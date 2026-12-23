import Canon.Lemmas.KhovanovRozansky.BaseIndex
import Canon.Lemmas.KhovanovRozansky.DifferentialEntries
import Canon.Lemmas.KhovanovRozansky.ForgetChains
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Marked diagrams without crossings

A marked diagram without crossings has one arc starting at each mark, and it goes to the next mark
on its circle.  The equations of a cycle of the factorizations, differentiated by a mark and read
with all marks set equal to `1`, say that certain coefficients are constant along each circle.

## Main results

* `KhovanovRozansky.LinkMarking.arcLoop`, `KhovanovRozansky.LinkMarking.existsUnique_fst`:
  the arcs.
* `KhovanovRozansky.LinkMarking.apply_eq_of_flow`: a flow on the arcs is constant on each circle.
* `KhovanovRozansky.LinkMarking.factorDifferential_apply_crossingless`: the differential.
-/

noncomputable section

open MvPolynomial
open MatrixFactorization (paritySign)

namespace KhovanovRozansky.LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} [IsEmpty X.1.Crossing] (m : LinkMarking X)

/-- Without crossings the diagram has no darts. -/
instance isEmpty_dart_crossingless : IsEmpty (TangleB.PD.ofLinkCode X.1).Dart :=
  ⟨fun d => d.elim (fun x => isEmptyElim (α := X.1.Crossing) x.1)
    fun p => p.elim (fun i => i.elim0) fun i => i.elim0⟩

/-- Every mark lies on a circle. -/
theorem exists_eq_loopMark (x : m.MarkVar) :
    ∃ l r, x = m.loopMark (linkOrientation X.1 X.2) l r := by
  rcases x with p | y | ⟨l, r⟩
  · exact p.elim (fun i => i.elim0) fun i => i.elim0
  · exact isEmptyElim y.1.1
  · exact ⟨l, r, rfl⟩

/-- The circle of a mark. -/
def markLoop (x : m.MarkVar) : Fin X.1.loops :=
  Sum.elim (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)
    (Sum.elim (fun y => isEmptyElim y.1.1) fun y => y.1) x

/-- A mark placed on a circle lies on that circle. -/
@[simp]
theorem markLoop_loopMark (l : Fin X.1.loops) (r : Fin (m.loopMarks l)) :
    m.markLoop (m.loopMark (linkOrientation X.1 X.2) l r) = l := rfl

/-- The circle of an arc, that of the mark at which it starts. -/
def arcLoop (a : Fin m.linkArcs.length) : Fin X.1.loops :=
  m.markLoop (m.linkArcs.get a).1

/-- Without crossings all arcs are those of the circles. -/
theorem linkArcs_eq_loopArcs :
    m.linkArcs = (List.ofFn (m.loopArcs (linkOrientation X.1 X.2))).flatten := by
  have h : allDarts (TangleB.PD.ofLinkCode X.1) = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun d => isEmptyElim d
  show (allDarts _).flatMap _ ++ _ = _
  rw [h]
  rfl

/-- The arcs are the pairs of a mark and the next one on its circle. -/
theorem mem_linkArcs {p : m.MarkVar × m.MarkVar} :
    p ∈ m.linkArcs ↔ ∃ l r, (m.loopMark (linkOrientation X.1 X.2) l r,
      m.loopMark (linkOrientation X.1 X.2) l (finRotate _ r)) = p := by
  rw [linkArcs_eq_loopArcs]
  simp only [List.mem_flatten, List.mem_ofFn, Marking.loopArcs]
  exact ⟨fun ⟨_, ⟨l, rfl⟩, h⟩ => ⟨l, List.mem_ofFn.1 h⟩,
    fun ⟨l, h⟩ => ⟨_, ⟨l, rfl⟩, List.mem_ofFn.2 h⟩⟩

/-- An arc joins a mark to the next one on its circle. -/
theorem exists_get_eq (a : Fin m.linkArcs.length) :
    ∃ l r, m.linkArcs.get a = (m.loopMark (linkOrientation X.1 X.2) l r,
      m.loopMark (linkOrientation X.1 X.2) l (finRotate _ r)) := by
  obtain ⟨l, r, h⟩ := m.mem_linkArcs.1 (List.get_mem m.linkArcs a)
  exact ⟨l, r, h.symm⟩

/-- Two arcs do not start at one mark. -/
theorem get_fst_injective : Function.Injective fun a => (m.linkArcs.get a).1 := by
  have hn : (m.linkArcs.map Prod.fst).Nodup := by
    rw [linkArcs_eq_loopArcs, List.map_flatten]
    refine List.nodup_flatten.2 ⟨?_, ?_⟩
    · intro L hL
      simp only [List.mem_map, List.mem_ofFn] at hL
      obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := hL
      rw [Marking.loopArcs, List.map_ofFn]
      refine List.nodup_ofFn.2 fun r r' h => ?_
      simpa [Marking.loopMark] using h
    · rw [List.map_ofFn, List.pairwise_ofFn]
      intro l l' hl x hx hx'
      simp only [Function.comp_apply, Marking.loopArcs, List.map_ofFn, List.mem_ofFn] at hx hx'
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨r', h⟩ := hx'
      exact hl.ne' (congrArg m.markLoop h)
  intro a b h
  have := List.nodup_iff_injective_get.1 hn (a₁ := Fin.cast (by simp) a)
    (a₂ := Fin.cast (by simp) b) (by simpa using h)
  exact Fin.ext (by simpa using congrArg Fin.val this)

/-- An arc starts at each mark. -/
theorem existsUnique_fst (x : m.MarkVar) :
    ∃! a, (m.linkArcs.get a).1 = x := by
  obtain ⟨l, r, rfl⟩ := m.exists_eq_loopMark x
  obtain ⟨a, ha⟩ := List.mem_iff_get.1 (m.mem_linkArcs.2 ⟨l, r, rfl⟩)
  exact ⟨a, congrArg Prod.fst ha,
    fun b hb => m.get_fst_injective (hb.trans (congrArg Prod.fst ha).symm)⟩

/-- The arc that starts at a mark. -/
def arcFrom (x : m.MarkVar) : Fin m.linkArcs.length :=
  (m.existsUnique_fst x).choose

/-- The arc from a mark starts there. -/
theorem get_arcFrom (l : Fin X.1.loops) (r : Fin (m.loopMarks l)) :
    m.linkArcs.get (m.arcFrom (m.loopMark (linkOrientation X.1 X.2) l r)) =
      (m.loopMark (linkOrientation X.1 X.2) l r,
        m.loopMark (linkOrientation X.1 X.2) l (finRotate _ r)) := by
  obtain ⟨a, ha⟩ := List.mem_iff_get.1 (m.mem_linkArcs.2 ⟨l, r, rfl⟩)
  rwa [show m.arcFrom (m.loopMark (linkOrientation X.1 X.2) l r) = a from
    ((m.existsUnique_fst _).choose_spec.2 a (congrArg Prod.fst ha)).symm]

/-- Every arc is the one from its mark. -/
theorem exists_eq_arcFrom (a : Fin m.linkArcs.length) :
    ∃ r, a = m.arcFrom (m.loopMark (linkOrientation X.1 X.2) (m.arcLoop a) r) := by
  obtain ⟨l, r, h⟩ := m.exists_get_eq a
  have hl : m.arcLoop a = l := congrArg (fun p : m.MarkVar × m.MarkVar => m.markLoop p.1) h
  subst hl
  exact ⟨r, m.get_fst_injective ((congrArg Prod.fst h).trans
    (congrArg Prod.fst (m.get_arcFrom (m.arcLoop a) r)).symm)⟩

/-- One arc ends at each mark. -/
theorem eq_of_snd_eq {a b : Fin m.linkArcs.length}
    (h : (m.linkArcs.get a).2 = (m.linkArcs.get b).2) : a = b := by
  obtain ⟨l, r, e⟩ := m.exists_get_eq a
  obtain ⟨l', r', e'⟩ := m.exists_get_eq b
  rw [e, e'] at h
  obtain ⟨el, er⟩ := Sigma.mk.inj (Sum.inr_injective (Sum.inr_injective h))
  subst el
  obtain rfl := (finRotate _).injective (eq_of_heq er)
  exact m.get_fst_injective ((congrArg Prod.fst e).trans (congrArg Prod.fst e').symm)

omit [IsEmpty X.1.Crossing] in
/-- The rotation takes a number to the next, before the last. -/
theorem finRotate_mk {M k : ℕ} (h : k + 1 < M) :
    finRotate M ⟨k, Nat.lt_of_succ_lt h⟩ = ⟨k + 1, h⟩ := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  refine Fin.ext ?_
  rw [finRotate_apply, Fin.val_add_one_of_lt]
  show k < M
  omega

open Classical in
/-- A weight on the arcs that is, at each mark, that of the arc coming in and of the arc going
out, is constant on each circle. -/
theorem apply_eq_of_flow (b : Fin m.linkArcs.length → ℚ)
    (hb : ∀ x, (∑ a, ((if (m.linkArcs.get a).2 = x then b a else 0) -
      if (m.linkArcs.get a).1 = x then b a else 0)) = 0)
    {a a' : Fin m.linkArcs.length} (h : m.arcLoop a = m.arcLoop a') : b a = b a' := by
  have hstep : ∀ l (r : Fin (m.loopMarks l)),
      b (m.arcFrom (m.loopMark (linkOrientation X.1 X.2) l r)) =
        b (m.arcFrom (m.loopMark (linkOrientation X.1 X.2) l (finRotate _ r))) := by
    intro l r
    have := hb (m.loopMark (linkOrientation X.1 X.2) l (finRotate _ r))
    rw [Finset.sum_sub_distrib, sub_eq_zero,
      Finset.sum_eq_single (m.arcFrom (m.loopMark (linkOrientation X.1 X.2) l r)),
      Finset.sum_eq_single
        (m.arcFrom (m.loopMark (linkOrientation X.1 X.2) l (finRotate _ r)))] at this
    · rwa [if_pos (congrArg Prod.snd (m.get_arcFrom l r)),
        if_pos (congrArg Prod.fst (m.get_arcFrom l _))] at this
    · exact fun c _ hc => if_neg fun e => hc (m.get_fst_injective
        (e.trans (congrArg Prod.fst (m.get_arcFrom l _)).symm))
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun c _ hc => if_neg fun e => hc (m.eq_of_snd_eq
        (e.trans (congrArg Prod.snd (m.get_arcFrom l r)).symm))
    · exact fun h => absurd (Finset.mem_univ _) h
  have hzero : ∀ l (r : Fin (m.loopMarks l)),
      b (m.arcFrom (m.loopMark (linkOrientation X.1 X.2) l r)) =
        b (m.arcFrom (m.loopMark (linkOrientation X.1 X.2) l ⟨0, r.pos⟩)) := by
    intro l ⟨r, hr⟩
    induction r with
    | zero => rfl
    | succ k ih =>
      refine Eq.trans ?_ (ih (by omega))
      rw [hstep l ⟨k, by omega⟩]
      rw [finRotate_mk hr]
  have heq : ∀ {l l'} (r : Fin (m.loopMarks l)) (r' : Fin (m.loopMarks l')), l = l' →
      b (m.arcFrom (m.loopMark (linkOrientation X.1 X.2) l r)) =
        b (m.arcFrom (m.loopMark (linkOrientation X.1 X.2) l' r')) := by
    rintro l _ r r' rfl
    exact (hzero l r).trans (hzero l r').symm
  obtain ⟨r, hr⟩ := m.exists_eq_arcFrom a
  obtain ⟨r', hr'⟩ := m.exists_eq_arcFrom a'
  exact (congrArg b hr).trans ((heq r r' h).trans (congrArg b hr').symm)

variable {n : ℕ} (hm : ∀ l, 0 < m.loopMarks l)

open Classical in
/-- The choice of the odd generator on the arcs of a set and of `1` on the others. -/
def onesIndex (S : Finset (Fin m.linkArcs.length)) : m.Index n
  | .inl c => isEmptyElim c
  | .inr (.inl a) => ((if a ∈ S then 1 else 0) : Fin 2)
  | .inr (.inr q) => ((isEmpty_marklessLoops hm).elim q)

omit [IsEmpty X.1.Crossing] in
/-- The arcs come in their order in the tensor product. -/
theorem positionEquiv_arc_lt_iff {a b : Fin m.linkArcs.length} :
    m.positionEquiv (.inr (.inl a)) < m.positionEquiv (.inr (.inl b)) ↔ a < b := by
  rw [Fin.lt_def, Fin.lt_def]
  simp [positionEquiv]

/-- A sum over the factors is one over the arcs. -/
theorem sum_position {A : Type*} [AddCommMonoid A] (hm : ∀ l, 0 < m.loopMarks l)
    (F : m.Position → A) : (∑ r, F r) = ∑ a, F (.inr (.inl a)) := by
  have := isEmpty_marklessLoops hm
  simp [Fintype.sum_sum_type]

open Classical in
/-- Every choice is that of a set of arcs. -/
theorem exists_eq_onesIndex (γ : m.Index n) : ∃ S, γ = m.onesIndex hm S := by
  refine ⟨Finset.univ.filter fun a => (show Fin 2 from γ (.inr (.inl a))) = 1, funext fun r => ?_⟩
  rcases r with c | a | q
  · exact isEmptyElim c
  · show (γ (.inr (.inl a)) : Fin 2) = if _ then 1 else 0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize (γ (.inr (.inl a)) : Fin 2) = x
    fin_cases x <;> simp
  · exact (isEmpty_marklessLoops hm).elim q

open Classical in
/-- The parities of the choice of a set add to its size, the degrees to `1 - n` times it. -/
theorem degrees_onesIndex (S : Finset (Fin m.linkArcs.length)) :
    pieceParity (m.tensorProduct n) (m.indexEquiv n (m.onesIndex hm S)) = (S.card : ZMod 2) ∧
      (m.indexEquiv n (m.onesIndex hm S)).1 = 0 ∧
      pieceDeg (m.tensorProduct n) (m.indexEquiv n (m.onesIndex hm S)) =
        S.card * (1 - (n : ℤ)) := by
  obtain ⟨hp, hh, hd⟩ := m.degrees_indexEquiv n (m.onesIndex hm S)
  rw [sum_position m hm] at hp hh hd
  refine ⟨hp.trans ?_, hh.trans (Finset.sum_eq_zero fun a _ => rfl), hd.trans ?_⟩
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.sum_ite_mem_eq S fun _ => ((1 : ℕ) : ZMod 2)]
    refine Finset.sum_congr rfl fun a _ => ?_
    show (((if a ∈ S then 1 else 0 : Fin 2) : ℕ) : ZMod 2) = _
    split <;> simp
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
      ← Finset.sum_ite_mem_eq S fun _ => ((1 : ℕ) : ℤ) * (1 - (n : ℤ))]
    refine Finset.sum_congr rfl fun a _ => ?_
    show (if (if a ∈ S then 1 else 0 : Fin 2) = 0 then (0 : ℤ) else n + 1 - 2 * n) = _
    split_ifs <;> simp_all; ring

/-- What a tridegree says of the coefficient of a set of arcs. -/
theorem HasTridegree.of_onesIndex {ε : ZMod 2} {i j : ℤ} {v : m.Chain n}
    (hv : m.HasTridegree n ε i j v) {S : Finset (Fin m.linkArcs.length)}
    {d : m.MarkVar →₀ ℕ} (hd : d ∈ (v (m.onesIndex hm S)).support) :
    (S.card : ZMod 2) = ε ∧ 0 = i ∧ S.card * (1 - (n : ℤ)) + 2 * (d.degree : ℕ) = j := by
  obtain ⟨hp, hh, hg⟩ := m.degrees_onesIndex hm (n := n) S
  obtain ⟨h₁, h₂, h₃⟩ := hv _ d hd
  exact ⟨hp.symm.trans h₁, hh.symm.trans h₂, (congrArg (· + _) hg.symm).trans h₃⟩

/-- A coefficient all of whose terms have degree `k` is homogeneous. -/
theorem HasTridegree.isHomogeneous_apply {ε : ZMod 2} {i j : ℤ} {v : m.Chain n}
    (hv : m.HasTridegree n ε i j v) (S : Finset (Fin m.linkArcs.length)) {k : ℕ}
    (hk : j = S.card * (1 - (n : ℤ)) + 2 * k) :
    MvPolynomial.IsHomogeneous (v (m.onesIndex hm S)) k := by
  intro d hd
  have h := (hv.of_onesIndex m hm (mem_support_iff.2 hd)).2.2
  rw [show Finsupp.weight (1 : m.MarkVar → ℕ) d = d.degree from
    (DFunLike.congr_fun Finsupp.degree_eq_weight_one d).symm]
  omega

open Classical in
/-- The differential of the factorizations, on the choices of sets of arcs. -/
theorem factorDifferential_apply_crossingless (v : m.Chain n)
    (S : Finset (Fin m.linkArcs.length)) :
    m.factorDifferential n v (m.onesIndex hm S) =
      ∑ a, paritySign ((S.filter (· < a)).card : ZMod 2) •
        if a ∈ S then
          arcPoly n (MvPolynomial.X (m.linkArcs.get a).2) (MvPolynomial.X (m.linkArcs.get a).1) *
            v (m.onesIndex hm (S.erase a))
        else (MvPolynomial.X (m.linkArcs.get a).2 - MvPolynomial.X (m.linkArcs.get a).1) *
            v (m.onesIndex hm (insert a S)) := by
  rw [factorDifferential_apply, sum_position m hm]
  refine Finset.sum_congr rfl fun a _ => congrArg₂ (· • ·) (congrArg paritySign ?_) ?_
  · rw [sum_position m hm, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
      ← Finset.sum_ite_mem_eq S fun b => if b < a then ((1 : ℕ) : ZMod 2) else 0]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine (if_congr (m.positionEquiv_arc_lt_iff (a := b) (b := a)) rfl rfl).trans ?_
    show (if b < a then (((if b ∈ S then 1 else 0 : Fin 2) : ℕ) : ZMod 2) else 0) = _
    split_ifs <;> simp
  · have hup : ∀ h : Fin 2, Function.update (m.onesIndex hm S : m.Index n) (.inr (.inl a)) h =
        m.onesIndex hm (if h = 1 then insert a S else S.erase a) := by
      intro h
      funext r
      rcases r with c | b | q
      · exact isEmptyElim c
      · by_cases e : b = a
        · subst e
          rw [Function.update_self]
          show h = if _ then 1 else 0
          fin_cases h <;> simp
        · rw [Function.update_of_ne (by simpa using e)]
          show (if b ∈ S then 1 else 0 : Fin 2) = if _ then 1 else 0
          fin_cases h <;> simp [e]
      · exact (isEmpty_marklessLoops hm).elim q
    refine (Fin.sum_univ_two fun h : Fin 2 =>
      m.dEntry n (.inr (.inl a)) (m.onesIndex hm S (.inr (.inl a))) h *
        v (Function.update (m.onesIndex hm S) (.inr (.inl a)) h)).trans ?_
    rw [hup, hup]
    simp only [dEntry, onesIndex]
    by_cases ha : a ∈ S <;> simp [ha]

/-- All marks set equal to `1`. -/
abbrev evalOne : MvPolynomial m.MarkVar ℚ →+* ℚ :=
  MvPolynomial.eval fun _ => 1

open Classical in
/-- The weight of an arc at a set of arcs in a chain: its coefficient with the arc put in, with
all marks equal to `1` and with the Koszul sign. -/
def flowWeight (v : m.Chain n) (S : Finset (Fin m.linkArcs.length))
    (a : Fin m.linkArcs.length) : ℚ :=
  if a ∈ S then 0
  else (paritySign ((S.filter (· < a)).card : ZMod 2) : ℚ) *
    m.evalOne (v (m.onesIndex hm (insert a S)))

open Classical in
/-- At a set of arcs from which a cycle has nothing with one arc less, the weights of the other
arcs are a flow, so constant on each circle. -/
theorem flowWeight_eq {v : m.Chain n} (hv : m.factorDifferential n v = 0)
    {S : Finset (Fin m.linkArcs.length)} (hS : ∀ a ∈ S, v (m.onesIndex hm (S.erase a)) = 0)
    {a a' : Fin m.linkArcs.length} (h : m.arcLoop a = m.arcLoop a') :
    m.flowWeight hm v S a = m.flowWeight hm v S a' := by
  refine m.apply_eq_of_flow _ (fun x => ?_) h
  have h₀ := congrArg (fun p => m.evalOne (pderiv x p))
    ((m.factorDifferential_apply_crossingless hm v S).symm.trans
      ((DFunLike.congr_fun hv _).trans Finsupp.zero_apply))
  simp only [map_sum, map_zero, map_zsmul] at h₀
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h₀
  rw [flowWeight]
  by_cases hb : b ∈ S
  · simp [hb, hS b hb]
  · simp only [if_neg hb, pderiv_mul, map_add, map_mul, map_sub, pderiv_X, eval_X, sub_self,
      zero_mul, add_zero, zsmul_eq_mul]
    simp only [Pi.single_apply]
    split_ifs <;> simp

end KhovanovRozansky.LinkMarking

end
