import Canon.Lemmas.KhovanovRozansky.CrossinglessHomology
import Canon.Lemmas.KhovanovRozansky.MorseUnique

/-!
# The saddle from one circle to two circles has one map

Whatever the numbers of marks and the arcs inside the disc, the maps `η` of a saddle from a circle
to two circles induce one map of homology up to a non-zero factor: the class of `Xᵏ` goes to a
multiple of the sum of `X₁ᵃX₂ᵇ` with `a + b = n - 1 + k`, and the multiple is not zero.

## Main results

* `KhovanovRozansky.DiscMatching.exists_coeff_of_split`: the values of such a map;
* `KhovanovRozansky.DiscMatching.homologyMap_eq_of_split`: two of them give one morphism.
-/

noncomputable section

open MvPolynomial
open MatrixFactorization (paritySign)
open scoped DirectSum

namespace KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

namespace LinkMarking

open Classical in
/-- An exchange has no value where the factor does not have its new basis element. -/
theorem replaceGen_apply_of_ne (m : LinkMarking X) (r : m.Position) (a b : FactorGen n (m.kind r))
    (w : m.Chain n) {γ : m.Index n} (hγ : γ r ≠ b) : m.replaceGen n r a b w γ = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single δ p =>
    rw [replaceGen, Finsupp.linearCombination_single, Finsupp.smul_apply]
    split_ifs with h
    · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne fun e => hγ (by rw [e, Function.update_self]),
        smul_zero, smul_zero]
    · rw [Finsupp.zero_apply, smul_zero]

variable [IsEmpty X.1.Crossing] (m : LinkMarking X) (hm : ∀ l, 0 < m.loopMarks l)

open Classical in
/-- Putting in an arc at a choice of a set. -/
theorem arcUp_onesIndex {S : Finset (Fin m.linkArcs.length)} {a : Fin m.linkArcs.length}
    (ha : a ∉ S) (p : MvPolynomial m.MarkVar ℚ) :
    m.arcUp n a (Finsupp.single (m.onesIndex hm S) p) =
      paritySign ((S.filter (· < a)).card : ZMod 2) •
        Finsupp.single (m.onesIndex hm (insert a S)) p := by
  have hS : (m.onesIndex hm S : m.Index n) (.inr (.inl a)) = (0 : Fin 2) := if_neg ha
  conv_lhs => rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, arcUp,
    replaceGen_single _ _ _ _ _ hS]
  have hup : Function.update (m.onesIndex hm S : m.Index n) (.inr (.inl a)) (1 : Fin 2) =
      m.onesIndex hm (insert a S) := funext fun r => by
    rcases r with c | b | q
    · exact isEmptyElim c
    · by_cases e : b = a
      · subst e
        rw [Function.update_self]
        show (1 : Fin 2) = if _ then 1 else 0
        simp
      · rw [Function.update_of_ne (by simpa using e)]
        show (if b ∈ S then 1 else 0 : Fin 2) = if _ then 1 else 0
        simp [e]
    · exact (isEmpty_marklessLoops hm).elim q
  rw [hup, smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine congrArg₂ (· • ·) ?_ rfl
  have hsum : (∑ s, if m.positionEquiv s < m.positionEquiv (.inr (.inl a)) then
      genParity n (m.kind s) ((m.onesIndex hm S : m.Index n) s) else 0) =
      ((S.filter (· < a)).card : ZMod 2) := by
    rw [sum_position m hm, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
      ← Finset.sum_ite_mem_eq S fun b => if b < a then ((1 : ℕ) : ZMod 2) else 0]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine (if_congr (m.positionEquiv_arc_lt_iff (a := b) (b := a)) rfl rfl).trans ?_
    show (if b < a then (((if b ∈ S then 1 else 0 : Fin 2) : ℕ) : ZMod 2) else 0) = _
    split_ifs <;> simp
  rw [passSign, hsum]
  simp [genParity, genHeight]

open Classical in
/-- The base element is the choice of no arc. -/
theorem isBase_onesIndex_empty : m.IsBase n (m.onesIndex hm ∅) :=
  ⟨fun c => isEmptyElim c, fun a =>
    (if_neg (Finset.notMem_empty a) : ((if a ∈ (∅ : Finset _) then 1 else 0) : Fin 2) = 0)⟩

omit [IsEmpty X.1.Crossing] in
/-- A homogeneous coefficient of degree zero is its value at `1`. -/
theorem eq_C_evalOne {p : MvPolynomial m.MarkVar ℚ} (hp : p.IsHomogeneous 0) :
    p = MvPolynomial.C (m.evalOne p) := by
  have h := (totalDegree_zero_iff_isHomogeneous _).2 hp
  obtain ⟨r, rfl⟩ : ∃ r, p = MvPolynomial.C r := ⟨_, totalDegree_eq_zero_iff_eq_C.1 h⟩
  rw [eval_C]

open Classical in
/-- Some cycle has coefficient `1` at the closing arcs and the parity and degree of the class
`1`. -/
theorem exists_closing_cycle (hn : 0 < n) {j : ℤ} (hj : j = X.1.loops * (1 - (n : ℤ)))
    (hspan : Submodule.span ℚ {z : linkHomology n X.1 X.2 0 j | ∃ ε v,
      m.HasTridegree n ε 0 j v ∧ m.factorDifferential n v = 0 ∧
        KhovanovRozansky.Represents n X ε 0 j (m.forget n v) z} = ⊤) :
    ∃ v, m.HasTridegree n (X.1.loops : ZMod 2) 0 j v ∧ m.factorDifferential n v = 0 ∧
      v (m.onesIndex hm m.closingArcs) = 1 := by
  obtain ⟨μ₀, hμ₀⟩ := exists_loopExponent_eq (X := X) (n := n) 0 fun _ => hn
  have ht : (minimalMarking X).HasTridegree n (X.1.loops : ZMod 2) 0 j (Finsupp.single μ₀ 1) := by
    simpa [hμ₀, hj] using hasTridegree_single_crossingless (X := X) (n := n) μ₀
  obtain ⟨z₀, hz₀⟩ := exists_represents (isCycle_single ht)
  -- some cycle has a coefficient at the closing arcs
  obtain ⟨ε, v, hv, hd, hne⟩ : ∃ ε v, m.HasTridegree n ε 0 j v ∧
      m.factorDifferential n v = 0 ∧ m.forget n v ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (⊤ : Submodule ℚ (linkHomology n X.1 X.2 0 j)) ≤ ⊥ := by
      rw [← hspan, Submodule.span_le]
      rintro z ⟨ε, v, hv, hd, hr⟩
      rw [hall ε v hv hd] at hr
      exact hr.eq (by simpa using hr.smul 0)
    obtain rfl : z₀ = 0 := (Submodule.mem_bot ℚ).1 (h0 Submodule.mem_top)
    have := DFunLike.congr_fun (eq_zero_of_represents_zero_crossingless hz₀) μ₀
    simp at this
  have hp : v (m.onesIndex hm m.closingArcs) ≠ 0 := by
    intro h
    refine hne (Finsupp.ext fun μ => ?_)
    rw [forget_apply_crossingless m hm, h]
    simp
  obtain ⟨d, hdp⟩ := MvPolynomial.ne_zero_iff.1 hp
  obtain ⟨hε, -, -⟩ := hv.of_onesIndex m hm (mem_support_iff.2 hdp)
  rw [m.card_closingArcs hm] at hε
  subst hε
  have hC := m.eq_C_evalOne (hv.isHomogeneous_apply m hm m.closingArcs
    (by rw [m.card_closingArcs hm, hj, Nat.cast_zero, mul_zero, add_zero]))
  set b := m.evalOne (v (m.onesIndex hm m.closingArcs))
  have hb0 : b ≠ 0 := fun e => hp (by rw [hC, e, map_zero])
  refine ⟨b⁻¹ • v, fun γ a ha => hv γ a ?_, by rw [LinearMap.map_smul_of_tower, hd, smul_zero],
    by rw [Finsupp.smul_apply, hC, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hb0, map_one]⟩
  rw [Finsupp.smul_apply] at ha
  exact support_smul ha

open Classical in
/-- A circle has a cycle over its class `1` that is `1` on each arc alone. -/
theorem exists_unit_cycle (hn : 0 < n) (h1 : X.1.loops = 1)
    (hspan : Submodule.span ℚ {z : linkHomology n X.1 X.2 0 (1 - (n : ℤ)) | ∃ ε v,
      m.HasTridegree n ε 0 (1 - (n : ℤ)) v ∧ m.factorDifferential n v = 0 ∧
        KhovanovRozansky.Represents n X ε 0 (1 - (n : ℤ)) (m.forget n v) z} = ⊤) :
    ∃ v, m.HasTridegree n 1 0 (1 - (n : ℤ)) v ∧ m.factorDifferential n v = 0 ∧
      ∀ a, v (m.onesIndex hm {a}) = 1 := by
  obtain ⟨v, hv, hd, h⟩ := m.exists_closing_cycle hm hn
    (by rw [show (X.1.loops : ℤ) = 1 by simp [h1], one_mul]) hspan
  rw [show ((X.1.loops : ℕ) : ZMod 2) = 1 by simp [h1]] at hv
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.1 ((m.card_closingArcs hm).trans h1)
  refine ⟨v, hv, hd, fun a => ?_⟩
  have he := m.flowWeight_eq hm hd (S := ∅) (by simp) (a := a) (a' := a₀)
    (Fin.ext (by have := (m.arcLoop a).isLt; have := (m.arcLoop a₀).isLt; omega))
  rw [ha₀] at h
  simp only [flowWeight, Finset.notMem_empty, if_false, insert_empty_eq, h, map_one,
    Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
    show paritySign (0 : ZMod 2) = 1 from rfl, Int.cast_one, one_mul] at he
  rw [m.eq_C_evalOne (hv.isHomogeneous_apply m hm {a} (by simp)), he, map_one]

open Classical in
/-- A cycle of parity `0` and of degree at most zero has nothing without arcs. -/
theorem apply_empty_eq_zero {u : m.Chain n} {j : ℤ} (hu : m.HasTridegree n 0 0 j u) (hj : j ≤ 0)
    (hd : m.factorDifferential n u = 0) (p : Fin m.linkArcs.length) :
    u (m.onesIndex hm ∅) = 0 := by
  have hC : MvPolynomial.IsHomogeneous (u (m.onesIndex hm ∅)) 0 := fun d hd => by
    have h := (hu.of_onesIndex m hm (mem_support_iff.2 hd)).2.2
    rw [show Finsupp.weight (1 : m.MarkVar → ℕ) d = d.degree from
      (DFunLike.congr_fun Finsupp.degree_eq_weight_one d).symm]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add] at h
    omega
  have h := congrArg m.evalOne ((m.factorDifferential_apply_crossingless hm u {p}).symm.trans
    ((DFunLike.congr_fun hd _).trans Finsupp.zero_apply))
  rw [map_sum, Finset.sum_eq_single p] at h
  · rw [map_zero, map_zsmul, if_pos (Finset.mem_singleton_self p), Finset.erase_singleton,
      map_mul] at h
    rw [m.eq_C_evalOne hC]
    have hpi : m.evalOne (arcPoly n (MvPolynomial.X (m.linkArcs.get p).2)
        (MvPolynomial.X (m.linkArcs.get p).1)) = (n + 1 : ℕ) := by
      simp [arcPoly]
    rw [hpi] at h
    rw [Finset.filter_singleton, if_neg (lt_irrefl p)] at h
    simp only [Finset.card_empty, Nat.cast_zero, paritySign, if_true, one_smul, mul_eq_zero] at h
    rw [h.resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)), map_zero]
  · intro b _ hb
    rw [if_neg (by simpa using hb)]
    simp
  · exact fun h => absurd (Finset.mem_univ _) h

open Classical in
/-- The weight of an arc at another is, up to a sign, the value at the two. -/
theorem flowWeight_singleton_ne_zero_iff {u : m.Chain n} {p q : Fin m.linkArcs.length} :
    m.flowWeight hm u {p} q ≠ 0 ↔ p ≠ q ∧ m.evalOne (u (m.onesIndex hm {p, q})) ≠ 0 := by
  by_cases h : p = q
  · subst h
    simp [flowWeight]
  simp only [flowWeight, Finset.mem_singleton, if_neg (Ne.symm h), Finset.filter_singleton,
    Finset.pair_comm p q, ne_eq, h, not_false_eq_true, true_and, mul_eq_zero]
  split_ifs <;> simp [paritySign]

open Classical in
/-- Without a coefficient at no arc, a cycle with a value at two arcs has them on two circles, and
with two circles it has a value at any two such arcs. -/
theorem evalOne_pair_ne_zero {u : m.Chain n} (h0 : u (m.onesIndex hm ∅) = 0)
    (hd : m.factorDifferential n u = 0) {p q : Fin m.linkArcs.length} (hpq : p ≠ q)
    (hne : m.evalOne (u (m.onesIndex hm {p, q})) ≠ 0) :
    m.arcLoop p ≠ m.arcLoop q ∧ (X.1.loops = 2 → ∀ p' q', m.arcLoop p' ≠ m.arcLoop q' →
      m.evalOne (u (m.onesIndex hm {p', q'})) ≠ 0) := by
  have hflow : ∀ i {a a'}, m.arcLoop a = m.arcLoop a' →
      m.flowWeight hm u {i} a = m.flowWeight hm u {i} a' := fun i _ _ h =>
    m.flowWeight_eq hm hd (fun c hc => by
      obtain rfl := Finset.mem_singleton.1 hc
      rwa [Finset.erase_singleton]) h
  have hpl : m.arcLoop p ≠ m.arcLoop q := fun h => (m.flowWeight_singleton_ne_zero_iff hm).2
    ⟨hpq, hne⟩ ((hflow p h.symm).trans (if_pos (Finset.mem_singleton_self p)))
  refine ⟨hpl, fun h2 p' q' hl => ?_⟩
  -- move one arc of a pair along its circle
  have move : ∀ i a a', m.arcLoop a = m.arcLoop a' → m.arcLoop i ≠ m.arcLoop a' →
      m.evalOne (u (m.onesIndex hm {i, a})) ≠ 0 →
      m.evalOne (u (m.onesIndex hm {i, a'})) ≠ 0 := fun i a a' h hia hne => by
    refine ((m.flowWeight_singleton_ne_zero_iff hm).1 ?_).2
    rw [← hflow i h]
    exact (m.flowWeight_singleton_ne_zero_iff hm).2 ⟨fun e => hia (e ▸ h), hne⟩
  have hcases : ∀ l l' l'' : Fin X.1.loops, l' ≠ l'' → l = l' ∨ l = l'' := fun l l' l'' h => by
    have := l.isLt; have := l'.isLt; have := l''.isLt
    simp only [Fin.ext_iff, ne_eq] at h ⊢
    omega
  rcases hcases (m.arcLoop p) _ _ hl with hP | hP
  · have hQ : m.arcLoop q = m.arcLoop q' :=
      (hcases _ _ _ hl).resolve_left fun e => hpl (hP.trans e.symm)
    have h₁ := move p q q' hQ (hP ▸ hl) hne
    rw [Finset.pair_comm] at h₁ ⊢
    exact move q' p p' hP hl.symm h₁
  · have hQ : m.arcLoop q = m.arcLoop p' :=
      (hcases _ _ _ hl).resolve_right fun e => hpl (hP.trans e.symm)
    have h₁ := move p q p' hQ (hP ▸ hl.symm) hne
    rw [Finset.pair_comm] at h₁
    exact move p' p q' hP hl h₁

open Classical in
/-- With two circles, a cycle of parity `0` and degree `0` that at two arcs has a value not zero
has one at the closing arcs. -/
theorem evalOne_closingArcs_ne_zero (h2 : X.1.loops = 2) {u : m.Chain n}
    (hu : m.HasTridegree n 0 0 0 u) (hd : m.factorDifferential n u = 0)
    {p q : Fin m.linkArcs.length} (hpq : p ≠ q)
    (hne : m.evalOne (u (m.onesIndex hm {p, q})) ≠ 0) :
    m.evalOne (u (m.onesIndex hm m.closingArcs)) ≠ 0 := by
  obtain ⟨A, B, hAB, hC⟩ := Finset.card_eq_two.1 ((m.card_closingArcs hm).trans h2)
  rw [hC]
  exact (m.evalOne_pair_ne_zero hm (m.apply_empty_eq_zero hm hu le_rfl hd p) hd hpq hne).2 h2 A B
    fun h => hAB (m.eq_of_mem_closingArcs (by simp [hC]) (by simp [hC]) h)

end LinkMarking

namespace DiscMatching

variable [IsEmpty X.1.Crossing] [IsEmpty Y.1.Crossing] {L : DiscMatching X Y}
  {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

omit [IsEmpty X.1.Crossing] [IsEmpty Y.1.Crossing] in
open Classical in
/-- The arcs inside a saddle are the two named. -/
theorem eq_or_eq_of_positions_eq_none (hI : L.HasInside 0 2 0)
    {j₁ j₂ : Fin L.marking.linkArcs.length} (hj : j₁ ≠ j₂)
    (hp₁ : L.positions (.inr (.inl j₁)) = none) (hp₂ : L.positions (.inr (.inl j₂)) = none)
    {a : Fin L.marking.linkArcs.length} (ha : L.positions (.inr (.inl a)) = none) :
    a = j₁ ∨ a = j₂ := by
  by_contra hne
  rw [not_or] at hne
  have : 2 < Nat.card {a : Fin L.marking.linkArcs.length //
      L.positions (.inr (.inl a)) = none} := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.two_lt_card_iff.2 ⟨⟨a, ha⟩, ⟨j₁, hp₁⟩, ⟨j₂, hp₂⟩,
      fun e => hne.1 (congrArg Subtype.val e), fun e => hne.2 (congrArg Subtype.val e),
      fun e => hj (congrArg Subtype.val e)⟩
  have := hI.2.1
  omega

open Classical in
/-- A choice with an arc outside goes to none with only arcs inside. -/
theorem apply_single_eq_zero_of_outside (hlin : L.IsOutsideLinear n 1 0 g)
    (hm : ∀ l, 0 < L.marking.loopMarks l) (hm' : ∀ l, 0 < L.marking'.loopMarks l)
    (hk : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r')
    {T : Finset (Fin L.marking'.linkArcs.length)}
    (hT : ∀ a' ∈ T, L.positions.symm (.inr (.inl a')) = none)
    {S : Finset (Fin L.marking.linkArcs.length)} (p : MvPolynomial L.marking.MarkVar ℚ)
    {a : Fin L.marking.linkArcs.length} (ha : a ∈ S)
    (hpos : L.positions (.inr (.inl a)) ≠ none) :
    g (Finsupp.single (L.marking.onesIndex hm S) p) (L.marking'.onesIndex hm' T) = 0 := by
  obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 hpos
  have e := hk _ _ hr'
  rcases r' with c' | a' | q
  · exact isEmptyElim c'
  · have hnot : a' ∉ T := fun h => by
      have hs : L.positions.symm (.inr (.inl a')) = some (.inr (.inl a)) :=
        L.positions.eq_some_iff.2 hr'
      rw [hT a' h] at hs
      exact absurd hs (by simp)
    have h := DFunLike.congr_fun (hlin.2 _ _ hr' e (0 : Fin 2) (1 : Fin 2)
      (Finsupp.single (L.marking.onesIndex hm (S.erase a)) p)) (L.marking'.onesIndex hm' T)
    rw [Finsupp.smul_apply, LinkMarking.replaceGen_apply_of_ne _ _ _ _ _
      (γ := L.marking'.onesIndex hm' T) (by
        show (if a' ∈ T then 1 else 0 : Fin 2) ≠ 1
        simp [hnot]), smul_zero] at h
    have hup := L.marking.arcUp_onesIndex (n := n) hm (Finset.notMem_erase a S) p
    rw [LinkMarking.arcUp] at hup
    rw [hup, Finset.insert_erase ha, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul] at h
    refine (mul_eq_zero.1 h).resolve_left ?_
    simp only [paritySign]
    split_ifs <;> simp
  · exact (LinkMarking.isEmpty_marklessLoops hm').elim q

open Classical in
/-- At a choice of arcs inside a saddle only the choices of arcs inside contribute. -/
theorem apply_onesIndex_inside (hlin : L.IsOutsideLinear n 1 0 g)
    (hm : ∀ l, 0 < L.marking.loopMarks l) (hm' : ∀ l, 0 < L.marking'.loopMarks l)
    (hk : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r')
    (hI : L.HasInside 0 2 0) {j₁ j₂ : Fin L.marking.linkArcs.length} (hj : j₁ ≠ j₂)
    (hp₁ : L.positions (.inr (.inl j₁)) = none) (hp₂ : L.positions (.inr (.inl j₂)) = none)
    {T : Finset (Fin L.marking'.linkArcs.length)}
    (hT : ∀ a' ∈ T, L.positions.symm (.inr (.inl a')) = none) (v : L.marking.Chain n) :
    g v (L.marking'.onesIndex hm' T) =
      g (Finsupp.single (L.marking.onesIndex hm ∅) (v (L.marking.onesIndex hm ∅)))
          (L.marking'.onesIndex hm' T) +
        g (Finsupp.single (L.marking.onesIndex hm {j₁}) (v (L.marking.onesIndex hm {j₁})))
          (L.marking'.onesIndex hm' T) +
        g (Finsupp.single (L.marking.onesIndex hm {j₂}) (v (L.marking.onesIndex hm {j₂})))
          (L.marking'.onesIndex hm' T) +
        g (Finsupp.single (L.marking.onesIndex hm {j₁, j₂}) (v (L.marking.onesIndex hm {j₁, j₂})))
          (L.marking'.onesIndex hm' T) := by
  have hinj : Function.Injective fun S => (L.marking.onesIndex hm S : L.marking.Index n) := by
    intro S S' e
    refine Finset.ext fun a => ?_
    have := congrFun e (.inr (.inl a))
    change (if a ∈ S then (1 : Fin 2) else 0) = if a ∈ S' then 1 else 0 at this
    split_ifs at this <;> simp_all
  have hv : v = ∑ S, Finsupp.single (L.marking.onesIndex hm S) (v (L.marking.onesIndex hm S)) := by
    refine Finsupp.ext fun γ => ?_
    obtain ⟨S, rfl⟩ := L.marking.exists_eq_onesIndex hm γ
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single S
      (fun S' _ h => Finsupp.single_eq_of_ne fun e => h (hinj e).symm)
      (fun h => absurd (Finset.mem_univ S) h), Finsupp.single_eq_same]
  conv_lhs => rw [hv, map_sum, Finsupp.finsetSum_apply]
  rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset _).powerset) fun S _ hS => ?_]
  · have hj' : j₁ ∉ ({j₂} : Finset _) := by simpa using hj
    have hp : ({j₂} : Finset (Fin L.marking.linkArcs.length)).powerset = {∅, {j₂}} := by
      ext S; simp [Finset.subset_singleton_iff]
    rw [Finset.sum_powerset_insert hj', hp, Finset.sum_pair (Finset.singleton_ne_empty _).symm,
      Finset.sum_pair (Finset.singleton_ne_empty _).symm, insert_empty_eq]
    abel
  · obtain ⟨a, ha, hne⟩ := Finset.not_subset.1 fun h => hS (Finset.mem_powerset.2 h)
    refine apply_single_eq_zero_of_outside hlin hm hm' hk hT _ ha fun h => hne ?_
    simpa using eq_or_eq_of_positions_eq_none hI hj hp₁ hp₂ h

open Classical in
/-- The value of the saddle map of a cycle that is `1` on each arc alone is not zero at the two
arcs inside. -/
theorem exists_pair_evalOne_ne_zero (hn : 0 < n) {r : MvPolynomial (Fin 4) ℚ}
    (hg : L.IsSaddleMap n r g)
    (hI : L.HasInside 0 2 0) (hm : ∀ l, 0 < L.marking.loopMarks l)
    (hm' : ∀ l, 0 < L.marking'.loopMarks l)
    (hk : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r')
    {v : L.marking.Chain n} {j : ℤ} (hv : L.marking.HasTridegree n 1 0 j v)
    (h1 : ∀ a, v (L.marking.onesIndex hm {a}) = 1) :
    ∃ p q, p ≠ q ∧
      L.marking'.evalOne (g v (L.marking'.onesIndex hm' {p, q})) ≠ 0 := by
  obtain ⟨hlin, j₁, j₂, j₁', j₂', x, x', c, hc, hj, hj', hp₁, hp₂, hq₁, hq₂, -, -, -, -, -, hv'⟩ :=
    hg
  refine ⟨j₁', j₂', hj', ?_⟩
  set T : L.marking'.Index n := L.marking'.onesIndex hm' {j₁', j₂'} with hT
  set e₁ : L.marking.Chain n := Finsupp.single (L.marking.onesIndex hm {j₁}) 1 with he₁
  set e₂ : L.marking.Chain n := Finsupp.single (L.marking.onesIndex hm {j₂}) 1 with he₂
  -- by parity only the two choices of one arc inside contribute
  have hpar : ∀ S : Finset (Fin L.marking.linkArcs.length), (S.card : ZMod 2) ≠ 1 →
      v (L.marking.onesIndex hm S) = 0 := fun S hS => by
    by_contra h
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 h
    exact hS (hv.of_onesIndex L.marking hm (mem_support_iff.2 hd)).1
  have hvT : g v T = g e₁ T + g e₂ T := by
    rw [apply_onesIndex_inside hlin hm hm' hk hI hj hp₁ hp₂ (by simp [hq₁, hq₂]) v, h1, h1,
      hpar ∅ (by simp), hpar {j₁, j₂} (by rw [Finset.card_pair hj]; decide)]
    simp [he₁, he₂, hT]
  obtain ⟨-, -, v₁, v₂⟩ := hv' _ _ (L.marking.isBase_onesIndex_empty hm)
    (L.marking'.isBase_onesIndex_empty hm')
  rw [LinkMarking.arcUp_onesIndex _ _ (Finset.notMem_empty _)] at v₁ v₂
  rw [Finset.filter_empty, Finset.card_empty, Nat.cast_zero] at v₁ v₂
  simp only [show paritySign (0 : ZMod 2) = 1 from rfl, one_smul, insert_empty_eq] at v₁ v₂
  rw [LinkMarking.arcUp_onesIndex _ _ (Finset.notMem_empty _)] at v₁ v₂
  rw [Finset.filter_empty, Finset.card_empty, Nat.cast_zero] at v₁ v₂
  simp only [show paritySign (0 : ZMod 2) = 1 from rfl, one_smul, insert_empty_eq] at v₁ v₂
  rw [LinkMarking.arcUp_onesIndex _ _ (by simpa using Ne.symm hj')] at v₁ v₂
  rw [Finset.pair_comm] at v₁ v₂
  have hT0 : T ≠ L.marking'.onesIndex hm' ∅ := fun e => by
    have := congrFun e (.inr (.inl j₁'))
    change (if j₁' ∈ ({j₁', j₂'} : Finset _) then (1 : Fin 2) else 0) =
      if j₁' ∈ (∅ : Finset _) then 1 else 0 at this
    simp at this
  have hev : L.marking'.evalOne (g v T) =
      c * paritySign ((({j₁'} : Finset _).filter (· < j₂')).card : ZMod 2) *
        (MvPolynomial.eval (fun _ => 1) ((saddleMatrices n r).2 1 0) +
          MvPolynomial.eval (fun _ => 1) ((saddleMatrices n r).2 1 1)) := by
    rw [hvT, he₁, he₂, v₁, v₂]
    simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, ← hT,
      Finsupp.single_eq_of_ne hT0, Finsupp.single_eq_same, mul_zero, zero_add, map_add,
      smul_eq_C_mul, map_mul, eval_C, zsmul_eq_mul, map_intCast, eval_rename, mul_one,
      Function.comp_def]
    ring
  have hsp : ∀ a b d : Fin 4, MvPolynomial.eval (fun _ => (1 : ℚ))
      (saddlePoly n (MvPolynomial.X a) (MvPolynomial.X b) (MvPolynomial.X d)) =
      1 / 2 * ∑ i ∈ Finset.range n, ((n - i : ℕ) : ℚ) := fun a b d => by
    simp [saddlePoly]
  rw [hev]
  simp only [saddleMatrices, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, map_sub, map_add,
    map_neg, map_mul, eval_X, sub_self, hsp]
  refine mul_ne_zero (mul_ne_zero (show c ≠ 0 by rcases hc with rfl | rfl <;> norm_num) ?_) ?_
  · simp only [paritySign]
    split_ifs <;> simp
  · have hs : 0 < ∑ i ∈ Finset.range n, ((n - i : ℕ) : ℚ) :=
      Finset.sum_pos (fun i hi => Nat.cast_pos.2 (by have := Finset.mem_range.1 hi; omega))
        ⟨0, Finset.mem_range.2 hn⟩
    intro h
    linarith

open Classical in
/-- The values of the map of a saddle from one circle to two. -/
theorem exists_coeff_of_split (hn : 0 < n) (hX : X.1.loops = 1) (hY : Y.1.loops = 2)
    (hg : L.IsMorseMap n .saddle g)
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)}
    {q : ℤ} (hq : q = (n : ℤ) - 1) (hφ : L.Induces n 1 0 q g φ) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ (μ : (minimalMarking X).Index n) ε i j
        (z : linkHomology n X.1 X.2 i j), (minimalMarking X).HasTridegree n ε i j
          (Finsupp.single μ 1) → Represents n X ε i j (Finsupp.single μ 1) z →
      ∃ z' h', φ (DirectSum.lof ℚ (ℤ × ℤ)
          (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) (i, j) z) =
          DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2))
            (i, j + q) z' ∧
        Represents n Y (ε + 1) i (j + q) h' z' ∧
        ∀ μ', h' μ' = MvPolynomial.C
          (if (LinkMarking.loopExponent n μ').degree =
              n - 1 + (LinkMarking.loopExponent n μ).degree then c else 0) := by
  obtain ⟨hmatch, hshape, hchain, r, -, hs⟩ := hg
  obtain ⟨hm, hm', hk, -, -⟩ := hmatch
  obtain ⟨hI, hI'⟩ := hshape
  obtain ⟨-, hval⟩ := DiscMatching.induces_zero_iff.1 hφ
  have hspan := DiscMatching.span_isCycleOver_of_marked (L := L) (n := n) hm
  obtain ⟨v, hv, hd, h1⟩ := L.marking.exists_unit_cycle hm hn hX (by
    refine eq_top_iff.2 ((hspan 0 (1 - (n : ℤ))).ge.trans (Submodule.span_mono ?_))
    rintro z ⟨ε, w, h₁, h₂, -, h₄⟩
    exact ⟨ε, w, h₁, h₂, h₄⟩)
  obtain ⟨hu, hdu, -⟩ := isCycle_map hchain (L.marking.isCycle_of_isEmpty hv hd)
  obtain ⟨p₁, p₂, hp, hne⟩ := exists_pair_evalOne_ne_zero hn hs hI hm hm'
    (fun r r' h => (hk r r' h).1) hv h1
  obtain ⟨hlin, -⟩ := hs
  have hu₀ : L.marking'.HasTridegree n 0 0 0 (g v) := by
    convert hu using 1
    · decide
    · simp [stepEulerCharacteristic]
  have hev := L.marking'.evalOne_closingArcs_ne_zero hm' hY hu₀ hdu hp hne
  set Q := rename L.marking'.markLoop (g v (L.marking'.onesIndex hm' L.marking'.closingArcs))
    with hQdef
  have hQ : Q.IsHomogeneous (n - 1) := by
    refine (hu₀.isHomogeneous_apply L.marking' hm' _ ?_).rename_isHomogeneous
    rw [LinkMarking.card_closingArcs _ hm', hY, Nat.cast_sub hn]
    push_cast
    ring
  -- the two circles and a mark on each
  have hmk : ∀ l, ∃ x x', x' ∈ L.marks x ∧ L.marking'.markLoop x' = l := fun l => by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
      ((not_inside_of_hasInside_zero (L := L.symm) hI').2.2 rfl
        (L.marking'.loopMark (linkOrientation Y.1 Y.2) l ⟨0, hm' l⟩))
    exact ⟨x, _, L.marks.eq_some_iff.1 hx, LinkMarking.markLoop_loopMark _ _ _⟩
  have hgpow : ∀ {x x'}, x' ∈ L.marks x → ∀ (k : ℕ) w,
      g ((MvPolynomial.X x ^ k : MvPolynomial L.marking.MarkVar ℚ) • w) =
        (MvPolynomial.X x' ^ k : MvPolynomial L.marking'.MarkVar ℚ) • g w := by
    intro x x' hx k w
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, hlin.1 x x' hx, ih, ← mul_smul, ← pow_succ']
  have hfor : ∀ x' (k : ℕ) μ',
      L.marking'.forget n ((MvPolynomial.X x' ^ k : MvPolynomial L.marking'.MarkVar ℚ) • g v) μ' =
        MvPolynomial.C (MvPolynomial.coeff (LinkMarking.loopExponent n μ')
          (MvPolynomial.X (L.marking'.markLoop x') ^ k * Q)) := fun x' k μ' => by
    rw [LinkMarking.forget_apply_crossingless _ hm', Finsupp.smul_apply, smul_eq_mul, map_mul,
      map_pow, rename_X]
  have hlX : ∀ l l' : Fin X.1.loops, l = l' := fun l l' =>
    Fin.ext (by have := l.isLt; have := l'.isLt; omega)
  have hforX : ∀ x (k : ℕ) μ,
      L.marking.forget n ((MvPolynomial.X x ^ k : MvPolynomial L.marking.MarkVar ℚ) • v) μ =
        MvPolynomial.C (if Finsupp.single (L.marking.markLoop x) k = LinkMarking.loopExponent n μ
          then 1 else 0) := fun x k μ => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((L.marking.card_closingArcs hm).trans hX)
    rw [LinkMarking.forget_apply_crossingless _ hm, Finsupp.smul_apply, smul_eq_mul, map_mul,
      map_pow, rename_X, ha, h1, map_one, mul_one, coeff_X_pow]
  -- the two circles do the same
  have hsymm : ∀ la lb (e : Fin Y.1.loops →₀ ℕ), (∀ l, e l < n) →
      MvPolynomial.coeff e (MvPolynomial.X la * Q) =
        MvPolynomial.coeff e (MvPolynomial.X lb * Q) := by
    intro la lb e he
    obtain ⟨μ', rfl⟩ := LinkMarking.exists_loopExponent_eq e he
    obtain ⟨xa, xa', ha, rfl⟩ := hmk la
    obtain ⟨xb, xb', hb, rfl⟩ := hmk lb
    set w := (MvPolynomial.X xa ^ 1 : MvPolynomial L.marking.MarkVar ℚ) • v -
      (MvPolynomial.X xb ^ 1 : MvPolynomial L.marking.MarkVar ℚ) • v with hw
    have hw0 : L.marking.forget n w = 0 := Finsupp.ext fun μ => by
      rw [hw, map_sub, Finsupp.sub_apply, hforX, hforX, hlX (L.marking.markLoop xa)
        (L.marking.markLoop xb), sub_self, Finsupp.zero_apply]
    have hwt : L.marking.HasTridegree n 1 0 (1 - (n : ℤ) + 2 * ((1 : ℕ) : ℤ)) w := by
      rw [hw, ← one_smul ℚ ((MvPolynomial.X xb ^ 1 : MvPolynomial L.marking.MarkVar ℚ) • v)]
      exact hasTridegree_sub_smul (hv.pow_smul L.marking xa 1) (hv.pow_smul L.marking xb 1) 1
    have hwd : L.marking.factorDifferential n w = 0 := by
      rw [hw, map_sub, map_smul, map_smul, hd, smul_zero, smul_zero, sub_zero]
    have hz : Represents n X 1 0 (1 - (n : ℤ) + 2 * ((1 : ℕ) : ℤ)) (L.marking.forget n w) 0 := by
      rw [hw0]
      obtain ⟨z, hz⟩ := exists_represents
        ((L.marking.isCycle_of_isEmpty hwt hwd).forget hm)
      rw [hw0] at hz
      simpa using hz.smul 0
    obtain ⟨z', e', r'⟩ := hval 1 0 _ w 0 ⟨hwt, hwd, (L.marking.isCycle_of_isEmpty hwt hwd).2.2, hz⟩
    rw [map_zero, map_zero, eq_comm, DirectSum.lof_eq_of, ← map_zero (DirectSum.of _ _)] at e'
    obtain rfl := DirectSum.of_injective _ e'
    have := DFunLike.congr_fun (LinkMarking.eq_zero_of_represents_zero_crossingless r') μ'
    rw [hw, map_sub, map_sub, hgpow ha, hgpow hb, Finsupp.sub_apply, hfor, hfor, pow_one, pow_one,
      Finsupp.zero_apply, sub_eq_zero] at this
    exact MvPolynomial.C_injective _ _ this
  obtain ⟨la, lb, hlab, hall⟩ : ∃ la lb : Fin Y.1.loops, la ≠ lb ∧ ∀ l, l = la ∨ l = lb :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff],
      fun l => by have := l.isLt; simp only [Fin.ext_iff]; omega⟩
  have heq : ∀ e : Fin Y.1.loops →₀ ℕ, e = Finsupp.single la (e la) + Finsupp.single lb (e lb) :=
    fun e => Finsupp.ext fun l => by
      rcases hall l with rfl | rfl <;> simp [hlab, Ne.symm hlab]
  have hdeg : ∀ e : Fin Y.1.loops →₀ ℕ, e.degree = e la + e lb := fun e => by
    conv_lhs => rw [heq e]
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  set c := MvPolynomial.coeff (Finsupp.single lb (n - 1)) Q with hcdef
  have hcoef : ∀ i, i ≤ n - 1 →
      MvPolynomial.coeff (Finsupp.single la i + Finsupp.single lb (n - 1 - i)) Q = c := by
    intro i
    induction i with
    | zero => intro _; simp [hcdef]
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      have h := hsymm la lb (Finsupp.single la (i + 1) + Finsupp.single lb (n - 1 - i)) fun l => by
        rcases hall l with rfl | rfl <;> simp [hlab, Ne.symm hlab] <;> omega
      have h₁ : Finsupp.single la (i + 1) + Finsupp.single lb (n - 1 - i) =
          Finsupp.single la 1 + (Finsupp.single la i + Finsupp.single lb (n - 1 - i)) := by
        rw [← add_assoc, ← Finsupp.single_add, add_comm 1 i]
      have h₂ : Finsupp.single la (i + 1) + Finsupp.single lb (n - 1 - i) =
          Finsupp.single lb 1 +
            (Finsupp.single la (i + 1) + Finsupp.single lb (n - 1 - (i + 1))) := by
        rw [add_left_comm, ← Finsupp.single_add, show 1 + (n - 1 - (i + 1)) = n - 1 - i by omega]
      nth_rewrite 1 [h₁] at h
      rw [coeff_X_mul, h₂, coeff_X_mul] at h
      exact h.symm
  have hQc : ∀ e : Fin Y.1.loops →₀ ℕ,
      MvPolynomial.coeff e Q = if e.degree = n - 1 then c else 0 := fun e => by
    split_ifs with he
    · rw [heq e, show e lb = n - 1 - e la by have := hdeg e; omega]
      exact hcoef _ (by have := hdeg e; omega)
    · exact hQ.coeff_eq_zero he
  have hc : c ≠ 0 := by
    intro hc
    refine hev ?_
    have hQ0 : Q = 0 := MvPolynomial.ext _ _ fun e => by simp [hQc, hc]
    have := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) hQ0
    rwa [hQdef, eval_rename, map_zero] at this
  refine ⟨c, hc, fun μ ε i j z hμ hz => ?_⟩
  set k := (LinkMarking.loopExponent n μ).degree with hkdef
  obtain ⟨rfl, rfl, rfl⟩ : (1 : ZMod 2) = ε ∧ (0 : ℤ) = i ∧
      1 - (n : ℤ) + 2 * (k : ℕ) = j := by
    obtain ⟨hp', hh', hd'⟩ := LinkMarking.degrees_minimal_crossingless μ
    obtain ⟨h₁, h₂, h₃⟩ := hμ μ 0 (by simp)
    refine ⟨?_, hh'.symm.trans h₂, ?_⟩
    · rw [← h₁]
      exact (hp'.trans (by rw [hX]; rfl)).symm
    · rw [← h₃, map_zero, Nat.cast_zero, mul_zero, add_zero]
      refine (hd'.trans ?_).symm
      rw [show (X.1.loops : ℤ) = 1 by simp [hX], one_mul]
  obtain ⟨xa, xa', ha, hla⟩ := hmk la
  set w := (MvPolynomial.X xa ^ k : MvPolynomial L.marking.MarkVar ℚ) • v with hw
  have hwd : L.marking.factorDifferential n w = 0 := by rw [hw, map_smul, hd, smul_zero]
  have hwf : L.marking.forget n w = Finsupp.single μ 1 := Finsupp.ext fun μ₂ => by
    rw [hw, hforX, Finsupp.single_apply]
    by_cases e : μ = μ₂
    · subst e
      rw [if_pos rfl, if_pos, map_one]
      refine Finsupp.ext fun l => ?_
      rw [hlX l (L.marking.markLoop xa), Finsupp.single_eq_same, hkdef, Finsupp.degree_eq_sum]
      exact (Fintype.sum_eq_single _ fun b hb => absurd (hlX b _) hb)
    · rw [if_neg e, if_neg, map_zero]
      intro h
      refine e (LinkMarking.loopExponent_injective (Eq.trans ?_ h))
      refine Finsupp.ext fun l => ?_
      rw [hlX l (L.marking.markLoop xa), Finsupp.single_eq_same, hkdef, Finsupp.degree_eq_sum]
      exact (Fintype.sum_eq_single _ fun b hb => absurd (hlX b _) hb).symm
  have hwt := hv.pow_smul L.marking xa k
  obtain ⟨z', e', r'⟩ := hval 1 0 _ w z ⟨hwt, hwd,
    (L.marking.isCycle_of_isEmpty hwt hwd).2.2, by rw [hwf]; exact hz⟩
  refine ⟨z', _, e', r', fun μ' => ?_⟩
  rw [hw, hgpow ha, hfor, hla]
  congr 1
  obtain ⟨hla', hlb'⟩ : LinkMarking.loopExponent n μ' la < n ∧
      LinkMarking.loopExponent n μ' lb < n :=
    ⟨LinkMarking.loopExponent_lt n μ' la, LinkMarking.loopExponent_lt n μ' lb⟩
  have hd' := hdeg (LinkMarking.loopExponent n μ')
  split_ifs with he
  · obtain ⟨e, hee⟩ : ∃ e, LinkMarking.loopExponent n μ' = Finsupp.single la k + e :=
      ⟨LinkMarking.loopExponent n μ' - Finsupp.single la k,
        (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
    rw [hee, X_pow_eq_monomial, coeff_monomial_mul, one_mul, hQc, if_pos]
    have := congrArg Finsupp.degree hee
    rw [map_add, Finsupp.degree_single] at this
    omega
  · exact ((isHomogeneous_X_pow la k).mul hQ).coeff_eq_zero (by omega)

omit [IsEmpty Y.1.Crossing] in
/-- Two maps whose values at the classes of the basis elements are proportional give one
morphism of link homology. -/
theorem homologyMap_eq_of_values {p : ZMod 2} {q : ℤ} {r : ℚ} (hr₀ : r ≠ 0)
    {φ ψ : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d}}
    (hv : ∀ (μ : (minimalMarking X).Index n) ε i j (z : linkHomology n X.1 X.2 i j),
      (minimalMarking X).HasTridegree n ε i j (Finsupp.single μ 1) →
      Represents n X ε i j (Finsupp.single μ 1) z →
      ∃ z₁ h₁ z₂ h₂, φ.1 (DirectSum.lof ℚ (ℤ × ℤ)
          (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) (i, j) z) =
          DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2))
            (i, j + q) z₁ ∧ Represents n Y (ε + p) i (j + q) h₁ z₁ ∧
        ψ.1 (DirectSum.lof ℚ (ℤ × ℤ)
          (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) (i, j) z) =
          DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2))
            (i, j + q) z₂ ∧ Represents n Y (ε + p) i (j + q) h₂ z₂ ∧ h₂ = r • h₁) :
    (Quot.mk _ φ : homologyObject n X ⟶ homologyObject n Y) = Quot.mk _ ψ := by
  classical
  refine Quot.sound ⟨Units.mk0 _ hr₀, ?_⟩
  show ψ.1 = r • φ.1
  refine DirectSum.linearMap_ext ℚ fun ⟨i, j⟩ => LinearMap.ext fun z => ?_
  -- it is enough to compare at classes of basis elements
  let D := (ψ.1 - r • φ.1) ∘ₗ DirectSum.lof ℚ (ℤ × ℤ)
    (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) (i, j)
  suffices hD : ∀ z, D z = 0 by
    exact sub_eq_zero.1 (hD z)
  suffices hpar : ∀ ε (y : (linkComplex n X.1 X.2 ε j).homology i),
      D (parityInclusion n X i j ε y) = 0 by
    intro z
    rw [show z = parityInclusion n X i j 0 z.1 + parityInclusion n X i j 1 z.2 from
      Prod.ext (add_zero _).symm (zero_add _).symm]
    exact (map_add D _ _).trans (by rw [hpar, hpar, add_zero])
  intro ε y
  obtain ⟨h, ⟨ht, -, -⟩, hr⟩ := exists_isCycle_represents y
  have hbasis : ∀ μ ∈ h.support, ∃ z, Represents n X ε i j (Finsupp.single μ 1) z ∧ D z = 0 := by
    intro μ hμ
    have ht' := ht.single_of_ne_zero (Finsupp.mem_support_iff.1 hμ)
    obtain ⟨z, hz⟩ := exists_represents (LinkMarking.isCycle_single ht')
    refine ⟨z, hz, ?_⟩
    obtain ⟨z₁, h₁, z₂, h₂, e₁, r₁, e₂, r₂, hh⟩ := hv μ ε i j z ht' hz
    subst hh
    show ψ.1 _ - r • φ.1 _ = 0
    rw [e₁, e₂, ← map_smul, ← map_sub, r₂.eq (r₁.smul _), sub_self, map_zero]
  have hsum : ∀ s ⊆ h.support, ∃ z, Represents n X ε i j
      (∑ μ ∈ s, MvPolynomial.constantCoeff (h μ) • Finsupp.single μ 1) z ∧ D z = 0 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simpa using hr.smul 0, map_zero D⟩
    | insert μ s hμ ih =>
      obtain ⟨z, hz, hz0⟩ := ih fun x hx => hs (Finset.mem_insert_of_mem hx)
      obtain ⟨z₁, hz₁, hz₁0⟩ := hbasis μ (hs (Finset.mem_insert_self μ s))
      refine ⟨MvPolynomial.constantCoeff (h μ) • z₁ + z, ?_, ?_⟩
      · rw [Finset.sum_insert hμ]
        exact (hz₁.smul _).add hz
      · rw [map_add, map_smul, hz₁0, hz0, smul_zero, add_zero]
  obtain ⟨z, hz, hz0⟩ := hsum h.support subset_rfl
  have heq : ∑ μ ∈ h.support, MvPolynomial.constantCoeff (h μ) • Finsupp.single μ 1 = h := by
    conv_rhs => rw [← h.sum_single]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finsupp.smul_single, smul_eq_C_mul, mul_one]
    refine congrArg (Finsupp.single μ) (MvPolynomial.ext _ _ fun d => ?_)
    rw [Subsingleton.elim d 0, coeff_zero_C, constantCoeff_eq]
  rw [heq] at hz
  rwa [hr.eq hz]


/-- Two maps of saddles from one circle to two give one morphism of link homology, whatever their
matchings. -/
theorem homologyMap_eq_of_split (hn : 0 < n) (hX : X.1.loops = 1) (hY : Y.1.loops = 2)
    {L' : DiscMatching X Y} {g' : L'.marking.Chain n →ₗ[ℚ] L'.marking'.Chain n}
    (hg : L.IsMorseMap n .saddle g) (hg' : L'.IsMorseMap n .saddle g') {q : ℤ}
    (hq : q = (n : ℤ) - 1)
    {φ ψ : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d}}
    (hφ : L.Induces n 1 0 q g φ.1) (hψ : L'.Induces n 1 0 q g' ψ.1) :
    (Quot.mk _ φ : homologyObject n X ⟶ homologyObject n Y) = Quot.mk _ ψ := by
  obtain ⟨c, hc, hv⟩ := exists_coeff_of_split hn hX hY hg hq hφ
  obtain ⟨c', hc', hv'⟩ := exists_coeff_of_split hn hX hY hg' hq hψ
  refine homologyMap_eq_of_values (p := 1) (q := q) (div_ne_zero hc' hc) fun μ ε i j z ht hz => ?_
  obtain ⟨z₁, h₁, e₁, r₁, f₁⟩ := hv μ ε i j z ht hz
  obtain ⟨z₂, h₂, e₂, r₂, f₂⟩ := hv' μ ε i j z ht hz
  refine ⟨z₁, h₁, z₂, h₂, e₁, r₁, e₂, r₂, Finsupp.ext fun μ' => ?_⟩
  rw [Finsupp.smul_apply, f₁, f₂, smul_eq_C_mul, ← map_mul]
  congr 1
  split_ifs
  · rw [div_mul_cancel₀ _ hc]
  · rw [mul_zero]

end DiscMatching

end KhovanovRozansky

end
