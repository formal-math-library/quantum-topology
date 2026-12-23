import Canon.Lemmas.KhovanovRozansky.ForgetChains
import Canon.Lemmas.KhovanovRozansky.MarkAdjacency
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Erasing marks is bijective on classes

For a marking with marks on every component without crossings, the chains that vanish when the
marks are erased form an acyclic complex for the differential of the factorizations: this is the
exclusion of variables behind Proposition 35 of Khovanov and Rozansky, done on chains.  The
polynomials `x_t - x_s` of the arcs `s → t` that do not close a component, followed by the
polynomials `(n + 1) xⁿ` of those that do, are a regular sequence, and they generate what
erasing sends to zero.  So every cycle of the minimally marked diagram lifts to a cycle of the
marked one, and a cycle over the class zero differs from zero by images of both differentials.

## Main definitions

* `KhovanovRozansky.LinkMarking.tridegreePart`: the part of a chain in one tridegree.

## Main results

* `KhovanovRozansky.LinkMarking.exists_eq_factorDifferential_of_forget_eq_zero`: acyclicity.
* `KhovanovRozansky.LinkMarking.exists_isCycle_forget_eq`: cycles lift.
* `KhovanovRozansky.LinkMarking.exists_eq_of_represents_zero`: the cycles over zero.
-/

noncomputable section

open MatrixFactorization MvPolynomial

namespace KhovanovRozansky

open CategoryTheory in
/-- An element with class zero in homology comes from the term before. -/
theorem exists_toCycles_eq {K : CochainComplex (ModuleCat ℚ) ℤ} (i : ℤ) (c : K.cycles (i + 1))
    (h : (K.homologyπ (i + 1)).hom c = 0) : ∃ b, (K.toCycles i (i + 1)).hom b = c :=
  (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ i (i + 1)))
      (K.homologyIsCokernel i (i + 1) (by simp))) c h

/-- The first members of a zip are some of the first list. -/
theorem map_fst_zip_sublist {α β : Type*} :
    ∀ (l : List α) (k : List β), List.Sublist ((l.zip k).map Prod.fst) l
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: l, y :: k => by simpa using (map_fst_zip_sublist l k).cons_cons x

/-- With variables of degree two the weight is twice the degree. -/
theorem weight_two_eq {σ : Type*} (b : σ →₀ ℕ) :
    Finsupp.weight (fun _ => (2 : ℤ)) b = 2 * (b.degree : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Finset.mul_sum, mul_comm]

namespace LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- The place of a mark on its segment or component. -/
def markPlace : m.MarkVar → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun x => x.2) fun x => x.2)

theorem arcMarks_eq_ofFn
    (e : {d : (TangleB.PD.ofLinkCode X.1).Dart // (linkOrientation X.1 X.2).out d = true}) :
    m.arcMarks (linkOrientation X.1 X.2) e = List.ofFn (m.arcMark (linkOrientation X.1 X.2) e) := by
  unfold Marking.arcMarks
  split
  · next q _ => exact isEmptyElim q
  · split
    · next q _ => exact isEmptyElim q
    · simp

theorem mem_linkArcs_iff {p : m.MarkVar × m.MarkVar} :
    p ∈ m.linkArcs ↔
      (∃ (e : _) (r r' : Fin (m.marks e.1)), (r' : ℕ) = r + 1 ∧
        p = (m.arcMark (linkOrientation X.1 X.2) e r, m.arcMark _ e r')) ∨
      ∃ (l : Fin X.1.loops) (r : Fin (m.loopMarks l)),
        p = (m.loopMark (linkOrientation X.1 X.2) l r, m.loopMark _ l (finRotate _ r)) := by
  refine List.mem_append.trans (or_congr ?_ ?_)
  · constructor
    · intro h
      obtain ⟨d, -, h⟩ := List.mem_flatMap.1 h
      unfold Marking.arcsAt at h
      split at h
      · next hd =>
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
        have hi' : i + 1 < m.marks d := by
          have := hi
          rw [List.length_zip, List.length_tail, arcMarks_eq_ofFn, List.length_ofFn] at this
          simp only at this
          omega
        refine ⟨⟨d, hd⟩, ⟨i, (Nat.lt_succ_self i).trans hi'⟩, ⟨i + 1, hi'⟩, rfl, ?_⟩
        simp [arcMarks_eq_ofFn]
      · simp at h
    · rintro ⟨e, r, r', hr, rfl⟩
      refine List.mem_flatMap.2 ⟨e.1, mem_allDarts _ _, ?_⟩
      unfold Marking.arcsAt
      rw [dif_pos e.2, List.mem_iff_getElem]
      refine ⟨r, by simp [arcMarks_eq_ofFn]; omega, ?_⟩
      simp [arcMarks_eq_ofFn, Subtype.coe_eta, ← hr]
  · simp only [List.mem_flatten, List.mem_ofFn, Marking.loopArcs]
    constructor
    · rintro ⟨L, ⟨l, rfl⟩, h⟩
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 h
      exact ⟨l, r, rfl⟩
    · rintro ⟨l, r, rfl⟩
      exact ⟨_, ⟨l, rfl⟩, List.mem_ofFn.2 ⟨r, rfl⟩⟩

theorem nodup_darts {a b : ℕ} (D : TangleB.PD a b) : (allDarts D).Nodup := by
  have h4 : ((0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 2 ∧ (0 : ZMod 4) ≠ 3) ∧
      ((1 : ZMod 4) ≠ 2 ∧ (1 : ZMod 4) ≠ 3) ∧ (2 : ZMod 4) ≠ 3 := by decide
  simp only [allDarts, List.nodup_append, List.nodup_flatten, List.pairwise_ofFn, List.mem_ofFn,
    List.mem_append, List.mem_flatten, List.nodup_ofFn, List.disjoint_left]
  refine ⟨⟨⟨?_, ?_⟩, fun i j h => by simpa using h, ?_⟩, fun i j h => by simpa using h, ?_⟩
  · rintro L ⟨c, rfl⟩
    simp [h4]
  · intro i j hij x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hij.ne] at hy
  · rintro x ⟨L, ⟨c, rfl⟩, hx⟩ y ⟨i, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  · rintro x (⟨L, ⟨c, rfl⟩, hx⟩ | ⟨i, rfl⟩) y ⟨j, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    · simp

/-- Every mark is the start of one arc at most. -/
theorem nodup_sources : (m.linkArcs.map Prod.fst).Nodup := by
  classical
  have hsub : ∀ d, (((m.arcsAt (linkOrientation X.1 X.2) d).map Prod.fst).Nodup) ∧
      ∀ x ∈ (m.arcsAt (linkOrientation X.1 X.2) d).map Prod.fst, ∃ hd r,
        x = m.arcMark (linkOrientation X.1 X.2) ⟨d, hd⟩ r := by
    intro d
    unfold Marking.arcsAt
    split
    · next hd =>
      have hs : List.Sublist (((m.arcMarks (linkOrientation X.1 X.2) ⟨d, hd⟩).zip
          (m.arcMarks (linkOrientation X.1 X.2) ⟨d, hd⟩).tail).map Prod.fst)
          (m.arcMarks (linkOrientation X.1 X.2) ⟨d, hd⟩) := by
        exact map_fst_zip_sublist _ _
      rw [arcMarks_eq_ofFn] at hs ⊢
      refine ⟨hs.nodup (List.nodup_ofFn.2 fun r r' h => ?_), fun x hx => ?_⟩
      · simpa [Marking.arcMark] using h
      · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 (hs.subset hx)
        exact ⟨hd, r, rfl⟩
    · simp
  show (List.map Prod.fst (_ ++ _)).Nodup
  rw [List.map_append, List.map_flatMap, List.map_flatten, List.nodup_append,
    List.nodup_flatMap, List.nodup_flatten]
  refine ⟨⟨fun d _ => (hsub d).1, (nodup_darts _).imp fun {d d'} hne => ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x hx hx'
    obtain ⟨hd, r, rfl⟩ := (hsub d).2 x hx
    obtain ⟨hd', r', h⟩ := (hsub d').2 _ hx'
    exact hne (congrArg (fun y => y.1.1) (Sum.inl.inj (Sum.inr.inj h)))
  · intro L hL
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hL
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hK
    rw [Marking.loopArcs, List.map_ofFn, List.nodup_ofFn]
    exact fun r r' h => by simpa [Marking.loopMark] using h
  · rw [List.map_ofFn, List.pairwise_ofFn]
    intro l l' hl x hx hx'
    simp only [Function.comp_apply, Marking.loopArcs, List.map_ofFn, List.mem_ofFn] at hx hx'
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨r', h⟩ := hx'
    exact hl.ne (congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj h))).symm
  · intro x hx y hy
    obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 hx
    obtain ⟨_, r, rfl⟩ := (hsub d).2 x hd
    obtain ⟨L, hL, hy⟩ := List.mem_flatten.1 hy
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hL
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hK
    simp only [Marking.loopArcs, List.map_ofFn, List.mem_ofFn] at hy
    obtain ⟨r', rfl⟩ := hy
    simp [Marking.arcMark, Marking.loopMark]

/-- An arc is told by its first mark. -/
theorem source_injective : Function.Injective fun a => (m.linkArcs.get a).1 := fun a b h =>
  Fin.cast_injective (List.length_map (as := m.linkArcs) Prod.fst).symm
    (List.nodup_iff_injective_get.1 m.nodup_sources (by simpa using h))

variable {m}

/-- An arc that closes nothing leads to the next place on the same segment or component. -/
theorem arc_next {a : Fin m.linkArcs.length} (ha : ¬m.IsClosingArc a) :
    markImage (m.linkArcs.get a).2 = markImage (m.linkArcs.get a).1 ∧
      m.markPlace (m.linkArcs.get a).2 = m.markPlace (m.linkArcs.get a).1 + 1 := by
  rcases (m.mem_linkArcs_iff).1 (List.get_mem m.linkArcs a) with ⟨e, r, r', hr, h⟩ | ⟨l, r, h⟩
  · rw [h]
    exact ⟨rfl, hr⟩
  · rw [h]
    refine ⟨rfl, ?_⟩
    show ((finRotate _ r : Fin _) : ℕ) = r + 1
    obtain ⟨N, hN⟩ : ∃ N, m.loopMarks l = N + 1 := ⟨m.loopMarks l - 1, by have := r.2; omega⟩
    have key : ∀ (M : ℕ) (r : Fin M), M = N + 1 →
        ((finRotate M r : ℕ) = r + 1 ∨ ((finRotate M r : ℕ) = 0 ∧ (r : ℕ) + 1 = M)) := by
      rintro M r rfl
      rcases eq_or_ne r (Fin.last N) with rfl | hne
      · right
        simp
      · left
        exact coe_finRotate_of_ne_last hne
    rcases key _ r hN with h' | ⟨h', h''⟩
    · exact h'
    · exact absurd ⟨l, _, r, h', h'', h⟩ ha

/-- A closing arc goes from the last to the first mark of one component. -/
theorem closing_source {a : Fin m.linkArcs.length} (ha : m.IsClosingArc a) :
    ∃ l, markImage (m.linkArcs.get a).1 = .inl l ∧ markImage (m.linkArcs.get a).2 = .inl l ∧
      ∀ b, m.IsClosingArc b → markImage (m.linkArcs.get b).1 = .inl l → b = a := by
  obtain ⟨l, first, last, -, hlast, h⟩ := ha
  refine ⟨l, by rw [h]; rfl, by rw [h]; rfl, fun b ⟨l', first', last', _, hlast', h'⟩ hb => ?_⟩
  rw [h'] at hb
  obtain rfl : l' = l := Sum.inl.inj hb
  refine m.source_injective ?_
  show (m.linkArcs.get b).1 = (m.linkArcs.get a).1
  rw [h, h', show last' = last from Fin.ext (by omega)]

/-- Every component without crossings has a closing arc. -/
theorem exists_closingArc (hm : ∀ l, 0 < m.loopMarks l) (l : Fin X.1.loops) :
    ∃ a, m.IsClosingArc a ∧ markImage (m.linkArcs.get a).1 = .inl l := by
  let r : Fin (m.loopMarks l) := ⟨m.loopMarks l - 1, Nat.sub_lt (hm l) one_pos⟩
  obtain ⟨a, ha⟩ := List.get_of_mem ((m.mem_linkArcs_iff).2 (Or.inr ⟨l, r, rfl⟩))
  refine ⟨a, ⟨l, finRotate _ r, r, ?_, Nat.sub_add_cancel (hm l), ha⟩, by rw [ha]; rfl⟩
  have key : ∀ (N : ℕ) (hN : N - 1 < N), ((finRotate N ⟨N - 1, hN⟩ : Fin N) : ℕ) = 0 := by
    rintro (_ | N) hN
    · exact absurd hN (by omega)
    · simp [finRotate_apply, Fin.val_add]
  exact key _ _

/-- A mark after the first of its segment or component ends an arc that closes nothing. -/
theorem exists_arc_to {x : m.MarkVar} (hx : 0 < m.markPlace x) :
    ∃ a, ¬m.IsClosingArc a ∧ (m.linkArcs.get a).2 = x := by
  rcases x with p | ⟨e, r⟩ | ⟨l, r⟩
  · exact isEmptyElim p
  · have hr : 0 < (r : ℕ) := hx
    obtain ⟨a, ha⟩ := List.get_of_mem ((m.mem_linkArcs_iff).2
      (Or.inl ⟨e, ⟨r - 1, by omega⟩, r, by simp only; omega, rfl⟩))
    refine ⟨a, ?_, by rw [ha]; rfl⟩
    rintro ⟨l, first, last, -, -, h⟩
    rw [ha] at h
    simp [Marking.arcMark, Marking.loopMark] at h
  · have hr : 0 < (r : ℕ) := hx
    have hrot : finRotate _ (⟨r - 1, by omega⟩ : Fin (m.loopMarks l)) = r := by
      have key : ∀ (N : ℕ) (r : Fin N) (h : (r : ℕ) - 1 < N), 0 < (r : ℕ) →
          finRotate N ⟨r - 1, h⟩ = r := by
        rintro (_ | N) r h hr
        · exact r.elim0
        · refine Fin.ext ?_
          rw [coe_finRotate_of_ne_last]
          · simp only; omega
          · simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega
      exact key _ r _ hr
    obtain ⟨a, ha⟩ := List.get_of_mem ((m.mem_linkArcs_iff).2
      (Or.inr ⟨l, ⟨r - 1, by omega⟩, rfl⟩))
    rw [hrot] at ha
    refine ⟨a, ?_, by rw [ha]; rfl⟩
    rintro ⟨l', first, last, hfirst, -, h⟩
    rw [ha] at h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Prod.ext_iff.1 h).2))
    rw [← eq_of_heq h] at hfirst
    omega

/-- The first mark of a segment or component is told by what it becomes. -/
theorem eq_of_markImage_eq {x y : m.MarkVar} (h : markImage x = markImage y)
    (hx : m.markPlace x = 0) (hy : m.markPlace y = 0) : x = y := by
  rcases x with p | ⟨e, r⟩ | ⟨l, r⟩
  · exact isEmptyElim p
  all_goals rcases y with p | ⟨e', r'⟩ | ⟨l', r'⟩
  any_goals exact isEmptyElim p
  · have h' := Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))
    obtain rfl : e = e' := h'.1
    obtain rfl : r = r' := Fin.ext (hx.trans hy.symm)
    rfl
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inl_ne_inr
  · obtain rfl : l = l' := Sum.inl.inj h
    obtain rfl : r = r' := Fin.ext (hx.trans hy.symm)
    rfl

variable (m)

open Classical in
/-- The basis element of an arc that erasing keeps. -/
def keptGen (a : Fin m.linkArcs.length) : Fin 2 :=
  if m.IsClosingArc a then 1 else 0

/-- The entry that leads from the other basis element of an arc to the kept one. -/
def arcRelation (a : Fin m.linkArcs.length) : MvPolynomial m.MarkVar ℚ :=
  m.dEntry n (.inr (.inl a)) (m.keptGen a) (m.keptGen a + 1 : Fin 2)

/-- The ideal of the relations of some arcs. -/
def relationIdeal (S : Finset (Fin m.linkArcs.length)) : Ideal (MvPolynomial m.MarkVar ℚ) :=
  Ideal.span (m.arcRelation n '' S)

/-- The choice is the kept one on some arcs. -/
def IsKeptOn (S : Finset (Fin m.linkArcs.length)) (γ : m.Index n) : Prop :=
  ∀ a ∈ S, (show Fin 2 from γ (.inr (.inl a))) = m.keptGen a

variable {m n}

theorem arcRelation_of_not (a : Fin m.linkArcs.length) (h : ¬m.IsClosingArc a) :
    m.arcRelation n a = MvPolynomial.X (m.linkArcs.get a).2 - MvPolynomial.X (m.linkArcs.get a).1 := by
  simp only [arcRelation, keptGen, if_neg h]
  rfl

theorem arcRelation_of_closing (a : Fin m.linkArcs.length) (h : m.IsClosingArc a) :
    m.arcRelation n a = arcPoly n (MvPolynomial.X (m.linkArcs.get a).2) (MvPolynomial.X (m.linkArcs.get a).1) := by
  simp only [arcRelation, keptGen, if_pos h]
  rfl

theorem dEntry_keptGen_self (a : Fin m.linkArcs.length) :
    m.dEntry n (.inr (.inl a)) (m.keptGen a) (m.keptGen a) = 0 := by
  unfold keptGen
  split <;> rfl

/-- A polynomial killed by identifying variables lies in an ideal that identifies them. -/
theorem mem_of_rename_eq_zero {σ τ : Type*} {J : Ideal (MvPolynomial σ ℚ)} (φ : σ → τ)
    (hJ : ∀ x y, φ x = φ y → (MvPolynomial.X x - MvPolynomial.X y : MvPolynomial σ ℚ) ∈ J)
    {p : MvPolynomial σ ℚ} (hp : rename φ p = 0) : p ∈ J := by
  classical
  by_cases hσ : Nonempty σ
  swap
  · have := not_nonempty_iff.1 hσ
    rw [eq_C_of_isEmpty p, rename_C, C_eq_zero] at hp
    rw [eq_C_of_isEmpty p, hp, map_zero]
    exact zero_mem _
  let s : τ → σ := Function.invFun φ
  have key : ∀ q : MvPolynomial σ ℚ, q - rename s (rename φ q) ∈ J := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add u v hu hv =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hu hv
    | mul_X u i hu =>
      rw [map_mul, map_mul, rename_X, rename_X,
        show u * MvPolynomial.X i - rename s (rename φ u) * MvPolynomial.X (s (φ i)) =
          (u - rename s (rename φ u)) * MvPolynomial.X i + rename s (rename φ u) * (MvPolynomial.X i - MvPolynomial.X (s (φ i))) by
        ring]
      exact add_mem (J.mul_mem_right _ hu)
        (J.mul_mem_left _ (hJ _ _ (Function.invFun_eq ⟨i, rfl⟩).symm))
  simpa [hp] using key p

/-- The relations of all arcs that close nothing identify marks that become equal. -/
theorem X_sub_X_mem {S : Finset (Fin m.linkArcs.length)} (hS : ∀ a, ¬m.IsClosingArc a → a ∈ S)
    (x y : m.MarkVar) (h : markImage x = markImage y) :
    (MvPolynomial.X x - MvPolynomial.X y : MvPolynomial m.MarkVar ℚ) ∈ m.relationIdeal n S := by
  induction hk : m.markPlace x + m.markPlace y using Nat.strong_induction_on generalizing x y with
  | _ k ih =>
    subst hk
    have step : ∀ x : m.MarkVar, 0 < m.markPlace x → ∃ x', markImage x' = markImage x ∧
        m.markPlace x = m.markPlace x' + 1 ∧
        (MvPolynomial.X x - MvPolynomial.X x' : MvPolynomial m.MarkVar ℚ) ∈ m.relationIdeal n S := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := exists_arc_to hx
      refine ⟨_, (arc_next ha).1.symm, (arc_next ha).2, ?_⟩
      rw [← arcRelation_of_not a ha]
      exact Ideal.subset_span ⟨a, hS a ha, rfl⟩
    rcases Nat.eq_zero_or_pos (m.markPlace x) with hx | hx
    · rcases Nat.eq_zero_or_pos (m.markPlace y) with hy | hy
      · rw [eq_of_markImage_eq h hx hy, sub_self]
        exact zero_mem _
      · obtain ⟨y', hy', hpl, hmem⟩ := step y hy
        have := ih _ (by omega) x y' (h.trans hy'.symm) rfl
        simpa using sub_mem this hmem
    · obtain ⟨x', hx', hpl, hmem⟩ := step x hx
      simpa using add_mem hmem (ih _ (by omega) x' y (hx'.trans h) rfl)

theorem markImage_surjective (hm : ∀ l, 0 < m.loopMarks l) :
    Function.Surjective (markImage (m := m)) := by
  rintro (l | p | ⟨e, r⟩ | ⟨l, r⟩)
  · exact ⟨m.loopMark _ l ⟨0, hm l⟩, rfl⟩
  · exact isEmptyElim p
  · have hle : (minimalMarking X).marks e.1 ≤ 1 := by
      unfold minimalMarking Marking.minimal
      dsimp only
      split <;> omega
    have hpos : 0 < m.marks e.1 := by
      obtain ⟨d | p, he⟩ := e
      · exact m.marks_pos d _ rfl
      · exact isEmptyElim p
    refine ⟨m.arcMark _ e ⟨0, hpos⟩, congrArg Sum.inr ?_⟩
    refine congrArg ((minimalMarking X).arcMark _ e) (Fin.ext ?_)
    have := r.2
    show 0 = (r : ℕ)
    omega
  · exact Fin.elim0 r

/-- The relation of the arc that closes a component becomes a multiple of `xⁿ`. -/
theorem collapse_arcRelation_of_closing {a : Fin m.linkArcs.length} {l : Fin X.1.loops}
    (ha : m.IsClosingArc a) (hl : markImage (m.linkArcs.get a).1 = .inl l) :
    m.collapse (m.arcRelation n a) = ((n + 1 : ℕ) : MvPolynomial (Fin X.1.loops)
      (MvPolynomial (minimalMarking X).MarkVar ℚ)) * monomial (Finsupp.single l n) 1 := by
  have hX : ∀ {x}, markImage x = .inl l → m.collapse (MvPolynomial.X x) = MvPolynomial.X l := by
    intro x h
    rw [collapse_eq_rename, rename_X, h]
    simp
  obtain ⟨l', h₁, h₂, -⟩ := closing_source ha
  obtain rfl : l' = l := Sum.inl.inj (h₁.symm.trans hl)
  rw [arcRelation_of_closing a ha, show m.collapse (arcPoly n _ _) = _ from
    map_arcPoly m.collapse.toRingHom n _ _]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX h₁, hX h₂, arcPoly_diagonal,
    X_pow_eq_monomial]

theorem collapse_surjective (hm : ∀ l, 0 < m.loopMarks l) :
    Function.Surjective m.collapse := by
  rw [show (m.collapse : _ → _) = _ from funext collapse_eq_rename]
  exact (MvPolynomial.sumAlgEquiv ℚ (Fin X.1.loops) (minimalMarking X).MarkVar).surjective.comp
    (rename_surjective _ (markImage_surjective hm))

/-- The relations of some closing arcs, together with those of all others, are the polynomials
that erase to the ideal of their `xⁿ`. -/
theorem mem_relationIdeal_iff (hm : ∀ l, 0 < m.loopMarks l)
    {S : Finset (Fin m.linkArcs.length)} (hS : ∀ a, ¬m.IsClosingArc a → a ∈ S)
    (p : MvPolynomial m.MarkVar ℚ) :
    p ∈ m.relationIdeal n S ↔ ∀ e ∈ (m.collapse p).support,
      ∃ a ∈ S, ∃ l, m.IsClosingArc a ∧ markImage (m.linkArcs.get a).1 = .inl l ∧ n ≤ e l := by
  classical
  let E : Set (Fin X.1.loops →₀ ℕ) := {e | ∃ a ∈ S, ∃ l, m.IsClosingArc a ∧
    markImage (m.linkArcs.get a).1 = .inl l ∧ e = Finsupp.single l n}
  let M : Ideal (MvPolynomial (Fin X.1.loops) (MvPolynomial (minimalMarking X).MarkVar ℚ)) :=
    Ideal.span ((fun e => monomial e 1) '' E)
  have hunit : IsUnit ((n + 1 : ℕ) : MvPolynomial (Fin X.1.loops)
      (MvPolynomial (minimalMarking X).MarkVar ℚ)) := by
    rw [← map_natCast (algebraMap ℚ (MvPolynomial (Fin X.1.loops)
      (MvPolynomial (minimalMarking X).MarkVar ℚ)))]
    exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 n.succ_ne_zero)).map _
  have hmap : (m.relationIdeal n S).map m.collapse.toRingHom = M := by
    refine le_antisymm ?_ (Ideal.span_le.2 ?_)
    · rw [relationIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      by_cases hc : m.IsClosingArc a
      · obtain ⟨l, hl, -⟩ := closing_source hc
        show m.collapse _ ∈ M
        rw [collapse_arcRelation_of_closing hc hl]
        exact M.mul_mem_left _ (Ideal.subset_span ⟨_, ⟨a, ha, l, hc, hl, rfl⟩, rfl⟩)
      · show m.collapse _ ∈ M
        rw [arcRelation_of_not a hc, map_sub, ← collapse_arc a, sub_self]
        exact zero_mem _
    · rintro _ ⟨_, ⟨a, ha, l, hc, hl, rfl⟩, rfl⟩
      refine (Ideal.unit_mul_mem_iff_mem _ hunit).1 ?_
      rw [← collapse_arcRelation_of_closing hc hl]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨a, ha, rfl⟩)
  have hker : ∀ q, m.collapse q = 0 → q ∈ m.relationIdeal n S := fun q hq =>
    mem_of_rename_eq_zero (markImage (m := m)) (X_sub_X_mem hS)
      ((MvPolynomial.sumAlgEquiv ℚ (Fin X.1.loops) (minimalMarking X).MarkVar).injective
        (by rw [← collapse_eq_rename, hq, map_zero]))
  have : p ∈ m.relationIdeal n S ↔ m.collapse p ∈ M := by
    rw [← hmap]
    refine ⟨Ideal.mem_map_of_mem m.collapse.toRingHom, fun h => ?_⟩
    obtain ⟨q, hq, e⟩ := (Ideal.mem_map_iff_of_surjective m.collapse.toRingHom
      (collapse_surjective hm)).1 h
    have e' : m.collapse q = m.collapse p := e
    simpa using add_mem hq (hker (p - q) (by rw [map_sub, e', sub_self]))
  rw [this, mem_ideal_span_monomial_image]
  refine forall₂_congr fun e _ => ?_
  constructor
  · rintro ⟨_, ⟨a, ha, l, hc, hl, rfl⟩, hle⟩
    exact ⟨a, ha, l, hc, hl, by simpa using hle l⟩
  · rintro ⟨a, ha, l, hc, hl, hle⟩
    exact ⟨_, ⟨a, ha, l, hc, hl, rfl⟩, Finsupp.single_le_iff.2 hle⟩

/-- The relations of arcs that close nothing are the differences of what a map identifies. -/
theorem exists_identification (S : Finset (Fin m.linkArcs.length))
    (hS : ∀ a ∈ S, ¬m.IsClosingArc a) :
    ∃ θ : m.MarkVar → m.MarkVar, (∀ s, (∀ b ∈ S, (m.linkArcs.get b).1 ≠ s) → θ s = s) ∧
      (∀ i, m.markPlace i ≤ m.markPlace (θ i)) ∧
      (∀ b ∈ S, θ (m.linkArcs.get b).2 = θ (m.linkArcs.get b).1) ∧
      ∀ i, (MvPolynomial.X i - MvPolynomial.X (θ i) : MvPolynomial m.MarkVar ℚ) ∈ m.relationIdeal n S := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨id, fun _ _ => rfl, fun _ => le_rfl, by simp, fun i => by simp⟩
  | @insert a S ha ih =>
    obtain ⟨θ, hfix, hplace, heq, hmem⟩ := ih fun b hb => hS b (Finset.mem_insert_of_mem hb)
    have hnc := hS a (Finset.mem_insert_self a S)
    let s := (m.linkArcs.get a).1
    let t := (m.linkArcs.get a).2
    have hs : θ s = s := hfix s fun b hb h => ha (m.source_injective h ▸ hb)
    have hst : m.markPlace t = m.markPlace s + 1 := (arc_next hnc).2
    have ht : θ t ≠ s := fun h => by have := hplace t; rw [h, hst] at this; omega
    have hle : m.relationIdeal n S ≤ m.relationIdeal n (insert a S) :=
      Ideal.span_mono (Set.image_mono (by simp))
    refine ⟨fun i => if θ i = s then θ t else θ i, fun x hx => ?_, fun i => ?_, fun b hb => ?_,
      fun i => ?_⟩
    · show (if θ x = s then θ t else θ x) = x
      rw [hfix x fun b hb => hx b (Finset.mem_insert_of_mem hb), if_neg]
      exact fun e => hx a (Finset.mem_insert_self a S) e.symm
    · show m.markPlace i ≤ m.markPlace (if θ i = s then θ t else θ i)
      split
      · next h =>
        have := hplace i
        rw [h] at this
        have := hplace t
        omega
      · exact hplace i
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · show (if θ t = s then _ else _) = if θ s = s then _ else _
        rw [if_neg ht, if_pos hs]
      · show (if θ _ = s then _ else _) = if θ _ = s then _ else _
        rw [heq b hb]
    · show MvPolynomial.X i - MvPolynomial.X (if θ i = s then θ t else θ i) ∈ _
      split
      · next h =>
        have h₁ := hle (hmem i)
        rw [h] at h₁
        have h₂ : (MvPolynomial.X t - MvPolynomial.X s : MvPolynomial m.MarkVar ℚ) ∈
            m.relationIdeal n (insert a S) := by
          rw [← arcRelation_of_not a hnc]
          exact Ideal.subset_span ⟨a, by simp, rfl⟩
        have h₃ := hle (hmem t)
        convert add_mem (sub_mem h₁ h₂) h₃ using 1
        ring
      · exact hle (hmem i)

/-- The relations, those of closing arcs last, form a regular sequence. -/
theorem mem_of_arcRelation_mul_mem (hm : ∀ l, 0 < m.loopMarks l)
    {S : Finset (Fin m.linkArcs.length)} {a : Fin m.linkArcs.length} (ha : a ∉ S)
    (h : (¬m.IsClosingArc a ∧ ∀ b ∈ S, ¬m.IsClosingArc b) ∨
      (m.IsClosingArc a ∧ ∀ b, ¬m.IsClosingArc b → b ∈ S))
    {p : MvPolynomial m.MarkVar ℚ} (hp : m.arcRelation n a * p ∈ m.relationIdeal n S) :
    p ∈ m.relationIdeal n S := by
  classical
  rcases h with ⟨hc, hS⟩ | ⟨hc, hS⟩
  · obtain ⟨θ, hfix, hplace, heq, hmem⟩ := exists_identification (n := n) S hS
    have hker : ∀ q ∈ m.relationIdeal n S, rename θ q = 0 := fun q hq =>
      (Ideal.span_le (I := RingHom.ker (rename θ : MvPolynomial m.MarkVar ℚ →ₐ[ℚ] _).toRingHom)).2
        (by
          rintro _ ⟨b, hb, rfl⟩
          show rename θ _ = 0
          rw [arcRelation_of_not b (hS b hb), map_sub, rename_X, rename_X, heq b hb, sub_self]) hq
    have h0 := hker _ hp
    rw [map_mul, arcRelation_of_not a hc, map_sub, rename_X, rename_X] at h0
    refine mem_of_rename_eq_zero θ (fun x y hxy => ?_) ((mul_eq_zero.1 h0).resolve_left ?_)
    · have hx := hmem x
      rw [hxy] at hx
      simpa using sub_mem hx (hmem y)
    · intro e
      rw [sub_eq_zero, X_inj, hfix (m.linkArcs.get a).1 fun b hb e => ha (m.source_injective e ▸ hb)] at e
      have := hplace (m.linkArcs.get a).2
      rw [e, (arc_next hc).2] at this
      omega
  · obtain ⟨l, hl, hl', huniq⟩ := closing_source hc
    rw [mem_relationIdeal_iff hm hS] at hp ⊢
    intro e he
    have hsupp : Finsupp.single l n + e ∈ (m.collapse (m.arcRelation n a * p)).support := by
      rw [mem_support_iff, map_mul, collapse_arcRelation_of_closing hc hl, mul_assoc, ← map_natCast MvPolynomial.C, coeff_C_mul,
        coeff_monomial_mul, one_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero) (mem_support_iff.1 he)
    obtain ⟨b, hb, l', hbc, hbl, hle⟩ := hp _ hsupp
    refine ⟨b, hb, l', hbc, hbl, ?_⟩
    have hne : l ≠ l' := fun e' => ha (huniq b hbc (e' ▸ hbl) ▸ hb)
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne' hne, zero_add] at hle

theorem forget_eq_zero_of_isKeptOn (hm : ∀ l, 0 < m.loopMarks l) {x : m.Chain n}
    (h : ∀ γ, m.IsKeptOn n Finset.univ γ → x γ = 0) : m.forget n x = 0 :=
  Finsupp.ext fun μ => by
    rw [forget_apply hm, h _ fun a _ => rfl]
    simp

/-- What is erased lies, at the kept choices, in the ideal of all relations. -/
theorem mem_relationIdeal_of_forget_eq_zero (hm : ∀ l, 0 < m.loopMarks l) {v : m.Chain n}
    (hv : m.forget n v = 0) {γ : m.Index n} (hγ : m.IsKeptOn n Finset.univ γ) :
    v γ ∈ m.relationIdeal n Finset.univ := by
  classical
  rw [mem_relationIdeal_iff hm fun a _ => Finset.mem_univ a]
  intro e he
  by_cases hlt : ∀ l, e l < n
  · let μ := minimalIndex m n γ fun q => ⟨e _, hlt ((minimalMarking X).marklessLoops.get q)⟩
    have h := congrArg (fun u => u μ) hv
    rw [forget_apply hm] at h
    have hs : m.survivor n hm μ = γ := funext fun r => by
      rcases r with c | a | q
      · rfl
      · exact (hγ a (Finset.mem_univ a)).symm
      · exact (isEmpty_marklessLoops hm).elim q
    have hexp : loopExponent n μ = e := Finsupp.ext fun l => by
      obtain ⟨q, rfl⟩ := get_marklessLoops_bijective.2 l
      rw [loopExponent_get]
      rfl
    rw [hs, hexp] at h
    exact absurd h (mem_support_iff.1 he)
  · obtain ⟨l, hl⟩ := not_forall.1 hlt
    obtain ⟨a, ha, hal⟩ := exists_closingArc hm l
    exact ⟨a, Finset.mem_univ a, l, ha, hal, not_lt.1 hl⟩

variable (m n) in
/-- The chain is, where the choices on some arcs are the kept ones, in the ideal of those arcs. -/
def IsErasedOn (S : Finset (Fin m.linkArcs.length)) (v : m.Chain n) : Prop :=
  ∀ γ, m.IsKeptOn n S γ → v γ ∈ m.relationIdeal n S

theorem factorDifferential_factorDifferential (v : m.Chain n) :
    m.factorDifferential n (m.factorDifferential n v) = 0 := by
  refine Finsupp.ext fun γ => ?_
  obtain ⟨⟨i, g⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
  rw [← repr_element, element_factorDifferential, element_factorDifferential]
  refine (congrArg (fun y => ((m.tensorProduct n).2.X i).basis.repr y g)
    (((m.tensorProduct n).2.X i).d_sq _)).trans ?_
  have hw : (m.tensorProduct n).1 = 0 := by
    refine (complex.tensorList_pieces_fst n _ _ m (fun _ => false) fun p => isEmptyElim p).trans ?_
    simp [boundaryPotential]
  refine (congrArg (fun w => ((m.tensorProduct n).2.X i).basis.repr
    (w • m.element n i v) g) hw).trans ?_
  simp

open Classical in
/-- One arc is excluded: a cycle erased on `S` and `a` differs by a boundary from one erased on
`S`, and the chain bounded is zero at the choices kept on `a`. -/
theorem exists_erase_arc {S : Finset (Fin m.linkArcs.length)} {a : Fin m.linkArcs.length}
    (hreg : ∀ p, m.arcRelation n a * p ∈ m.relationIdeal n S → p ∈ m.relationIdeal n S)
    {v : m.Chain n} (hv : m.IsErasedOn n (insert a S) v) (hd : m.factorDifferential n v = 0) :
    ∃ U : m.Chain n, (∀ γ, m.IsKeptOn n Finset.univ γ → U γ = 0) ∧
      m.IsErasedOn n S (v - m.factorDifferential n U) := by
  have : ∀ r : m.Position, Finite (FactorGen n (m.kind r)) := by
    rintro (c | a | q) <;> dsimp only [kind, FactorGen] <;> infer_instance
  let σ : m.Position → m.Index n → ℤ := fun r γ => paritySign
    (∑ s, if m.positionEquiv s < m.positionEquiv r then genParity n (m.kind s) (γ s) else 0)
  let R : m.Position := .inr (.inl a)
  let k : FactorGen n (m.kind R) := m.keptGen a
  let o : FactorGen n (m.kind R) := (m.keptGen a + 1 : Fin 2)
  have hko : k ≠ o := by
    show m.keptGen a ≠ m.keptGen a + 1
    generalize m.keptGen a = x
    revert x
    decide
  have hcases : ∀ g : FactorGen n (m.kind R), g = k ∨ g = o := by
    show ∀ g : Fin 2, g = m.keptGen a ∨ g = m.keptGen a + 1
    generalize m.keptGen a = x
    revert x
    decide
  have hσ : ∀ γ, σ R γ * σ R γ = 1 := fun γ => by
    simp only [σ, paritySign]
    split_ifs <;> rfl
  -- the coefficient at the place of the arc
  have harc : ∀ (w : m.Chain n) (γ : m.Index n), γ R = k →
      ∑ h ∈ genFinset n (m.kind R), m.dEntry n R (γ R) h * w (Function.update γ R h) =
        m.arcRelation n a * w (Function.update γ R o) := by
    intro w γ hγ
    rw [Finset.sum_eq_single o (fun h _ hne => ?_) fun h => absurd (mem_genFinset n o) h, hγ]
    · rfl
    · rw [(hcases h).resolve_right hne, hγ]
      exact mul_eq_zero_of_left (dEntry_keptGen_self a) _
  have hsplit : ∀ γ, ∃ u, m.IsKeptOn n (insert a S) γ →
      v γ - m.arcRelation n a * u ∈ m.relationIdeal n S := by
    intro γ
    by_cases hk : m.IsKeptOn n (insert a S) γ
    · have h := hv γ hk
      rw [relationIdeal, Finset.coe_insert, Set.image_insert_eq,
        Ideal.mem_span_insert] at h
      obtain ⟨u, z, hz, e⟩ := h
      exact ⟨u, fun _ => by rw [e, mul_comm u, add_sub_cancel_left]; exact hz⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose u hu using hsplit
  let U : m.Chain n := Finsupp.equivFunOnFinite.symm fun δ =>
    if δ R = o then σ R δ • u (Function.update δ R k) else 0
  have hU : ∀ δ, δ R = k → U δ = 0 := fun δ h => if_neg (by rw [h]; exact hko)
  -- first the choices kept on the arc
  have hkept : ∀ γ, m.IsKeptOn n (insert a S) γ →
      (v - m.factorDifferential n U) γ ∈ m.relationIdeal n S := by
    intro γ hγ
    have hR : γ R = k := hγ a (Finset.mem_insert_self a S)
    rw [Finsupp.sub_apply, factorDifferential_apply, Fintype.sum_eq_single R fun r hr => ?_]
    · rw [harc U γ hR]
      have e : U (Function.update γ R o) = σ R γ • u γ := by
        show (if _ then _ else _) = _
        rw [Function.update_self, if_pos rfl, Function.update_idem, ← hR, Function.update_eq_self]
        exact congrArg (fun c => paritySign c • u γ) (m.sum_lt_update n _ R γ o)
      rw [e, mul_smul_comm, smul_smul, hσ, one_smul]
      exact hu γ hγ
    · refine (congrArg (_ • ·) (Finset.sum_eq_zero fun h _ => ?_)).trans (smul_zero _)
      rw [hU _ (by rw [Function.update_of_ne (Ne.symm hr)]; exact hR), mul_zero]
  refine ⟨U, fun γ hγ => hU γ (hγ a (Finset.mem_univ a)), fun γ hγ => ?_⟩
  -- then the others, from the equation of cycles
  rcases hcases (γ R) with hR | hR
  · exact hkept γ fun b hb => (Finset.mem_insert.1 hb).elim (fun e => by subst e; exact hR) (hγ b)
  set γ₀ := Function.update γ R k with hγ₀
  have hγ₀' : m.IsKeptOn n (insert a S) γ₀ := by
    intro b hb
    by_cases e : b = a
    · subst e
      exact Function.update_self R k γ
    · show γ₀ (.inr (.inl b)) = _
      rw [hγ₀, Function.update_of_ne (by simpa [R] using e)]
      exact hγ b ((Finset.mem_insert.1 hb).resolve_left e)
  have hd' : m.factorDifferential n (v - m.factorDifferential n U) = 0 := by
    rw [map_sub, hd, factorDifferential_factorDifferential, sub_zero]
  generalize v - m.factorDifferential n U = w at hkept hd' ⊢
  have h0 := congrArg (fun z => z γ₀) hd'
  simp only [Finsupp.zero_apply] at h0
  rw [factorDifferential_apply, Fintype.sum_eq_add_sum_compl R, harc w γ₀ (Function.update_self R k γ),
    hγ₀, Function.update_idem, ← hR, Function.update_eq_self, ← hγ₀] at h0
  refine hreg _ ?_
  have hrest := eq_neg_of_add_eq_zero_left h0
  rw [show m.arcRelation n a * w γ = σ R γ₀ • (σ R γ₀ • (m.arcRelation n a * w γ)) by
    rw [smul_smul, hσ, one_smul]]
  refine zsmul_mem ?_ _
  refine hrest ▸ neg_mem (sum_mem fun r hr => zsmul_mem (sum_mem fun h _ => ?_) _)
  rw [Finset.mem_compl, Finset.mem_singleton] at hr
  by_cases hr' : ∃ b ∈ S, r = .inr (.inl b)
  · obtain ⟨b, hb, rfl⟩ := hr'
    refine Ideal.mul_mem_right _ _ ?_
    have e : (show Fin 2 from γ₀ (.inr (.inl b))) = m.keptGen b :=
      hγ₀' b (Finset.mem_insert_of_mem hb)
    show m.dEntry n (.inr (.inl b)) (show Fin 2 from γ₀ (.inr (.inl b))) h ∈ _
    rw [e]
    rcases (show ∀ x g : Fin 2, g = x ∨ g = x + 1 by decide) (m.keptGen b) h with e' | e' <;>
      rw [e']
    · rw [dEntry_keptGen_self]
      exact zero_mem _
    · exact Ideal.subset_span ⟨b, hb, rfl⟩
  · refine Ideal.mul_mem_left _ _ (hkept _ fun b hb => ?_)
    by_cases e : r = .inr (.inl b)
    · rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd e hr
      · exact absurd ⟨b, hb', e⟩ hr'
    · rw [Function.update_of_ne (Ne.symm e)]
      exact hγ₀' b hb

/-- The chains that erase to zero form an acyclic complex of factorizations. -/
theorem exists_eq_factorDifferential_of_forget_eq_zero (hm : ∀ l, 0 < m.loopMarks l)
    {v : m.Chain n} (hd : m.factorDifferential n v = 0) (hv : m.forget n v = 0) :
    ∃ x, m.forget n x = 0 ∧ m.factorDifferential n x = v := by
  classical
  let P : m.Chain n → Prop := fun v => ∃ x : m.Chain n,
    (∀ γ, m.IsKeptOn n Finset.univ γ → x γ = 0) ∧ m.factorDifferential n x = v
  let Q : Finset (Fin m.linkArcs.length) → Prop := fun S =>
    ∀ v, m.IsErasedOn n S v → m.factorDifferential n v = 0 → P v
  have step : ∀ S a, (∀ p, m.arcRelation n a * p ∈ m.relationIdeal n S →
      p ∈ m.relationIdeal n S) → Q S → Q (insert a S) := by
    intro S a hreg hS v hv hd
    obtain ⟨U, hU, hU'⟩ := exists_erase_arc hreg hv hd
    obtain ⟨x, hx, hxe⟩ := hS _ hU'
      (by rw [map_sub, hd, factorDifferential_factorDifferential, sub_zero])
    exact ⟨x + U, fun γ h => by simp [hx γ h, hU γ h], by rw [map_add, hxe, sub_add_cancel]⟩
  let N := Finset.univ.filter fun a => ¬m.IsClosingArc a
  have h1 : ∀ S ⊆ N, Q S := fun S => by
    induction S using Finset.induction with
    | empty =>
      intro _ v hv _
      refine ⟨0, fun _ _ => rfl, ?_⟩
      rw [map_zero]
      refine (Finsupp.ext fun γ => ?_).symm
      have := hv γ fun b hb => absurd hb (Finset.notMem_empty b)
      simpa [relationIdeal] using this
    | @insert a S ha ih =>
      intro hsub
      refine step S a (fun p => mem_of_arcRelation_mul_mem hm ha (Or.inl ⟨?_, fun b hb => ?_⟩))
        (ih fun b hb => hsub (Finset.mem_insert_of_mem hb))
      · exact (Finset.mem_filter.1 (hsub (Finset.mem_insert_self a S))).2
      · exact (Finset.mem_filter.1 (hsub (Finset.mem_insert_of_mem hb))).2
  have h2 : ∀ C : Finset (Fin m.linkArcs.length), (∀ a ∈ C, m.IsClosingArc a) → Q (N ∪ C) :=
    fun C => by
    induction C using Finset.induction with
    | empty => exact fun _ => (Finset.union_empty N).symm ▸ h1 N subset_rfl
    | @insert a C ha ih =>
      intro hC
      rw [Finset.union_insert]
      have hca := hC a (Finset.mem_insert_self a C)
      refine step _ a (fun p => mem_of_arcRelation_mul_mem hm ?_ (Or.inr ⟨hca, fun b hb => ?_⟩))
        (ih fun b hb => hC b (Finset.mem_insert_of_mem hb))
      · simp [N, ha, hca]
      · exact Finset.mem_union_left _ (by simpa [N] using hb)
  have hQ := h2 (Finset.univ.filter m.IsClosingArc) fun a ha => (Finset.mem_filter.1 ha).2
  have hu : N ∪ Finset.univ.filter m.IsClosingArc = Finset.univ := by
    ext a
    simp [N, em']
  obtain ⟨x, hx, hxe⟩ := (hu ▸ hQ) v (fun γ hγ => mem_relationIdeal_of_forget_eq_zero hm hv hγ) hd
  exact ⟨x, forget_eq_zero_of_isKeptOn hm hx, hxe⟩

/-- Every chain of the minimal marking comes from one of the marked diagram. -/
theorem forget_surjective (hm : ∀ l, 0 < m.loopMarks l) : Function.Surjective (m.forget n) := by
  classical
  intro u
  induction u using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add u v hu hv =>
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨y, rfl⟩ := hv
    exact ⟨x + y, map_add _ _ _⟩
  | single μ c =>
    obtain ⟨p, hp⟩ := collapse_surjective hm (monomial (loopExponent n μ) c)
    refine ⟨Finsupp.single (m.survivor n hm μ) p, Finsupp.ext fun ν => ?_⟩
    rw [forget_apply hm]
    by_cases e : ν = μ
    · subst e
      simp [hp]
    rw [Finsupp.single_eq_of_ne e]
    by_cases hs : m.survivor n hm ν = m.survivor n hm μ
    · rw [hs, Finsupp.single_eq_same, hp, coeff_monomial, if_neg]
      refine fun he => e (funext fun r => ?_)
      rcases r with c | a | q
      · exact congrFun hs (.inl c)
      · exact isEmptyElim a
      · refine Fin.ext ?_
        rw [← loopExponent_get n ν q, ← loopExponent_get n μ q, he]
    · rw [Finsupp.single_eq_of_ne hs]
      simp

/-- The two differentials commute. -/
theorem edgeDifferential_factorDifferential (v : m.Chain n) :
    m.edgeDifferential n (m.factorDifferential n v) =
      m.factorDifferential n (m.edgeDifferential n v) := by
  refine Finsupp.ext fun γ => ?_
  obtain ⟨⟨k, g⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by ring⟩
  rw [← repr_element, ← repr_element, element_edgeDifferential, element_factorDifferential,
    element_factorDifferential, element_edgeDifferential]
  exact congrArg (fun y => ((m.tensorProduct n).2.X (i + 1)).basis.repr y g)
    (LinearMap.congr_fun ((m.tensorProduct n).2.d i (i + 1)).2.2 _)

variable (m n)

/-- The three degrees of a monomial at a choice of basis elements. -/
def monomialTridegree (γ : m.Index n) (a : m.MarkVar →₀ ℕ) : ZMod 2 × ℤ × ℤ :=
  (((m.tensorProduct n).2.X (m.indexEquiv n γ).1).parity (m.indexEquiv n γ).2,
    (m.indexEquiv n γ).1,
    ((m.tensorProduct n).2.X (m.indexEquiv n γ).1).deg (m.indexEquiv n γ).2 + 2 * (a.degree : ℕ))

open Classical in
/-- The part of a chain in one parity, cohomological degree and internal degree. -/
def tridegreePart (t : ZMod 2 × ℤ × ℤ) : m.Chain n →ₗ[ℚ] m.Chain n :=
  Finsupp.lsum ℚ fun γ => (MvPolynomial.basisMonomials m.MarkVar ℚ).constr ℚ fun a =>
    if m.monomialTridegree n γ a = t then Finsupp.single γ (monomial a 1) else 0

variable {m n}

theorem tridegreePart_single (t : ZMod 2 × ℤ × ℤ) (γ : m.Index n) (a : m.MarkVar →₀ ℕ) (c : ℚ) :
    m.tridegreePart n t (Finsupp.single γ (monomial a c)) =
      open Classical in
      if m.monomialTridegree n γ a = t then Finsupp.single γ (monomial a c) else 0 := by
  classical
  rw [tridegreePart, Finsupp.lsum_single,
    show monomial a c = c • (MvPolynomial.basisMonomials m.MarkVar ℚ a) by
      simp [smul_monomial],
    map_smul, Module.Basis.constr_basis]
  split <;> simp [smul_monomial]

theorem hasTridegree_single {γ : m.Index n} {a : m.MarkVar →₀ ℕ} {c : ℚ} :
    m.HasTridegree n (m.monomialTridegree n γ a).1 (m.monomialTridegree n γ a).2.1
      (m.monomialTridegree n γ a).2.2 (Finsupp.single γ (monomial a c)) := by
  classical
  intro δ b hb
  rw [Finsupp.single_apply] at hb
  split at hb
  · next h =>
    subst h
    obtain rfl : b = a := Finset.mem_singleton.1 (support_monomial_subset hb)
    exact ⟨rfl, rfl, rfl⟩
  · simp at hb

/-- A chain is the sum of its monomials. -/
theorem sum_single_monomial (v : m.Chain n) :
    ∑ γ ∈ v.support, ∑ a ∈ (v γ).support, Finsupp.single γ (monomial a ((v γ).coeff a)) = v := by
  conv_rhs => rw [← v.sum_single]
  refine Finset.sum_congr rfl fun γ _ => ?_
  refine (map_sum (Finsupp.singleAddHom γ) _ _).symm.trans ?_
  exact congrArg (Finsupp.single γ) (support_sum_monomial_coeff (v γ))

theorem hasTridegree_tridegreePart (ε : ZMod 2) (i j : ℤ) (v : m.Chain n) :
    m.HasTridegree n ε i j (m.tridegreePart n (ε, i, j) v) := by
  classical
  intro δ b hb
  rw [← sum_single_monomial v, map_sum, Finsupp.finsetSum_apply] at hb
  obtain ⟨γ, -, hb⟩ := Finset.mem_biUnion.1 (support_sum hb)
  rw [map_sum, Finsupp.finsetSum_apply] at hb
  obtain ⟨a, -, hb⟩ := Finset.mem_biUnion.1 (support_sum hb)
  rw [tridegreePart_single] at hb
  split at hb
  · next h =>
    have := hasTridegree_single δ b hb
    rw [h] at this
    exact this
  · simp at hb

theorem HasTridegree.tridegreePart_eq {ε : ZMod 2} {i j : ℤ} {v : m.Chain n}
    (h : m.HasTridegree n ε i j v) (t : ZMod 2 × ℤ × ℤ) :
    m.tridegreePart n t v = open Classical in if (ε, i, j) = t then v else 0 := by
  classical
  have he : ∀ γ, ∀ a ∈ (v γ).support, m.monomialTridegree n γ a = (ε, i, j) := fun γ a ha =>
    Prod.ext (h γ a ha).1 (Prod.ext (h γ a ha).2.1 (h γ a ha).2.2)
  conv_lhs => rw [← sum_single_monomial v]
  simp only [map_sum, tridegreePart_single]
  refine Eq.trans (Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun a ha => ?_) ?_
    (b := ∑ γ ∈ v.support, ∑ a ∈ (v γ).support,
      if (ε, i, j) = t then Finsupp.single γ (monomial a ((v γ).coeff a)) else 0)
  · rw [he γ a ha]
  · split
    · exact sum_single_monomial v
    · simp

/-- A homogeneous map takes parts to parts. -/
theorem tridegreePart_map {Y : Σ P : Diagram.PD, P.Orientation} {m' : LinkMarking Y}
    (F : m.Chain n →ₗ[ℚ] m'.Chain n) (p : ZMod 2) (h q : ℤ)
    (hF : ∀ ε i j v, m.HasTridegree n ε i j v → m'.HasTridegree n (ε + p) (i + h) (j + q) (F v))
    (t : ZMod 2 × ℤ × ℤ) (v : m.Chain n) :
    m'.tridegreePart n (t + (p, h, q)) (F v) = F (m.tridegreePart n t v) := by
  classical
  rw [← sum_single_monomial v]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun a _ => ?_
  rw [(hF _ _ _ _ hasTridegree_single).tridegreePart_eq, tridegreePart_single]
  split <;> split
  · rfl
  · next h₁ h₂ => exact absurd (add_right_cancel (b := (p, h, q)) h₁) h₂
  · next h₁ h₂ => exact absurd (congrArg (· + (p, h, q)) h₂) h₁
  · exact (map_zero F).symm

/-- A differential given in each term by graded maps is homogeneous on chains. -/
theorem HasTridegree.factorDifferential {ε : ZMod 2} {i j : ℤ} {v : m.Chain n}
    (h : m.HasTridegree n ε i j v) :
    m.HasTridegree n (ε + 1) i (j + (n + 1)) (m.factorDifferential n v) := by
  classical
  intro δ b hb
  rw [← sum_single_monomial v, map_sum, Finsupp.finsetSum_apply] at hb
  obtain ⟨γ, -, hb⟩ := Finset.mem_biUnion.1 (support_sum hb)
  rw [map_sum, Finsupp.finsetSum_apply] at hb
  obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨hp, hi, hj⟩ := h γ a ha
  obtain ⟨⟨k, g⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
  rw [Equiv.apply_symm_apply] at hp hi hj
  rw [← Finsupp.smul_single_one, map_smul, factorDifferential_symm_single, Finsupp.smul_apply,
    smul_eq_mul] at hb
  by_cases hδ : δ ∈ Set.range fun g' => (m.indexEquiv n).symm (⟨k, g'⟩ : Σ i, _)
  swap
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hδ] at hb
    simp at hb
  obtain ⟨g', rfl⟩ := hδ
  rw [Finsupp.mapDomain_apply (f := fun g => (m.indexEquiv n).symm ⟨k, g⟩)
    (fun a b e => eq_of_heq (Sigma.mk.inj ((m.indexEquiv n).symm.injective e)).2)] at hb
  obtain ⟨hz, hdeg⟩ := ((m.tensorProduct n).2.X k).d_graded g g'
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hb)
  obtain rfl : b₁ = a := Finset.mem_singleton.1 (support_monomial_subset hb₁)
  have hd : ((2 : ℤ) * (b₂.degree : ℕ)) = _ :=
    (weight_two_eq b₂).symm.trans (hdeg (mem_support_iff.1 hb₂))
  rw [Equiv.apply_symm_apply]
  dsimp only at hp hi hj ⊢
  refine ⟨?_, hi, ?_⟩
  · rw [← hp]
    by_contra hne
    exact mem_support_iff.1 hb₂ (by rw [hz hne, coeff_zero])
  · rw [map_add, Nat.cast_add]
    linarith

theorem HasTridegree.edgeDifferential {ε : ZMod 2} {i j : ℤ} {v : m.Chain n}
    (h : m.HasTridegree n ε i j v) :
    m.HasTridegree n ε (i + 1) j (m.edgeDifferential n v) := by
  classical
  intro δ b hb
  rw [← sum_single_monomial v, map_sum, Finsupp.finsetSum_apply] at hb
  obtain ⟨γ, -, hb⟩ := Finset.mem_biUnion.1 (support_sum hb)
  rw [map_sum, Finsupp.finsetSum_apply] at hb
  obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨hp, hi, hj⟩ := h γ a ha
  obtain ⟨⟨k, g⟩, rfl⟩ := (m.indexEquiv n).symm.surjective γ
  rw [Equiv.apply_symm_apply] at hp hi hj
  rw [← Finsupp.smul_single_one, map_smul, edgeDifferential_symm_single, Finsupp.smul_apply,
    smul_eq_mul] at hb
  by_cases hδ : δ ∈ Set.range fun g' => (m.indexEquiv n).symm (⟨k + 1, g'⟩ : Σ i, _)
  swap
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hδ] at hb
    simp at hb
  obtain ⟨g', rfl⟩ := hδ
  rw [Finsupp.mapDomain_apply (f := fun g => (m.indexEquiv n).symm ⟨k + 1, g⟩)
    (fun a b e => eq_of_heq (Sigma.mk.inj ((m.indexEquiv n).symm.injective e)).2)] at hb
  obtain ⟨hz, hdeg⟩ := ((m.tensorProduct n).2.d k (k + 1)).2.1 g g'
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hb)
  obtain rfl : b₁ = a := Finset.mem_singleton.1 (support_monomial_subset hb₁)
  have hd : ((2 : ℤ) * (b₂.degree : ℕ)) = _ :=
    (weight_two_eq b₂).symm.trans (hdeg (mem_support_iff.1 hb₂))
  rw [Equiv.apply_symm_apply]
  dsimp only at hp hi hj ⊢
  refine ⟨?_, congrArg (· + 1) hi, ?_⟩
  · rw [← hp]
    by_contra hne
    exact mem_support_iff.1 hb₂ (by rw [hz (by rwa [add_zero]), coeff_zero])
  · rw [map_add, Nat.cast_add]
    linarith

/-- The parts commute with the differential of the factorizations. -/
theorem factorDifferential_tridegreePart (t : ZMod 2 × ℤ × ℤ) (v : m.Chain n) :
    m.factorDifferential n (m.tridegreePart n t v) =
      m.tridegreePart n (t + (1, 0, (n : ℤ) + 1)) (m.factorDifferential n v) :=
  (tridegreePart_map ((m.factorDifferential n).restrictScalars ℚ) 1 0 (n + 1)
    (fun ε i j v h => by rw [add_zero]; exact h.factorDifferential) t v).symm

/-- The parts commute with erasing marks. -/
theorem forget_tridegreePart (hm : ∀ l, 0 < m.loopMarks l) (t : ZMod 2 × ℤ × ℤ) (v : m.Chain n) :
    m.forget n (m.tridegreePart n t v) =
      (minimalMarking X).tridegreePart n t (m.forget n v) := by
  have := tridegreePart_map (m' := minimalMarking X) (m.forget n) 0 0 0
    (fun ε i j v h => by simpa using h.forget hm) t v
  simpa [show ((0 : ZMod 2), (0 : ℤ), (0 : ℤ)) = 0 from rfl] using this.symm

/-- A cycle of factorizations lifts, in its tridegree. -/
theorem exists_factorCycle_forget_eq (hm : ∀ l, 0 < m.loopMarks l) {ε : ZMod 2} {i j : ℤ}
    {u : (minimalMarking X).Chain n} (ht : (minimalMarking X).HasTridegree n ε i j u)
    (hd : (minimalMarking X).factorDifferential n u = 0) :
    ∃ v, m.HasTridegree n ε i j v ∧ m.factorDifferential n v = 0 ∧ m.forget n v = u := by
  classical
  obtain ⟨w, hw⟩ := forget_surjective hm u
  obtain ⟨x, hx, hxw⟩ := exists_eq_factorDifferential_of_forget_eq_zero hm
    (factorDifferential_factorDifferential w) (by rw [forget_factorDifferential hm, hw, hd])
  refine ⟨m.tridegreePart n (ε, i, j) (w - x), hasTridegree_tridegreePart _ _ _ _, ?_, ?_⟩
  · rw [factorDifferential_tridegreePart, map_sub, hxw, sub_self, map_zero]
  · rw [forget_tridegreePart hm, map_sub, hw, hx, sub_zero, ht.tridegreePart_eq, if_pos rfl]

/-- A cycle of the factorizations that erases to a boundary is one. -/
theorem mem_range_of_forget_mem_range (hm : ∀ l, 0 < m.loopMarks l) {v : m.Chain n}
    (hd : m.factorDifferential n v = 0)
    (h : m.forget n v ∈ LinearMap.range ((minimalMarking X).factorDifferential n)) :
    v ∈ LinearMap.range (m.factorDifferential n) := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', rfl⟩ := forget_surjective hm y
  obtain ⟨x, -, hx⟩ := exists_eq_factorDifferential_of_forget_eq_zero hm
    (v := v - m.factorDifferential n y')
    (by rw [map_sub, hd, factorDifferential_factorDifferential, sub_zero])
    (by rw [map_sub, forget_factorDifferential hm, hy, sub_self])
  exact ⟨x + y', by rw [map_add, hx, sub_add_cancel]⟩

/-- Every cycle of the minimal marking lifts. -/
theorem exists_isCycle_forget_eq (hm : ∀ l, 0 < m.loopMarks l) {ε : ZMod 2} {i j : ℤ}
    {u : (minimalMarking X).Chain n} (hu : (minimalMarking X).IsCycle n ε i j u) :
    ∃ v, m.IsCycle n ε i j v ∧ m.forget n v = u := by
  obtain ⟨v, ht, hd, rfl⟩ := exists_factorCycle_forget_eq hm hu.1 hu.2.1
  refine ⟨v, ⟨ht, hd, mem_range_of_forget_mem_range hm ?_ ?_⟩, rfl⟩
  · rw [← edgeDifferential_factorDifferential, hd, map_zero]
  · rw [forget_edgeDifferential hm]
    exact hu.2.2

/-- A cycle that represents zero is a sum of images of the two differentials. -/
theorem exists_eq_of_represents_zero (hm : ∀ l, 0 < m.loopMarks l) {ε : ZMod 2} {i j : ℤ}
    {v : m.Chain n} (hv : m.IsCycle n ε i j v) (h : Represents n X ε i j (m.forget n v) 0) :
    ∃ x z, m.HasTridegree n ε (i - 1) j z ∧ m.factorDifferential n z = 0 ∧
      v = m.factorDifferential n x + m.edgeDifferential n z := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by ring⟩
  rw [add_sub_cancel_right]
  obtain ⟨hx, c, hc, hc0⟩ := h
  have hπ : ((linkComplex n X.1 X.2 ε j).homologyπ (k + 1)).hom c = 0 := by
    have hinj : Function.Injective (parityInclusion n X (k + 1) j ε) := by
      fin_cases ε
      · exact LinearMap.inl_injective
      · exact LinearMap.inr_injective
    exact hinj (hc0.trans (map_zero _).symm)
  obtain ⟨b, hb⟩ := exists_toCycles_eq k c hπ
  obtain ⟨y, rfl⟩ := (linkTerm n X k).cohomologyClass_surjective ε j b
  obtain ⟨z₀, hz₀, hzy⟩ := (linkCoordinates_bijOn n X k).2.2 (Set.mem_univ (y : _ →₀ ℚ))
  have hzd : (minimalMarking X).factorDifferential n z₀ = 0 := by
    refine (linkCoordinates_bijOn n X k).2.1 (hz₀.factorDifferential _ _)
      (fun γ hγ => absurd rfl hγ) ?_
    rw [linkCoordinates_factorDifferential, hzy, linkCoordinates_zero]
    exact y.2.1
  obtain ⟨z, hzt, hzd', rfl⟩ := exists_factorCycle_forget_eq hm
    (hasTridegree_of_linkCoordinates hz₀ (hzy.symm ▸ y.2.2)) hzd
  rw [← hb] at hc
  have hclass := (congrArg (fun f => f.hom ((linkTerm n X k).cohomologyClass ε j y))
      ((linkComplex n X.1 X.2 ε j).toCycles_i k (k + 1))).symm.trans hc
  obtain ⟨y', hy'⟩ := (Submodule.Quotient.eq _).1
    ((linkComplex_d_cohomologyClass ε k j y).symm.trans hclass)
  obtain ⟨x₀, hx₀, hxy⟩ := (linkCoordinates_bijOn n X (k + 1)).2.2 (Set.mem_univ y')
  have key : m.forget n (m.edgeDifferential n z) =
      m.forget n v + (minimalMarking X).factorDifferential n x₀ := by
    rw [forget_edgeDifferential hm]
    refine (linkCoordinates_bijOn n X (k + 1)).2.1 (hz₀.edgeDifferential _ _) ?_ ?_
    · intro γ hγ
      by_contra hne
      refine hγ ?_
      rw [Finsupp.add_apply, by_contra fun e => hne ((hv.1.forget hm).isInDegree _ _ γ e),
        by_contra fun e => hne (hx₀.factorDifferential _ _ γ e), add_zero]
    · rw [linkCoordinates_edgeDifferential, linkCoordinates_add,
        linkCoordinates_factorDifferential, hzy, hxy]
      exact eq_add_of_sub_eq' hy'.symm
  obtain ⟨x, hxv⟩ := mem_range_of_forget_mem_range hm (v := v - m.edgeDifferential n z)
    (by rw [map_sub, hv.2.1, ← edgeDifferential_factorDifferential, hzd', map_zero, sub_zero])
    ⟨-x₀, by rw [map_sub, key, map_neg, sub_add_cancel_left]⟩
  exact ⟨x, z, hzt, hzd', by rw [hxv, sub_add_cancel]⟩

end LinkMarking

end KhovanovRozansky
