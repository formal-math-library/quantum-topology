/-
The dimension of the Floer homology of two pulled tight curves.
-/
import Canon.Lemmas.FurtherTheory.CurveFloer.Position
import Canon.Lemmas.FurtherNotions.CurveFloer.LinkedClasses
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The dimension formula for the Floer homology of curves

The homology of the bigons of two curves is a sum over the classes of translations of their lifts.
For two curves that are no proper powers a class with linked ends adds the product of the ranks, and
there is one class with common periods if the curves are parallel and none otherwise.  Linked
classes are counted by the least number of crossings in the two free homotopy classes.

## Main statements

* `FurtherNotions.CurveFloer.exists_finrank_bigonHomology`: the dimension for two curves.
* `FurtherNotions.CurveFloer.finrank_bigonHomology_eq_sum`: the dimension for two collections.
-/

open Set Module
open scoped Kronecker

noncomputable section

namespace FurtherNotions.CurveFloer

open BorderedFloer BorderedFloer.CurveFloer BorderedFloer.CurvePosition BorderedFloer.PuncturedTorus
open BorderedFloer.CurvePairing (homology HasClassHomology)

/-- An element of a free group that is conjugate to another and to its inverse is trivial. -/
theorem eq_one_of_conj {α : Type*} {W V g h : FreeGroup α} (hg : W = g * V * g⁻¹)
    (hh : W = h * V⁻¹ * h⁻¹) : W = 1 := by
  have e : h * g⁻¹ * W = W⁻¹ * (h * g⁻¹) := by
    conv_lhs => rw [hg]
    rw [hh]
    group
  have : (W * (h * g⁻¹)) ^ 2 = (h * g⁻¹) ^ 2 := by
    rw [sq, sq, mul_assoc, ← mul_assoc (h * g⁻¹) W, e]
    group
  exact mul_eq_right.1 (pow_left_injective two_ne_zero this)

/-- Two translations that carry an element to the same primitive one differ by a power of it. -/
theorem exists_zpow_mul_eq {W V g h : FreeGroup (Fin 2)} (hW : IsPrimitive W)
    (hg : W = g * V * g⁻¹) (hh : W = h * V * h⁻¹) : ∃ n : ℤ, h = W ^ n * g := by
  have hc : Commute W (h * g⁻¹) := by
    show W * (h * g⁻¹) = h * g⁻¹ * W
    conv_lhs => rw [hh]
    conv_rhs => rw [hg]
    group
  obtain ⟨c, i, j, hi, hj⟩ := exists_common_root hc
  have hci : c = W ^ i := by
    have := hW.natAbs_eq_one hi
    rcases Int.natAbs_eq_iff.1 this with h1 | h1
    · rw [h1] at hi ⊢
      simpa using hi.symm
    · rw [h1] at hi ⊢
      rw [hi]
      simp
  exact ⟨i * j, by rw [zpow_mul, ← hci, ← hj, inv_mul_cancel_right]⟩

variable {c c' : DecoratedCurve} {L : LiftedPair c.curve c'.curve}

/-- A translation with a common period carries one primitive period to the other or its inverse. -/
theorem exists_eq_conj_of_fixer_ne_bot (hW : IsPrimitive L.period₁) (hW' : IsPrimitive L.period₂)
    {g : FreeGroup (Fin 2)} (h : L.fixer g ≠ ⊥) :
    ∃ ε : ℤ, ε * ε = 1 ∧ L.period₁ = g * L.period₂ ^ ε * g⁻¹ := by
  obtain h0 | ⟨n, hn, -, e⟩ := LiftedPair.fixer_eq_bot_or_eq_zmultiples hW.ne_one hW'.ne_one g
  · exact absurd h0 h
  have hmem : n ∈ L.fixer g := e ▸ AddSubgroup.mem_zmultiples n
  have hmem' : L.period₁ ^ n.1 * g = g * L.period₂ ^ n.2 := hmem
  rcases eq_or_eq_inv_of_zpow_eq hW (hW'.conj g) (e := n.1) (e' := n.2) hn.ne'
    (by rw [conj_zpow, ← hmem', mul_inv_cancel_right]) with h | h
  · exact ⟨1, one_mul 1, by rw [zpow_one, ← h]⟩
  · exact ⟨-1, by norm_num, by rw [h]; group⟩

/-- The shifts that fix a translation that carries one period to the other or its inverse. -/
theorem fixer_eq_zmultiples (hW' : L.period₂ ≠ 1) {g : FreeGroup (Fin 2)} {ε : ℤ}
    (hg : L.period₁ = g * L.period₂ ^ ε * g⁻¹) :
    L.fixer g = AddSubgroup.zmultiples ((1, ε) : ℤ × ℤ) := by
  ext n
  rw [AddSubgroup.mem_zmultiples_iff]
  show L.period₁ ^ n.1 * g = g * L.period₂ ^ n.2 ↔ _
  rw [hg, conj_zpow, inv_mul_cancel_right, mul_right_inj, ← zpow_mul]
  constructor
  · intro e
    refine ⟨n.1, Prod.ext (by simp) ?_⟩
    rw [← mul_inv_eq_one, ← zpow_neg, ← zpow_add, IsMulTorsionFree.zpow_eq_one_iff_right hW'] at e
    show n.1 • ε = n.2
    rw [smul_eq_mul]
    linarith
  · rintro ⟨k, rfl⟩
    simp [mul_comm]

/-- The class of a translation that carries one primitive period to the other or its inverse is the
only one with common periods, and these are known. -/
theorem fixer_out_eq (hW : IsPrimitive L.period₁) (hW' : IsPrimitive L.period₂)
    {g : FreeGroup (Fin 2)} {ε : ℤ} (hε : ε * ε = 1) (hg : L.period₁ = g * L.period₂ ^ ε * g⁻¹)
    (q : DoubleCoset.Quotient (Subgroup.zpowers L.period₁ : Set (FreeGroup (Fin 2)))
      (Subgroup.zpowers L.period₂ : Set (FreeGroup (Fin 2)))) :
    (q = DoubleCoset.mk _ _ g →
        L.fixer (Quotient.out q) = AddSubgroup.zmultiples ((1, ε) : ℤ × ℤ)) ∧
      (q ≠ DoubleCoset.mk _ _ g → L.fixer (Quotient.out q) = ⊥) := by
  refine ⟨?_, fun hne => ?_⟩
  · rintro rfl
    obtain ⟨a, b, ⟨m, rfl⟩, ⟨n, rfl⟩, e⟩ := DoubleCoset.mk_out_eq_mul (Subgroup.zpowers L.period₁)
      (Subgroup.zpowers L.period₂) g
    refine fixer_eq_zmultiples hW'.ne_one ?_
    calc L.period₁ = L.period₁ ^ m * L.period₁ * (L.period₁ ^ m)⁻¹ := by group
      _ = L.period₁ ^ m * (g * L.period₂ ^ ε * g⁻¹) * (L.period₁ ^ m)⁻¹ := by rw [← hg]
      _ = _ := by rw [e]; group
  · by_contra hbot
    obtain ⟨ε', hε', h⟩ := exists_eq_conj_of_fixer_ne_bot hW hW' hbot
    refine hne ?_
    have hsign : ε' = ε ∨ ε' = -ε := by
      rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one ε hε) with rfl | rfl <;>
        rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one ε' hε') with rfl | rfl <;> simp
    rcases hsign with rfl | rfl
    · obtain ⟨n, hn⟩ := exists_zpow_mul_eq hW h hg
      rw [← DoubleCoset.out_eq' _ _ q, DoubleCoset.eq]
      exact ⟨_, ⟨n, rfl⟩, 1, one_mem _, by rw [mul_one, hn]⟩
    · exact absurd (eq_one_of_conj hg (zpow_neg L.period₂ ε ▸ h)) hW.ne_one

open Classical in
/-- A constant on finitely many classes adds up to a multiple of it. -/
theorem finsum_ite_mem_eq {α : Type*} {S : Set α} (hS : S.Finite) (k : ℕ) :
    (Function.support fun q => if q ∈ S then k else 0).Finite ∧
      ∑ᶠ q, (if q ∈ S then k else 0) = S.ncard * k := by
  have hsub : (Function.support fun q => if q ∈ S then k else 0) ⊆ S := fun q hq => by
    by_contra h
    exact hq (if_neg h)
  refine ⟨hS.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hS.toFinset) _ (by simpa using hsub),
    Finset.sum_congr rfl fun q hq => if_pos (hS.mem_toFinset.1 hq), Finset.sum_const,
    ncard_eq_toFinset_card S hS, smul_eq_mul]

variable [Fintype (intersectionParameters c.curve c'.curve)]

open Classical in
/-- The homology of the bigons of two curves that are not parallel. -/
theorem finrank_homology_bigonMatrix_of_not_parallel (hL : HasClassHomology L)
    (hW : IsPrimitive L.period₁) (hW' : IsPrimitive L.period₂)
    (hfin : (linkedClasses L.period₁ L.period₂).Finite)
    (h : ∀ (g : FreeGroup (Fin 2)) (ε : ℤ), ε * ε = 1 → L.period₁ ≠ g * L.period₂ ^ ε * g⁻¹) :
    finrank (ZMod 2) (homology (bigonMatrix c c').vecMulLinear) =
      (linkedClasses L.period₁ L.period₂).ncard * (c'.rank * c.rank) := by
  rw [CurvePairing.finrank_homology_bigonMatrix_eq_finsum L, ← (finsum_ite_mem_eq hfin _).2]
  refine finsum_congr fun q => hL.1 _ ?_
  by_contra hbot
  obtain ⟨ε, hε, e⟩ := exists_eq_conj_of_fixer_ne_bot hW hW' hbot
  exact h _ ε hε e

open Classical in
/-- The homology of the bigons of two parallel curves. -/
theorem finrank_homology_bigonMatrix_of_parallel (hL : HasClassHomology L)
    (hW : IsPrimitive L.period₁) (hW' : IsPrimitive L.period₂)
    (hfin : (linkedClasses L.period₁ L.period₂).Finite) {g : FreeGroup (Fin 2)} {ε : ℤ}
    (hε : ε * ε = 1) (hg : L.period₁ = g * L.period₂ ^ ε * g⁻¹) :
    finrank (ZMod 2) (homology (bigonMatrix c c').vecMulLinear) =
      (linkedClasses L.period₁ L.period₂).ncard * (c'.rank * c.rank) +
        2 * finrank (ZMod 2) (LinearMap.ker (1 + transport c c' (1, ε)).vecMulLinear) := by
  obtain ⟨hsupp, hsum⟩ := finsum_ite_mem_eq hfin (c'.rank * c.rank)
  obtain ⟨hsupp', hsum'⟩ := finsum_ite_mem_eq (finite_singleton (DoubleCoset.mk
    (Subgroup.zpowers L.period₁) (Subgroup.zpowers L.period₂) g))
    (2 * finrank (ZMod 2) (LinearMap.ker (1 + transport c c' (1, ε)).vecMulLinear))
  rw [ncard_singleton, one_mul] at hsum'
  rw [CurvePairing.finrank_homology_bigonMatrix_eq_finsum L, ← hsum, ← hsum',
    ← finsum_add_distrib hsupp hsupp']
  refine finsum_congr fun q => ?_
  obtain ⟨h₁, h₂⟩ := fixer_out_eq hW hW' hε hg q
  by_cases hq : q ∈ ({DoubleCoset.mk _ _ g} : Set (DoubleCoset.Quotient
      (Subgroup.zpowers L.period₁ : Set (FreeGroup (Fin 2)))
      (Subgroup.zpowers L.period₂ : Set (FreeGroup (Fin 2)))))
  · have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
    have hn : q ∉ linkedClasses L.period₁ L.period₂ := fun hl => by
      have hmem : ((1, ε) : ℤ × ℤ) ∈ L.fixer (Quotient.out q) :=
        h₁ hq ▸ AddSubgroup.mem_zmultiples _
      exact hε0 (hl.hasNoCommonPeriod 1 ε hmem)
    rw [if_neg hn, if_pos hq, zero_add]
    exact hL.2 _ _ (h₁ hq) one_pos hε0
  · rw [if_neg hq, add_zero]
    exact hL.1 _ (h₂ hq)

/-- The vectors fixed by the transport once round both curves, counted by a rank. -/
theorem finrank_ker_transport (c c' : DecoratedCurve) (ε : ℤ) :
    finrank (ZMod 2) (LinearMap.ker (1 + transport c c' (1, ε)).vecMulLinear) =
      c.rank * c'.rank - ((c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)) ⊗ₖ
        ((c'.monodromy ^ ε : GL (Fin c'.rank) (ZMod 2)) :
          Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)) + 1).rank := by
  set M := (c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)) ⊗ₖ
    ((c'.monodromy ^ ε : GL (Fin c'.rank) (ZMod 2)) :
      Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)) + 1
  have e : (1 + transport c c' (1, ε)).transpose =
      M.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, transport, Matrix.kroneckerMap_transpose,
      Matrix.transpose_transpose, zpow_one]
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [M, Matrix.add_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.one_apply, Prod.mk.injEq]
    rw [add_comm, mul_comm]
    simp only [and_comm]
  have h := LinearMap.finrank_range_add_finrank_ker (1 + transport c c' (1, ε)).transpose.mulVecLin
  rw [show finrank (ZMod 2) (LinearMap.range (1 + transport c c' (1, ε)).transpose.mulVecLin) =
    M.rank by rw [e]; exact Matrix.rank_submatrix _ _ _, Matrix.mulVecLin_transpose] at h
  simp only [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h
  rw [mul_comm c.rank]
  omega

/-- The Floer homology of two single curves is the homology of their bigons. -/
theorem finrank_bigonHomology_pair
    (h : IsAdmissiblePair (fun _ : Fin 1 => c) fun _ : Fin 1 => c') :
    finrank (ZMod 2) (bigonHomology (fun _ : Fin 1 => c) (fun _ : Fin 1 => c') h) =
      finrank (ZMod 2) (homology (bigonMatrix c c').vecMulLinear) := by
  let _ : ∀ i : Fin 1 × Fin 1, Fintype (intersectionParameters
      ((fun _ : Fin 1 => c) i.1).curve ((fun _ : Fin 1 => c') i.2).curve) :=
    fun _ => ‹Fintype (intersectionParameters c.curve c'.curve)›
  rw [finrank_floerHomology]
  exact Fintype.sum_subsingleton _ ((0, 0) : Fin 1 × Fin 1)

/-- Two closed curves have sheets with any periods in their classes. -/
theorem exists_liftedPair {γ γ' : ℝ → ℝ × ℝ} (h : IsClosedCurve γ) (h' : IsClosedCurve γ')
    {W W' : FreeGroup (Fin 2)} (hW : holonomy γ = ConjClasses.mk W)
    (hW' : holonomy γ' = ConjClasses.mk W') :
    ∃ L : LiftedPair γ γ', L.period₁ = W ∧ L.period₂ = W' := by
  have key : ∀ {α : ℝ → ℝ × ℝ} {V : FreeGroup (Fin 2)}, IsClosedCurve α →
      holonomy α = ConjClasses.mk V → ∃ w, IsSheet α w ∧ w 1 * (w 0)⁻¹ = V :=
    fun {α V} hα hV => by
      obtain ⟨w, hw⟩ := exists_isSheet_of_isClosedCurve hα
      rw [holonomy_eq hw hα, ConjClasses.mk_eq_mk_iff_isConj] at hV
      obtain ⟨a, ha⟩ := isConj_iff.1 hV
      refine ⟨fun t => a * w t, fun t i hi => ?_, by rw [← ha]; group⟩
      filter_upwards [hw t i hi] with b hb
      rw [mul_assoc, mul_assoc, hb]
  obtain ⟨w, hw, e⟩ := key h hW
  obtain ⟨w', hw', e'⟩ := key h' hW'
  exact ⟨⟨h, h', w, w', hw, hw'⟩, e, e'⟩

/-- **Dimension formula.**  For pulled tight curves `c`, `c'` in admissible position, neither a
proper power, the Floer homology has the dimension `k k' N` of the least number `N` of crossings of
transverse curves in the two classes, and `2 (k k' - rank (A ⊗ A' + 1))` more if the curves are
freely homotopic, with the inverse of `A'` if they are so after one is reversed. -/
theorem exists_finrank_bigonHomology {c c' : DecoratedCurve} (hc : c.IsPulledTight)
    (hc' : c'.IsPulledTight) (hp : ¬ c.IsProperPower) (hp' : ¬ c'.IsProperPower)
    (h : IsAdmissiblePair (fun _ : Fin 1 => c) fun _ : Fin 1 => c') :
    ∃ N, IsLeast {n | ∃ δ δ' : ℝ → ℝ × ℝ, IsImmersedCurve δ ∧ IsImmersedCurve δ' ∧
        IsFreelyHomotopic c.curve δ ∧ IsFreelyHomotopic c'.curve δ' ∧ IsTransverse δ δ' ∧
          (intersectionParameters δ δ').ncard = n} N ∧
      (IsFreelyHomotopic c.curve c'.curve →
        finrank (ZMod 2) (bigonHomology (fun _ : Fin 1 => c) (fun _ : Fin 1 => c') h) =
          c.rank * c'.rank * N + 2 * (c.rank * c'.rank -
            ((c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)) ⊗ₖ
              (c'.monodromy : Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)) + 1).rank)) ∧
      (IsFreelyHomotopic c.curve (fun t => c'.curve (-t)) →
        finrank (ZMod 2) (bigonHomology (fun _ : Fin 1 => c) (fun _ : Fin 1 => c') h) =
          c.rank * c'.rank * N + 2 * (c.rank * c'.rank -
            ((c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)) ⊗ₖ
              ((c'.monodromy⁻¹ : GL (Fin c'.rank) (ZMod 2)) :
                Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)) + 1).rank)) ∧
      (¬ IsFreelyHomotopic c.curve c'.curve → ¬ IsFreelyHomotopic c.curve (fun t => c'.curve (-t)) →
        finrank (ZMod 2) (bigonHomology (fun _ : Fin 1 => c) (fun _ : Fin 1 => c') h) =
          c.rank * c'.rank * N) := by
  classical
  have hcl := c.isImmersed.1
  have hcl' := c'.isImmersed.1
  obtain ⟨V, hV⟩ := ConjClasses.exists_rep (holonomy c.curve)
  obtain ⟨V', hV'⟩ := ConjClasses.exists_rep (holonomy c'.curve)
  obtain ⟨W, e, hW, ⟨s⟩⟩ := exists_shape (isPrimitive_of_not_isProperPower hp hV.symm)
  obtain ⟨W', e', hW', ⟨s'⟩⟩ := exists_shape (isPrimitive_of_not_isProperPower hp' hV'.symm)
  have hol : holonomy c.curve = ConjClasses.mk W := hV.symm.trans e
  have hol' : holonomy c'.curve = ConjClasses.mk W' := hV'.symm.trans e'
  obtain ⟨L, rfl, rfl⟩ := exists_liftedPair hcl hcl' hol hol'
  let _ : Fintype (intersectionParameters c.curve c'.curve) :=
    (finite_intersectionParameters c.isImmersed c'.isImmersed (h 0 0).1).fintype
  have hL := FurtherTheory.CurveFloer.hasClassHomology_of_isPulledTight c c' hc hc' (h 0 0).1
    (h 0 0).2 L
  obtain ⟨hfin, -⟩ := ncard_linkedClasses_le hW.ne_one hW'.ne_one c.isImmersed c'.isImmersed
    (h 0 0).1 hol hol'
  have hsum := finrank_bigonHomology_pair h
  have hconj : ∀ {γ : ℝ → ℝ × ℝ} {X : FreeGroup (Fin 2)}, IsClosedCurve γ →
      holonomy γ = ConjClasses.mk X →
      (IsFreelyHomotopic c.curve γ ↔ ∃ g, L.period₁ = g * X * g⁻¹) := fun {γ X} hγ hX => by
    rw [isFreelyHomotopic_iff_holonomy_eq hcl hγ, hol, hX, ConjClasses.mk_eq_mk_iff_isConj,
      isConj_comm, isConj_iff]
    exact exists_congr fun g => eq_comm
  have h₁ := hconj hcl' hol'
  have h₂ := hconj (isClosedCurve_reverse hcl') (holonomy_reverse_eq hcl' hol')
  refine ⟨(linkedClasses L.period₁ L.period₂).ncard, ⟨?_, ?_⟩, fun hh => ?_, fun hh => ?_,
    fun hh hh' => ?_⟩
  · obtain ⟨δ, δ', hδ, hδ', k, k', ht, hn⟩ :=
      exists_ncard_intersectionParameters_le hW.ne_one hW'.ne_one s s'
    exact ⟨δ, δ', hδ, hδ', (isFreelyHomotopic_iff_holonomy_eq hcl hδ.1).2 (hol.trans k.symm),
      (isFreelyHomotopic_iff_holonomy_eq hcl' hδ'.1).2 (hol'.trans k'.symm), ht, hn⟩
  · rintro n ⟨δ, δ', hδ, hδ', k, k', ht, rfl⟩
    exact (ncard_linkedClasses_le hW.ne_one hW'.ne_one hδ hδ' ht
      ((holonomy_eq_of_isFreelyHomotopic k).symm.trans hol)
      ((holonomy_eq_of_isFreelyHomotopic k').symm.trans hol')).2
  · obtain ⟨g, hg⟩ := h₁.1 hh
    rw [hsum, finrank_homology_bigonMatrix_of_parallel hL hW hW' hfin (one_mul 1)
      (by rw [zpow_one]; exact hg), finrank_ker_transport, zpow_one]
    ring
  · obtain ⟨g, hg⟩ := h₂.1 hh
    rw [hsum, finrank_homology_bigonMatrix_of_parallel hL hW hW' hfin (ε := -1) (by norm_num)
      (by rw [zpow_neg_one]; exact hg), finrank_ker_transport, zpow_neg_one]
    ring
  · rw [hsum, finrank_homology_bigonMatrix_of_not_parallel hL hW hW' hfin fun g ε hε hg => ?_]
    · ring
    · rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one ε hε) with rfl | rfl
      · exact hh (h₁.2 ⟨g, by simpa using hg⟩)
      · exact hh' (h₂.2 ⟨g, by simpa using hg⟩)

/-- The Floer homology of two collections in admissible position has the dimension of the direct sum
of those of all pairs of components. -/
theorem finrank_bigonHomology_eq_sum {r r' : ℕ} (C : Fin r → DecoratedCurve)
    (C' : Fin r' → DecoratedCurve) (h : IsAdmissiblePair C C') :
    finrank (ZMod 2) (bigonHomology C C' h) = ∑ i : Fin r, ∑ j : Fin r',
      finrank (ZMod 2) (bigonHomology (fun _ : Fin 1 => C i) (fun _ : Fin 1 => C' j)
        (show IsAdmissiblePair (fun _ : Fin 1 => C i) fun _ : Fin 1 => C' j from
          fun _ _ => h i j)) := by
  classical
  let inst (i : Fin r × Fin r') : Fintype (intersectionParameters (C i.1).curve (C' i.2).curve) :=
    (finite_intersectionParameters (C i.1).isImmersed (C' i.2).isImmersed (h i.1 i.2).1).fintype
  rw [finrank_floerHomology, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (@finrank_bigonHomology_pair _ _ (inst (i, j)) _).symm

end FurtherNotions.CurveFloer
