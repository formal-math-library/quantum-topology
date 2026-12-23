/-
Eigenvectors of the operator of a complex quadratic form with three squares.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Eigenvectors of complex quadratic forms

The real part of a complex quadratic form on a Hermitian space is the form of a symmetric operator
over the reals.  If the complex form is minus a sum of three squares, then three eigenvalues are
negative and three are positive, and the real parts of the three coordinates are coordinates on the
sum of the eigenspaces of the negative eigenvalues.

## Main results

* `FurtherProofs.SeidelSmith.exists_basis_of_eigenvectors`
* `FurtherProofs.SeidelSmith.exists_fold_eigenvectors`
-/

open Module Set
open scoped InnerProductSpace

noncomputable section

namespace FurtherProofs.SeidelSmith

/-- Independent eigenvectors for eigenvalues that are not zero, whose span contains all values of
the map, are completed to a basis by vectors of the kernel. -/
theorem exists_basis_of_eigenvectors {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] V) {S : Type} {u : S → V} {μ : S → ℝ}
    (hμ : ∀ i, μ i ≠ 0) (hu : ∀ i, L (u i) = μ i • u i) (hli : LinearIndependent ℝ u)
    (hr : ∀ v, L v ∈ Submodule.span ℝ (range u)) :
    ∃ b : Basis (Fin (finrank ℝ (LinearMap.ker L)) ⊕ S) ℝ V,
      (∀ i, L (b (.inl i)) = 0) ∧ ∀ j, b (.inr j) = u j := by
  have hrange : LinearMap.range L = Submodule.span ℝ (range u) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨v, rfl⟩ := hx
      exact hr v
    · rintro _ ⟨i, rfl⟩
      exact ⟨(μ i)⁻¹ • u i, by rw [map_smul, hu, smul_smul, inv_mul_cancel₀ (hμ i), one_smul]⟩
  have hdis : Disjoint (LinearMap.ker L) (Submodule.span ℝ (range u)) := by
    rw [Submodule.disjoint_def]
    intro x hx hxu
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := u)).1 hxu
    have h1 : (c.sum fun i a => (a * μ i) • u i) = 0 := by
      have := LinearMap.mem_ker.1 hx
      rw [Finsupp.sum, map_sum] at this
      simpa [Finsupp.sum, hu, smul_smul] using this
    refine Finset.sum_eq_zero fun i hi => ?_
    have h2 := linearIndependent_iff'.1 hli c.support _ h1 i hi
    simp [(mul_eq_zero.1 h2).resolve_right (hμ i)]
  have hc : IsCompl (LinearMap.ker L) (Submodule.span ℝ (range u)) :=
    (Submodule.isCompl_iff_disjoint _ _ (by
      rw [← hrange, add_comm, LinearMap.finrank_range_add_finrank_ker])).2 hdis
  refine ⟨((finBasis ℝ (LinearMap.ker L)).prod (Basis.span hli)).map
    (Submodule.prodEquivOfIsCompl _ _ hc), fun i => ?_, fun j => ?_⟩
  · simp
  · simp [Basis.span_apply]

/-- A part of a finite family is independent if no combination of it vanishes. -/
theorem linearIndependent_part {S F : Type} [Fintype S] [AddCommGroup F] [Module ℝ F]
    {p : S → Prop} {f : S → F}
    (h : ∀ c : S → ℝ, (∀ i, ¬p i → c i = 0) → ∑ i, c i • f i = 0 → c = 0) :
    LinearIndependent ℝ fun i : {i // p i} => f i := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 := h (fun i => if hi : p i then c ⟨i, hi⟩ else 0) (fun i hi => dif_neg hi) (by
    rw [← Fintype.sum_subtype_add_sum_subtype p, ← hc,
      Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬p i})) fun i _ => by simp [i.2],
      add_zero]
    exact Finset.sum_congr rfl fun i _ => by simp [i.2])
  simpa [i.2] using congrFun h1 i

/-- The vectors on which a diagonal form is negative have independent images under a map on whose
kernel the form is nonnegative. -/
theorem linearIndependent_of_nonneg_ker {E S F : Type} [AddCommGroup E] [Module ℝ E] [Fintype S]
    [AddCommGroup F] [Module ℝ F] {R : E →ₗ[ℝ] F} {u : S → E} {μ : S → ℝ}
    (hR : ∀ c : S → ℝ, R (∑ i, c i • u i) = 0 → 0 ≤ ∑ i, μ i * c i ^ 2) :
    LinearIndependent ℝ fun i : {i // μ i < 0} => R (u i) := by
  refine linearIndependent_part (f := fun i => R (u i)) fun c hc h => ?_
  have h1 := hR c (by rw [map_sum, ← h]; exact Finset.sum_congr rfl fun i _ => R.map_smul _ _)
  have h2 : ∀ i ∈ Finset.univ, 0 ≤ -(μ i * c i ^ 2) := fun i _ => by
    by_cases hi : μ i < 0
    · nlinarith [sq_nonneg (c i)]
    · simp [hc i hi]
  ext i
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (le_antisymm
    (by rw [Finset.sum_neg_distrib]; exact neg_nonpos.2 h1) (Finset.sum_nonneg h2)) i
    (Finset.mem_univ i)
  by_cases hi : μ i < 0
  · simpa [hi.ne] using h3
  · exact hc i hi

/-- Let a form be diagonal in the family `u` of at least six vectors, and let it be nonnegative on
the kernel of `R` and nonpositive on that of `R'`, where `R` and `R'` have values in a space of
dimension three.  Then `R` is one to one from the span of the vectors on which the form is negative
onto this space. -/
theorem exists_negative_inverse {E S F : Type} [AddCommGroup E] [Module ℝ E] [Fintype S]
    [AddCommGroup F] [Module ℝ F] [Module.Finite ℝ F] (hF : finrank ℝ F = 3) {R R' : E →ₗ[ℝ] F}
    {u : S → E} {μ : S → ℝ} (hμ : ∀ i, μ i ≠ 0)
    (hR : ∀ c : S → ℝ, R (∑ i, c i • u i) = 0 → 0 ≤ ∑ i, μ i * c i ^ 2)
    (hR' : ∀ c : S → ℝ, R' (∑ i, c i • u i) = 0 → ∑ i, μ i * c i ^ 2 ≤ 0)
    (hS : 6 ≤ Fintype.card S) :
    ∃ I : F →ₗ[ℝ] E, (∀ c, R (I c) = c) ∧ (∀ i, μ i < 0 → I (R (u i)) = u i) ∧
      ∀ c, ∃ a : S → ℝ, I c = ∑ i, a i • u i ∧ ∀ i, 0 < μ i → a i = 0 := by
  classical
  have hneg := linearIndependent_of_nonneg_ker hR
  have hpos := linearIndependent_of_nonneg_ker (R := R') (u := u) (μ := fun i => -μ i)
    fun c h => by simpa using hR' c h
  have h3 : Fintype.card {i // μ i < 0} = finrank ℝ F := by
    have h1 := hneg.fintype_card_le_finrank
    have h2 := hpos.fintype_card_le_finrank
    have h4 := Fintype.card_subtype_compl fun i => μ i < 0
    have h5 : Fintype.card {i // ¬μ i < 0} = Fintype.card {i // -μ i < 0} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
        rw [neg_lt_zero, not_lt]; exact ⟨fun h => h.lt_of_ne (hμ i).symm, le_of_lt⟩)
    omega
  have hne : Nonempty {i // μ i < 0} := Fintype.card_pos_iff.1 (by omega)
  let β := basisOfLinearIndependentOfCardEqFinrank hneg h3
  have hβ : ∀ i, β i = R (u i) := fun i => by simp [β]
  have hI : ∀ i, β.constr ℝ (fun i => u i) (β i) = u i := fun i => β.constr_basis ℝ _ i
  refine ⟨β.constr ℝ fun i => u i, fun c => ?_, fun i hi => ?_, fun c => ?_⟩
  · have h6 : R ∘ₗ β.constr ℝ (fun i => u i) = LinearMap.id := β.ext fun i => by
      rw [LinearMap.comp_apply, hI, LinearMap.id_apply, hβ]
    exact LinearMap.congr_fun h6 c
  · rw [← hβ ⟨i, hi⟩, hI]
  · refine ⟨fun i => if hi : μ i < 0 then β.repr c ⟨i, hi⟩ else 0, ?_, fun i hi =>
      dif_neg hi.not_gt⟩
    rw [← Fintype.sum_subtype_add_sum_subtype fun i => μ i < 0,
      Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬μ i < 0})) fun i _ => by simp [i.2],
      add_zero, Module.Basis.constr_apply_fintype]
    exact Finset.sum_congr rfl fun i _ => by simp [i.2]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Let `T` be the operator of the form `B` on the subspace `H`, where `B` is minus the sum of the
squares of three coordinates `N`.  It has real eigenvectors in `H` that span its values, and the
real part `R` of the coordinates is one to one from the span of the eigenvectors for negative
eigenvalues onto the space of its values. -/
theorem exists_fold_eigenvectors (H : Submodule ℂ E) {T : E →ₗ[ℝ] E} {B : E →L[ℂ] E →L[ℂ] ℂ}
    {N : E →L[ℂ] Fin 3 → ℂ} (hT : ∀ v, T v ∈ H) (hTB : ∀ v, ∀ b ∈ H, ⟪T v, b⟫_ℂ = B v b)
    (hB : ∀ v w, B v w = B w v) (hN : ∀ v ∈ H, B v v = -∑ i, N v i ^ 2)
    (hsurj : ∀ c, ∃ v ∈ H, N v = c) (hker : ∀ v ∈ H, N v = 0 → B v = 0)
    {F : Type} [AddCommGroup F] [Module ℝ F] (hF : finrank ℝ F = 3) {R : E →ₗ[ℝ] F}
    (hR : ∀ v, R v = 0 → ∀ j, (N v j).re = 0) :
    ∃ (S : Type) (_ : Fintype S) (u : S → E) (μ : S → ℝ), LinearIndependent ℝ u ∧ (∀ i, μ i ≠ 0) ∧
      (∀ i, T (u i) = μ i • u i) ∧ (∀ v, T v ∈ Submodule.span ℝ (range u)) ∧
      ∃ I : F →ₗ[ℝ] E, (∀ c, R (I c) = c) ∧ (∀ i, μ i < 0 → I (R (u i)) = u i) ∧
        (∀ c, ∃ a : S → ℝ, I c = ∑ i, a i • u i ∧ ∀ i, 0 < μ i → a i = 0) ∧
          ∀ c ≠ 0, I c ∈ H ∧ (B (I c) (I c)).re < 0 := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have hre : ∀ v w : E, ⟪v, w⟫_ℝ = (⟪v, w⟫_ℂ).re := fun v w => rfl
  have hHr : ∀ (r : ℝ), ∀ v ∈ H, r • v ∈ H := fun r v hv => H.smul_mem (r : ℂ) hv
  -- the form in the coordinates
  have hpol : ∀ v ∈ H, ∀ w ∈ H, B v w = -∑ i, N v i * N w i := fun v hv w hw => by
    have h1 := hN _ (H.add_mem hv hw)
    simp only [map_add, add_apply, hB w v, hN v hv, hN w hw, Pi.add_apply, add_sq,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at h1
    linear_combination h1 / 2
  have hzero : ∀ v ∈ H, (∀ b ∈ H, B v b = 0) → N v = 0 := fun v hv h => by
    ext j
    obtain ⟨b, hb, hbj⟩ := hsurj (Pi.single j 1)
    have := h b hb
    rw [hpol v hv b hb, hbj] at this
    simpa [Pi.single_apply] using this
  -- the operator is made symmetric on the whole space
  let T' : E →ₗ[ℝ] E := T ∘ₗ (H.starProjection : E →ₗ[ℂ] E).restrictScalars ℝ
  have hT' : ∀ v, T' v = T (H.starProjection v) := fun v => rfl
  have hH : ∀ v ∈ H, T' v = T v := fun v hv => by
    rw [hT', Submodule.starProjection_eq_self_iff.2 hv]
  have hBT : ∀ v w, ⟪T' v, w⟫_ℝ = (B (H.starProjection v) (H.starProjection w)).re := fun v w => by
    rw [hre, hT', ← hTB _ _ (Submodule.starProjection_apply_mem _ w),
      ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (hT _)]
  have hsym : T'.IsSymmetric := fun v w => by
    rw [real_inner_comm (T' w) v, hBT, hBT, hB]
  let e := hsym.eigenvectorBasis rfl
  let l := hsym.eigenvalues rfl
  have he : ∀ i, T' (e i) = l i • e i := hsym.apply_eigenvectorBasis rfl
  let S := {i // l i ≠ 0}
  let u : S → E := fun i => e i
  have huH : ∀ i, u i ∈ H := fun i => by
    have h1 : u i = (l i)⁻¹ • T' (e i) := by
      rw [he, smul_smul, inv_mul_cancel₀ i.2, one_smul]
    rw [h1]
    exact hHr _ _ (hT _)
  have huT : ∀ i, T (u i) = l i • u i := fun i => by rw [← hH _ (huH i)]; exact he i
  have hon : Orthonormal ℝ u := e.orthonormal.comp Subtype.val Subtype.val_injective
  have hsumH : ∀ c : S → ℝ, ∑ i, c i • u i ∈ H := fun c => H.sum_mem fun i _ => hHr _ _ (huH i)
  have hquad : ∀ c : S → ℝ, (B (∑ i, c i • u i) (∑ i, c i • u i)).re = ∑ i : S, l i * c i ^ 2 :=
    fun c => by
    rw [← hTB _ _ (hsumH c), ← hre, map_sum]
    simp only [map_smul, huT, smul_smul]
    rw [hon.inner_sum]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  have hNre : ∀ v ∈ H, (B v v).re = -∑ j, ((N v j).re ^ 2 - (N v j).im ^ 2) := fun v hv => by
    rw [hN v hv]
    simp [sq]
  -- the values of the operator
  have hspan : ∀ v, T v ∈ Submodule.span ℝ (range u) := fun v => by
    choose b hbH hb using fun j : Fin 3 => hsurj (Pi.single j 1)
    obtain ⟨v', hv', hNv⟩ := hsurj fun j => -B v (b j)
    have h1 : T v = T v' := by
      have h2 : ∀ w ∈ H, B v w = B v' w := fun w hw => by
        have h3 : w - ∑ j, N w j • b j ∈ H :=
          H.sub_mem hw (H.sum_mem fun j _ => H.smul_mem _ (hbH j))
        have h4 : N (w - ∑ j, N w j • b j) = 0 := by
          ext k
          simp [hb, Pi.single_apply]
        have h5 := congrArg (fun L : E →L[ℂ] ℂ => L v) (hker _ h3 h4)
        simp only [zero_apply] at h5
        rw [hB, map_sub, map_sum, sub_eq_zero] at h5
        rw [h5, hpol v' hv' w hw, hNv]
        simp [mul_comm]
      have h3 : T v - T v' ∈ H := H.sub_mem (hT v) (hT v')
      refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℂ).1 ?_)
      rw [inner_sub_left, hTB _ _ h3, hTB _ _ h3, h2 _ h3, sub_self]
    rw [h1, ← hH v' hv', ← e.sum_repr' (T' v')]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : l i = 0
    · rw [← hsym, he, hi, zero_smul, inner_zero_left, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hcard : 6 ≤ Fintype.card S := by
    choose b hbH hb using fun j : Fin 3 => hsurj (Pi.single j 1)
    have hNb : ∀ c : Fin 3 → ℂ, N (∑ j, c j • b j) = c := fun c => by
      ext k
      simp [hb, Pi.single_apply]
    let G : (Fin 3 → ℂ) →ₗ[ℝ] Submodule.span ℝ (range u) :=
      (T ∘ₗ (Fintype.linearCombination ℂ b).restrictScalars ℝ).codRestrict _ fun c => hspan _
    have hG : Function.Injective G := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      have h1 : T (∑ j, c j • b j) = 0 := congrArg Subtype.val hc
      have h2 : ∑ j, c j • b j ∈ H := H.sum_mem fun j _ => H.smul_mem _ (hbH j)
      rw [← hNb c]
      exact hzero _ h2 fun w hw => by rw [← hTB _ w hw, h1, inner_zero_left]
    have h1 := LinearMap.finrank_le_finrank_of_injective hG
    rw [finrank_span_eq_card hon.linearIndependent, finrank_pi_fintype] at h1
    simpa using h1
  have hF' : Module.Finite ℝ F := Module.finite_of_finrank_pos (by omega)
  have h4 : ∀ v ∈ H, R v = 0 → 0 ≤ (B v v).re := fun v hv h => by
    rw [hNre v hv]
    simp [hR _ h, Finset.sum_nonneg, sq_nonneg]
  have h5 : ∀ v ∈ H, R (Complex.I • v) = 0 → (B v v).re ≤ 0 := fun v hv h => by
    have h := hR _ h
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Complex.I_mul_re, neg_eq_zero] at h
    rw [hNre v hv]
    simp [h, Finset.sum_nonneg, sq_nonneg]
  obtain ⟨I, h1, h2, h3⟩ := exists_negative_inverse hF (R := R)
    (R' := R ∘ₗ (LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) (u := u) (μ := fun i => l i)
    (fun i => i.2) (fun c hc => hquad c ▸ h4 _ (hsumH c) hc)
    (fun c hc => hquad c ▸ h5 _ (hsumH c) hc) hcard
  refine ⟨S, inferInstance, u, fun i => l i, hon.linearIndependent, fun i => i.2, huT, hspan, I,
    h1, h2, h3, fun c hc => ?_⟩
  obtain ⟨a, ha, ha'⟩ := h3 c
  refine ⟨ha ▸ hsumH a, ?_⟩
  rw [ha, hquad]
  have h6 : ∀ i : S, l i * a i ^ 2 ≤ 0 := fun i => by
    rcases lt_or_gt_of_ne i.2 with hi | hi
    · exact mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _)
    · simp [ha' i hi]
  refine (Finset.sum_nonpos fun i _ => h6 i).lt_of_ne fun h => hc ?_
  have h7 : ∀ i, a i = 0 := fun i => by
    have h8 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => h6 i).1 h i (Finset.mem_univ i)
    simpa [i.2] using h8
  rw [← h1 c, ha]
  simp [h7]

end FurtherProofs.SeidelSmith

end
