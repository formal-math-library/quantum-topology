import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleSteps

/-!
# The back step of a triple and the pairs of Cartan elements

The isomorphism of a triple carries the element of a combination of labels of the first set to
that of the same combination of their images, and so keeps the product of opposite root vectors.
Hence the back step is the inverse isomorphism on weight spaces of coefficients of negative sum
supported on the second set of labels, and it kills the other weight spaces of its degree.

## Main results

* `LieAlgebra.BelavinDrinfeld.exists_cartan_pair`: the elements of corresponding combinations.
* `LieAlgebra.BelavinDrinfeld.form_map_sourced`: the invariance of the product.
* `LieAlgebra.BelavinDrinfeld.tripleBackStep_apply_targeted`,
  `LieAlgebra.BelavinDrinfeld.tripleBackStep_apply_of_ne_zero`: the back step.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {B : LinearMap.BilinForm ℂ g}
  {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)} {e : Dual ℂ H → g}
  {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target}
  {E F : Option b.support → g}
  (hθ) (he : IsNormalisedRootVectors B H e)
  (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
    F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
  (hϑ : IsTripleIsomorphism T E F ϑ) (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
  (hB_inv : B.lieInvariant g)

include hB hB_inv hB_symm hEF hϑ in
/-- Corresponding combinations of the elements of the labels. -/
theorem exists_cartan_pair {c : Option b.support → ℤ} (hc : ∀ o ∉ T.source, c o = 0) :
    ∃ t t' : H, (∀ h : H, B (t : g) (h : g) = labelSum b θ c h) ∧
      (∀ h : H, B (t' : g) (h : g) = labelSum b θ (T.pushCoeff c) h) ∧
      ∃ ht : (t : g) ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source,
        (ϑ ⟨t, ht⟩ : g) = t' := by
  classical
  choose u hu using fun o : Option b.support ↦
    exists_formDual hB hB_inv (extendedSimpleRoot b θ hθ o)
  have hbr : ∀ o, ⁅E o, F o⁆ = (u o : g) := fun o ↦ by
    rw [lie_rootVectors hB hB_symm hB_inv (β := labelIndex b θ o)
      (mem_rootSpace_idx _ root_labelIndex (hEF o).1)
      (mem_rootSpace_neg_idx _ root_labelIndex (hEF o).2.1) (t := u o)
      (by rw [root_labelIndex]; exact hu o), (hEF o).2.2, one_smul]
  have hmem : ∀ γ : T.source, ∃ h : (u γ : g) ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source,
      (ϑ ⟨u γ, h⟩ : g) = u (T.map γ) := by
    intro γ
    obtain ⟨⟨hE, hϑE⟩, hF, hϑF⟩ := hϑ.2.2.2 γ
    have hS := (rootSubalgebra (extendedSimpleRoot b θ hθ) T.source).lie_mem hE hF
    refine ⟨hbr γ ▸ hS, ?_⟩
    rw [show (⟨(u γ : g), hbr γ ▸ hS⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) =
      ⁅(⟨E γ, hE⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source), ⟨F γ, hF⟩⁆ from
        Subtype.ext (hbr γ).symm, LieEquiv.map_lie, LieSubalgebra.coe_bracket, hϑE, hϑF, hbr]
  choose hS hϑu using hmem
  refine ⟨∑ γ : T.source, (c γ : ℂ) • u γ, ∑ γ : T.source, (c γ : ℂ) • u (T.map γ),
    fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · rw [labelSum_def (hθ := hθ), T.sum_source hc]
    simp [hu, LinearMap.sum_apply]
  · rw [labelSum_pushCoeff]
    simp [hu, LinearMap.sum_apply]
  · have hsum : ((∑ γ : T.source, (c γ : ℂ) • u γ : H) : g) =
        ((∑ γ : T.source, (c γ : ℂ) • (⟨u γ, hS γ⟩ :
          rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) :
            rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) : g) := by
      simp
    have hmemS : ((∑ γ : T.source, (c γ : ℂ) • u γ : H) : g) ∈
        rootSubalgebra (extendedSimpleRoot b θ hθ) T.source := by rw [hsum]; exact SetLike.coe_mem _
    refine ⟨hmemS, ?_⟩
    rw [show (⟨_, hmemS⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) =
      ∑ γ : T.source, (c γ : ℂ) • (⟨u γ, hS γ⟩ :
        rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) from Subtype.ext hsum]
    simp only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hϑu]

include hθ hB hB_inv hB_symm hEF hϑ in
/-- The isomorphism keeps the product of opposite root vectors. -/
theorem form_map_sourced {c : Option b.support → ℤ} (hc : ∀ o ∉ T.source, c o = 0)
    (hn : ∑ o, c o ≠ 0) {x w : g} (hxS : x ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source)
    (hwS : w ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source)
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ))
    (hw : w ∈ rootSpace H (labelSum b θ (-c) : H → ℂ))
    (hx' : (ϑ ⟨x, hxS⟩ : g) ∈ rootSpace H (labelSum b θ (T.pushCoeff c) : H → ℂ))
    (hw' : (ϑ ⟨w, hwS⟩ : g) ∈ rootSpace H (labelSum b θ (T.pushCoeff (-c)) : H → ℂ)) :
    B (ϑ ⟨x, hxS⟩ : g) (ϑ ⟨w, hwS⟩ : g) = B x w := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [show (⟨0, hxS⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) = 0 from rfl,
        map_zero]
    simp
  have hy0 : (ϑ ⟨x, hxS⟩ : g) ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val
    (ϑ.toLinearEquiv.map_eq_zero_iff.mp (Subtype.ext h)))
  obtain ⟨β, hβ, hxβ⟩ := exists_root_of_labelSum hθ T.exists_notMem_source hc hn hx hx0
  obtain ⟨β', hβ', hyβ⟩ := exists_root_of_labelSum hθ T.exists_notMem_target
    (fun o ho ↦ T.pushCoeff_of_notMem c ho) (by rwa [T.sum_pushCoeff_eq hc]) hx' hy0
  obtain ⟨t, t', ht, ht', htS, hϑt⟩ := exists_cartan_pair hθ hEF hϑ hB hB_symm hB_inv hc
  rw [labelSum_neg, hβ] at hw
  rw [T.pushCoeff_neg, labelSum_neg, hβ'] at hw'
  have h1 := lie_rootVectors hB hB_symm hB_inv hxβ hw (t := t) (by simpa only [← hβ] using ht)
  have h2 := lie_rootVectors hB hB_symm hB_inv hyβ hw' (t := t') (by simpa only [← hβ'] using ht')
  have h3 : ⁅(ϑ ⟨x, hxS⟩ : g), (ϑ ⟨w, hwS⟩ : g)⁆ = B x w • (t' : g) := by
    rw [← LieSubalgebra.coe_bracket, ← LieEquiv.map_lie, ← hϑt,
      show ⁅(⟨x, hxS⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source), ⟨w, hwS⟩⁆ =
        B x w • ⟨(t : g), htS⟩ from Subtype.ext h1,
      map_smul, SetLike.val_smul]
  refine smul_left_injective ℂ ?_ (h2.symm.trans h3)
  intro h0
  refine (rootSystem H).ne_zero β' (LinearMap.ext fun h ↦ ?_)
  rw [← hβ', ← ht' h, h0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

include hθ hEF hϑ in
/-- The inverse isomorphism moves the weight spaces of negative sum on the second set. -/
theorem symm_map_mem_of_targeted {d : Option b.support → ℤ} (hd : ∀ o ∉ T.target, d o = 0)
    (hn : ∑ o, d o < 0) {y : g} (hy : y ∈ rootSpace H (labelSum b θ d : H → ℂ)) :
    ∃ h : y ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.target,
      (ϑ.symm ⟨y, h⟩ : g) ∈ rootSpace H (labelSum b θ (T.pullCoeff d) : H → ℂ) := by
  classical
  rcases eq_or_ne y 0 with rfl | hy0
  · refine ⟨zero_mem _, ?_⟩
    rw [show (⟨0, zero_mem _⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) = 0 from rfl,
      map_zero]
    exact zero_mem _
  obtain ⟨β, hβ, hyβ⟩ := exists_root_of_labelSum hθ T.exists_notMem_target hd hn.ne hy hy0
  have hnp : ∀ γ : T.target, ((-d γ).toNat : ℤ) = -d γ := fun γ ↦
    Int.toNat_of_nonneg (neg_nonneg.mpr (labelCoeff_nonpos hθ hy hy0 hn γ))
  let u : T.target → H.root := fun γ ↦
    (rootSystem H).reflectionPerm (labelIndex b θ γ) (labelIndex b θ γ)
  have hu : ∀ γ, (rootSystem H).root (u γ) = -extendedSimpleRoot b θ hθ γ := fun γ ↦ by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, root_labelIndex]
  have hF0 : ∀ γ : T.target, F γ ≠ 0 := fun γ h ↦ by simpa [h] using (hEF γ).2.2
  obtain ⟨h, hmap⟩ := map_rootSpace_of_generators ϑ.symm u
    (fun γ ↦ -extendedSimpleRoot b θ hθ (T.map.symm γ))
    (by
      simp only [hu]
      exact (linearIndependent_extendedSimpleRoot hθ T.exists_notMem_target).neg)
    (fun γ ↦ F γ) (fun γ ↦ by
      change F γ ∈ rootSpace H ((rootSystem H).root (u γ) : H → ℂ)
      rw [hu]
      exact (hEF γ).2.1)
    hF0 (fun γ ↦ by
      obtain ⟨-, hF, hϑF⟩ := hϑ.2.2.2 (T.map.symm γ)
      rw [Equiv.apply_symm_apply] at hϑF
      have hF' : F γ ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.target :=
        mem_rootSubalgebra γ (Or.inr (hEF γ).2.1)
      refine ⟨hF', ?_⟩
      rw [show (⟨F γ, hF'⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) = ϑ ⟨_, hF⟩ from
        Subtype.ext hϑF.symm, LieEquiv.symm_apply_apply]
      exact (hEF (T.map.symm γ)).2.1)
    β (fun γ ↦ (-d γ).toNat) (by
      rw [← hβ, labelSum_def (hθ := hθ),
          ← Finset.sum_subset (Finset.subset_univ T.target) (fun o _ ho ↦ by
        rw [hd o ho, zero_smul]), ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [← natCast_zsmul, hnp, hu, neg_smul_neg]) hyβ
  refine ⟨h, ?_⟩
  have hls : labelSum b θ (T.pullCoeff d) =
      ∑ γ : T.target, (-d γ).toNat • -extendedSimpleRoot b θ hθ (T.map.symm γ) := by
    rw [labelSum_def (hθ := hθ), T.sum_source (fun o ho ↦ T.pullCoeff_of_notMem d ho),
        ← Equiv.sum_comp T.map.symm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [T.pullCoeff_coe, Equiv.apply_symm_apply, ← natCast_zsmul, hnp, neg_smul_neg]
  rw [hls]
  exact hmap

include hθ he hEF hϑ hB hB_symm hB_inv in
/-- The back step on coefficients of negative sum on the second set is the inverse isomorphism. -/
theorem tripleBackStep_apply_targeted {d : Option b.support → ℤ} {n : ℤ}
    (hd : ∀ o ∉ T.target, d o = 0) (hsum : ∑ o, d o = n) (hn : n < 0) {y : g}
    (hy : y ∈ rootSpace H (labelSum b θ d : H → ℂ)) :
    ∃ h : y ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.target,
      tripleBackStep T e ϑ n y = (ϑ.symm ⟨y, h⟩ : g) ∧
      tripleBackStep T e ϑ n y ∈ rootSpace H (labelSum b θ (T.pullCoeff d) : H → ℂ) := by
  classical
  subst hsum
  obtain ⟨h, hmem⟩ := symm_map_mem_of_targeted hθ hEF hϑ hd hn hy
  suffices tripleBackStep T e ϑ (∑ o, d o) y = (ϑ.symm ⟨y, h⟩ : g) from ⟨h, this, this ▸ hmem⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [map_zero, show (⟨0, h⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) = 0 from rfl,
      map_zero, ZeroMemClass.coe_zero]
  set s := ϑ.symm ⟨y, h⟩ with hs
  have hϑs : ϑ s = ⟨y, h⟩ := ϑ.apply_symm_apply _
  have hs0 : (s : g) ≠ 0 := fun e0 ↦ hy0 (by
    have h0 : s = 0 := Subtype.ext e0
    rw [h0, map_zero] at hϑs
    exact (congrArg Subtype.val hϑs).symm)
  set c := -T.pullCoeff d with hc
  have hc0 : ∀ o ∉ T.source, c o = 0 := fun o ho ↦ by simp [hc, T.pullCoeff_of_notMem d ho]
  have hcsum : ∑ o, c o = -∑ o, d o := by
    simp [hc, T.sum_pullCoeff_eq hd]
  have hpush : T.pushCoeff c = -d := by rw [hc, T.pushCoeff_neg, T.pushCoeff_pullCoeff hd]
  obtain ⟨β₀, hβ₀, hsβ⟩ := exists_root_of_labelSum hθ T.exists_notMem_source
    (fun o ho ↦ T.pullCoeff_of_notMem d ho) (by rw [T.sum_pullCoeff_eq hd]; exact hn.ne) hmem hs0
  set β := (rootSystem H).reflectionPerm β₀ β₀ with hβdef
  have hβ : labelSum b θ c = (rootSystem H).root β := by
    rw [hc, labelSum_neg, hβ₀, hβdef, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self]
  have heβ : e ((rootSystem H).root β) ∈ rootSpace H (labelSum b θ c : H → ℂ) := by
    rw [hβ]; exact (he β).1
  obtain ⟨heS, heϑ⟩ := map_mem_of_sourced hθ hEF hϑ hc0 (by omega) heβ
  have hβmem : β ∈ sourceRootsOfDegree T (-∑ o, d o) := by
    have hnn : ∀ γ : T.source, ((c γ).toNat : ℤ) = c γ := fun γ ↦ Int.toNat_of_nonneg (by
      have := labelCoeff_nonpos hθ hmem hs0 (by rw [T.sum_pullCoeff_eq hd]; exact hn) γ
      simp only [hc, Pi.neg_apply]
      omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun γ ↦ (c γ).toNat, ?_, ?_⟩
    · rw [← hβ, labelSum_def (hθ := hθ), T.sum_source hc0]
      simp [← natCast_zsmul, hnn]
    · rw [← hcsum]
      simpa [hnn] using T.sum_source hc0 fun _ ↦ (1 : ℤ)
  have hneg : -(rootSystem H).root β = (rootSystem H).root β₀ := by
    rw [hβdef, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg]
  have he2 := (he β).2
  obtain ⟨a, ha⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root β₀)
    (x := e (-(rootSystem H).root β)) (by rw [hneg]; exact (he β₀).1)
    (fun e0 ↦ by rw [e0, map_zero] at he2; exact zero_ne_one he2) hsβ
  rw [tripleBackStep, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single β]
  · rw [LinearMap.smulRight_apply, show iterateOn ϑ 1 (e ((rootSystem H).root β)) =
      (ϑ ⟨_, heS⟩ : g) from dif_pos heS, show y = (ϑ s : g) from (congrArg Subtype.val hϑs).symm,
      form_map_sourced hθ hEF hϑ hB hB_symm hB_inv hc0 (by omega) heS s.2 heβ
        (by simpa [hc] using hmem) heϑ
        (by rw [T.pushCoeff_neg, hpush, neg_neg]; simpa [hϑs] using hy),
      ← ha, map_smul, he2, smul_eq_mul, mul_one]
  · intro β' hβ' hne
    obtain ⟨c', -, hc', hsum', hls, hpos, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ'
    obtain ⟨hS', hϑ'⟩ := map_mem_of_sourced hθ hEF hϑ hc' (hsum' ▸ hpos)
      (x := e ((rootSystem H).root β')) (by rw [hls]; exact (he β').1)
    rw [LinearMap.smulRight_apply, show iterateOn ϑ 1 (e ((rootSystem H).root β')) =
      (ϑ ⟨_, hS'⟩ : g) from dif_pos hS', form_eq_zero_of_add_ne_zero hB_inv hϑ' hy fun h0 ↦ hne ?_,
      zero_smul]
    have h1 : T.pushCoeff c' = -d := labelCoeff_unique hθ
      (by rw [labelSum_neg]; exact eq_neg_of_add_eq_zero_left (DFunLike.coe_injective h0))
      (by rw [T.sum_pushCoeff_eq hc', hsum']; simp)
    rw [← hpush] at h1
    have h2 := congrArg T.pullCoeff h1
    rw [T.pullCoeff_pushCoeff hc', T.pullCoeff_pushCoeff hc0] at h2
    exact (rootSystem H).root.injective (by rw [← hls, h2, hβ])
  · exact fun h' ↦ absurd hβmem h'

include hθ he hEF hϑ hB_inv in
/-- The back step kills weight spaces of its degree with a coefficient outside the second set. -/
theorem tripleBackStep_apply_of_ne_zero {d : Option b.support → ℤ} {n : ℤ}
    (hsum : ∑ o, d o = n) {o : Option b.support} (ho : o ∉ T.target) (hdo : d o ≠ 0) {y : g}
    (hy : y ∈ rootSpace H (labelSum b θ d : H → ℂ)) : tripleBackStep T e ϑ n y = 0 := by
  rw [tripleBackStep, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  obtain ⟨c', -, hc', hsum', hls, hpos, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
  obtain ⟨hS', hϑ'⟩ := map_mem_of_sourced hθ hEF hϑ hc' (hsum' ▸ hpos)
    (x := e ((rootSystem H).root β)) (by rw [hls]; exact (he β).1)
  rw [LinearMap.smulRight_apply, show iterateOn ϑ 1 (e ((rootSystem H).root β)) =
    (ϑ ⟨_, hS'⟩ : g) from dif_pos hS', form_eq_zero_of_add_ne_zero hB_inv hϑ' hy fun h0 ↦ hdo ?_,
    zero_smul]
  have h1 : T.pushCoeff c' = -d := labelCoeff_unique hθ
    (by rw [labelSum_neg]; exact eq_neg_of_add_eq_zero_left (DFunLike.coe_injective h0))
    (by rw [T.sum_pushCoeff_eq hc', hsum']; simp [hsum])
  have h2 := congrFun h1 o
  rw [T.pushCoeff_of_notMem _ ho, Pi.neg_apply] at h2
  omega

end LieAlgebra.BelavinDrinfeld

end
