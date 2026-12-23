/-
The ring of the Kirby colour round an object of a modular category.
-/
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# The Kirby ring projects to the unit isotypic part

In a modular category the sum of the loops coloured by the simple objects, weighted by their
dimensions, is `dim C` times the projection of an object to the sum of its unit summands.  In
particular it vanishes on an object without morphisms from the unit, and round two parallel
strands coloured by a simple object and its dual it cuts the strands into a cap and a cup.

## Main results

* `LatticeConjectures.Skein.encircle_out_eq_smul`: a loop round a simple object.
* `LatticeConjectures.Skein.sum_smul_encircle_eq_smul_sum`: the Kirby ring is the projection.
* `LatticeConjectures.Skein.sum_smul_encircle_eq_zero`: it kills objects without invariants.
* `LatticeConjectures.Skein.sum_smul_encircle_tensor_rightDual`,
  `LatticeConjectures.Skein.sum_smul_encircle_tensor_rightDual_eq_zero`: two parallel strands.
-/

universe w v u

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorCat

namespace LatticeConjectures.Skein

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The loop coloured by a simple object `b`, closed on the right, round a simple object `a` is
multiplication by `s_{a,b} / d(a)`. -/
theorem encircle_out_eq_smul (hC : IsPremodular k θ) (b a : SimpleClass C) :
    @Pivotal.encircle C _ _ _ b.out b.outᘁ _ (twistedPairing θ b.out) a.out =
      (sMatrix k θ a b / ribbonScalarDim k θ a.out) • 𝟙 a.out := by
  have := hC.1
  have hend := IsLocallyFinite.bijective_algebraMap_end k a.out
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨c, hc⟩ := exists_smul_id_eq hend
    (@Pivotal.encircle C _ _ _ b.out b.outᘁ _ (twistedPairing θ b.out) a.out)
  have h1 := (sPairing_eq_ribbonTrace_encircle hC.2.1 a.out b.out).symm
  rw [← hc, ribbonTrace_smul] at h1
  have h2 : c * ribbonScalarDim k θ a.out = sMatrix k θ a b := by
    rw [sMatrix, ← h1, endScalar_smul hunit]
    rfl
  rw [← hc, ← h2, mul_div_cancel_right₀ _ (ribbonScalarDim_ne_zero k θ a.out)]

variable [Fintype (SimpleClass C)]

open Classical in
/-- The Kirby ring round a simple object is `dim C` on the unit class and `0` on the others. -/
theorem sum_smul_encircle_out [IsFusion k C] (hC : IsModular k θ) (a : SimpleClass C) :
    ∑ b : SimpleClass C, ribbonScalarDim k θ b.out •
        @Pivotal.encircle C _ _ _ b.out b.outᘁ _ (twistedPairing θ b.out) a.out =
      (if a = SimpleClass.unit k C then premodularDim k θ else 0) • 𝟙 a.out := by
  simp only [encircle_out_eq_smul hC.1, smul_smul, ← Finset.sum_smul, mul_div_assoc']
  rw [← Finset.sum_div]
  have h : ∑ b : SimpleClass C, ribbonScalarDim k θ b.out * sMatrix k θ a b =
      if a = SimpleClass.unit k C then premodularDim k θ else 0 := by
    simp_rw [sMatrix_symm k θ a]
    exact hC.1.2.sum_ribbonScalarDim_mul_sMatrix k (hC.isUnit_det_sMatrix k) a
  rw [h]
  split_ifs with ha
  · subst ha
    rw [ribbonScalarDim_unit_out k θ hC.1.2.1, div_one]
  · rw [zero_div]

open Classical in
/-- **The Kirby ring is the projection to the unit isotypic part.** For a basis `e` of the
morphisms `𝟙 ⟶ X` and a dual family `g`, the Kirby ring round `X` is `dim C` times
`∑ i, g i ≫ e i`. -/
theorem sum_smul_encircle_eq_smul_sum (hC : IsModular k θ) {X : C} {ι : Type*} [Fintype ι]
    (e : Module.Basis ι k (𝟙_ C ⟶ X)) (g : ι → (X ⟶ 𝟙_ C))
    (hg : ∀ i j, e i ≫ g j = if i = j then 𝟙 (𝟙_ C) else 0) :
    ∑ b : SimpleClass C, ribbonScalarDim k θ b.out •
        @Pivotal.encircle C _ _ _ b.out b.outᘁ _ (twistedPairing θ b.out) X =
      premodularDim k θ • ∑ i, g i ≫ e i := by
  have := hC.1.1
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  obtain ⟨D⟩ := nonempty_decomposition_out k (C := C) X
  have hfix : ∀ f : 𝟙_ C ⟶ X, f ≫ (∑ i, g i ≫ e i) = f := fun f => by
    conv_rhs => rw [← e.sum_repr f]
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← e.sum_repr f]
    rw [← Category.assoc, Preadditive.sum_comp, Finset.sum_eq_single j]
    · rw [Linear.smul_comp, hg, if_pos rfl, Linear.smul_comp, Category.id_comp]
    · intro i _ hi
      rw [Linear.smul_comp, hg, if_neg hi, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [← D.total_comp (∑ b : SimpleClass C, ribbonScalarDim k θ b.out • _),
    ← D.total_comp (premodularDim k θ • ∑ i, g i ≫ e i)]
  refine Finset.sum_congr rfl fun j _ => congrArg (D.π j ≫ ·) ?_
  have hnat : D.ι j ≫ (∑ b : SimpleClass C, ribbonScalarDim k θ b.out •
      @Pivotal.encircle C _ _ _ b.out b.outᘁ _ (twistedPairing θ b.out) X) =
      (∑ b : SimpleClass C, ribbonScalarDim k θ b.out •
        @Pivotal.encircle C _ _ _ b.out b.outᘁ _ (twistedPairing θ b.out) (D.idx j).out) ≫
        D.ι j := by
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun b _ => by
      let _ := twistedPairing θ b.out
      rw [Linear.comp_smul, Linear.smul_comp, Pivotal.encircle_naturality]
  rw [hnat, sum_smul_encircle_out hC, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  split_ifs with hj
  · congr 1
    let v : (D.idx j).out ≅ 𝟙_ C := eqToIso (congrArg (fun a : SimpleClass C => a.out) hj) ≪≫ u
    have h := hfix (v.inv ≫ D.ι j)
    rw [Category.assoc] at h
    exact ((cancel_epi v.inv).mp h).symm
  · have hz : ∀ f : (D.idx j).out ⟶ 𝟙_ C, f = 0 := fun f => by
      rw [← cancel_mono u.inv, SimpleClass.homOrthogonal_out.eq_zero hj (f ≫ u.inv),
        Limits.zero_comp]
    rw [zero_smul, Preadditive.comp_sum, Finset.sum_eq_zero, smul_zero]
    intro i _
    rw [← Category.assoc, hz (D.ι j ≫ g i), Limits.zero_comp]

/-- The Kirby ring kills an object without morphisms from the unit. -/
theorem sum_smul_encircle_eq_zero (hC : IsModular k θ) {X : C} (hX : ∀ f : 𝟙_ C ⟶ X, f = 0) :
    ∑ b : SimpleClass C, ribbonScalarDim k θ b.out •
        @Pivotal.encircle C _ _ _ b.out b.outᘁ _ (twistedPairing θ b.out) X = 0 := by
  have : Subsingleton (𝟙_ C ⟶ X) := ⟨fun f g => (hX f).trans (hX g).symm⟩
  rw [sum_smul_encircle_eq_smul_sum hC (Module.Basis.empty _ (ι := PEmpty.{1}))
    (fun i => i.elim) (fun i => i.elim)]
  simp

/-- The Kirby ring round two parallel strands coloured by a simple object `Y` and its dual
cuts them: it is `dim C / d(Y)` times the cap of the twist followed by the cup. -/
theorem sum_smul_encircle_tensor_rightDual (hC : IsModular k θ) (Y : C) [Simple Y] :
    ∑ b : SimpleClass C, ribbonScalarDim k θ b.out •
        @Pivotal.encircle C _ _ _ b.out b.outᘁ _ (twistedPairing θ b.out) (Y ⊗ (Yᘁ : C)) =
      (premodularDim k θ / ribbonScalarDim k θ Y) •
        ((@ExactPairing.evaluation C _ _ (Yᘁ : C) Y (twistedPairing θ Y)) ≫ η_ Y (Yᘁ : C)) := by
  have := hC.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hend := IsLocallyFinite.bijective_algebraMap_end k Y
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  let _ := twistedPairing θ Y
  have hd : ribbonScalarDim k θ Y ≠ 0 := by
    obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    obtain ⟨a, ⟨φ⟩⟩ := SimpleClass.exists_nonempty_iso_out Y inferInstance
    rw [ribbonScalarDim_eq_of_iso k θ φ]
    exact ribbonScalarDim_ne_zero k θ a.out
  have hη : η_ Y (Yᘁ : C) ≫ ε_ (Yᘁ : C) Y = ribbonScalarDim k θ Y • 𝟙 (𝟙_ C) := by
    rw [ribbonScalarDim, endScalar_smul_id_eq hunit, ribbonDim, ribbonTrace_eq_rightTrace]
    simp [Pivotal.rightTrace]
  have hspan : ∀ f : 𝟙_ C ⟶ Y ⊗ (Yᘁ : C), ∃ c : k, c • η_ Y (Yᘁ : C) = f := fun f => by
    obtain ⟨c, hc⟩ := exists_smul_id_eq hend
      ((λ_ Y).inv ≫ (tensorRightHomEquiv (𝟙_ C) Y (Yᘁ : C) Y).symm f)
    refine ⟨c, ?_⟩
    rw [← (tensorRightHomEquiv (𝟙_ C) Y (Yᘁ : C) Y).apply_symm_apply f,
      (Iso.inv_comp_eq _).mp hc.symm]
    simp [tensorRightHomEquiv, Linear.comp_smul, ← unitors_inv_equal]
  have hne : η_ Y (Yᘁ : C) ≠ 0 := fun h => hd <| by
    have h' := congrArg (endScalar k) hη
    rwa [h, Limits.zero_comp, endScalar_zero, endScalar_smul_id k
      (id_ne_zero_of_bijective_algebraMap hunit), eq_comm] at h'
  let e : Module.Basis (Fin 1) k (𝟙_ C ⟶ Y ⊗ (Yᘁ : C)) :=
    .mk (v := fun _ => η_ Y (Yᘁ : C)) (linearIndependent_unique_iff.mpr hne) (fun f _ => by
      obtain ⟨c, rfl⟩ := hspan f
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩))
  rw [sum_smul_encircle_eq_smul_sum hC e
    (fun _ => (ribbonScalarDim k θ Y)⁻¹ • ε_ (Yᘁ : C) Y) (fun i j => by
      rw [Module.Basis.mk_apply, Linear.comp_smul, hη, smul_smul, inv_mul_cancel₀ hd, one_smul,
        if_pos (Subsingleton.elim i j)])]
  simp [e, Linear.smul_comp, smul_smul, div_eq_mul_inv]

/-- The Kirby ring kills two parallel strands coloured by a simple object `Y` and the dual of a
simple object `Z` that is not isomorphic to `Y`. -/
theorem sum_smul_encircle_tensor_rightDual_eq_zero (hC : IsModular k θ) (Y Z : C) [Simple Y]
    [Simple Z] (hYZ : IsEmpty (Y ≅ Z)) :
    ∑ b : SimpleClass C, ribbonScalarDim k θ b.out •
        @Pivotal.encircle C _ _ _ b.out b.outᘁ _ (twistedPairing θ b.out) (Y ⊗ (Zᘁ : C)) = 0 := by
  have := hC.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  refine sum_smul_encircle_eq_zero hC fun f => ?_
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  by_contra hf
  obtain ⟨t, rfl⟩ := (tensorRightHomEquiv (𝟙_ C) Z (Zᘁ : C) Y).surjective f
  by_cases h : (λ_ Z).inv ≫ t = 0
  · apply hf
    rw [(Iso.inv_comp_eq _).mp h, Limits.comp_zero]
    simp [tensorRightHomEquiv]
  · have := isIso_of_hom_simple h
    exact hYZ.false (asIso ((λ_ Z).inv ≫ t)).symm

end LatticeConjectures.Skein
