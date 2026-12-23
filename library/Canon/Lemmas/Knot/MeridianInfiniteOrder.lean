/-
The meridian of a knot in an oriented integral homology sphere has infinite order in the first
homology of the complement.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Manifold3.HomologySphereSecond
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.SingularHomology.MayerVietoris
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold.ModelTopology

/-!
# Meridians in homology spheres

For a tube of a link in an oriented integral homology sphere, the class of the meridian of a
component has infinite order in the abelianised fundamental group of the complement of that
component.  In the Mayer-Vietoris sequence of the complement and the open solid torus a multiple
of the meridian which dies in both pieces comes from the second homology of the sphere, which is
torsion, while the angle of the disc coordinate sees every multiple of the meridian.

## Main results

* `Knot.Tube.zpow_meridian_injective_of_isIntegralHomologySphere`.
* `Knot.Tube.zpow_meridianHomology_injective_of_isIntegralHomologySphere`: the same for
  `Knot.Tube.meridianHomology`.
-/

open CategoryTheory Limits Set unitInterval AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

/-- An element killed by two linear maps is killed by the map into their biproduct. -/
theorem ModuleCat.hom_biprod_lift_eq_zero {A B C : ModuleCat.{0} ℤ} (f : A ⟶ B) (g : A ⟶ C)
    (x : A) (hf : f.hom x = 0) (hg : g.hom x = 0) : (biprod.lift f g).hom x = 0 := by
  rw [biprod.lift_eq]
  simp [hf, hg]

namespace Knot.Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The disc coordinate scaled to length one, on a punctured open solid torus, lies on the
unit circle. -/
theorem inv_norm_mul_discCoord_mem (T : Tube L) (i : Fin n)
    (x : ↥((Set.range (L i))ᶜ ∩ Set.range (T i))) :
    (‖T.discCoord i ⟨x, x.2.2⟩‖ : ℂ)⁻¹ * T.discCoord i ⟨x, x.2.2⟩ ∈
      Submonoid.unitSphere ℂ := by
  have h := T.discCoord_ne_zero i ⟨x, x.2.2⟩ x.2.1
  simp [Submonoid.unitSphere, norm_ne_zero_iff.2 h]

/-- The angle of the disc coordinate on a punctured open solid torus of a tube. -/
def discAngle (T : Tube L) (i : Fin n) :
    C(↥((Set.range (L i))ᶜ ∩ Set.range (T i)), Circle) where
  toFun x := ⟨_, T.inv_norm_mul_discCoord_mem i x⟩
  continuous_toFun := by
    have hc : Continuous fun x : ↥((Set.range (L i))ᶜ ∩ Set.range (T i)) =>
        T.discCoord i ⟨x, x.2.2⟩ :=
      (T.continuous_discCoord i).comp (continuous_inclusion inter_subset_right)
    exact Continuous.subtype_mk
      (((Complex.continuous_ofReal.comp hc.norm).inv₀ fun x => Complex.ofReal_ne_zero.2
        (norm_ne_zero_iff.2 (T.discCoord_ne_zero i ⟨x, x.2.2⟩ x.2.1))).mul hc) _

/-- **The meridian has infinite order.**  For a tube around a link in an oriented integral
homology sphere, the powers of the class of a meridian `μ` of the `i`-th component in the
abelianised fundamental group of the complement of that component are pairwise different. -/
theorem zpow_meridian_injective_of_isIntegralHomologySphere
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (o : Manifold.Orientation (𝓡 3) M)
    (T : Tube L) (i : Fin n) {b : ↥(Set.range (L i))ᶜ} (μ : Path b b)
    (hμ : ∀ s : I, (μ s : M) = T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) :
    Function.Injective fun k : ℤ =>
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) ^ k := by
  have := hM.2.1
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  suffices key : ∀ k : ℤ,
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) ^ k = 1 →
        k = 0 by
    intro a c h
    have h' := key (a - c) (by simp only at h; rw [zpow_sub, h, mul_inv_cancel])
    omega
  intro k hk
  have hUo : IsOpen (Set.range (L i))ᶜ := isOpen_compl_range L i
  have hVo : IsOpen (Set.range (T i)) := (T.isOpenMap i).isOpen_range
  have hUV : interior (Set.range (L i))ᶜ ∪ interior (Set.range (T i)) = univ := by
    rw [hUo.interior_eq, hVo.interior_eq]
    exact T.compl_range_union_range i
  have : PathConnectedSpace ↥(Set.range (L i))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range i)
  have hb : (b : M) = T i (0, 1) := T.coe_base_of_meridian i μ hμ
  let y : ↥((Set.range (L i))ᶜ ∩ Set.range (T i)) := ⟨b, b.2, (0, 1), hb.symm⟩
  let γ : Path y y :=
    { toFun := fun s => ⟨μ s, (μ s).2, (0, Complex.exp (2 * Real.pi * s * Complex.I)),
        (hμ s).symm⟩
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp μ.continuous) _
      source' := Subtype.ext (congrArg Subtype.val μ.source :)
      target' := Subtype.ext (congrArg Subtype.val μ.target :) }
  let ψ : ModuleCat.of ℤ ℤ ≃ₗ[ℤ] ℤ := LinearEquiv.refl ℤ ℤ
  let g : FundamentalGroup ↥((Set.range (L i))ᶜ ∩ Set.range (T i)) y :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  let c := Hurewicz.loopClass ψ y (Additive.ofMul (g ^ k))
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  -- the class dies in the complement
  have hcU : (F.map (SingularHomology.subspaceInclusion
      (inter_subset_left : (Set.range (L i))ᶜ ∩ Set.range (T i) ⊆ (Set.range (L i))ᶜ))).hom c =
        0 := by
    refine (Hurewicz.loopClass_map ψ _ y _).trans ((Hurewicz.loopClass_eq_zero_iff ψ _ _).2 ?_)
    refine (QuotientGroup.eq_one_iff _).1 ?_
    change Abelianization.of (FundamentalGroup.map _ y (g ^ k)) = 1
    rw [map_zpow, map_zpow]
    exact hk
  -- the class dies in the solid torus
  let dp : C(ℂ, ↥(Set.range (T i))) := ⟨fun w => T.rangeMap i (0, w),
    ((T.continuous i).comp (by fun_prop)).subtype_mk _⟩
  let el : Path (1 : ℂ) 1 :=
    { toFun := fun s => Complex.exp (2 * Real.pi * s * Complex.I)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hcV : (F.map (SingularHomology.subspaceInclusion
      (inter_subset_right : (Set.range (L i))ᶜ ∩ Set.range (T i) ⊆ Set.range (T i)))).hom c =
        0 := by
    refine (Hurewicz.loopClass_map ψ _ y _).trans ?_
    have h1 : FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_right :
        (Set.range (L i))ᶜ ∩ Set.range (T i) ⊆ Set.range (T i))) y g = 1 := by
      have e1 : ContinuousMap.inclusion (inter_subset_right :
          (Set.range (L i))ᶜ ∩ Set.range (T i) ⊆ Set.range (T i)) y = dp 1 := Subtype.ext hb
      have hh := ((SimplyConnectedSpace.paths_homotopic el (Path.refl 1)).map dp).pathCast e1 e1
      have ea : γ.map (ContinuousMap.inclusion (inter_subset_right :
          (Set.range (L i))ᶜ ∩ Set.range (T i) ⊆ Set.range (T i))).continuous =
          (el.map dp.continuous).cast e1 e1 := by
        ext s
        exact hμ s
      have eb : ((Path.refl (1 : ℂ)).map dp.continuous).cast e1 e1 = Path.refl _ := by
        ext s
        exact hb.symm
      rw [eb, ← ea] at hh
      exact Quotient.sound hh
    show Hurewicz.loopClass ψ _ (Additive.ofMul (FundamentalGroup.map (ContinuousMap.inclusion
      (inter_subset_right : (Set.range (L i))ᶜ ∩ Set.range (T i) ⊆ Set.range (T i))) y
        (g ^ k))) = 0
    rw [map_zpow, h1, one_zpow, ofMul_one, map_zero]
  -- so it comes from the torsion group `H₂`
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (SingularHomology.mayerVietoris_exact₁ (ModuleCat.of ℤ ℤ) (Set.range (L i))ᶜ
      (Set.range (T i)) hUV 1) c (by
      exact ModuleCat.hom_biprod_lift_eq_zero _ _ c hcU hcV)
  obtain ⟨m, hm, hmw⟩ := Manifold3.exists_int_smul_eq_zero_homology_two hM o w
  have hmc : m • c = 0 := by
    rw [← hw]
    exact (map_zsmul _ m w).symm.trans (by rw [hmw, map_zero])
  -- the angle sees every multiple
  have h2 := congrArg (F.map (TopCat.ofHom (T.discAngle i))).hom hmc
  rw [map_zero, map_zsmul] at h2
  change m • (F.map (TopCat.ofHom (T.discAngle i))).hom c = 0 at h2
  rw [Hurewicz.loopClass_map, ← map_zsmul, ← ofMul_zpow] at h2
  have h3 : Circle.fundamentalGroupEquiv (T.discAngle i y)
      (FundamentalGroup.map (T.discAngle i) y g) = Multiplicative.ofAdd 1 := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map (T.discAngle i).continuous)
      ⟨fun s => 2 * Real.pi * s, by fun_prop⟩ (fun s => ?_) 1).2 (by simp)
    apply Subtype.ext
    have e : (⟨(γ s : M), (γ s).2.2⟩ : Set.range (T i)) =
        T.rangeMap i (0, Complex.exp (2 * Real.pi * s * Complex.I)) := Subtype.ext (hμ s)
    show (Circle.exp (2 * Real.pi * s) : ℂ) =
      (‖T.discCoord i ⟨(γ s : M), (γ s).2.2⟩‖ : ℂ)⁻¹ *
        T.discCoord i ⟨(γ s : M), (γ s).2.2⟩
    rw [e, discCoord_rangeMap]
    simp [Complex.norm_exp]
  have h4 := (Hurewicz.loopClass_eq_zero_iff ψ _ _).1 h2
  have h5 : Circle.fundamentalGroupEquiv (T.discAngle i y)
      ((FundamentalGroup.map (T.discAngle i) y (g ^ k)) ^ m) = 1 :=
    MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker
      (Circle.fundamentalGroupEquiv (T.discAngle i y)).toMonoidHom h4)
  rw [map_zpow, map_zpow, map_zpow, h3, ← ofAdd_zsmul, ← ofAdd_zsmul] at h5
  simpa [hm] using congrArg Multiplicative.toAdd h5

/-- The class `Knot.Tube.meridianHomology` of the meridian of a component in an oriented integral
homology sphere has infinite order. -/
theorem zpow_meridianHomology_injective_of_isIntegralHomologySphere
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (o : Manifold.Orientation (𝓡 3) M)
    (T : Tube L) (i : Fin n) : Function.Injective fun k : ℤ => T.meridianHomology i ^ k :=
  T.zpow_meridian_injective_of_isIntegralHomologySphere hM o i (T.meridianLoop i) fun _ => rfl

end Knot.Tube
