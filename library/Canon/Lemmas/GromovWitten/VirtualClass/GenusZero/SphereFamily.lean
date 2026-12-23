/-
Spheres with moving marks, and families that lose marks.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ForgetMarks
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Family

/-!
# Holomorphic families with constant curve, and families that lose marks

When points of a compact Riemann surface move holomorphically with a parameter in a ball, the
surface with these marks is a holomorphic family over the ball: the total space is the product.  For
the sphere this gives families of stable curves of genus zero.  A holomorphic family of smooth
stable curves stays one when each curve loses the same marks and remains stable.

## Main results

* `StableMappingClass.Moduli.isBallFamily_of_product`: moving marks on a fixed surface.
* `StableMappingClass.Moduli.isBallFamily_of_sphere`: moving marks on the sphere.
* `StableMappingClass.Moduli.isBallFamily_of_keepsMarks`: a family that loses marks.
-/

open Function Set Metric Topology Filter TopologicalSpace
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g m n d : ℕ}

/-- **A ball family loses marks.**  If each curve of a holomorphic family over the ball keeps only
the marks numbered by `σ` and is still stable, these curves are a holomorphic family. -/
theorem isBallFamily_of_keepsMarks {B : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n}
    (h : StableNodalCurve.IsBallFamily d B) {σ : Fin m → Fin n}
    {D : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g m} (hD : ∀ b, KeepsMarks (B b) σ (D b)) :
    StableNodalCurve.IsBallFamily d D := by
  obtain ⟨hnodes, E, i₁, i₂, i₃, i₄, π, s, i, hr, hπ, hsub, hK, hs, hi⟩ := h
  choose e he hm using hD
  refine ⟨fun b => ?_, E, i₁, i₂, i₃, i₄, π, fun j => s (σ j), fun b => i b ∘ (e b).toEquiv, hr, hπ,
    hsub, hK, fun j => hs _, fun b => ?_⟩
  · rw [← ncard_nodePairs,
      ← ncard_image_of_injective _ (Sym2.map.injective (e b).toEquiv.injective), he,
      ncard_nodePairs]
    exact hnodes b
  · obtain ⟨hid, hinj, hdinj, hrange, hmark⟩ := hi b
    refine ⟨hid.comp (e b).mdifferentiable_toFun, hinj.comp (e b).toEquiv.injective,
      fun x => ?_, ((e b).toEquiv.surjective.range_comp (i b)).trans hrange, fun j => ?_⟩
    · have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e b).toEquiv x := (e b).mdifferentiable_toFun x
      change Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b ∘ (e b).toEquiv) x)
      rw [mfderiv_comp x (hid _) h]
      exact (hdinj _).comp (injective_mfderiv_of_leftInverse ((e b).mdifferentiable_invFun _) h
        (.of_forall (e b).toEquiv.symm_apply_apply))
    · exact (congrArg (i b) (hm b j)).trans (hmark _)

/-! ### Moving marks on a fixed surface -/

open Classical in
/-- A vector of length less than one as a point of the unit ball; the other vectors go to the
centre. -/
def toBall (b : Fin d → ℂ) : unitBall d :=
  if h : b ∈ unitBall d then ⟨b, h⟩ else ⟨0, mem_ball_self one_pos⟩

/-- `toBall` is the identity on the ball. -/
theorem toBall_coe (b : unitBall d) : toBall (b : Fin d → ℂ) = b := dif_pos b.2

/-- `toBall` is holomorphic on the ball. -/
theorem mdifferentiableOn_toBall : MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
    (toBall (d := d)) (ball 0 1) := fun b hb =>
  (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 <|
    (mdifferentiableWithinAt_id (I := 𝓘(ℂ, Fin d → ℂ)) (x := b) (s := ball 0 1)).congr
      (fun c hc => congrArg Subtype.val (toBall_coe ⟨c, hc⟩))
      (congrArg Subtype.val (toBall_coe ⟨b, hb⟩))

variable (d) (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The product of the unit ball of `ℂ^d` and a surface, with charts in `ℂ^{d+1}`. -/
abbrev ProductSpace : Type :=
  Manifold.ModelChange (modelChangeMap d) (unitBall d × X) fun _ => mem_modelChangeMap_source _

variable {d X}

/-- The points of the product, as points of `ProductSpace`. -/
def toProduct : unitBall d × X ≃ ProductSpace d X :=
  Manifold.ModelChange.equiv _ _ _

variable [RiemannSurface X]

/-- `toProduct` and its inverse are analytic. -/
theorem contMDiff_toProduct :
    ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) ω (toProduct (d := d) (X := X)) ∧
      ContMDiff 𝓘(ℂ, Fin (d + 1) → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (toProduct (d := d) (X := X)).symm :=
  Manifold.ModelChange.contMDiff_equiv (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
    (contMDiffOn_modelChangeMap d).1 (contMDiffOn_modelChangeMap d).2 _ _

/-- The graph of a holomorphic map of the ball to the surface is a holomorphic section. -/
theorem mdifferentiableOn_toProduct {z : (Fin d → ℂ) → X}
    (hz : MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) z (ball 0 1)) :
    MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ)
      (fun b => toProduct (toBall b, z b)) (ball 0 1) :=
  (contMDiff_toProduct.1.mdifferentiable (by simp)).comp_mdifferentiableOn
    (mdifferentiableOn_toBall.prodMk hz)

/-- **Moving marks on a fixed surface.**  Smooth stable curves which are one compact Riemann surface
with marks depending holomorphically on a point of the ball are a holomorphic family. -/
theorem isBallFamily_of_product [CompactSpace X]
    {C : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n} (hC : ∀ b, (C b).nodes = 0)
    {z : Fin n → (Fin d → ℂ) → X}
    (hz : ∀ j, MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (z j) (ball 0 1))
    (h : ∀ b, ∃ e : RiemannSurface.Biholomorph X (C b).carrier,
      ∀ j, (C b).mark j = e.toEquiv (z j b)) : StableNodalCurve.IsBallFamily d C := by
  choose e he using h
  have h1 := (contMDiff_toProduct (d := d) (X := X)).1.mdifferentiable (by simp)
  have h2 := (contMDiff_toProduct (d := d) (X := X)).2.mdifferentiable (by simp)
  have hπ : MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ)
      fun y : ProductSpace d X => ((toProduct.symm y).1 : Fin d → ℂ) :=
    ((contMDiff_subtype_val.comp contMDiff_fst).comp
      contMDiff_toProduct.2).mdifferentiable (n := ω) (by simp)
  have h3 (b : unitBall d) :
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) fun x => toProduct (b, (e b).toEquiv.symm x) :=
    h1.comp (mdifferentiable_const.prodMk (e b).mdifferentiable_invFun)
  refine ⟨hC, ProductSpace d X, inferInstance, inferInstance, inferInstance,
    Manifold.ModelChange.isManifold (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
      (contMDiffOn_modelChangeMap d).1 (contMDiffOn_modelChangeMap d).2 _ _,
    fun y => (toProduct.symm y).1, fun j b => toProduct (toBall b, z j b),
    fun b x => toProduct ((b : unitBall d), (e b).toEquiv.symm x), ?_, hπ, fun y => ?_,
    fun K hK hKb => ?_, fun j => ⟨mdifferentiableOn_toProduct (hz j), fun b hb => ?_⟩,
    fun b => ⟨h3 b, ?_, fun x => ?_, ?_, fun j => ?_⟩⟩
  · rintro _ ⟨y, rfl⟩
    exact (toProduct.symm y).1.2
  · obtain ⟨⟨b, p⟩, rfl⟩ := toProduct.surjective y
    have h4 := surjective_mfderiv_of_rightInverse (hπ _) ((mdifferentiableOn_toProduct
      (z := fun _ => p) mdifferentiableOn_const b b.2).mdifferentiableAt
        (isOpen_ball.mem_nhds b.2)) (by
      filter_upwards [isOpen_ball.mem_nhds b.2] with c hc
      exact congrArg Subtype.val (toBall_coe ⟨c, hc⟩))
    rwa [toBall_coe] at h4
  · have hK' : IsCompact ((Subtype.val : unitBall d → Fin d → ℂ) ⁻¹' K) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe]
      exact (inter_eq_left.2 hKb).symm ▸ hK
    have h4 := (hK'.prod (isCompact_univ (X := X))).image h1.continuous
    rwa [Equiv.image_eq_preimage_symm, prod_univ] at h4
  · exact congrArg Subtype.val (toBall_coe ⟨b, hb⟩)
  · exact fun x y h => (e b).toEquiv.symm.injective (Prod.ext_iff.1 (toProduct.injective h)).2
  · exact injective_mfderiv_of_leftInverse (r := fun y => (e b).toEquiv (toProduct.symm y).2)
      (((e b).mdifferentiable_toFun.comp (mdifferentiable_snd.comp h2)) _) (h3 b x)
      (.of_forall (e b).toEquiv.apply_symm_apply)
  · refine Set.ext fun y => ⟨?_, fun hy => ⟨(e b).toEquiv (toProduct.symm y).2, ?_⟩⟩
    · rintro ⟨x, rfl⟩
      rfl
    · exact toProduct.symm.injective (Prod.ext (Subtype.ext (mem_singleton_iff.1 hy).symm)
        ((e b).toEquiv.symm_apply_apply _))
  · exact congrArg toProduct (Prod.ext (toBall_coe b).symm ((e b).toEquiv.symm_apply_eq.2 (he b j)))

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- **Moving marks on the sphere.**  Smooth stable curves of genus zero whose marks are finite
points of the sphere depending holomorphically on a point of the ball are a holomorphic family. -/
theorem isBallFamily_of_sphere {C : ball (0 : Fin d → ℂ) 1 → StableNodalCurve 0 n}
    (hC : ∀ b, (C b).nodes = 0) {z : Fin n → (Fin d → ℂ) → ℂ}
    (hz : ∀ j, DifferentiableOn ℂ (z j) (ball 0 1))
    (h : ∀ b, ∃ e : RiemannSurface.Biholomorph (OnePoint ℂ) (C b).carrier,
      ∀ j, (C b).mark j = e.toEquiv (z j b)) : StableNodalCurve.IsBallFamily d C :=
  isBallFamily_of_product hC (z := fun j b => (z j b : OnePoint ℂ)) (fun j b hb =>
    (mdifferentiableAt_atlas_symm chartZero_mem_atlas
      (chartZero_target ▸ mem_univ _)).comp_mdifferentiableWithinAt b
        (hz j b hb).mdifferentiableWithinAt) h

end StableMappingClass.Moduli
