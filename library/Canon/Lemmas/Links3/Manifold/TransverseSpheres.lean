import Canon.Export.CGP.IsotopyOff
import Canon.Lemmas.Links3.Manifold.TransverseImages
import Canon.Lemmas.Manifold.BallNormalise
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Unit spheres

Two unit spheres in a Euclidean space are transverse unless they are equal or touch, and every unit
sphere in three-dimensional space is moved to every other one by an isotopy with compact support.

## Main results

* `Published3.areTransverseSurfaces_sphere_iff`: spheres that do not touch are transverse.
* `Published3.exists_isIsotopicToIdOff_image_sphere`: the spheres are isotopic.
-/

namespace Published3

open Function Metric Set Topology
open scoped Manifold ContDiff

section Transverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

/-- The unit sphere with centre `c` is an embedded submanifold, the image of the standard sphere by
a translation, and its tangent spaces are orthogonal to the radii. -/
theorem isEmbeddedSubmanifold_sphere (c : E) :
    Manifold.IsEmbeddedSubmanifold (𝓡 n) 𝓘(ℝ, E) (fun x : sphere (0 : E) 1 => (x : E) + c) ∧
      (range fun x : sphere (0 : E) 1 => (x : E) + c) = sphere c 1 ∧
        ∀ x : sphere (0 : E) 1, LinearMap.range (show EuclideanSpace ℝ (Fin n) →L[ℝ] E from
          mfderiv (𝓡 n) 𝓘(ℝ, E) (fun x : sphere (0 : E) 1 => (x : E) + c) x).toLinearMap =
            (ℝ ∙ (x : E))ᗮ := by
  have h (x : sphere (0 : E) 1) :
      mfderiv (𝓡 n) 𝓘(ℝ, E) (fun x : sphere (0 : E) 1 => (x : E) + c) x =
        mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x := by
    have h1 : HasMFDerivAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x _ :=
      ((contMDiff_coe_sphere (m := ∞) x).mdifferentiableAt (by simp)).hasMFDerivAt
    exact HasMFDerivAt.mfderiv ⟨h1.1.add continuousAt_const, h1.2.add_const c⟩
  refine ⟨⟨?_, ?_, fun x => ?_⟩, ?_, fun x => ?_⟩
  · exact (Homeomorph.addRight c).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  · exact contMDiff_coe_sphere.add contMDiff_const
  · rw [h]
    exact injective_mvfderiv_subtypeVal_sphere x
  · ext p
    refine ⟨?_, fun hp => ⟨⟨p - c, ?_⟩, sub_add_cancel p c⟩⟩
    · rintro ⟨x, rfl⟩
      simp
    · simpa [mem_sphere_iff_norm] using hp
  · rw [h]
    exact range_mvfderiv_subtypeVal x

/-- The planes orthogonal to two unit vectors span the space exactly when the vectors are neither
equal nor opposite. -/
theorem sup_orthogonal_eq_top_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (x y : sphere (0 : F) 1) :
    (ℝ ∙ (x : F))ᗮ ⊔ (ℝ ∙ (y : F))ᗮ = ⊤ ↔ (x : F) ≠ y ∧ (x : F) ≠ -y := by
  rw [← Submodule.orthogonal_eq_bot_iff, ← Submodule.inf_orthogonal,
    Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal, ← disjoint_iff,
    Submodule.disjoint_span_singleton' (ne_zero_of_mem_unit_sphere y), Submodule.mem_span_singleton,
    ← not_or, not_iff_not]
  constructor
  · rintro ⟨c, hc⟩
    have h := congrArg norm hc
    rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_eq zero_le_one] at h
    rcases h with rfl | rfl
    · exact Or.inl ((one_smul ℝ _).symm.trans hc)
    · exact Or.inr (by rw [← hc, neg_smul, one_smul, neg_neg])
  · rintro (h | h)
    · exact ⟨1, by rw [one_smul, h]⟩
    · exact ⟨-1, by rw [neg_smul, one_smul, h, neg_neg]⟩

/-- Two unit spheres are transverse exactly when they are different and do not touch. -/
theorem areTransverseSurfaces_sphere_iff {a b : E} :
    AreTransverseSurfaces (𝓡 n) (𝓡 n) 𝓘(ℝ, E) (sphere a 1) (sphere b 1) ↔ a ≠ b ∧ dist a b ≠ 2 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : ProperSpace E := .of_locallyCompactSpace ℝ
  obtain ⟨ha, ha', hda⟩ := isEmbeddedSubmanifold_sphere (n := n) a
  obtain ⟨hb, hb', hdb⟩ := isEmbeddedSubmanifold_sphere (n := n) b
  rw [← ha', ← hb', areTransverseSurfaces_range_iff_of_boundaryless ha hb,
    FurtherTheory.transverse_iff_range_sup_eq_top]
  simp only [hda, hdb, sup_orthogonal_eq_top_iff]
  constructor
  · intro h
    refine ⟨?_, fun h2 => ?_⟩
    · rintro rfl
      have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ
        (Fact.out : Module.finrank ℝ E = n + 1)
      obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : E)).2 zero_le_one
      exact (h ⟨x, hx⟩ ⟨x, hx⟩ rfl).1 rfl
    · have h3 : ‖(2⁻¹ : ℝ) • (b - a)‖ = 1 := by
        rw [norm_smul, ← dist_eq_norm, dist_comm, h2]
        norm_num
      refine (h ⟨(2⁻¹ : ℝ) • (b - a), by simpa using h3⟩
        ⟨-((2⁻¹ : ℝ) • (b - a)), by simpa using h3⟩ ?_).2 (neg_neg _).symm
      change (2⁻¹ : ℝ) • (b - a) + a = -((2⁻¹ : ℝ) • (b - a)) + b
      module
  · rintro ⟨h0, h2⟩ x y hxy
    refine ⟨fun h => h0 (add_left_cancel (h ▸ hxy)), fun h => h2 ?_⟩
    have h3 : a - b = (2 : ℝ) • (y : E) := by
      refine sub_eq_zero.1 (Eq.trans ?_ (sub_eq_zero.2 hxy))
      rw [h]
      module
    rw [dist_eq_norm, h3, norm_smul, norm_eq_of_mem_sphere]
    norm_num

end Transverse

/-- Two different unit spheres in space whose centres do not have distance two are transverse. -/
theorem areTransverseSurfaces_sphere {a b : EuclideanSpace ℝ (Fin 3)} (h0 : a ≠ b)
    (h2 : dist a b ≠ 2) : AreTransverseSurfaces (𝓡 2) (𝓡 2) (𝓡 3) (sphere a 1) (sphere b 1) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  areTransverseSurfaces_sphere_iff.2 ⟨h0, h2⟩

/-- A unit sphere in space is moved to any other one by an isotopy with compact support. -/
theorem exists_isIsotopicToIdOff_image_sphere (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ h, Export.IsIsotopicToIdOff (𝓡 3) ∅ h ∧ h '' sphere 0 1 = sphere v 1 := by
  have hd : ∀ x, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x + v)
      (ContinuousLinearMap.id ℝ _) x := fun x => (hasFDerivAt_id x).add_const v
  obtain ⟨Θ, ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, -, hf⟩, h5⟩ :=
    Manifold.exists_supportedFamily_eqOn_ball (ψ := fun x : EuclideanSpace ℝ (Fin 3) => x + v)
      isOpen_univ (subset_univ _) (contDiff_id.add contDiff_const).contDiffOn
      (add_left_injective v).injOn (fun x _ => by rw [(hd x).fderiv]; exact Function.bijective_id)
      (by
        rw [(hd 0).fderiv]
        change 0 < LinearMap.det LinearMap.id
        rw [LinearMap.det_id]
        exact one_pos)
  refine ⟨Θ 1, ⟨fun t =>
    { toFun := Θ t
      invFun := Θ' t
      left_inv := fun x => (h4 t x).1
      right_inv := fun x => (h4 t x).2
      contMDiff_toFun := (h1.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (h3.comp (contDiff_const.prodMk contDiff_id)).contMDiff },
    ⟨?_, Diffeomorph.ext h2, C, hC, hf⟩, ⟨C, hC, disjoint_empty C, hf⟩, rfl⟩, ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h1.contMDiff
  · rw [image_congr fun x hx => h5.self_of_nhdsSet x (sphere_subset_closedBall hx)]
    ext y
    simp only [mem_image, mem_sphere_iff_norm, sub_zero]
    exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, add_sub_cancel_right, hx],
      fun hy => ⟨y - v, hy, sub_add_cancel _ _⟩⟩

end Published3
