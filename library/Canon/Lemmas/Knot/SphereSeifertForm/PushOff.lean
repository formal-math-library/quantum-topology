/-
Push-offs of Seifert surfaces of links of the 3-sphere in a rotated stereographic chart.
-/
import Canon.Lemmas.Knot.SphereSeifertForm.Normal
import Canon.Lemmas.StandardForms.Blanchfield.LinkingSums
import Canon.Lemmas.StandardForms.Blanchfield.PushOff

/-!
# Push-offs of Seifert surfaces in a rotated chart

A rotated stereographic chart shows a surface `F` of the 3-sphere as a surface `S` of `ℝ³`.  The
positive unit normal field of `S` gives that of `F`, and the small push-offs of `S` along its field
are homotopic, in the complement of `F`, to the push-offs of `F` along its own.

## Main results

* `Knot.exists_normal_of_space`: the positive unit normal field of the surface of the sphere.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open AlgebraicTopology CategoryTheory Metric Set Filter

noncomputable section

namespace Knot

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {S : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}

/-- **From space to the sphere.**  The frame of the chart carries the positive unit normal field of
an oriented surface of `ℝ³` to that of the corresponding surface of the 3-sphere. -/
theorem exists_normal_of_space (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1)
    (χ : S ≃ₜ F) (hχ : ∀ x : S, ((χ x : S3) : E4) = R (stereoInv (x : E3)))
    (hk : ∀ i s, (L i s : E4) = R (stereoInv (k i s)))
    (h : IsSphereSeifertMatrix.IsOrientedSurface k S ν) :
    ∃ μ : C(F, E4), L.IsPositiveNormal F μ ∧ ∀ x : S, μ (χ x) = chartFrame R x (ν x) := by
  obtain ⟨-, hν, hunit, ho⟩ := h
  have hc : Continuous fun y : F => ((χ.symm y : S) : E3) :=
    continuous_subtype_val.comp χ.symm.continuous
  let μ : C(F, E4) := ⟨fun y => chartFrame R (χ.symm y) (ν (χ.symm y)),
    ((continuous_chartFrame R).comp hc).clm_apply (hν.continuous.comp hc)⟩
  have hμ : ∀ x : S, μ (χ x) = chartFrame R x (ν x) := fun x => by simp [μ]
  have hpole : ∀ x : S, ((χ x : S3) : E4) ≠ R (EuclideanSpace.single 3 1) := fun x hx =>
    stereoInv_ne_pole (x : E3) (R.injective ((hχ x).symm.trans hx))
  refine ⟨μ, ⟨fun y => ?_, fun y γ w h0 hγ hw => ?_⟩, hμ⟩
  · obtain ⟨x, rfl⟩ := χ.surjective y
    rw [hμ, hχ]
    refine ⟨?_, inner_chartFrame_stereoInv R x _⟩
    have h1 := inner_chartFrame R x (ν x) (ν x)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hunit x x.2, one_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  -- the curve in the chart
  obtain ⟨x, rfl⟩ := χ.surjective y
  set P : E4 → E3 := fun z => stereoProj (‖z‖⁻¹ • R.symm z) with hP
  have hPχ : ∀ x : S, P (χ x : S3) = x := fun x => by
    rw [hP]
    simp only [norm_eq_of_mem_sphere, inv_one, one_smul]
    rw [hχ, LinearIsometryEquiv.symm_apply_apply, stereoProj_stereoInv]
  have hPd := (StandardForms.Blanchfield.radial_chart_spec R (norm_eq_of_mem_sphere (χ x : S3))
    (hpole x)).2.1
  have h3 : HasDerivWithinAt (P ∘ γ) (fderiv ℝ P (γ 0) w) (Ici 0) 0 := by
    refine HasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) ?_ hw
    rw [h0]
    exact (hPd.differentiableAt (by norm_num)).hasFDerivAt
  have h3S : ∀ s, 0 ≤ s → (P ∘ γ) s ∈ S ∧ γ s = R (stereoInv ((P ∘ γ) s)) := fun s hs => by
    obtain ⟨y, hy⟩ := hγ s hs
    obtain ⟨z, rfl⟩ := χ.surjective y
    rw [Function.comp_apply, hy, hPχ]
    exact ⟨z.2, hχ z⟩
  have h30 : (P ∘ γ) 0 = x := (congrArg P h0).trans (hPχ x)
  have hw' := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hw ((hasDerivWithinAt_chart R h3).congr
    (fun s hs => (h3S s hs).2) (h3S 0 le_rfl).2)
  obtain ⟨o1, o2⟩ := ho (P ∘ γ) _ (fun s hs => (h3S s hs).1) h3
  rw [h30] at hw' o1 o2
  generalize fderiv ℝ P (γ 0) w = u at hw' o1 o2
  refine ⟨by rw [hμ, hw', inner_smul_right, inner_chartFrame, o1, mul_zero], fun i s hs => ?_⟩
  have hks : (x : E3) = k i s :=
    stereoInv_injective (Subtype.ext (R.injective (by rw [← hχ, hs, hk])))
  obtain ⟨J, hJ, hJdet⟩ := exists_det_chartFrame R hdet x
  have o3 := o2 i s hks
  rw [h0, hχ, hw', hμ, deriv_link_eq_chartFrame hk, ← hks, ← map_smul, ← map_smul, hJdet]
  have hq : (0 : ℝ) ≤ (2 / (‖(x : E3)‖ ^ 2 + 1)) ^ 2 := by positivity
  refine mul_nonneg hJ.le ((mul_nonneg hq o3).trans_eq ?_)
  simp [Matrix.det_fin_three]
  ring

section Chart

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)] (χ : S ≃ₜ F)

/-- A homeomorphism given by the rotated chart, in terms of the rotation of the sphere. -/
private theorem chart_eq (hχ : ∀ x : S, ((χ x : S3) : E4) = R (stereoInv (x : E3))) (x : S) :
    (χ x : S3) = Manifold.sphereDiffeomorph (n := 3) R (stereoInv (x : E3)) :=
  Subtype.ext ((hχ x).trans (Manifold.coe_sphereDiffeomorph (n := 3) R _).symm)

/-- The surface of space is the preimage of that of the sphere. -/
private theorem mem_iff_chart_mem (hχ : ∀ x : S, ((χ x : S3) : E4) = R (stereoInv (x : E3)))
    (x : E3) : x ∈ S ↔ Manifold.sphereDiffeomorph (n := 3) R (stereoInv x) ∈ F := by
  refine ⟨fun hx => chart_eq χ hχ ⟨x, hx⟩ ▸ (χ ⟨x, hx⟩).2, fun hx => ?_⟩
  have e := chart_eq χ hχ (χ.symm ⟨_, hx⟩)
  rw [χ.apply_symm_apply] at e
  rw [stereoInv_injective ((Manifold.sphereDiffeomorph (n := 3) R).injective e)]
  exact (χ.symm ⟨_, hx⟩).2

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)] in
/-- The surface of the sphere misses the pole of the chart. -/
private theorem ne_pole_of_chart (hχ : ∀ x : S, ((χ x : S3) : E4) = R (stereoInv (x : E3)))
    (y : S3) (hy : y ∈ F) : (y : E4) ≠ R (EuclideanSpace.single 3 1) := fun h => by
  obtain ⟨x, hx⟩ := χ.surjective ⟨y, hy⟩
  refine stereoInv_ne_pole (x : E3) (R.injective ?_)
  rw [← hχ, hx, ← h]

/-- The push-offs of the two surfaces along corresponding normal fields can be joined by segments of
the chart that miss the surface. -/
private theorem exists_pos_segment (hχ : ∀ x : S, ((χ x : S3) : E4) = R (stereoInv (x : E3)))
    (h : IsSphereSeifertMatrix.IsOrientedSurface k S ν) {μ : C(F, E4)}
    (hμ : ∀ x : F, ‖μ x‖ = 1 ∧ ⟪μ x, ((x : S3) : E4)⟫ = 0)
    (hμν : ∀ x : S, μ (χ x) = chartFrame R x (ν x)) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ ∈ Ioo 0 η, ∀ x : S, ∃ G : E3,
      R (stereoInv G : E4) = (√(1 + δ ^ 2))⁻¹ • ((R (stereoInv (x : E3) : E4)) +
        δ • μ ⟨Manifold.sphereDiffeomorph (n := 3) R (stereoInv x),
          (mem_iff_chart_mem χ hχ x).1 x.2⟩) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • ((x : E3) + δ • ν x) + t • G ∉ S := by
  obtain ⟨⟨hcpt, hint, hedge, -⟩, hν, hunit, ho⟩ := h
  refine StandardForms.Blanchfield.exists_pos_segment_notMem R (ne_pole_of_chart χ hχ)
    (mem_iff_chart_mem χ hχ) hcpt hint hedge hν.continuous hunit
    (fun γ w hγ hw => (ho γ w hγ hw).1) μ hμ fun x => ?_
  have e : (⟨Manifold.sphereDiffeomorph (n := 3) R (stereoInv x),
      (mem_iff_chart_mem χ hχ x).1 x.2⟩ : F) = χ x := Subtype.ext (chart_eq χ hχ x).symm
  have hx1 : ‖(R (stereoInv (x : E3)) : E4)‖ = 1 := by simp [norm_eq_of_mem_sphere]
  have h1 := (StandardForms.Blanchfield.radial_chart_spec R hx1
    fun h => stereoInv_ne_pole (x : E3) (R.injective h)).2.2.2.2.2 (ν x)
  have h2 := DFunLike.congr_fun (R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
    (x : E3) (contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt).fderiv (ν x)
  simp only [hx1, inv_one, one_smul, LinearIsometryEquiv.symm_apply_apply,
    stereoProj_stereoInv] at h1
  have h3 : μ (χ x) = ((‖(x : E3)‖ ^ 2 + 1) / 2) •
      fderiv ℝ (fun y : E3 => R (stereoInv y : E4)) x (ν x) :=
    (hμν x).trans (congrArg (((‖(x : E3)‖ ^ 2 + 1) / 2) • ·) h2.symm)
  rw [e, h3, map_smul, h1, inner_smul_right, real_inner_self_eq_norm_sq, hunit x x.2]
  positivity

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)] in
/-- **A push-off of the surface of the sphere** along its positive unit normal field. -/
theorem exists_pushOff_of_chart (hχ : ∀ x : S, ((χ x : S3) : E4) = R (stereoInv (x : E3)))
    (h : IsSphereSeifertMatrix.IsOrientedSurface k S ν) {μ : C(F, E4)}
    (hμ : ∀ x : F, ‖μ x‖ = 1 ∧ ⟪μ x, ((x : S3) : E4)⟫ = 0)
    (hμν : ∀ x : S, μ (χ x) = chartFrame R x (ν x)) :
    ∃ (f : C(F, ↥Fᶜ)) (ε : ℝ), 0 < ε ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ x y : F,
        (√(1 + δ ^ 2))⁻¹ • (((x : S3) : E4) + δ • μ x) ≠ ((y : S3) : E4)) ∧
      ∀ x : F, ((f x : S3) : E4) = (√(1 + ε ^ 2))⁻¹ • (((x : S3) : E4) + ε • μ x) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  StandardForms.Blanchfield.exists_pushOff_of_segment R (ne_pole_of_chart χ hχ)
    (mem_iff_chart_mem χ hχ) μ hμ (exists_pos_segment χ hχ h hμ hμν)

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)] in
/-- **The Seifert form in a rotated chart.**  The linking numbers of curves of the surface of `ℝ³`
with their push-offs along the positive normal give those of the integer combinations of their
classes, pushed off the surface of the sphere. -/
theorem isLinkingNumber_of_chart (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1)
    (hχ : ∀ x : S, ((χ x : S3) : E4) = R (stereoInv (x : E3)))
    (h : IsSphereSeifertMatrix.IsOrientedSurface k S ν) {μ : C(F, E4)}
    (hμ : ∀ x : F, ‖μ x‖ = 1 ∧ ⟪μ x, ((x : S3) : E4)⟫ = 0)
    (hμν : ∀ x : S, μ (χ x) = chartFrame R x (ν x)) {f : C(F, ↥Fᶜ)} {ε : ℝ} (hε : 0 < ε)
    (hoff : ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ x y : F,
      (√(1 + δ ^ 2))⁻¹ • (((x : S3) : E4) + δ • μ x) ≠ ((y : S3) : E4))
    (hf : ∀ x : F, ((f x : S3) : E4) = (√(1 + ε ^ 2))⁻¹ • (((x : S3) : E4) + ε • μ x)) {r : ℕ}
    (a : Fin r → C(Circle, S)) (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : E3))
    {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, A i j = curveLinkingNumber
      (fun t => (a i (Circle.exp t) : E3))
      fun t => (a j (Circle.exp t) : E3) + δ • ν (a j (Circle.exp t))) (u v : Fin r → ℤ) :
    StandardForms.Blanchfield.IsLinkingNumber
      (∑ i, u i • StandardForms.Blanchfield.curveClass ((χ : C(S, F)).comp (a i)))
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom
          (∑ j, v j • StandardForms.Blanchfield.curveClass ((χ : C(S, F)).comp (a j))))
      (∑ i, ∑ j, u i * v j * A i j) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨δ, ⟨φ, hφ, hφf⟩, hAδ⟩ := ((StandardForms.Blanchfield.eventually_homotopic_of_segment R
    (mem_iff_chart_mem χ hχ) h.2.1.continuous μ hμ (exists_pos_segment χ hχ h hμ hμν) hε hoff hf
    (χ : C(S, F)) (chart_eq χ hχ)).and hA).exists
  have h1 := StandardForms.Blanchfield.IsLinkingNumber.of_sums disjoint_compl_right R hdet
    (fun i t => (a i (Circle.exp t) : E3))
    (fun j t => (a j (Circle.exp t) : E3) + δ • ν (a j (Circle.exp t)))
    (fun i => (χ : C(S, F)).comp (a i)) (fun j => φ.comp (a j)) ha
    (fun j => (ha j).add ((h.2.1.comp (ha j)).const_smul δ)) (fun i t => hχ _)
    (fun j t => (congrArg Subtype.val (hφ _)).trans (Manifold.coe_sphereDiffeomorph (n := 3) R _))
    u v
  simp only [← hAδ] at h1
  refine Eq.subst (motive := fun b => StandardForms.Blanchfield.IsLinkingNumber _ b _) ?_ h1
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, StandardForms.Blanchfield.homologyMap_curveClass]
  congr 1
  exact StandardForms.Blanchfield.curveClass_eq_of_homotopic
    (hφf.comp (ContinuousMap.Homotopic.refl (a j)))

end Chart

end Knot
