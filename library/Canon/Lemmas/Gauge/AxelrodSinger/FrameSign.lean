/-
A frame times a locally constant sign has the same connection.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Interface
import Canon.Lemmas.Manifold.ExpFrame

/-!
# Frames times a locally constant sign

A frame of a three-manifold times a locally constant sign has the Levi-Civita connection form of the
frame.  So such a sign does not change the gravitational Chern–Simons integral of a framing, also on
manifolds which are not connected.

## Main results

* `AdditionalLemmas.frameConnectionEntry_eq_of_sign`: the connection.
* `AdditionalLemmas.isGravitationalChernSimons_of_sign`: the integral.
-/

open Set Module Manifold
open scoped Manifold ContDiff Bundle

noncomputable section

namespace AdditionalLemmas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {σ : M → ℝ}

section Frame

variable (hσ : ∀ x, σ x * σ x = 1) (h : ∀ i x, e' i x = σ x • e i x)
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)

include hσ h in
/-- The coframe of a frame times a sign is the coframe times the sign. -/
theorem coeff_eq_sign_mul (l : Fin 3) (x : M) (v : TangentSpace (𝓡 3) x) :
    he'.coeff l x v = σ x * he.coeff l x v := by
  have h1 := he'.coeff_sum_eq (fun y => (show TangentSpace (𝓡 3) y from v)) (mem_univ x)
  have h2 : v = ∑ i, (he'.coeff i x v * σ x) • e i x := by
    conv_lhs => rw [h1]
    exact Finset.sum_congr rfl fun i _ => by rw [h, smul_smul]
  have h3 : he.coeff l x v = he'.coeff l x v * σ x := by
    conv_lhs => rw [h2]
    exact he.coeff_sum_smul (mem_univ x) _ l
  rw [h3, mul_comm, mul_assoc, hσ, mul_one]

include hσ h in
/-- The structure functions of a frame times a locally constant sign are the structure functions
times the sign. -/
theorem structureFunction_eq_sign_mul (hloc : IsLocallyConstant σ) (i j k : Fin 3) (x : M) :
    structureFunction he' i j k x = σ x * structureFunction he i j k x := by
  have hd : ∀ l, MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun y => (⟨y, e l y⟩ : TangentBundle (𝓡 3) M)) x := fun l =>
    ((contMDiffOn_univ.1 (he.contMDiffOn l)) x).mdifferentiableAt (by simp)
  have hev : ∀ l, e' l =ᶠ[nhds x] σ x • e l := fun l =>
    (hloc.eventually_eq x).mono fun y hy => by rw [h, hy]; rfl
  have hb : VectorField.mlieBracket (𝓡 3) (e' i) (e' j) x =
      VectorField.mlieBracket (𝓡 3) (e i) (e j) x := by
    rw [(hev i).mlieBracket_vectorField_eq (hev j), VectorField.mlieBracket_const_smul_left (hd i),
      VectorField.mlieBracket_const_smul_right (hd j), smul_smul, hσ, one_smul]
  unfold structureFunction
  rw [hb, coeff_eq_sign_mul hσ h he he']

include hσ h in
/-- A frame times a locally constant sign has the connection of the frame. -/
theorem frameConnectionEntry_eq_of_sign (hloc : IsLocallyConstant σ) :
    frameConnectionEntry he' = frameConnectionEntry he := by
  funext k j x
  refine congrArg (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ 0)
    (congrArg LinearMap.toContinuousLinearMap (LinearMap.ext fun v => ?_))
  show (∑ i, frameLeviCivitaCoeff he' i j k x • he'.coeff i x) v =
    (∑ i, frameLeviCivitaCoeff he i j k x • he.coeff i x) v
  refine (LinearMap.sum_apply _ _ _).trans
    ((Finset.sum_congr rfl fun i _ => ?_).trans (LinearMap.sum_apply _ _ _).symm)
  show frameLeviCivitaCoeff he' i j k x * he'.coeff i x v =
    frameLeviCivitaCoeff he i j k x * he.coeff i x v
  refine (congrArg (frameLeviCivitaCoeff he' i j k x * ·)
    (coeff_eq_sign_mul hσ h he he' i x v)).trans ?_
  simp only [frameLeviCivitaCoeff, structureFunction_eq_sign_mul hσ h he he' hloc]
  linear_combination (structureFunction he i j k x - structureFunction he j k i x +
    structureFunction he k i j x) / 2 * he.coeff i x v * hσ x

include hσ h he in
/-- A frame times a locally constant sign is a frame. -/
theorem isLocalFrameOn_of_sign (hloc : IsLocallyConstant σ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ where
  linearIndependent {x} hx := by
    have h0 : σ x ≠ 0 := fun h0 => by simpa [h0] using hσ x
    rw [show (fun i => e' i x) = fun i => σ x • e i x from funext fun i => h i x]
    exact (he.linearIndependent hx).map' (LinearEquiv.smulOfNeZero ℝ _ (σ x) h0).toLinearMap
      (LinearEquiv.ker _)
  generating {x} hx := by
    refine (he.generating hx).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    have h1 := Submodule.smul_mem _ (σ x) (Submodule.subset_span (R := ℝ)
      (mem_range_self (f := fun i => e' i x) i))
    simpa [h, smul_smul, hσ] using h1
  contMDiffOn i := by
    have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ := fun x =>
      contMDiffAt_const.congr_of_eventuallyEq (hloc.eventually_eq x)
    rw [show e' i = σ • e i from funext (h i)]
    exact hs.contMDiffOn.smul_section (he.contMDiffOn i)

end Frame

/-- Multiplying the framing by a locally constant sign keeps the gravitational Chern–Simons
integral. -/
theorem isGravitationalChernSimons_of_sign [T2Space M] [CompactSpace M]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {o : Manifold.Orientation (𝓡 3) M} {r : ℝ}
    {f f' : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    (hσ : ∀ x, σ x * σ x = 1) (hloc : IsLocallyConstant σ) (h : ∀ x v, f' x v = σ x • f x v)
    (hr : IsGravitationalChernSimons o g f r) : IsGravitationalChernSimons o g f' r := by
  obtain ⟨e, hge, he, hr⟩ := hr
  have hs := isLocalFrameOn_of_sign (e' := fun i x => σ x • e i x) hσ (fun _ _ => rfl) he hloc
  refine ⟨fun i x => σ x • e i x, fun x i => ⟨fun j => ?_, ?_, ?_⟩, hs, ?_⟩
  · have h1 := (hge x i).1 j
    simp [hσ, h1]
  · refine Submodule.smul_mem _ _ ?_
    have hsub : Submodule.span ℝ ((fun j => f x (EuclideanSpace.single j 1)) '' Iic i) ≤
        Submodule.span ℝ ((fun j => f' x (EuclideanSpace.single j 1)) '' Iic i) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      have h1 := Submodule.smul_mem _ (σ x) (Submodule.subset_span (R := ℝ)
        (mem_image_of_mem (fun j => f' x (EuclideanSpace.single j 1)) hj))
      simpa [h, smul_smul, hσ] using h1
    exact hsub (hge x i).2.1
  · have h1 := (hge x i).2.2
    simpa [h, ← mul_assoc, hσ] using h1
  · rw [frameConnectionEntry_eq_of_sign hσ (fun _ _ => rfl) he hs hloc]
    exact hr

end AdditionalLemmas

end
