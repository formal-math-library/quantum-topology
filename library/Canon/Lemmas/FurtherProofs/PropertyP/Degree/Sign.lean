/-
The signs of solutions with an insertion on a manifold with translations and rotations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.DegreeIntegral
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Kernel
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.MovedSum
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.PointDeterminant
import Canon.Lemmas.FurtherProofs.PropertyP.Held.NearSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.KernelSign

/-!
# The signs of solutions with an insertion

Let the insertion consist of one point of the fibre over one, at which a sum of transports vanishes.
If the linearised problem with a weight is an isomorphism at an anti-self-dual connection, then its
kernel without the insertion is given by the translations and the rotations, and its sign is the
sign of the zero of the moved sum of transports.

## Main results

* `FurtherProofs.PropertyP.weightedDeformation_comp_leftJets`: complex linear operators.
* `FurtherProofs.PropertyP.IsPlaneMotion.weightedSign_eq`: the sign.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} {s : M → ℍ[ℝ]}
  {τ : M → ℝ} {δ : ℝ} {K₀ : ℝ≥0} (ht : IsTwist e q)
  (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
  (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hδ : 0 ≤ δ)
  (hs : IsComplexField he G s) (h0 : ∀ x, leftCommutator he s x = 0)

include h0 in
/-- The deformation operator with a weight is complex linear if the complex structure has no
torsion. -/
theorem weightedDeformation_comp_leftJets :
    weightedDeformation ht hA hm hτ hτG δ ∘L leftJets ht hs =
      leftLp q hs ∘L weightedDeformation ht hA hm hτ hτG δ := by
  rw [weightedDeformation, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    deformationOperator_comp_leftJets ht hs h0, ContinuousLinearMap.comp_assoc,
    twistedValue_comp_leftJets, ← ContinuousLinearMap.comp_assoc, weightTerm_comp_leftLp,
    ContinuousLinearMap.comp_assoc]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The derivative of a function in the standard basis. -/
theorem frameDifferential_eq_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : M → V)
    (y : M) (ξ : ℍ[ℝ]) : frameDifferential e f y ξ =
      ∑ j, quaternionBasis.repr ξ j • frameDeriv e j f y :=
  (frameDifferential_apply f ξ).trans (by rw [coe_quaternionBasis_repr]; rfl)

variable {ι κ : Type*} [Unique ι] [Fintype κ] {C : Insertions e G ι κ ℂ} {x : ι → M}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × ℂ} {v : Fin 4 → M → ℂ}
  {ρ : M → ℂ} {μ : ℂ → M → M}

include hK₀ hd h0 in
/-- **The sign of an anti-self-dual connection with an insertion** is that of a zero of the moved
sum of transports. -/
theorem IsPlaneMotion.weightedSign_eq (h : IsPlaneMotion G e v ρ μ)
    (hw : IsTransportWeight (C.path default) (C.weight default))
    (hF : ∀ i x, selfDualCurvature he A i x = 0)
    (hI : ∀ x, moveVector v Complex.I x = s x * moveVector v 1 x)
    (hF2 : ∀ i j, MemLp (fun x => Real.exp (δ * τ x) • curvature he A i j x) 2 (frameVolume e))
    (hne : ∃ x i j, curvature he A i j x ≠ 0)
    (hl : IsInsertionLinearization 0 C A x (deformationOperator ht hA hm) l)
    (hT : (weightedProblem l (C.derivPoints q A x) ht hA hm hτ hτG hδ).IsInvertible)
    (hx : transportSum q (C.path default) (C.weight default) A (x default) = 0)
    (hC : C.place default = fun x => ρ x - 1) (hρ : ρ (x default) = 1) :
    weightedSign l (C.derivPoints q A x) ht hA hm hτ hτG hδ hs =
      SignType.sign (quaternionBasis.det
        (movedDeriv e ρ q (C.path default) (C.weight default) μ A (x default))) := by
  obtain ⟨k, hk, hkI, hk0⟩ := h.exists_kernel ht hA hm hτ hτG hδ hF2 hF hs h0 hI hne
  let Ψ : (ι → ℍ[ℝ] × ℂ) ≃L[ℝ] ℂ × (ι → ℍ[ℝ]) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ((v default).2, fun i => (v i).1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p i => (p.2 i, p.1)
      left_inv := fun v => funext fun i => by rw [Unique.eq_default i]
      right_inv := fun _ => rfl }
  have hΨ : IsComplexIso (valueLeft ι ℂ)
      ((ContinuousLinearMap.mul ℝ ℂ Complex.I).prodMap (pointLeft ι)) (Ψ : _ →L[ℝ] _) :=
    ⟨⟨Ψ, rfl⟩, rfl⟩
  have hkJ : k ∘L ContinuousLinearMap.mul ℝ ℂ Complex.I = leftJets ht hs ∘L k :=
    ContinuousLinearMap.ext hkI
  rw [weightedSign, weightedProblem, complexSign_border_eq_sign_det (leftJets_comp_self ht hs)
    (leftLp_comp_self q hs) (pointLeft_comp_self ι) (valueLeft_comp_self ι ℂ)
    (weightedDeformation_comp_leftJets ht hA hm hτ hτG hs h0) hT hk (fun c => (hk0 c).1) hkJ hΨ]
  -- the conditions on the kernel
  have hlk : ∀ c, (l ∘L expJets ht he hτ hτG hδ) (k c) default =
      (transportSumDeriv q (C.path default) (C.weight default) A (moveForm he v A c) (x default),
        0) := fun c => by
    have h1 : deformationOperator ht hA hm (expJets ht he hτ hτG hδ (k c)) = 0 := by
      rw [deformationOperator_expJets ht hA hm hK₀ hd, (hk0 c).1, map_zero]
    exact congrFun (hl.eq_derivForm h1 fun i => ⟨(hk0 c).2.contMDiff.continuous.continuousOn,
      ae_restrict_of_ae ((hk0 c).2.ae_eq.mono fun x hx => congrArg Prod.fst hx)⟩) default
  let a : ℂ →ₗ[ℝ] ℍ[ℝ] := (ContinuousLinearMap.fst ℝ ℍ[ℝ] ℂ ∘L
    ContinuousLinearMap.proj default ∘L (l ∘L expJets ht he hτ hτG hδ) ∘L k).toLinearMap
  let b : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := (frameDifferential e
    (transportSum q (C.path default) (C.weight default) A) (x default)).toLinearMap
  let ζ : ℍ[ℝ] →ₗ[ℝ] ℂ := quaternionBasis.constr ℝ fun j => placeRate e ρ j (x default)
  let X : ℂ →ₗ[ℝ] ℍ[ℝ] := Complex.reLm.smulRight (moveVector v 1 (x default)) +
    Complex.imLm.smulRight (moveVector v Complex.I (x default))
  have hζ' : ∀ v, ζ v = ∑ j, quaternionBasis.repr v j • placeRate e ρ j (x default) := fun v =>
    quaternionBasis.constr_apply_fintype ℝ _ v
  have hX : ∀ c, X c = moveVector v c (x default) := fun c => (moveVector_eq_add c _).symm
  have hζ : ∀ c, ζ (X c) = c := fun c => by
    refine Eq.trans ?_ (h.sum_inner_placeRate c (x default))
    rw [hζ', hX, Fin.sum_univ_four, Fin.sum_univ_four, coe_quaternionBasis_repr]
    rfl
  rw [sign_det_of_unique (a := a) (b := b) hζ (α := 2 * Real.pi) (by simp [Real.pi_ne_zero])]
  · have h1 : ∀ f : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ], LinearMap.det f =
        quaternionBasis.det fun j => f (quaternionBasis j) := fun f => by
      have h1 := quaternionBasis.det_comp f quaternionBasis
      rw [quaternionBasis.det_self, mul_one] at h1
      exact h1.symm
    rw [h1]
    refine congrArg (fun f : Fin 4 → ℍ[ℝ] => (SignType.sign (quaternionBasis.det f) : ℤ))
      (funext fun j => ?_)
    have h2 : ζ (quaternionBasis j) = placeRate e ρ j (x default) :=
      quaternionBasis.constr_basis ℝ _ j
    have h3 : b (quaternionBasis j) = frameDeriv e j
        (transportSum q (C.path default) (C.weight default) A) (x default) := by
      refine (frameDifferential_eq_sum _ _ _).trans ?_
      rw [quaternionBasis.repr_self]
      simp [Finsupp.single_apply]
    have h4 : ∀ c, a c = transportSumDeriv q (C.path default) (C.weight default) A
        (moveForm he v A c) (x default) := fun c => congrArg Prod.fst (hlk c)
    have h5 : ∀ c, b (moveVector v c (x default)) =
        ∑ i, inner ℝ c (v i (x default)) • frameDeriv e i
          (transportSum q (C.path default) (C.weight default) A) (x default) := fun c => by
      refine (frameDifferential_eq_sum _ _ _).trans ?_
      rw [Fin.sum_univ_four, Fin.sum_univ_four, coe_quaternionBasis_repr]
      rfl
    rw [movedDeriv, h.fderiv_movedSum he hw ht hA, hx, zero_mul, mul_zero, sub_zero, add_zero, ← h3,
      ← h4, ← h5]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, h2, hX]
    abel
  · intro v
    have h1 : ∀ c, (l ∘L expJets ht he hτ hτG hδ) (k c) default = (a c, 0) := fun c =>
      Prod.ext rfl (show _ = (0 : ℂ) by rw [hlk])
    refine (congrArg (· + C.derivPoints q A x _ default) (h1 (v default).2)).trans
      (Prod.ext rfl ((zero_add _).trans ?_))
    refine (frameDifferential_eq_sum _ _ _).trans ?_
    rw [hζ', Finset.mul_sum]
    have h2 : ∀ j, frameDeriv e j (C.place default) (x default) =
        2 * Real.pi * placeRate e ρ j (x default) := fun j => by
      have h2 := frameDeriv_fun_add e j (h.contMDiff_place.mdifferentiable (by simp) (x default))
        (mdifferentiableAt_const (c := (-1 : ℂ)))
      rw [frameDeriv_fun_const, add_zero] at h2
      have h3 : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      simp only [hC, sub_eq_add_neg]
      rw [h2, placeRate, hρ, mul_one, mul_div_cancel₀ _ h3]
    simp only [h2, mul_smul_comm]
    rfl

end FurtherProofs.PropertyP
