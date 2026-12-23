/-
Two necks over one double torus whose frames differ by the right label.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NormalTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PantsCopy
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TurnedCircle
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.LabelCurves
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SewnTori
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.NeckSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.CrossedPairs
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Lemmas.Surface.TypeEuler

/-!
# Two necks over a double torus

The maps of a double torus to the circle and a stable frame make it the surface of a neck.  If the
lower torus is twisted, then so is the frame: it is turned by the right label.

## Main definition

* `FurtherProofs.PropertyP.torusNeck`: the neck of a double torus.

## Main results

* `FurtherProofs.PropertyP.isCopy_torusNeck`: the double torus with charts in the complex plane.
* `FurtherProofs.PropertyP.exists_doubleNecks`: the two necks.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Module Real

noncomputable section

namespace FurtherProofs.PropertyP

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H R] [IsManifold I ∞ R]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H' S] [IsManifold J ∞ S]

/-- The stable frame which a diffeomorphism carries to a given one. -/
theorem IsStableFrame.mpullback {n : Fin 3 → S → ℝ} {u : Fin 3 → (s : S) → TangentSpace J s}
    (h : IsStableFrame J n u) (Θ : R ≃ₘ^∞⟮I, J⟯ S) :
    IsStableFrame I (fun i r => n i (Θ r)) fun i => VectorField.mpullback I J Θ (u i) := by
  have h1 (r) (c : Fin 3 → ℝ) : mfderiv I J Θ r (∑ i, c i • VectorField.mpullback I J Θ (u i) r) =
      ∑ i, c i • u i (Θ r) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, mfderiv_mpullback Θ.isLocalDiffeomorph]
  have h2 (r) : Function.Injective (mfderiv I J Θ r) :=
    ((Θ.isLocalDiffeomorph r).mfderivToContinuousLinearEquiv (by simp)).injective
  exact
    { contMDiff_normal := fun i => (h.contMDiff_normal i).comp Θ.contMDiff
      contMDiff_tangent := fun i => ContMDiff.mpullback_vectorField (h.contMDiff_tangent i)
        Θ.contMDiff (n := ∞) (fun r =>
          ⟨(Θ.isLocalDiffeomorph r).mfderivToContinuousLinearEquiv (by simp), rfl⟩) le_rfl
      sum_mul_self := fun r => h.sum_mul_self _
      sum_smul := fun r => h2 r ((h1 r fun i => n i (Θ r)).trans
        ((h.sum_smul _).trans (map_zero _).symm))
      eq_zero := fun r c hc hc' => h.eq_zero _ c hc ((h1 r c).symm.trans
        ((congrArg _ hc').trans (map_zero _)))
      exists_eq := fun r v => (h.exists_eq _ (mfderiv I J Θ r v)).imp fun c hc =>
        h2 r ((h1 r c).trans hc) }

end Frame

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {n : Fin 3 → S → ℝ} {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s}

/-- The matrix of the turn about the normal. -/
theorem turnedTangent_eq_sum (h : IsStableFrame (𝓡 2) n u) {ψ : S → ℂ} (i : Fin 3) (s : S)
    (hψ : ‖ψ s‖ = 1) : turnedTangent n u ψ i s =
      ∑ k : Fin 3, normalMatrix (normalField n s) (ψ s) i.succ k.succ • u k s :=
  congrArg Prod.snd ((stableFrame_turnedTangent h i.succ ((0, s) : ℂ × S) hψ).trans
    (sum_smul_stableFrame _ ((0, s) : ℂ × S)))

variable [T2Space S] [CompactSpace S] [ConnectedSpace S] {up low : ℂ → S} {α : Fin 2 → S → Circle}

/-- The neck of a double torus. -/
def torusNeck (o : Manifold.Orientation (𝓡 2) S) (h : IsDoubleTorus (𝓡 2) up low)
    (hα : IsTorusLabel (𝓡 2) up low α) (hn : IsStableFrame (𝓡 2) n u) : SurfaceNeck where
  carrier := S
  normal := n
  tangent := u
  isStableFrame := hn
  left s := α 1 s
  right s := α 0 s
  contMDiff_left := (hα.isCrossedPair h).contMDiff_right
  contMDiff_right := (hα.isCrossedPair h).contMDiff_left
  norm_left := (hα.isCrossedPair h).norm_right
  norm_right := (hα.isCrossedPair h).norm_left
  exists_odd := by
    obtain ⟨m, hm, hm'⟩ := (hα.isCrossedPair h).exists_odd_circlePairing_eq o
    obtain ⟨h0, h0', h1, h1', -⟩ := hα.isCrossedPair h
    exact ⟨o, fun s => α 1 s, -m, h1, h1', hm.neg, by
      rw [circlePairing_swap o h0 h0' h1 h1', hm', Int.cast_neg]⟩

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]

/-- A double torus with charts in the complex plane is the surface of its neck. -/
theorem isCopy_torusNeck (o : Manifold.Orientation (𝓡 2) S) (h : IsDoubleTorus (𝓡 2) up low)
    (hα : IsTorusLabel (𝓡 2) up low α) (hn : IsStableFrame (𝓡 2) n u)
    (hu : ∀ z ∈ widePlane, ∀ i, n i (up z) = (sheetBasis i).1 ∧
      u i (up z) = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) up z (sheetBasis i).2) (Ψ : R ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ S) :
    ∃ β : Fin 2 → C(R, Circle), IsFramedDoubleTorus (Ψ.symm ∘ up) (Ψ.symm ∘ low) β
        (fun i r => n i (Ψ r)) (fun i => VectorField.mpullback 𝓘(ℝ, ℂ) (𝓡 2) Ψ (u i)) ∧
      (torusNeck o h hα hn).IsCopy β (fun i r => n i (Ψ r))
        (fun i => VectorField.mpullback 𝓘(ℝ, ℂ) (𝓡 2) Ψ (u i)) Ψ := by
  refine ⟨fun i => ⟨fun r => α i (Ψ r), (hα.contMDiff i).continuous.comp Ψ.continuous⟩,
    ⟨h.comp_diffeomorph Ψ.symm, ⟨fun i => (hα.contMDiff i).comp Ψ.contMDiff, fun i z hz => ?_,
      fun i z hz => ?_⟩, hn.mpullback Ψ, fun i z hz => ?_, fun i z hz => ?_⟩,
    ⟨Ψ.isLocalDiffeomorph, Ψ.bijective, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun i r =>
      mfderiv_mpullback Ψ.isLocalDiffeomorph _ _⟩⟩
  · exact (congrArg (α i) (Ψ.apply_symm_apply _)).trans (hα.apply_up i z hz)
  · exact (congrArg (α i) (Ψ.apply_symm_apply _)).trans (hα.apply_low i z hz)
  · exact (congrArg (n i) (Ψ.apply_symm_apply _)).trans (hu z hz i).1
  · refine ((Ψ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    have h1 := (congrArg (fun s => (u i s : EuclideanSpace ℝ (Fin 2)))
      (Ψ.apply_symm_apply (up z))).trans (hu z hz i).2
    have h2 : Ψ ∘ Ψ.symm ∘ up = up := funext fun z => Ψ.apply_symm_apply _
    refine (mfderiv_mpullback Ψ.isLocalDiffeomorph _ _).trans (h1.trans ?_)
    refine (congrArg (fun p : ℂ → S => (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z (sheetBasis i).2 :
      EuclideanSpace ℝ (Fin 2))) h2.symm).trans ?_
    exact mfderiv_comp_apply z (Ψ.contMDiff.mdifferentiableAt (by simp))
      (((h.comp_diffeomorph Ψ.symm).isHoledTorus_up.isLocalDiffeomorphAt z
        (widePlane_subset hz)).contMDiffAt.mdifferentiableAt (by simp)) _

/-- **Two necks over a double torus**: the frame of the second one is that of the first, turned by
the right label. -/
theorem exists_doubleNecks : ∃ (K K' : SurfaceNeck) (i : K' → K) (R : Type) (_ : TopologicalSpace R)
    (_ : ChartedSpace ℂ R) (_ : IsManifold 𝓘(ℝ, ℂ) ∞ R) (_ : T2Space R) (_ : CompactSpace R)
    (_ : ConnectedSpace R) (up up' low low' : ℂ → R) (α α' : Fin 2 → C(R, Circle))
    (n : Fin 3 → R → ℝ) (u u' : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r) (d : R → K) (d' : R → K'),
    IsFramedDoubleTorus up low α n u ∧ IsFramedDoubleTorus up' low' α' n u' ∧ K.IsCopy α n u d ∧
      K'.IsCopy α' n u' d' ∧ K.IsTurned K' K.right i ∧ K.complexity = 2 ∧
      IsCrossing K.right K.left := by
  obtain ⟨oR⟩ := StableMappingClass.Moduli.exists_orientation_real SewnTori
  obtain ⟨S, _, _, _, o, Ψ, -⟩ := oR.exists_overEuclidean Complex.finrank_real_complex
  have := isOfType_sewnTori.pathConnectedSpace
  have := Ψ.toHomeomorph.t2Space
  have := Ψ.toHomeomorph.compactSpace
  have : ConnectedSpace S := Ψ.toHomeomorph.surjective.connectedSpace Ψ.continuous
  have h := isDoubleTorus_sewnTori.comp_diffeomorph Ψ
  obtain ⟨n, u, hn, hu⟩ := h.exists_isStableFrame
  obtain ⟨α, hα⟩ := h.exists_isTorusLabel
  obtain ⟨β, hβ, hβ'⟩ := isCopy_torusNeck o h hα hn hu Ψ
  obtain ⟨Φ, θ, hΦ, hθ, hΦα⟩ := hα.exists_twist h
  have hα' : IsTorusLabel (𝓡 2) (Φ ∘ Ψ ∘ upperTorus) (Φ ∘ Ψ ∘ lowerTorus) fun i => α i ∘ Φ.symm :=
    ⟨fun i => (hα.contMDiff i).comp Φ.symm.contMDiff, fun i z hz =>
      (congrArg (α i) (Φ.symm_apply_apply _)).trans (hα.apply_up i z hz), fun i z hz =>
      (congrArg (α i) (Φ.symm_apply_apply _)).trans (hα.apply_low i z hz)⟩
  obtain ⟨hψ, hψ1, -⟩ := hα.isCrossedPair h
  have hu' : ∀ z ∈ widePlane, ∀ i, n i ((Φ ∘ Ψ ∘ upperTorus) z) = (sheetBasis i).1 ∧
      turnedTangent n u (fun s => (α 0 s : ℂ)) i ((Φ ∘ Ψ ∘ upperTorus) z) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (Φ ∘ Ψ ∘ upperTorus) z (sheetBasis i).2 := fun z hz i => by
    have h1 : Φ ∘ Ψ ∘ upperTorus =ᶠ[𝓝 z] Ψ ∘ upperTorus := by
      filter_upwards [isOpen_widePlane.mem_nhds hz] with w hw using hΦ w hw
    have h2 : turnedTangent n u (fun s => (α 0 s : ℂ)) i ((Ψ ∘ upperTorus) z) =
        u i ((Ψ ∘ upperTorus) z) := by
      have h3 : α 0 ((Ψ ∘ upperTorus) z) = 1 := hα.apply_up 0 z hz
      simp only [turnedTangent, h3, Circle.coe_one, Complex.one_re, Complex.one_im, one_smul,
        zero_smul, add_zero]
    refine ⟨(congrArg (n i) (hΦ z hz)).trans (hu z hz i).1, ?_⟩
    refine (congrArg (fun s => (turnedTangent n u (fun s => (α 0 s : ℂ)) i s :
      EuclideanSpace ℝ (Fin 2))) (hΦ z hz)).trans (h2.trans ((hu z hz i).2.trans ?_))
    exact congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (sheetBasis i).2)
      h1.mfderiv_eq.symm
  obtain ⟨γ, hγ, hγ'⟩ := isCopy_torusNeck o (h.comp_diffeomorph Φ) hα' (hn.turned hψ hψ1) hu' Ψ
  refine ⟨torusNeck o h hα hn, torusNeck o (h.comp_diffeomorph Φ) hα' (hn.turned hψ hψ1), id,
    SewnTori, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, _, _, _, _, β, γ, _, _, _, Ψ, Ψ, hβ, hγ, hβ', hγ', ?_, ?_, hα.isCrossing h⟩
  · refine ⟨hψ, hψ1, (Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph, Function.bijective_id,
      ?_, ?_, fun _ _ => rfl, fun j s => ?_⟩
    · exact ⟨fun _ => 1, continuousOn_const, fun s _ => ⟨one_ne_zero, by
        rw [one_pow, one_mul]
        exact congrArg Subtype.val (hΦα s).1⟩⟩
    · refine ⟨fun s => Circle.exp (π * θ s), (continuous_subtype_val.comp
        (Circle.exp.continuous.comp (continuous_const.mul hθ))).continuousOn, fun s _ =>
          ⟨Circle.coe_ne_zero _, ?_⟩⟩
      have h1 : Circle.exp (2 * π * θ s) = Circle.exp (π * θ s) * Circle.exp (π * θ s) := by
        rw [← Circle.exp_add]
        congr 1
        ring
      refine (congrArg Subtype.val (hΦα s).2).trans ?_
      show ((Circle.exp (2 * π * θ s) * (α 1 s * (α 0 s)⁻¹) : Circle) : ℂ) =
        (Circle.exp (π * θ s) : ℂ) ^ 2 * ((α 1 s : ℂ) * conj (α 0 s : ℂ))
      rw [h1, Circle.coe_mul, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj, pow_two]
    · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        L (turnedTangent n u (fun s => (α 0 s : ℂ)) j s)) mfderiv_id).trans
          (turnedTangent_eq_sum hn (ψ := fun s => (α 0 s : ℂ)) j s (hψ1 s))
  · have h1 := (isOfType_sewnTori.of_homeomorph Ψ.toHomeomorph).eulerCharacteristic_eq_of_compact.2
    show -AlgebraicTopology.eulerCharacteristic S = 2
    omega

end FurtherProofs.PropertyP
