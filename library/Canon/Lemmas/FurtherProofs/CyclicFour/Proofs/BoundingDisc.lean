/-
Discs bounded by contractible circle tubes in a spin open set.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.BoundingDisc

/-!
# Discs bounded by contractible circle tubes

In an open set of a closed four-manifold with a class odd on turns, two circle tubes with
homotopic cores on which the class has one value are carried to one another near the cores by a
diffeomorphism fixed off the set.  So a tube which is homotopic to one in a ball and has its value
bounds the framed disc of a model.  The set need not be simply connected.

## Main results

* `FurtherProofs.CyclicFour.exists_diffeomorph_of_homotopic`: two tubes with equal values.
* `FurtherProofs.CyclicFour.exists_bounding_extension`: a model of the whole disc which agrees
  near the circle with a given map.
-/

open Set Function Filter Topology Module Canon
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.CyclicFour

variable {Z : ClosedFour} {S : Set Z.carrier}
  {u : singularHomology 1 ↥(framesOn Z.orientation S) →+ ZMod 2}

/-- The core of a circle tube as a circle of an open set. -/
def coreOn {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T) (hTS : ∀ θ, T (0, θ) ∈ S) :
    C(Circle, ↥S) :=
  ⟨fun θ => ⟨T (0, θ), hTS θ⟩, hT.coreMap.continuous.subtype_mk _⟩

/-- **Two tubes with equal values.**  Circle tubes of a spin open set with homotopic cores and one
value of a class odd on turns are carried to one another near the cores by a diffeomorphism fixed
off the set. -/
theorem exists_diffeomorph_of_homotopic {T U : CircleModel → Z.carrier}
    (hT : IsCircleTube Z T) (hU : IsCircleTube Z U) (hS : IsOpen S)
    (hTS : ∀ θ, T (0, θ) ∈ S) (hUS : ∀ θ, U (0, θ) ∈ S)
    (hH : (coreOn hU hUS).Homotopic (coreOn hT hTS)) (hu : IsTurnOdd u)
    (h : u (closedCurveClass (hU.frameLoop hUS)) = u (closedCurveClass (hT.frameLoop hTS))) :
    ∃ (φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (ε : ℝ),
      Z.orientation.Preserves Z.orientation φ ∧ (∀ x ∉ S, φ x = x) ∧ 0 < ε ∧
      ∀ p : CircleModel, ‖p.1‖ ≤ ε → φ (U p) = T p := by
  -- the cores
  obtain ⟨hU1, hU2⟩ := hU.isEmbeddedLoop_coreMap
  obtain ⟨hT1, hT2⟩ := hT.isEmbeddedLoop_coreMap
  obtain ⟨H⟩ := hH
  obtain ⟨Φ, hΦ, hcore⟩ := exists_ambientIsotopy_of_homotopy hU1 hT1 hU2 hT2
    ({ toFun := fun x => (H x).1
       continuous_toFun := continuous_subtype_val.comp H.continuous
       map_zero_left := fun θ => congrArg Subtype.val (H.apply_zero θ)
       map_one_left := fun θ => congrArg Subtype.val (H.apply_one θ) } :
      hU.coreMap.Homotopy hT.coreMap) hS fun x => (H x).2
  have hU' := hU.comp_isotopy hΦ 1
  have hsub : circleCore T ⊆ S := by
    rintro _ ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
    exact hTS θ
  have hcore' : ∀ θ, (Φ 1 ∘ U) (0, θ) = T (0, θ) := hcore
  obtain ⟨Ψ, ε, hΨ, -, hε, hend⟩ := hT.exists_isotopy_or_twist hU' hcore' hS hsub
  have hΦΨ := hΦ.trans hΨ
  rcases hend with hend | hend
  · exact ⟨_, ε, hΦΨ.preserves 1, fun x hx => hΦΨ.apply_of_notMem 1 hx, hε, hend⟩
  exfalso
  have hU'' := hU.comp_isotopy hΦΨ 1
  have hU''S : ∀ θ, ((Φ 1).trans (Ψ 1) ∘ U) (0, θ) ∈ S := fun θ =>
    hΦΨ.mapsTo Subset.rfl 1 (hUS θ)
  have hT'S : ∀ θ, linearTube T axialTwist (0, θ) ∈ S := fun θ => by
    simpa [linearTube] using hTS θ
  have hgerm : ∀ θ : Circle, (Φ 1).trans (Ψ 1) ∘ U =ᶠ[𝓝 (((0 : EuclideanSpace ℝ (Fin 3)), θ) :
      CircleModel)] linearTube T axialTwist := fun θ => by
    filter_upwards [(continuous_norm.comp continuous_fst).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show ‖((0 : EuclideanSpace ℝ (Fin 3)), θ).1‖ < ε by simpa))] with p hp
    exact hend p (le_of_lt hp)
  have h1 : u (closedCurveClass (hU''.frameLoop hU''S)) =
      u (closedCurveClass (hU.frameLoop hUS)) :=
    hΦΨ.apply_moveFrames hS Subset.rfl u 1 fun θ =>
      (hU.pushOn_frameLoop hU'' hS ((Φ 1).trans (Ψ 1)).contMDiff
        (fun x _ => hΦΨ.preserves 1 x) (hΦΨ.mapsTo Subset.rfl 1) hUS hU''S rfl θ).symm
  rw [hT.twist.frameLoop_congr hU'' hT'S hU''S hgerm, hu.apply_frameLoop_twist hS hT hTS hT'S,
    h] at h1
  exact one_ne_zero (add_eq_left.1 h1)

variable {o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}

/-- **A model of the whole disc.**  If a circle tube read through a map of the plane pair has on a
class odd on turns the value of the same tube in a ball and the cores are homotopic, then a
positive open embedding of the whole plane pair into the set agrees with the map near the
circle. -/
theorem exists_bounding_extension (hS : IsOpen S) {Θ : ℂ × ℂ → Z.carrier}
    {Q : CircleModel → ℂ × ℂ} (hQ : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ Q)
    {j : ℂ × ℂ → Z.carrier} (hj : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ j) (hji : Injective j)
    (hjo : (planesOrientation o).Preserves Z.orientation j) (hjS : range j ⊆ S)
    (hU : IsCircleTube Z (Θ ∘ Q)) (hUS : ∀ θ, (Θ ∘ Q) (0, θ) ∈ S) (hT : IsCircleTube Z (j ∘ Q))
    (hTS : ∀ θ, (j ∘ Q) (0, θ) ∈ S) (hH : (coreOn hU hUS).Homotopic (coreOn hT hTS))
    (hu : IsTurnOdd u)
    (h : u (closedCurveClass (hU.frameLoop hUS)) = u (closedCurveClass (hT.frameLoop hTS))) :
    ∃ (E : ℂ × ℂ → Z.carrier) (W : Set (ℂ × ℂ)),
      IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ E ∧ Injective E ∧
      (planesOrientation o).Preserves Z.orientation E ∧ range E ⊆ S ∧
      IsOpen W ∧ (∀ θ, Q (0, θ) ∈ W) ∧ EqOn E Θ W := by
  obtain ⟨φ, ε, hφ, hfix, hε, hend⟩ :=
    exists_diffeomorph_of_homotopic hT hU hS hTS hUS hH hu h
  refine ⟨φ.symm ∘ j, Q '' {p | ‖p.1‖ < ε}, fun z =>
    IsLocalDiffeomorphAt.comp _ _ (hj z) (φ.symm.isLocalDiffeomorph _),
    φ.symm.injective.comp hji, fun z => ?_, ?_,
    hQ.isOpenMap _ (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const),
    fun θ => ⟨(0, θ), by simpa using hε, rfl⟩, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hφ.diffeomorph_symm _) (hjo z)
      (φ.symm.mdifferentiable (by simp) _) (hj.contMDiff.mdifferentiableAt (by simp))
  · rintro _ ⟨z, rfl⟩
    by_contra hz
    have h' : φ (φ.symm (j z)) = φ.symm (j z) := hfix _ hz
    rw [φ.apply_symm_apply] at h'
    exact hz (show φ.symm (j z) ∈ S from h' ▸ hjS (mem_range_self z))
  · rintro _ ⟨p, hp, rfl⟩
    show φ.symm (j (Q p)) = Θ (Q p)
    rw [show j (Q p) = φ (Θ (Q p)) from (hend p (le_of_lt hp)).symm]
    exact φ.symm_apply_apply _

end FurtherProofs.CyclicFour
