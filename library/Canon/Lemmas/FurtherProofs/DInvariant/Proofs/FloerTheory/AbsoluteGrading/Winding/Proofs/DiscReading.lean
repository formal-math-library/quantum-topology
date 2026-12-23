import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Frames.Proofs.Germ
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Winding.Proofs.DiscComplement
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Winding.Proofs.ReadingShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.PuncturedComplement

/-!
# The reading on the loops off a disc

A marking of a surface less a point reads the rim of a disc about the point as the surface word.
The diffeomorphisms that fix the disc fix the point and the rim, so they are read as elements of
the stabiliser of the word, and they move the loops off the disc as their readings move the words.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.mem_fixedSubgroup_of_eqOn`: fixing an open
  set gives positivity.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_discReading`: the marking off the
  disc and the reading. -/

open Set Function Metric Topology FundamentalGroup

open FloerAnalysis HeegaardFloer.CurveFamily

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A diffeomorphism of a connected surface that fixes a set with an interior point keeps the
orientation, so it belongs to the group of the set. -/
theorem mem_fixedSubgroup_of_eqOn [PreconnectedSpace S] {W : Set S} {p : S} (hp : W ∈ 𝓝 p)
    {s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hs : EqOn s id W) : s ∈ fixedSubgroup S W := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := .of_le (n := ∞) (by simp)
  obtain ⟨o, ho⟩ := Diag.exists_complexPositive_orientation S
  refine ⟨fun x _ => FloerAnalysis.Surgery.det_mfderiv_pos_of_preserves ho ho ?_, hs⟩
  exact (o.preservesAt_of_eventuallyEq_id
    (Filter.eventually_of_mem hp hs)).of_isPreconnected_of_isLocalDiffeomorphAt (by simp)
      isPreconnected_univ (fun y _ => s.isLocalDiffeomorph y) (mem_univ _) (mem_univ x)

variable {D : EuclideanSpace ℝ (Fin 2) → S}

/-- An embedded plane is open. -/
theorem isOpenEmbedding_discPlane (hD : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ D) (hinj : Injective D)
    (hbij : ∀ v, Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) D v)) : IsOpenEmbedding D := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := .of_le (n := ∞) (by simp)
  exact .of_continuous_injective_isOpenMap hD.continuous hinj
    (Manifold.isOpenMap_of_bijective_mfderiv (hD.of_le (by simp)) hbij)

variable {g : ℕ}

omit [RiemannSurface S] in
/-- A diffeomorphism that fixes the disc fixes the centre and the rim. -/
theorem mem_rimFixing_of_eqOn {rim : C(Circle, ↥({D 0}ᶜ : Set S))}
    (hrim : ∀ u, (rim u : S) = D (Surface.circlePlane u)) {s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
    (hs : EqOn s id (D '' closedBall 0 1)) : s.toHomeomorph ∈ rimFixing (D 0) rim :=
  ⟨hs ⟨0, mem_closedBall_self zero_le_one, rfl⟩, fun u => by
    rw [hrim]
    exact hs ⟨_, mem_closedBall_zero_iff.2 (Surface.norm_circlePlane u).le, rfl⟩⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The surface less the centre is connected by paths. -/
theorem pathConnectedSpace_compl_centre (hS : Surface.IsOfType S g 0 0) :
    PathConnectedSpace ↥({D 0}ᶜ : Set S) :=
  (hS.compl_of_closed (finite_singleton _)).pathConnectedSpace

/-- **The reading off a disc**: a marking of the surface less the disc with the classes of the
given marking of the surface less the centre, and the reading of the diffeomorphisms that fix the
disc, which moves its loops. -/
theorem exists_discReading (hS : Surface.IsOfType S g 0 0) (hD : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ D)
    (hinj : Injective D) (hbij : ∀ v, Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) D v))
    {rim : C(Circle, ↥({D 0}ᶜ : Set S))} (hrim : ∀ u, (rim u : S) = D (Surface.circlePlane u))
    (E : FundamentalGroup ↥({D 0}ᶜ : Set S) (rim 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hrel : E (FundamentalGroup.circleClass rim) = Surface.surfaceRelator g) :
    ∃ (x₀ : ↥((D '' closedBall 0 1)ᶜ : Set S))
      (E' : FundamentalGroup ↥((D '' closedBall 0 1)ᶜ : Set S) x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
      (ρ : (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) → wordStabilizer g),
      (∀ w γ, RepresentsLoop (E'.symm w) γ ↔
        RepresentsLoop (E.symm w) ((inclDisc D).comp γ)) ∧
      (∀ (s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hs : EqOn s id (D '' closedBall 0 1)),
        ρ s = reading E hrel ⟨s.toHomeomorph, mem_rimFixing_of_eqOn hrim hs⟩) ∧
      (∀ s (hs : s ∈ fixedSubgroup S (D '' closedBall 0 1)), ∀ w γ,
        RepresentsLoop (E'.symm w) γ →
          RepresentsLoop (E'.symm ((ρ s : Aut g) w)) ((restrictCompl hs.2).comp γ)) ∧
      (∀ s ∈ fixedSubgroup S (D '' closedBall 0 1), ∀ t ∈ fixedSubgroup S (D '' closedBall 0 1),
        ρ (t.trans s) = ρ s * ρ t) ∧
      ∀ s ∈ fixedSubgroup S (D '' closedBall 0 1),
        s.symm ∈ fixedSubgroup S (D '' closedBall 0 1) := by
  classical
  have := hS.connectedSpace
  have hoD := isOpenEmbedding_discPlane hD hinj hbij
  have := pathConnectedSpace_compl_centre (D := D) hS
  set W : Set S := D '' closedBall 0 1
  let x₀ : ↥(Wᶜ : Set S) := ⟨D ((2 : ℝ) • Surface.circlePlane 1), by
    rintro ⟨v, hv, e⟩
    rw [hinj e, mem_closedBall_zero_iff, norm_smul, Surface.norm_circlePlane] at hv
    norm_num at hv⟩
  let q := PathConnectedSpace.somePath (rim 1) (inclDisc D x₀)
  let E' : FundamentalGroup ↥(Wᶜ : Set S) x₀ ≃* FreeGroup (Fin g ⊕ Fin g) :=
    ((MulEquiv.ofBijective _ (bijective_map_inclDisc hoD x₀)).trans
      (fundamentalGroupMulEquivOfPath q).symm).trans E
  have hiff : ∀ w γ, RepresentsLoop (E'.symm w) γ ↔
      RepresentsLoop (E.symm w) ((inclDisc D).comp γ) := fun w γ => by
    rw [← representsLoop_inclDisc_iff hoD,
      show map (inclDisc D) x₀ (E'.symm w) = fundamentalGroupMulEquivOfPath q (E.symm w) from
        (MulEquiv.ofBijective _ (bijective_map_inclDisc hoD x₀)).apply_symm_apply _]
    exact representsLoop_mulEquivOfPath_iff q
  let ρ : (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) → wordStabilizer g := fun s =>
    if h : EqOn s id W then reading E hrel ⟨s.toHomeomorph, mem_rimFixing_of_eqOn hrim h⟩ else 1
  have hρ : ∀ (s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hs : EqOn s id W),
      ρ s = reading E hrel ⟨s.toHomeomorph, mem_rimFixing_of_eqOn hrim hs⟩ := fun s hs => dif_pos hs
  refine ⟨x₀, E', ρ, hiff, hρ, fun s hs w γ h => ?_, fun s hs t ht => ?_, fun s hs => ?_⟩
  · set Φ : rimFixing (D 0) rim := ⟨s.toHomeomorph, mem_rimFixing_of_eqOn hrim hs.2⟩
    rw [hiff] at h ⊢
    rw [hρ s hs.2, show E.symm ((reading E hrel Φ : Aut g) w) =
      mapOfEq ⟨punctured Φ, (punctured Φ).continuous⟩ (punctured_rim Φ 1) (E.symm w) by
        rw [MulEquiv.symm_apply_eq, ← reading_apply E hrel Φ, E.apply_symm_apply],
      mapOfEq_eq_mulEquivOfPath]
    exact (representsLoop_mulEquivOfPath_iff _).2
      (h.map ⟨punctured Φ, (punctured Φ).continuous⟩)
  · have hts := trans_mem_fixedSubgroup hs ht
    rw [hρ _ hs.2, hρ _ ht.2, hρ _ hts.2, ← map_mul]
    exact congrArg _ (Subtype.ext (Homeomorph.ext fun x => rfl))
  · refine mem_fixedSubgroup_of_eqOn (p := D 0) ?_ fun x hx => ?_
    · exact Filter.mem_of_superset (hoD.isOpenMap.image_mem_nhds (ball_mem_nhds 0 one_pos))
        (image_mono ball_subset_closedBall)
    · show s.symm x = x
      conv_lhs => rw [show x = s x from (hs.2 hx).symm]
      exact s.symm_apply_apply x

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
