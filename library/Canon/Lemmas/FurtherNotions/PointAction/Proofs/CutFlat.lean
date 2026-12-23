/-
A flat framed link is cut into two halves.
-/
import Canon.Lemmas.FurtherNotions.FlatCrossing.FlatImage
import Canon.Lemmas.FurtherNotions.FlatCrossing.OpenPart
import Canon.Lemmas.FurtherNotions.PointAction.FlatSeam
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.CylinderCollars
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughStrands

/-!
# Flat framed links are cut into two halves

A framed link of the thickened surface, which is flat between two heights and does not leave the
tubes there, is cut into two halves by a cylinder in the middle.  It runs straight through this
cylinder, and other framed links have room there.

## Main results

* `FurtherNotions.PointAction.exists_cut`
-/

noncomputable section

open BordismB hiding cylinder
open Function Set Skein
open FurtherNotions.FlatCrossing
open FurtherNotions.QuantumAction (cylinder squeeze)
open WRT (BandedPoints)
open scoped Manifold ContDiff Topology

namespace FurtherNotions.PointAction

/-- A framed link which is flat in the thickened surface meets the levels of the cylinder in cables
and runs through the level seams. -/
theorem runsThrough_squeeze {S : ExtendedSurface} {Q : BandedPoints S} {a m r : ℝ}
    {E : Fin Q.count → ℂ → S.surface.carrier}
    (hD : ∀ t ∈ Icc (-1 : ℝ) 1, ((m + r * t : ℝ) : ℂ) ∈ annulus)
    (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i (m + r * t : ℝ) = Q.interval i t)
    {J : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)}
    (hJ : IsFlat annulus (fun i v => (E i v.1, v.2)) a m r Q.colour J)
    (hJe : ∀ y ∈ J, |y.2| ≤ a → ∃ i, ∃ v ∈ annulus, E i v = y.1) :
    (∀ z, |z| ≤ a → ∀ y, squeeze S.surface (y, z) ∈ squeeze S.surface '' J ↔ y ∈ Q.cableSet) ∧
    ∀ {B : ℝ × S.surface.carrier → (BordismB.cylinder S.surface).carrier} {φ : ℝ → ℝ},
      ContDiff ℝ ∞ φ → |φ 0| < a → 0 < deriv φ 0 →
      (∀ᶠ x in 𝓝 0, ∀ y, B (x, y) = squeeze S.surface (y, φ x)) →
        RunsThrough Q B (squeeze S.surface '' J) := by
  have hc := QuantumAction.contMDiff_squeeze S.surface
  have hi := QuantumAction.injective_squeeze S.surface
  have hJ' := FramedLink.coe_map hc hi (QuantumAction.preserves_squeeze S.surface) J
  have hflat : IsFlat annulus (fun i v => squeeze S.surface (E i v.1, v.2)) a m r Q.colour
      (J.map (squeeze S.surface)) :=
    isFlat_image hc hi (QuantumAction.preserves_squeeze S.surface) hJ (fun _ _ _ _ => rfl)
      (fun i k t ht => hD _ (cableStrand_mem_Icc k ht)) hJ' fun i v hv => absurd hv.1 hv.2
  have hJD : ∀ z, |z| ≤ a → ∀ y, squeeze S.surface (y, z) ∈ J.map (squeeze S.surface) →
      ∃ i, ∃ v ∈ annulus, E i v = y := fun z hz y hy => by
    obtain ⟨q, hq, hqy⟩ := hJ'.le hy
    obtain rfl := hi hqy
    exact hJe _ hq hz
  rw [← hJ']
  exact ⟨fun z hz => mem_iff_of_isFlat (B := fun q => squeeze S.surface (q.2, q.1))
    (fun _ _ _ _ _ => rfl) hD hE hflat hJD hz, fun {B φ} hφ h0 h' hB =>
    runsThrough_of_isFlat_height (B := fun q => squeeze S.surface (q.2, q.1))
      (fun _ _ _ _ _ => rfl) hD hE hflat hJD (fun y y' h => congrArg Prod.fst (hi h)) hφ h0 h' hB⟩

/-- **Flat framed links are cut into two halves.**  The cylinder is glued from three cylinders,
keeping the points of the surface.  A framed link that is flat at heights between `-4` and `4` lies
in the first and in the third one and runs straight through the second one, beside everything at
heights between `-1` and `1`. -/
theorem exists_cut (S : ExtendedSurface) :
    ∃ κ κ' ν ν' : (cylinder S).toBordismB.carrier → (cylinder S).toBordismB.carrier,
      (cylinder S).IsGluing (cylinder S) (cylinder S) κ κ' ∧
      (cylinder S).IsGluing (cylinder S) (cylinder S) ν' ν ∧
      (∀ w, (cylinderDiffeomorph S.surface (κ w)).2 = (cylinderDiffeomorph S.surface w).2 ∧
        (cylinderDiffeomorph S.surface (κ' w)).2 = (cylinderDiffeomorph S.surface w).2 ∧
        (cylinderDiffeomorph S.surface (ν w)).2 = (cylinderDiffeomorph S.surface w).2 ∧
        (cylinderDiffeomorph S.surface (ν' w)).2 = (cylinderDiffeomorph S.surface w).2) ∧
      ∀ {P Q : BandedPoints S} {E : Fin Q.count → ℂ → S.surface.carrier},
        (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i (5 / 8 + 1 / 8 * t : ℝ) = Q.interval i t) →
        ∀ J : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ),
        IsFlat annulus (fun i v => (E i v.1, v.2)) 4 (5 / 8) (1 / 8) Q.colour J →
        (∀ y ∈ J, |y.2| ≤ 4 → ∃ i, ∃ v ∈ annulus, E i v = y.1) →
        (∀ y ∈ J, y.1 ∉ intervalSet P) →
        ∃ L U : Set (cylinder S).toBordismB.carrier,
          IsThrough (BandedPoints.empty S) Q (cylinder S).toBordismB L ∧
          IsThrough Q (BandedPoints.empty S) (cylinder S).toBordismB U ∧
          (∀ w ∈ L ∪ U, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P) ∧
          ∀ K : Set (S.surface.carrier × ℝ), (∀ y ∈ K, |y.2| ≤ 1) →
            squeeze S.surface '' (K ∪ J) =
              κ '' L ∪ κ' '' (ν' '' (squeeze S.surface '' K ∪ Q.strands) ∪ ν '' U) := by
  obtain ⟨α, β, κ, κ', ν, ν', -, hα, -, hβ, hκ, hν, hκl, hνl, hκ'l, hκ', hν'l, hν', h2,
    ⟨φ, hφ, hφ0, hφ', hφB⟩, ψ, hψ, hψ0, hψ', hψB⟩ := exists_isGluing_cylinders S
  refine ⟨κ, κ', ν, ν', hκ, hν, fun w => ⟨(hκl w).2, (h2 w).1, (hνl w).2, (h2 w).2⟩, ?_⟩
  intro P Q E hE J hJ hJe hJP
  have hD : ∀ t ∈ Icc (-1 : ℝ) 1, ((5 / 8 + 1 / 8 * t : ℝ) : ℂ) ∈ annulus := fun t ht =>
    ofReal_mem_annulus (p := 1 / 2) (q := 3 / 4) (by norm_num) (by norm_num)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set d := cylinderDiffeomorph S.surface
  have hJP' : ∀ w ∈ squeeze S.surface '' (J : Set _), (d w).2 ∉ intervalSet P := by
    rintro _ ⟨y, hy, rfl⟩
    exact hJP y hy
  obtain ⟨hJc, hJr⟩ := runsThrough_squeeze hD hE hJ hJe
  set Z := squeeze S.surface '' (J : Set _)
  refine ⟨κ ⁻¹' Z, ν ⁻¹' Z, isThrough_empty_left.2 ((hJr hφ hφ0 hφ' hφB).isTangle_left hκ.1),
    isThrough_empty_right.2 ((hJr hψ hψ0 hψ' hψB).isTangle_right hν.1), ?_, fun K hK => ?_⟩
  · rintro w (hw | hw)
    · exact (hκl w).2 ▸ hJP' _ hw
    · exact (hνl w).2 ▸ hJP' _ hw
  -- the upper end of the third cylinder lies above the second one
  have hκν : ∀ u, κ' (ν u) = ν u := fun u => by
    refine hκ' _ (le_of_lt ?_)
    by_contra h
    have h3 := hν' (ν u) (by linarith)
    obtain ⟨y, hy, -⟩ := (hν.1.eq_iff _ _).1 h3
    have h4 := (congrArg (fun w => ((d w).1 : ℝ)) hy).trans (fst_cylinderDiffeomorph_outCollar _)
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero] at h4
    linarith
  -- the heights of the second one
  have hmid : ∀ v, κ' (ν' v) ∈ Z ↔ v ∈ Q.strands := fun v => by
    have h3 : ((d (κ' (ν' v))).1 : ℝ) ≤ 9 / 10 := by
      by_contra h
      have h4 := hκ.1.injective_right (hκ' (κ' (ν' v)) (by linarith))
      rw [h4] at h
      exact h (hν'l v)
    obtain ⟨z, hz, hz'⟩ := exists_sigmoid_eq (hκ'l (ν' v)) h3
    have h4 : κ' (ν' v) = squeeze S.surface ((d v).2, z) := by
      obtain ⟨h5, h6⟩ := cylinderDiffeomorph_squeeze ((d v).2, z)
      exact d.injective (Prod.ext (Subtype.ext (hz'.symm.trans h5.symm))
        (((h2 _).1.trans (h2 v).2).trans h6.symm))
    rw [h4]
    exact hJc z hz.le _
  have hKm : ∀ w ∈ squeeze S.surface '' K, κ' (ν' w) = w := by
    rintro _ ⟨y, hy, rfl⟩
    have h3 := (cylinderDiffeomorph_squeeze y).1 ▸ sigmoid_mem_Icc (hK y hy)
    rw [hν' _ h3.2, hκ' _ h3.1]
  ext w
  constructor
  · rintro ⟨y, hy | hy, rfl⟩
    · exact Or.inr ⟨_, Or.inl ⟨_, Or.inl ⟨y, hy, rfl⟩, rfl⟩, hKm _ ⟨y, hy, rfl⟩⟩
    · have hw : squeeze S.surface y ∈ Z := ⟨y, hy, rfl⟩
      generalize squeeze S.surface y = w at hw
      rcases hκ.1.range_union.ge (mem_univ w) with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact Or.inl ⟨u, hw, rfl⟩
      · rcases hν.1.range_union.ge (mem_univ u) with ⟨v, rfl⟩ | ⟨v, rfl⟩
        · exact Or.inr ⟨_, Or.inl ⟨v, Or.inr ((hmid v).1 hw), rfl⟩, rfl⟩
        · exact Or.inr ⟨_, Or.inr ⟨v, (congrArg (· ∈ Z) (hκν v)).mp hw, rfl⟩, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨_, ⟨v, hv | hv, rfl⟩ | ⟨v, hv, rfl⟩, rfl⟩)
    · exact image_mono subset_union_right hu
    · exact (hKm v hv).symm ▸ image_mono subset_union_left hv
    · exact image_mono subset_union_right ((hmid v).2 hv)
    · exact (hκν v).symm ▸ image_mono subset_union_right hv

end FurtherNotions.PointAction

end
