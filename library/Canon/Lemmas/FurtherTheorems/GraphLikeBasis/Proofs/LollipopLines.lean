/-
The middle lines of a lollipop round the hole of an arch.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SectorLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Arch
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorDrawings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.GatedPicture
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PictureFraming

/-!
# Lollipops in the plane of an arch

A lower lollipop of the part of the cylinder which belongs to an arch lies in the plane of the arch,
and its middle lines are the lollipop reflected.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsLowerLollipop.exists_isCollaredFraming`
-/

open scoped Manifold ContDiff
open BordismB hiding cylinder
open Function GilmerMasbaum Set WRT
open Canon.BHMVPlanar (mirror netHeight petalStrand)
open FurtherNotions.QuantumAction (cylinder)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {S E : ExtendedSurface} {o : Manifold.Orientation (𝓡 2) F}
  {P : BandedPoints S} {i : Fin P.count} {ρ : F → ℝ} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} (A : Arch o P i ρ κ) {θ : ℝ → ℝ}

include A in
/-- The part of the strip over the banded point which belongs to an arch lies in the plane of the
arch, with levels which are those of the strip except near its upper edge. -/
theorem Arch.exists_levels (hθ : IsPictureLevels θ 1)
    (hl : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = A.level (v - 7)) :
    ∃ Y : ℝ → ℝ, Y '' Icc 9 24 = Icc 2 4 ∧ (∀ v ∈ Icc (1 / 2 : ℝ) 10, Y v = v - 7) ∧
      ∀ z ∈ pictureWindow, pictureChart P θ i z ∈ range A.left →
        A.outside (pictureChart P θ i z) = (A.plane (z.1, Y z.2), 0) := by
  obtain ⟨y, hy, hy', hy0, hyl, hp⟩ := A.exists_place
  obtain ⟨-, h24, hanti, -⟩ := hθ.bounds
  have hmid : ∀ v ∈ Icc (1 / 2 : ℝ) 10, y (θ v) = v - 7 := fun v hv => by
    rw [hl v ⟨by linarith [hv.1], by linarith [hv.2]⟩,
      hyl _ ⟨by linarith [hv.1], by linarith [hv.2]⟩]
  have hmono : MonotoneOn (y ∘ θ) (Icc 9 24) := fun v hv w hw h =>
    (strictAnti_of_deriv_neg hy').antitone (hanti.antitoneOn ⟨by linarith [hv.1], hv.2⟩
      ⟨by linarith [hw.1], hw.2⟩ h)
  have h9 : (y ∘ θ) 9 = 2 := by
    rw [comp_apply, hmid 9 (by norm_num)]
    norm_num
  have h24' : (y ∘ θ) 24 = 4 := by rw [comp_apply, h24, hy0]
  refine ⟨y ∘ θ, Subset.antisymm ?_ ?_, hmid, fun z hz hzA => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [← h9, ← h24']
    exact ⟨hmono (left_mem_Icc.2 (by norm_num)) hv hv.1,
      hmono hv (right_mem_Icc.2 (by norm_num)) hv.2⟩
  · rw [← h9, ← h24']
    exact intermediate_value_Icc (by norm_num)
      (hy.continuous.comp hθ.smooth.continuous).continuousOn
  · obtain ⟨h1, h2⟩ := pictureChart_coords hθ i (P := P) hz.2
    have ht := window_arg_mem hz.1
    have h3 : θ z.2 < A.level (-(11 / 2)) := by
      by_contra h
      exact (A.isDoorChart.stem _ ht _ h2).2 (by rw [h1]; exact not_lt.1 h) hzA
    rw [hp _ _ ht h2 (by
      rw [h1]
      exact h3.le.trans (A.isDoorChart.strictAnti (by norm_num)).le), h1]
    congr 3
    ring

/-- **The drawing of a lower lollipop in the plane.**  Turned to the levels of the plane it is the
lollipop reflected, below the rim. -/
theorem image_stripLines {Y : ℝ → ℝ} (hY : Y '' Icc 9 24 = Icc 2 4)
    (hY' : ∀ v ∈ Icc (1 / 2 : ℝ) 10, Y v = v - 7) {e m : ℕ} {T : Set (ℝ × ℝ)}
    (hT : ∀ p ∈ T, p.2 ∈ Icc (-2 : ℝ) 2) :
    (fun z : ℝ × ℝ => (z.1, Y z.2)) '' stripLines 0 m (lowerDrawing e T) =
      mirror 0 '' lowerSet e m T ∩ {p | p.2 ≤ 4} := by
  have h1 : ∀ q ∈ T ∪ ⋃ i, petalStrand ![e] 0 i, q.2 ∈ Icc (-2 : ℝ) 2 := by
    rintro q (hq | hq)
    · exact hT q hq
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      have h2 := (petalStrand_bounds hi).2.1
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have h2 : ∀ q ∈ T ∪ ⋃ i, petalStrand ![e] 0 i,
      ((mirror (netHeight 1) q).1, Y (mirror (netHeight 1) q).2) = mirror 0 q := fun q hq => by
    have h3 : (mirror (netHeight 1) q).2 = 7 - q.2 := by norm_num [mirror, netHeight]
    rw [h3, hY' _ ⟨by linarith [(h1 q hq).2], by linarith [(h1 q hq).1]⟩, mirror_zero]
    exact Prod.ext rfl (by ring)
  ext p
  constructor
  · rintro ⟨z, (⟨q, hq, rfl⟩ | ⟨-, r, -⟩) | ⟨hz, r, hr⟩, rfl⟩
    · dsimp only
      rw [h2 q hq, mirror_zero]
      exact ⟨⟨q, Or.inl hq, mirror_zero q⟩, by
        show -q.2 ≤ 4
        linarith [(h1 q hq).1]⟩
    · exact r.elim0
    · have h3 := hY.subset (mem_image_of_mem Y hz)
      refine ⟨mem_image_mirror.2 (Or.inr ⟨?_, r, hr⟩), h3.2⟩
      rw [mirror_zero]
      exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
  · rintro ⟨⟨q, hq | ⟨hq, r, hr⟩, rfl⟩, h4⟩
    · exact ⟨_, Or.inl (Or.inl ⟨q, hq, rfl⟩), h2 q hq⟩
    · rw [mirror_zero] at h4 ⊢
      obtain ⟨v, hv, hv'⟩ := hY.superset (⟨by linarith [hq.2], h4⟩ : -q.2 ∈ Icc (2 : ℝ) 4)
      exact ⟨(q.1, v), Or.inr ⟨hv, r, hr⟩, Prod.ext rfl hv'⟩

/-- **A lower lollipop in the plane of an arch.**  It consists of bands at level zero which run
along the collar of the cylinder, and their middle lines are the lollipop reflected, below the rim
of the plane. -/
theorem IsLowerLollipop.exists_isCollaredFraming (hP : P.count = 1) (hθ : IsPictureLevels θ 1)
    (hl : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = A.level (v - 7))
    {Ψ : (cylinder S).toBordismB.carrier → (cylinder S).toBordismB.carrier} (hΨ : Injective Ψ)
    (hΨθ : ∀ z ∈ pictureWindow, Ψ (pictureChart P θ i z) = pictureChart P stripLevel i z)
    (hg : A.inner.IsGluing A.outer (cylinder S) (Ψ ∘ A.left) (Ψ ∘ A.right))
    {c : Fin P.count → ℕ} {e m : ℕ} {T : Set (ℝ × ℝ)} (hT : ∀ p ∈ T, p.2 ∈ Icc (-2 : ℝ) 2)
    {W : Set A.inner.toBordismB.carrier}
    (hW : IsLowerLollipop P i c (Ψ ∘ A.left) (Ψ ∘ A.right) e m T W) :
    ∃ K, IsCollaredFraming (P.recolour (update c i m)) A.inner.toBordismB.inCollar W K ∧
      (fun w => A.outside (A.left w)) '' K =
        (A.plane '' (mirror 0 '' lowerSet e m T ∩ {p | p.2 ≤ 4})) ×ˢ {0} ∧
      ∀ w ∈ W, (A.outside (A.left w)).2 = 0 := by
  obtain ⟨Y, hY, hY', hA⟩ := A.exists_levels hθ hl
  obtain ⟨N, M, b, a, h, hset⟩ := hW.isDrawnTangle
  have hi : ∀ l, l = i := fun l => Fin.ext (by omega)
  have key : ∀ {B : Set A.inner.toBordismB.carrier} {L : Fin P.count → Set (ℝ × ℝ)},
      (Ψ ∘ A.left) '' B = ⋃ l, pictureChart P stripLevel l '' L l → L i ⊆ pictureWindow →
      (fun w => A.outside (A.left w)) '' B = (fun z => (A.plane (z.1, Y z.2), 0)) '' L i := by
    intro B L hB hL
    have h1 : ∀ z ∈ L i, ∀ w, Ψ (A.left w) = pictureChart P stripLevel i z →
        A.outside (A.left w) = (A.plane (z.1, Y z.2), 0) := fun z hz w hw => by
      have h2 : A.left w = pictureChart P θ i z := hΨ (hw.trans (hΨθ z (hL hz)).symm)
      rw [h2]
      exact hA z (hL hz) ⟨w, h2⟩
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨l, z, hz, hzw⟩ := mem_iUnion.1 (hB.subset (mem_image_of_mem _ hw))
      obtain rfl := hi l
      exact ⟨z, hz, (h1 z hz w hzw.symm).symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hB.superset (mem_iUnion.2 ⟨i, z, hz, rfl⟩)
      exact ⟨w, hw, h1 z hz w hwz⟩
  obtain ⟨K, -, h1, hK⟩ := hW.isDrawnTangle.exists_isCollaredFraming hg.1 hW.disjoint
  refine ⟨K, h1, (key hK ((h i).core_subset.trans (h i).subset_window)).trans ?_, fun w hw => ?_⟩
  · rw [update_self, ← image_stripLines hY hY' hT, prod_singleton, image_image, image_image]
  · obtain ⟨z, -, hz⟩ := (key hset (h i).subset_window).subset (mem_image_of_mem _ hw)
    exact congrArg Prod.snd hz.symm

end FurtherTheorems.GraphLikeBasis
