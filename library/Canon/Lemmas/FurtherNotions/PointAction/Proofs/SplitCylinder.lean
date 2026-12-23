/-
A gluing with a cylinder as a gluing with three cylinders.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SideTangles
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.StickPictures
import Canon.Lemmas.FurtherNotions.PointAction.GluingLeft
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.CylinderCollars

/-!
# A cylinder in three parts

The cylinder over a surface is cut into three cylinders.  Tangles close to its two ends go to the
first and to the third one, and everything in the middle keeps its place in the second one.  Flat
pictures of the strands of banded points which turn back between two neighbours do so in the
cylinder, too.

## Main results

* `FurtherNotions.PointAction.exists_threeCylinders`
* `FurtherNotions.PointAction.isolated_pictures`
-/

noncomputable section

open BordismB Function Set
open GilmerMasbaum
open WRT (BandedPoints)
open WRT.PointStateSpace (cylinderBox)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

open QuantumAction (cylinder) in
/-- **The cylinder in three parts.**  A gluing with a cylinder is a gluing with three of them, in
which the sets in the lowest and in the highest tenth go to the first and the third one, and those
in the middle keep their place in the second one. -/
theorem exists_threeCylinders (S : ExtendedSurface) :
    ∃ (β : ℝ → ℝ) (κ ν : (cylinder S).toBordismB.carrier → (cylinder S).toBordismB.carrier),
      StrictMono β ∧ Continuous ν ∧ Injective ν ∧
      (∀ w, ((cylinderDiffeomorph S.surface (ν w)).1 : ℝ) = β (cylinderDiffeomorph S.surface w).1 ∧
        (cylinderDiffeomorph S.surface (ν w)).2 = (cylinderDiffeomorph S.surface w).2) ∧
      (∀ w, 9 / 10 < ((cylinderDiffeomorph S.surface w).1 : ℝ) → w ∈ range ν) ∧
      (∀ (P : BandedPoints S) (A : Set (cylinder S).toBordismB.carrier),
        P.IsTangle (cylinder S).toBordismB.inCollar A →
        (∀ w ∈ A, ((cylinderDiffeomorph S.surface w).1 : ℝ) < 1 / 10) →
          P.IsTangle (cylinder S).toBordismB.inCollar (κ ⁻¹' A)) ∧
      (∀ (P : BandedPoints S) (B : Set (cylinder S).toBordismB.carrier),
        P.IsTangle (cylinder S).toBordismB.outCollar B →
        (∀ w ∈ B, 9 / 10 < ((cylinderDiffeomorph S.surface w).1 : ℝ)) →
          P.IsTangle (cylinder S).toBordismB.outCollar (ν ⁻¹' B)) ∧
      ∀ {E : ExtendedSurface} {U X : ExtendedBordismB E S}
        {j₁ : U.toBordismB.carrier → X.toBordismB.carrier}
        {j₂ : (cylinder S).toBordismB.carrier → X.toBordismB.carrier},
        U.IsGluing (cylinder S) X j₁ j₂ →
        ∃ (X₁ X₂ : ExtendedBordismB E S) (i₁ : U.toBordismB.carrier → X₁.toBordismB.carrier)
          (i₂ : (cylinder S).toBordismB.carrier → X₁.toBordismB.carrier)
          (k₁ : X₁.toBordismB.carrier → X₂.toBordismB.carrier)
          (k₂ : (cylinder S).toBordismB.carrier → X₂.toBordismB.carrier)
          (l₁ : X₂.toBordismB.carrier → X.toBordismB.carrier)
          (l₂ : (cylinder S).toBordismB.carrier → X.toBordismB.carrier),
          U.IsGluing (cylinder S) X₁ i₁ i₂ ∧ X₁.IsGluing (cylinder S) X₂ k₁ k₂ ∧
          X₂.IsGluing (cylinder S) X l₁ l₂ ∧
          ∀ (L : Set U.toBordismB.carrier) (A Z B : Set (cylinder S).toBordismB.carrier),
            (∀ w ∈ A, ((cylinderDiffeomorph S.surface w).1 : ℝ) < 1 / 10) →
            (∀ w ∈ Z, ((cylinderDiffeomorph S.surface w).1 : ℝ) ∈ Icc (1 / 4) (3 / 4)) →
            (∀ w ∈ B, 9 / 10 < ((cylinderDiffeomorph S.surface w).1 : ℝ)) →
            l₁ '' (k₁ '' (i₁ '' L ∪ i₂ '' (κ ⁻¹' A)) ∪ k₂ '' Z) ∪ l₂ '' (ν ⁻¹' B) =
              j₁ '' L ∪ j₂ '' (Z ∪ (A ∪ B)) := by
  obtain ⟨α, β, κ, κ', ν, ν', -, -, -, hβ, hκ, hν, -, hνl, hκ'l, hκ', hν'l, hν', -⟩ :=
    exists_isGluing_cylinders S
  have hA : ∀ A : Set (cylinder S).toBordismB.carrier,
      (∀ w ∈ A, ((cylinderDiffeomorph S.surface w).1 : ℝ) < 1 / 10) → ∀ w ∈ A, w ∉ range κ' := by
    rintro A hA _ hw ⟨u, rfl⟩
    exact (hA _ hw).not_ge (hκ'l u)
  have hB : ∀ w, 9 / 10 < ((cylinderDiffeomorph S.surface w).1 : ℝ) → w ∉ range ν' := by
    rintro _ hw ⟨u, rfl⟩
    exact hw.not_ge (hν'l u)
  refine ⟨β, κ, ν, hβ, hν.1.continuous_right, hν.1.injective_right, hνl,
    fun w hw => (hν.1.range_union.ge (mem_univ w)).resolve_left (hB w hw),
    fun P A h h' => isTangle_preimage_inCollar P hκ.1 h (hA A h'),
    fun P B h h' => isTangle_preimage_outCollar P hν.1 h fun w hw => hB w (h' w hw), ?_⟩
  intro E U X j₁ j₂ hj
  obtain ⟨X₁, i₁, i₂, k, h1, h2, h3, h4⟩ := exists_isGluing_left hκ hj
  obtain ⟨X₂, k₁, k₂, l, h5, h6, h7, h8⟩ := exists_isGluing_left hν h2
  refine ⟨X₁, X₂, i₁, i₂, k₁, k₂, l, _, h1, h5, h6, fun L A Z B hAl hZl hBl => ?_⟩
  have e1 : l '' (k₁ '' (i₁ '' L)) = j₁ '' L := by rw [← image_comp, h7, ← image_comp, h3]
  have e2 : l '' (k₁ '' (i₂ '' (κ ⁻¹' A))) = j₂ '' A := by
    rw [← image_comp, h7, ← image_comp, h4, image_comp, image_preimage_eq_of_subset fun w hw =>
      (hκ.1.range_union.ge (mem_univ w)).resolve_right (hA A hAl w hw)]
  have e3 : l '' (k₂ '' Z) = j₂ '' Z := by
    rw [← image_comp, h8]
    exact image_congr fun w hw => by
      rw [comp_apply, comp_apply, hν' w (hZl w hw).2, hκ' w (hZl w hw).1]
  have e4 : ((j₂ ∘ κ') ∘ ν) '' (ν ⁻¹' B) = j₂ '' B := by
    rw [image_comp, image_preimage_eq_of_subset fun w hw =>
      (hν.1.range_union.ge (mem_univ w)).resolve_left (hB w (hBl w hw))]
    exact image_congr fun w hw => congrArg j₂ (hκ' w (by linarith [hBl w hw]))
  simp only [image_union, e1, e2, e3, e4]
  ac_rfl

/-- An embedding of the cylinder which takes all points near the upper end and keeps the points of
the surface changes the heights there by a function with values at inner heights. -/
theorem exists_height_eq {S : ClosedOrientedManifold 2} {β : ℝ → ℝ} (hβ : StrictMono β)
    {ν : (cylinder S).carrier → (cylinder S).carrier}
    (hν : ∀ w, ((cylinderDiffeomorph S (ν w)).1 : ℝ) = β (cylinderDiffeomorph S w).1) {b : ℝ}
    (hb : 0 ≤ b) (hr : ∀ w, b < ((cylinderDiffeomorph S w).1 : ℝ) → w ∈ range ν) (x : S.carrier)
    {c : ℝ} (hc : c ∈ Ioo b 1) : ∃ a ∈ Ioo (0 : ℝ) 1, β a = c := by
  have key : ∀ c ∈ Ioc b 1, ∃ a ∈ Icc (0 : ℝ) 1, β a = c := fun c hc => by
    have h1 := (cylinderDiffeomorph S).apply_symm_apply (⟨c, hb.trans hc.1.le, hc.2⟩, x)
    obtain ⟨w, hw⟩ := hr ((cylinderDiffeomorph S).symm (⟨c, hb.trans hc.1.le, hc.2⟩, x))
      (h1.symm ▸ hc.1)
    have h2 := hν w
    rw [hw, h1] at h2
    exact ⟨_, (cylinderDiffeomorph S w).1.2, h2.symm⟩
  obtain ⟨a, -, ha⟩ := key c (Ioo_subset_Ioc_self hc)
  obtain ⟨a₀, ha₀, h₀⟩ := key ((b + c) / 2) ⟨by linarith [hc.1], by linarith [hc.1, hc.2]⟩
  obtain ⟨a₁, ha₁, h₁⟩ := key 1 ⟨hc.1.trans hc.2, le_rfl⟩
  refine ⟨a, ⟨ha₀.1.trans_lt (hβ.lt_iff_lt.1 ?_), (hβ.lt_iff_lt.1 ?_).trans_le ha₁.2⟩, ha⟩
  · rw [h₀, ha]
    linarith [hc.1]
  · rw [h₁, ha]
    exact hc.2

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- Strands near the upper end of the cylinder which turn back between two neighbours do so after a
stretching of the heights, too. -/
theorem exists_preimage_box {β : ℝ → ℝ} (hβ : StrictMono β)
    {ν : (cylinder S.surface).carrier → (cylinder S.surface).carrier} (hνc : Continuous ν)
    (hνi : Injective ν)
    (hν : ∀ w,
      ((cylinderDiffeomorph S.surface (ν w)).1 : ℝ) = β (cylinderDiffeomorph S.surface w).1 ∧
        (cylinderDiffeomorph S.surface (ν w)).2 = (cylinderDiffeomorph S.surface w).2) {b : ℝ}
    (hb : 0 ≤ b) (hr : ∀ w, b < ((cylinderDiffeomorph S.surface w).1 : ℝ) → w ∈ range ν) {e : ℝ}
    (hbe : b < e) (he : e < 1) {L : Set (cylinder S.surface).carrier}
    (hL : ∀ w ∈ L, e < ((cylinderDiffeomorph S.surface w).1 : ℝ)) {i : Fin P.count}
    {k k' : Fin (P.colour i)} {c : ℝ} (hc : c < 1)
    (hconn : IsConnected (L ∩ cylinderBox P i k k' c))
    (hsep : ∃ O, IsOpen O ∧ L ∩ O = L ∩ cylinderBox P i k k' c) :
    ∃ a ∈ Ioo (0 : ℝ) 1, IsConnected (ν ⁻¹' L ∩ cylinderBox P i k k' a) ∧
      ∃ O, IsOpen O ∧ ν ⁻¹' L ∩ O = ν ⁻¹' L ∩ cylinderBox P i k k' a := by
  obtain ⟨a, ha, hβa⟩ := exists_height_eq hβ (fun w => (hν w).1) hb hr (P.interval i 0)
    (c := max c e) ⟨hbe.trans_le (le_max_right _ _), max_lt hc he⟩
  have hbox : ν ⁻¹' L ∩ cylinderBox P i k k' a = ν ⁻¹' (L ∩ cylinderBox P i k k' c) := by
    ext w
    constructor
    · rintro ⟨hw, hl, hs⟩
      refine ⟨hw, ?_, (hν w).2.symm ▸ hs⟩
      rw [(hν w).1]
      exact (le_max_left _ _).trans (hβa.symm.trans_le (hβ.monotone hl))
    · rintro ⟨hw, hl, hs⟩
      refine ⟨hw, hβ.le_iff_le.1 ?_, (hν w).2 ▸ hs⟩
      rw [hβa, ← (hν w).1]
      exact max_le hl (hL _ hw).le
  have hrange : L ∩ cylinderBox P i k k' c ⊆ range ν := fun w hw => hr w (hbe.trans (hL w hw.1))
  obtain ⟨O, hO, hLO⟩ := hsep
  refine ⟨a, ha, hbox.symm ▸ ⟨?_, ?_⟩, ν ⁻¹' O, hO.preimage hνc,
    (congrArg (ν ⁻¹' ·) hLO).trans hbox.symm⟩
  · obtain ⟨w, hw⟩ := hconn.nonempty
    obtain ⟨u, rfl⟩ := hrange hw
    exact ⟨u, hw⟩
  · refine (hνc.isClosedEmbedding hνi).isEmbedding.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset hrange]
    exact hconn.isPreconnected

/-- **Pictures which turn back in the cylinder.**  If the picture of one point is connected in the
column over two neighbouring strands and isolated there, then so is the union with the pictures of
the other points in the box of the cylinder over this column. -/
theorem isolated_pictures {θ : ℝ → ℝ} {κ : ℝ} (hθ : IsPictureLevels θ κ)
    {C : Fin P.count → Set (ℝ × ℝ)} (hC : ∀ l, C l ⊆ pictureWindow) {i : Fin P.count}
    {k k' : Fin (P.colour i)} {v : ℝ} (hv : v ∈ Ioo (-24 : ℝ) 24)
    (hconn : IsConnected (C i ∩ columnBox _ k k' v))
    (hsep : C i ∩ columnShare _ k k' v = C i ∩ columnBox _ k k' v) :
    IsConnected ((⋃ l, pictureChart P θ l '' C l) ∩ cylinderBox P i k k' (θ v)) ∧
      ∃ O, IsOpen O ∧ (⋃ l, pictureChart P θ l '' C l) ∩ O =
        (⋃ l, pictureChart P θ l '' C l) ∩ cylinderBox P i k k' (θ v) := by
  have hanti := hθ.bounds.2.2.1
  have hv' : v ∈ Icc (-24 : ℝ) 24 := Ioo_subset_Icc_self hv
  have hstrand : ∀ (r : Fin (P.colour i)) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      Skein.cableStrand _ r t ∈ Icc (-1 : ℝ) 1 := fun r t ht => Skein.cableStrand_mem_Icc r ht
  have hplace : ∀ (r : Fin (P.colour i)) t,
      strandPlace _ r t = 3 + 3 / 2 * Skein.cableStrand _ r t := fun _ _ => rfl
  -- the points of the pictures in the box
  have hbox : ∀ l, ∀ z ∈ C l, (pictureChart P θ l z ∈ cylinderBox P i k k' (θ v) ↔
      l = i ∧ z ∈ columnBox _ k k' v) := fun l z hz => by
    have hz' := hC l hz
    obtain ⟨h1, h2⟩ := pictureChart_coords (P := P) hθ l hz'.2
    rw [cylinderBox, mem_ofPred_eq, h1, h2]
    constructor
    · rintro ⟨h3, u, hu, h4⟩
      obtain ⟨rfl, rfl⟩ := P.interval_injective i l u ⟨(hstrand k (-1) (by norm_num)).1.trans hu.1,
        hu.2.trans (hstrand k' 1 (by norm_num)).2⟩ _ (window_arg_mem hz'.1) h4
      refine ⟨rfl, (hanti.le_iff_ge hv' hz'.2).1 h3, ?_, ?_⟩ <;> rw [hplace] <;>
        linarith [hu.1, hu.2]
    · rintro ⟨rfl, h3, h4⟩
      rw [hplace, hplace] at h4
      exact ⟨(hanti.le_iff_ge hv' hz'.2).2 h3, _, ⟨by linarith [h4.1], by linarith [h4.2]⟩, rfl⟩
  have hcolumn : (⋃ l, pictureChart P θ l '' C l) ∩ cylinderBox P i k k' (θ v) =
      pictureChart P θ i '' (C i ∩ columnBox _ k k' v) := by
    ext w
    constructor
    · rintro ⟨hw, hb⟩
      obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨rfl, h⟩ := (hbox l z hz).1 hb
      exact ⟨z, ⟨hz, h⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨mem_iUnion.2 ⟨i, z, hz, rfl⟩, (hbox i z hz).2 ⟨rfl, h⟩⟩
  refine ⟨hcolumn ▸ hconn.image _ ((contMDiffOn_pictureChart hθ i).continuousOn.mono
    (inter_subset_left.trans (hC i))), ?_⟩
  -- the other parts of the intervals
  let D : Fin P.count → Set ℝ := fun l =>
    {u ∈ Icc (-1 : ℝ) 1 | l = i → u ∉ Ioo (Skein.cableStrand _ k (-2)) (Skein.cableStrand _ k' 2)}
  have hD : ∀ l, IsCompact (D l) := fun l => by
    refine isCompact_Icc.inter_right (s := Icc (-1) 1) (t := {u : ℝ | l = i →
      u ∉ Ioo (Skein.cableStrand _ k (-2)) (Skein.cableStrand _ k' 2)}) ?_
    exact isClosed_imp isOpen_const isOpen_Ioo.isClosed_compl
  have hB : IsClosed (⋃ l, P.interval l '' D l) := isClosed_iUnion_of_finite fun l =>
    ((hD l).image_of_continuousOn ((P.contMDiffOn_interval l).continuousOn.mono
      fun u hu => hu.1)).isClosed
  refine ⟨{w | θ v < ((cylinderDiffeomorph S.surface w).1 : ℝ) ∧
    (cylinderDiffeomorph S.surface w).2 ∈ (⋃ l, P.interval l '' D l)ᶜ},
    (isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_fst.comp
      (cylinderDiffeomorph S.surface).continuous))).inter (hB.isOpen_compl.preimage
        (continuous_snd.comp (cylinderDiffeomorph S.surface).continuous)), ?_⟩
  rw [hcolumn, ← hsep]
  ext w
  constructor
  · rintro ⟨hw, h3, h4⟩
    obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.1 hw
    have hz' := hC l hz
    obtain ⟨h1, h2⟩ := pictureChart_coords (P := P) hθ l hz'.2
    rw [h1] at h3
    rw [h2] at h4
    obtain ⟨rfl, h5⟩ := Classical.not_imp.1 fun h =>
      h4 (mem_iUnion.2 ⟨l, _, ⟨window_arg_mem hz'.1, h⟩, rfl⟩)
    obtain ⟨h6, h7⟩ := not_not.1 h5
    refine ⟨z, ⟨hz, (hanti.lt_iff_gt hv' hz'.2).1 h3, ?_, ?_⟩, rfl⟩ <;> rw [hplace] <;> linarith
  · rintro ⟨z, ⟨hz, h3, h4⟩, rfl⟩
    have hz' := hC i hz
    obtain ⟨h1, h2⟩ := pictureChart_coords (P := P) hθ i hz'.2
    refine ⟨mem_iUnion.2 ⟨i, z, hz, rfl⟩, ?_, ?_⟩
    · rw [h1]
      exact hanti hz'.2 hv' h3
    · rw [h2]
      intro h
      obtain ⟨l, u, ⟨hu, hu'⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := P.interval_injective l i u hu _ (window_arg_mem hz'.1) e
      rw [hplace] at h4
      exact hu' rfl ⟨by linarith [h4.1], by linarith [h4.2, hplace k' 2]⟩

end FurtherNotions.PointAction

end
