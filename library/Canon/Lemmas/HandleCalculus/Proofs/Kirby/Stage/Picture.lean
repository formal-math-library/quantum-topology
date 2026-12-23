/-
The walls of the left column and their ball picture.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Picture.Model
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery

/-!
# The picture of the left column

The walls of the left column are a family of spheres, collared by the angles of their fans.  Off
them the column level is the three-sphere less two balls for each: over the strip of a row it
looks like the level over that hole alone, whose picture is transplanted, and outside the strips
the map of surgery is inverted.

## Main results

* `HandleCalculus.Calculus.exists_column_family`
-/

noncomputable section

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open HandleCalculus.HollowCut (bump cutFun IsCutData)

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {k : ℕ}

/-- The open strip of a row. -/
def rowStrip (l : Fin k) : Set ℂ :=
  {w | w.re < -(1 / 16) ∧ |w.im - rowHeight k l| < rowGap k / 3}

/-- The open strip is open. -/
theorem isOpen_rowStrip (l : Fin k) : IsOpen (rowStrip l) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const)

/-- The closed strip is closed. -/
theorem isClosed_rowBand (l : Fin k) : IsClosed (rowBand l) :=
  (isClosed_le Complex.continuous_re continuous_const).inter
    (isClosed_le (Complex.continuous_im.sub continuous_const).abs continuous_const)

/-- The closed strip lies in the open one. -/
theorem rowBand_subset_rowStrip (l : Fin k) : rowBand l ⊆ rowStrip l := fun _ hw =>
  ⟨by linarith [hw.1], by linarith [hw.2, (rowGap_mem k).1]⟩

/-- The open strips are disjoint. -/
theorem eq_of_mem_rowStrip {l l' : Fin k} {w : ℂ} (h : w ∈ rowStrip l) (h' : w ∈ rowStrip l') :
    l = l' := by
  by_contra hne
  have h1 := rowGap_le_abs_sub hne
  have h2 := abs_sub_le (rowHeight k l) w.im (rowHeight k l')
  rw [abs_sub_comm (rowHeight k l) w.im] at h2
  linarith [h.2, h'.2, (rowGap_mem k).1]

/-- Over the open strip of a row the cut is that of its hole alone. -/
theorem columnCut_eq_of_mem_rowStrip {l : Fin k} {p : E4} (hp : secondCoord p ∈ rowStrip l) :
    columnCut k (rowCentre k) p = columnCut k (fun _ : Fin 1 => rowCentre k l) p := by
  rw [columnCut_eq, columnCut_eq, planarCut, planarCut, Fin.sum_univ_one,
    Finset.sum_eq_single l (fun l' _ hl' => ?_) (by simp)]
  refine HollowCut.bump_eq_zero (pow_le_pow_left₀ (holeRadius_mem k).1.le ?_ 2)
  have h1 := rowGap_le_abs_sub hl'
  have h2 := abs_sub_le (rowHeight k l') (secondCoord p).im (rowHeight k l)
  rw [abs_sub_comm (rowHeight k l') (secondCoord p).im] at h2
  have h3 := Complex.abs_im_le_norm (secondCoord p - rowCentre k l')
  have h4 : (secondCoord p - rowCentre k l').im = (secondCoord p).im - rowHeight k l' := rfl
  have h8 : holeRadius k = rowGap k / 8 := rfl
  rw [h4] at h3
  linarith [hp.2, (rowGap_mem k).1]

variable {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4}

/-- Over the open strip of a row the column level is the level over that hole. -/
theorem exists_rowLift (l : Fin k)
    (hj : IsLevelCopy (columnNode k (rowCentre k)) (Manifold.Orientation.euclidean 4) Y j)
    {Y₁ : ClosedOrientedManifold 3} {j₁ : Y₁.carrier → E4}
    (hj₁ : IsLevelCopy (columnNode k fun _ : Fin 1 => rowCentre k l)
      (Manifold.Orientation.euclidean 4) Y₁ j₁) :
    ∃ L : Y.carrier → Y₁.carrier, ∀ y, secondCoord (j y) ∈ rowStrip l →
      j₁ (L y) = j y ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ L y := by
  obtain ⟨v⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨y₁, -⟩ : (rowFan l).point ((v : E3), 0) ∈ range j₁ :=
    hj₁.2.2.1.symm ▸ Fan.columnCut_point (rowFan_isValid_single l) v (mem_univ _)
  have : Nonempty Y₁.carrier := ⟨y₁⟩
  have hN₁ : (columnNode k fun _ : Fin 1 => rowCentre k l).IsRegular :=
    isRegular_cut (isCutData_rowSingle l)
  set V : Set Y.carrier := {y | secondCoord (j y) ∈ rowStrip l}
  have hV : IsOpen V := (isOpen_rowStrip l).preimage
    (Kirby.Straightening.continuous_secondCoord'.comp hj.1.continuous)
  have hmem : MapsTo j V (columnNode k fun _ : Fin 1 => rowCentre k l).level := fun y hy =>
    (columnCut_eq_of_mem_rowStrip hy).symm.trans (hj.2.2.1 ▸ mem_range_self y : j y ∈ _)
  have hs := hj₁.contMDiffOn_invFun hN₁ hj.1.contMDiffOn hmem
  refine ⟨invFun j₁ ∘ j, fun y hy => ⟨hj₁.apply_invFun (hmem hy), ?_⟩⟩
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [hV.mem_nhds hy] with z hz
    exact hs.contMDiffAt (hV.mem_nhds hz)
  · exact hj₁.bijective_mfderiv finrank_euclideanSpace_fin
      ((hs.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp))
      (eventually_of_mem (hV.mem_nhds hy) fun z hz => hj₁.apply_invFun (hmem hz))
      (hj.2.2.2.1 y)

variable {A : E4 ≃ₗᵢ[ℝ] E4} {ψ : SphereThree → Y.carrier} {σ : Fin k → ℝ × ℂ → Y.carrier}
  {α β m : ℝ → ℝ}

/-- The points of the sphere off all strips are points of the level, reached by the map of
surgery. -/
theorem IsColumnLevel.apply_of_notMem_rowBand (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m)
    {q : SphereThree}
    (hq : ∀ l : Fin k, (1 / 2 : ℝ) • secondCoord (A.symm q.1) ∉ rowBand l) :
    q ∉ (roundFramedLink h.circles).toLink.sphereImage ∧ j (ψ q) = (1 / 2 : ℝ) • A.symm q.1 ∧
      secondCoord (j (ψ q)) = (1 / 2 : ℝ) • secondCoord (A.symm q.1) := by
  have he := h.apply_eq_self (q := q) fun l => holeRadius_le_of_notMem_rowBand l (hq l)
  refine ⟨fun hm => ?_, he, by rw [he, secondCoord_half_smul]⟩
  obtain ⟨l, hl⟩ := (mem_sphereImage_roundFramedLink_iff h.circles q).1 hm
  refine hq l ?_
  rw [hl, unitCentre, smul_inv_smul₀ (by norm_num)]
  exact mem_rowBand_of_wall l rfl le_rfl

/-- **The picture of the column**: the pictures over the strips of the rows, and the inverse of
the map of surgery outside them. -/
theorem exists_stripPicture (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m) :
    ∃ (ι : Y.carrier → SphereThree) (e : Fin k → Bool → E3 → SphereThree),
      (∀ y ∈ (⋃ l, leftWall k j l)ᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι y) ∧
      InjOn ι (⋃ l, leftWall k j l)ᶜ ∧
      ι '' (⋃ l, leftWall k j l)ᶜ = (⋃ l, ⋃ b, e l b '' closedBall 0 (1 / 2))ᶜ ∧
      (∀ l b, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e l b) ∧ Injective (e l b)) ∧
      (∀ l l' b b', (l, b) ≠ (l', b') → Disjoint (range (e l b)) (range (e l' b'))) ∧
      (∀ (l : Fin k) (b : Bool) (v : S2) (r : ℝ) (y : Y.carrier), 1 / 2 < r →
        j y = (rowFan l).point ((v : E3), -faceSign b * (wallWidth k * Real.arctan (r - 1 / 2))) →
        ι y = e l b (r • (v : E3))) ∧
      ∃ q ∉ (roundFramedLink h.circles).toLink.sphereImage,
        ψ q ∈ (⋃ l, leftWall k j l)ᶜ ∧ ι ∘ ψ =ᶠ[𝓝 q] id := by
  classical
  choose Y₁ j₁ ι₁ e hj₁ hloc hinj himg hball hballd hband hiff hid hface using
    fun l : Fin k => exists_rowPicture l h.det_pos h.pole h.radial
  choose L hL using fun l : Fin k => exists_rowLift l h.isLevelCopy (hj₁ l)
  set U : Set SphereThree := (roundFramedLink h.circles).toLink.sphereImageᶜ
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  set w : Y.carrier → ℂ := fun y => secondCoord (j y)
  set η : SphereThree → ℂ := fun q => (1 / 2 : ℝ) • secondCoord (A.symm q.1)
  set ι : Y.carrier → SphereThree := fun y =>
    if hy : ∃ l : Fin k, w y ∈ rowBand l then ι₁ hy.choose (L hy.choose y) else invFunOn ψ U y
  -- outside the strips
  have hout : ∀ y, (∀ l : Fin k, w y ∉ rowBand l) →
      ∃ q, q ∈ U ∧ ψ q = y ∧ j y = (1 / 2 : ℝ) • A.symm q.1 ∧ η q = w y ∧ ι y = q := fun y hy => by
    obtain ⟨q, hq⟩ := exists_half_smul_of_level A
      (h.isLevelCopy.2.2.1 ▸ mem_range_self y : j y ∈ _)
      fun l => holeRadius_le_of_notMem_rowBand l (hy l)
    have hηw : η q = w y := by
      show _ = secondCoord (j y)
      rw [hq, secondCoord_half_smul]
    obtain ⟨hqU, hjq, -⟩ := h.apply_of_notMem_rowBand (q := q) fun l => by
      show η q ∉ _
      rw [hηw]
      exact hy l
    have hψ : ψ q = y := h.isLevelCopy.2.1.injective (hjq.trans hq.symm)
    refine ⟨q, hqU, hψ, hq, hηw, ?_⟩
    show dite _ _ _ = _
    rw [dif_neg (not_exists.2 hy), ← hψ]
    exact h.gluing.exterior_injective.leftInvOn_invFunOn hqU
  -- over a strip
  have hin : ∀ l y, w y ∈ rowStrip l → ι y = ι₁ l (L l y) := fun l y hy => by
    by_cases hb : ∃ l' : Fin k, w y ∈ rowBand l'
    · show dite _ _ _ = _
      rw [dif_pos hb,
        eq_of_mem_rowStrip (rowBand_subset_rowStrip _ hb.choose_spec) hy]
    · obtain ⟨q, -, -, hjq, hηw, hιq⟩ := hout y (not_exists.1 hb)
      rw [hιq, hid l (L l y) q ((hL l y hy).1.trans hjq) fun hm => hb ⟨l, hηw ▸ hm⟩]
  have hwall : ∀ l y, w y ∈ rowStrip l → y ∈ (⋃ l, leftWall k j l)ᶜ →
      L l y ∉ leftWall k (j₁ l) l := fun l y hy hC hm => hC (mem_iUnion.2 ⟨l, by
    obtain ⟨h1, h2⟩ := hm
    rw [(hL l y hy).1] at h1 h2
    exact ⟨h1, h2⟩⟩)
  have hwl : ∀ l y, y ∈ leftWall k j l → w y ∈ rowBand l := fun l y hy =>
    mem_rowBand_of_wall l hy.1 hy.2
  have hclass : ∀ y ∈ (⋃ l, leftWall k j l)ᶜ, ∀ l : Fin k,
      w y ∈ rowBand l ↔ η (ι y) ∈ rowBand l := by
    have key : ∀ y ∈ (⋃ l, leftWall k j l)ᶜ, ∀ l : Fin k, w y ∈ rowBand l → η (ι y) ∈ rowBand l :=
      fun y hy l hl => by
        have hs := rowBand_subset_rowStrip l hl
        rw [hin l y hs]
        exact (hiff l _ (hwall l y hs hy)).1 ((hL l y hs).1.symm ▸ hl)
    intro y hy l
    refine ⟨key y hy l, fun hl => ?_⟩
    by_cases hb : ∃ l' : Fin k, w y ∈ rowBand l'
    · obtain ⟨l', hl'⟩ := hb
      rw [eq_of_mem_rowStrip (rowBand_subset_rowStrip _ hl)
        (rowBand_subset_rowStrip _ (key y hy l' hl'))]
      exact hl'
    · obtain ⟨q, -, -, -, hηw, hιq⟩ := hout y (not_exists.1 hb)
      rwa [hιq, hηw] at hl
  have hsec : Continuous w :=
    Kirby.Straightening.continuous_secondCoord'.comp h.isLevelCopy.1.continuous
  have hO : IsOpen {y | ∀ l : Fin k, w y ∉ rowBand l} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun l => (isClosed_rowBand l).isOpen_compl.preimage hsec
  have hUo : IsOpen U :=
    ((roundFramedLink h.circles).toLink.isCompact_image.image
      Canon.contMDiff_toSphereThree.continuous).isClosed.isOpen_compl
  -- the base point
  have hN : ∀ l : Fin k, η SphereThree.northPole ∉ rowBand l := fun l hm => by
    have h1 : η SphereThree.northPole = (1 / 2 : ℝ) • (1 : ℂ) := by
      simp only [η, h.pole, Kirby.Straightening.secondCoord_join]
    rw [h1] at hm
    have h2 := hm.1
    simp at h2
    linarith
  obtain ⟨hNU, -, hNw⟩ := h.apply_of_notMem_rowBand hN
  have hNb : ∀ l : Fin k, w (ψ SphereThree.northPole) ∉ rowBand l := fun l => by
    show secondCoord (j _) ∉ _
    rw [hNw]
    exact hN l
  refine ⟨ι, e, fun y hy => ?_, fun a ha b hb hab => ?_, ?_, fun l b => hball l b,
    fun l l' b b' hne => ?_, fun l b v r y hr hy => ?_, SphereThree.northPole, hNU,
    fun hm => ?_, ?_⟩
  · -- local diffeomorphism
    by_cases hb : ∃ l : Fin k, w y ∈ rowBand l
    · obtain ⟨l, hl⟩ := hb
      have hs := rowBand_subset_rowStrip l hl
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp _ _ (hL l y hs).2 (hloc l _ (hwall l y hs hy))) ?_
      filter_upwards [((isOpen_rowStrip l).preimage hsec).mem_nhds hs] with z hz
      exact (hin l z hz).symm
    · obtain ⟨q, hqU, hψ, -, -, -⟩ := hout y (not_exists.1 hb)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hψ ▸ isLocalDiffeomorphAt_invFunOn hUo h.gluing.exterior_injective hqU
          (h.gluing.exterior_localDiffeomorph q hqU)) ?_
      filter_upwards [hO.mem_nhds (not_exists.1 hb)] with z hz
      show invFunOn ψ U z = dite _ _ _
      rw [dif_neg (not_exists.2 hz)]
  · -- injectivity
    by_cases hl : ∃ l : Fin k, w a ∈ rowBand l
    · obtain ⟨l, hl⟩ := hl
      have hs := rowBand_subset_rowStrip l hl
      have hs' := rowBand_subset_rowStrip l
        ((hclass b hb l).2 (hab ▸ (hclass a ha l).1 hl))
      rw [hin l a hs, hin l b hs'] at hab
      have he := hinj l (hwall l a hs ha) (hwall l b hs' hb) hab
      refine h.isLevelCopy.2.1.injective ?_
      rw [← (hL l a hs).1, ← (hL l b hs').1, he]
    · obtain ⟨q, -, hψ, -, -, hιq⟩ := hout a (not_exists.1 hl)
      obtain ⟨q', -, hψ', -, -, hιq'⟩ := hout b fun l hm =>
        hl ⟨l, (hclass a ha l).2 (hab ▸ (hclass b hb l).1 hm)⟩
      rw [← hψ, ← hψ', show q = q' from (hιq.symm.trans hab).trans hιq']
  · -- the image
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨y, hy, rfl⟩ hm
      obtain ⟨l, hm⟩ := mem_iUnion.1 hm
      obtain ⟨b, u, -, hu⟩ := mem_iUnion.1 hm
      have hl : w y ∈ rowBand l := (hclass y hy l).2 (hu ▸ hband l b u)
      have hs := rowBand_subset_rowStrip l hl
      have hnot : ι₁ l (L l y) ∈ (⋃ b, e l b '' closedBall 0 (1 / 2))ᶜ :=
        himg l ▸ mem_image_of_mem _ (hwall l y hs hy)
      exact hnot (hin l y hs ▸ hm)
    · by_cases hb : ∃ l : Fin k, η q ∈ rowBand l
      · obtain ⟨l, hl⟩ := hb
        obtain ⟨y₁, hy₁, rfl⟩ : q ∈ ι₁ l '' (leftWall k (j₁ l) l)ᶜ :=
          (himg l).symm ▸ fun hm => hq (mem_iUnion.2 ⟨l, hm⟩)
        have hw₁ : secondCoord (j₁ l y₁) ∈ rowBand l := (hiff l y₁ hy₁).2 hl
        obtain ⟨y, hy⟩ : j₁ l y₁ ∈ range j := by
          rw [h.isLevelCopy.2.2.1]
          exact (columnCut_eq_of_mem_rowStrip (rowBand_subset_rowStrip l hw₁)).trans
            ((hj₁ l).2.2.1 ▸ mem_range_self y₁ : j₁ l y₁ ∈ _)
        have hs : w y ∈ rowStrip l := by
          show secondCoord (j y) ∈ _
          rw [hy]
          exact rowBand_subset_rowStrip l hw₁
        refine ⟨y, fun hm => ?_, ?_⟩
        · obtain ⟨l', hm⟩ := mem_iUnion.1 hm
          obtain rfl := eq_of_mem_rowStrip (rowBand_subset_rowStrip l' (hwl l' y hm)) hs
          obtain ⟨h1, h2⟩ := hm
          rw [hy] at h1 h2
          exact hy₁ ⟨h1, h2⟩
        · rw [hin l y hs, (hj₁ l).2.1.injective ((hL l y hs).1.trans hy)]
      · obtain ⟨-, hjq, hwq⟩ := h.apply_of_notMem_rowBand (not_exists.1 hb)
        have hwb : ∀ l : Fin k, w (ψ q) ∉ rowBand l := fun l hm => hb ⟨l, by
          show (1 / 2 : ℝ) • secondCoord (A.symm q.1) ∈ _
          rw [← hwq]
          exact hm⟩
        refine ⟨ψ q, fun hm => ?_, ?_⟩
        · obtain ⟨l, hm⟩ := mem_iUnion.1 hm
          exact hwb l (hwl l _ hm)
        · obtain ⟨q', -, -, hjq', -, hιq⟩ := hout (ψ q) hwb
          rw [hιq]
          exact Subtype.ext (A.symm.injective
            (smul_right_injective E4 (by norm_num) (hjq'.symm.trans hjq)))
  · -- disjointness
    rcases eq_or_ne l l' with rfl | hl
    · have hb : b ≠ b' := fun h => hne (h ▸ rfl)
      cases b <;> cases b'
      exacts [absurd rfl hb, (hballd l).symm, hballd l, absurd rfl hb]
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨u', hu'⟩
      exact hl (eq_of_mem_rowStrip (rowBand_subset_rowStrip l (hband l b u))
        (rowBand_subset_rowStrip l' (hu' ▸ hband l' b' u')))
  · -- the faces
    have hθ : -faceSign b * (wallWidth k * Real.arctan (r - 1 / 2)) ∈ rowAngles k := by
      rw [← mul_assoc]
      refine mul_arctan_mem_rowAngles ?_ _
      rw [abs_mul, abs_of_pos (wallWidth_mem k).1]
      cases b <;> simp [faceSign]
    have hs : w y ∈ rowStrip l := by
      show secondCoord (j y) ∈ _
      rw [hy, Fan.point, Kirby.Straightening.secondCoord_join]
      exact rowBand_subset_rowStrip l
        (mem_rowBand l hθ (Fan.dist_mem (rowFan_isValid l) v hθ)).1
    rw [hin l y hs]
    exact hface l b v r _ hr ((hL l y hs).1.trans hy)
  · obtain ⟨l, hm⟩ := mem_iUnion.1 hm
    exact hNb l (hwl l _ hm)
  · -- near the base point
    filter_upwards [((h.gluing.exterior_localDiffeomorph _ hNU).contMDiffAt.continuousAt
      |>.eventually_mem (hO.mem_nhds hNb)), hUo.mem_nhds hNU] with q hq hqU
    show ι (ψ q) = q
    exact (dif_neg (not_exists.2 hq)).trans (h.gluing.exterior_injective.leftInvOn_invFunOn hqU)

/-- **The left column is a family of spheres with a ball picture**, the faces above the rows
chosen. -/
theorem exists_column_family (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m)
    (s : Fin k → Bool) :
    ∃ (W : Fin k → S2 × ℝ → Y.carrier) (ι : Y.carrier → SphereThree)
      (e : Fin k × Bool → E3 → SphereThree),
      IsSphereFamily W ∧ (∀ l, core (W l) = leftWall k j l) ∧
      (∀ l v t, (rowHeight k l < (secondCoord (j (W l (v, t)))).im ↔ 0 < faceSign (s l) * t)) ∧
      IsBallPicture Y.orientation W ι e := by
  have hN : (columnNode k (rowCentre k)).IsRegular := isRegular_cut h.cutData
  set a : Fin k → ℝ := fun l => -faceSign (s l) * wallWidth k with ha
  have ha' : ∀ l, |a l| = wallWidth k := fun l => by
    rw [ha, abs_mul, abs_of_pos (wallWidth_mem k).1]
    cases s l <;> simp [faceSign]
  have hΘ : ∀ l t, a l * Real.arctan t ∈ rowAngles k := fun l t =>
    mul_arctan_mem_rowAngles (ha' l).le t
  choose W hW hWj hWc using fun l : Fin k => Fan.exists_collar (rowFan_isValid l) hN h.isLevelCopy
    (a := a l) (abs_pos.1 ((ha' l).symm ▸ (wallWidth_mem k).1))
    ((ha' l).le.trans ((wallWidth_mem k).2.trans (by norm_num))) (hΘ l)
  have h0 : (0 : ℝ) ∈ rowAngles k := by
    constructor <;> linarith [(rowGap_mem k).1]
  have hcore : ∀ l, core (W l) = leftWall k j l := fun l => Set.ext fun y =>
    (hWc l y).trans (rowFan_core l h.cutData rfl (rowFan_isValid l) h0 h.isLevelCopy y).symm
  have hband : ∀ l v t, secondCoord (j (W l (v, t))) ∈ rowBand l ∧
      (rowHeight k l < (secondCoord (j (W l (v, t)))).im ↔ a l * Real.arctan t < 0) :=
    fun l v t => by
    rw [hWj, Fan.point, Kirby.Straightening.secondCoord_join]
    exact mem_rowBand l (hΘ l t) (Fan.dist_mem (rowFan_isValid l) v (hΘ l t))
  have hsign : ∀ l v t,
      (rowHeight k l < (secondCoord (j (W l (v, t)))).im ↔ 0 < faceSign (s l) * t) :=
    fun l v t => by
      rw [(hband l v t).2]
      have hw := (wallWidth_mem k).1
      have h1 : 0 < Real.arctan t ↔ 0 < t := by
        simp
      have h2 : Real.arctan t < 0 ↔ t < 0 := by
        simp
      cases hsl : s l <;>
        simp only [ha, hsl, faceSign, cond_true, cond_false, neg_neg, one_mul, neg_mul,
          neg_neg_iff_pos, Left.neg_pos_iff]
      · rw [← smul_eq_mul, smul_neg_iff_of_pos_left hw, h2]
      · rw [mul_pos_iff_of_pos_left hw, h1]
  obtain ⟨ι, e, hloc, hinj, himg, hball, hdisj, hface, q, hqU, hqC, hqev⟩ := exists_stripPicture h
  simp only [← hcore] at hloc hinj himg hqC
  set C := (⋃ l, core (W l))ᶜ
  have hCo : IsOpen C :=
    (isClosed_iUnion_of_finite fun l => (hW l).isCompact_core.isClosed).isOpen_compl
  set e' : Fin k × Bool → E3 → SphereThree := fun p => e p.1 (p.2 == s p.1)
  have he'd : Pairwise fun p p' => Disjoint (range (e' p)) (range (e' p')) := fun p p' hne =>
    hdisj _ _ _ _ fun he => hne (by
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      refine Prod.ext h1 ?_
      rw [h1] at h2
      revert h2
      cases p.2 <;> cases p'.2 <;> cases s p'.1 <;> simp)
  have himg' : ι '' C = (⋃ p, e' p '' closedBall 0 (1 / 2))ᶜ := by
    rw [himg, iUnion_prod']
    congr 1
    refine iUnion_congr fun l => ?_
    ext x
    simp only [mem_iUnion, e', Bool.exists_bool]
    cases s l <;> simp [or_comm]
  -- the complement is connected
  have hCc : IsPreconnected C := by
    have hc := isPreconnected_compl_closedBalls (e := e')
      (fun p => (hball _ _).1) (fun p => (hball _ _).2) he'd
    rw [← himg'] at hc
    have hf : IsOpenMap (C.domRestrict ι) := by
      intro V hV
      obtain ⟨V', hV', rfl⟩ := hV
      have : C.domRestrict ι '' (Subtype.val ⁻¹' V') = ι '' (C ∩ V') := by
        rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe]
      rw [this]
      exact isOpen_image_of_isLocalDiffeomorphAt (hCo.inter hV') fun x hx => hloc x hx.1
    have hp := hc.preimage_of_isOpenMap
      (hinj.injective) hf (by rw [range_domRestrict])
    rw [show C.domRestrict ι ⁻¹' (ι '' C) = univ from
      eq_univ_of_forall fun x => mem_image_of_mem ι x.2] at hp
    have := hp.image _ continuous_subtype_val.continuousOn
    rwa [image_univ, Subtype.range_coe] at this
  -- the orientation
  have hpres : ∀ x ∈ C,
      Canon.PreservesOrientationAt Y.orientation (Canon.ManifoldOrientation.sphere 3) ι x := by
    have : IsManifold (𝓡 3) 1 SphereThree := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold (𝓡 3) 1 Y.carrier := IsManifold.of_le (n := ∞) (by simp)
    have hU : IsClosed (roundFramedLink h.circles).toLink.sphereImage :=
      ((roundFramedLink h.circles).toLink.isCompact_image.image
        Canon.contMDiff_toSphereThree.continuous).isClosed
    have hbase := (h.gluing.preservesOrientationAt_exterior hqU hU).of_comp_right
      ((Canon.preservesOrientationAt_id q).congr hqev)
      ((hloc _ hqC).mdifferentiableAt (by simp))
      ((h.gluing.exterior_localDiffeomorph q hqU).mdifferentiableAt (by simp))
    exact fun x hx => Canon.PreservesOrientationAt.of_isPreconnected hCc
      (fun y hy => (hloc y hy).contMDiffAt.of_le (by simp))
      (fun y hy => Canon.bijective_differential (hloc y hy) (by simp)) hqC hbase hx
  refine ⟨W, ι, e', ⟨hW, fun l l' hl => disjoint_left.2 ?_, hCc⟩, hcore, hsign,
    hloc, hinj, hpres, fun p => (hball _ _).1, fun p => (hball _ _).2, he'd, himg',
    fun l b v r hr _ => hface l _ v r _ hr ?_⟩
  · rintro _ ⟨⟨v, t⟩, rfl⟩ ⟨⟨v', t'⟩, ht⟩
    exact hl (eq_of_mem_rowStrip (rowBand_subset_rowStrip l (hband l v t).1)
      (rowBand_subset_rowStrip l' (ht ▸ (hband l' v' t').1)))
  · rw [hWj]
    congr 2
    have hodd : ∀ x, Real.arctan (faceSign b * x) = faceSign b * Real.arctan x := fun x => by
      cases b <;> simp [faceSign]
    rw [ha, hodd]
    cases b <;> cases hsl : s l <;> simp [faceSign, hsl]

end HandleCalculus.Calculus

end
