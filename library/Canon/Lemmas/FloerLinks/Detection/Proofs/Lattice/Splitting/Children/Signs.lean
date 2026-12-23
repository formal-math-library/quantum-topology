/-
The sign of a child next to faces of one sign.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.KeptFaces
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitFaces
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRegions
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model

/-!
# The sign of a child next to faces of one sign

Let a layout be split by a slab and let a point lie on the rounding of a new region off the slab.
If all faces of its new sector near it have one sign, so have the old faces near it, and an added
face near it has the sign of the side of the slab.  So a value `T - λ H` has that sign there, when
`H` is the excess of the old indicator, `T` has the sign of the old faces and is small against
`λ H` where none is near, and `λ` has the sign of the side.

## Main results

* `FloerLinks.Lattice.Layout.isNegFace_split_iff`: the sign of an added face.
* `FloerLinks.Lattice.isPureAt_refined_of_split`: old faces have the sign of the new sector.
* `FloerLinks.Lattice.sub_mul_sign_of_isPureAt`: the value has that sign.
-/

noncomputable section

open Set Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {K : ℕ} {κ : ℝ}
  {y : Space} {b : Bool}

/-- Off the slab an added face is negative exactly above it. -/
theorem Layout.isNegFace_split_iff {v : Vertex} {a : Octant} {q : Plane}
    (ha : octantCube v a ∉ slab) (he : IsExposed (L.split M slab above).sheets v a q)
    (hne : ¬IsExposed (L.refined M).sheets v a q) :
    IsNegFace (L.split M slab above).sheets (L.split M slab above).neg v a q ↔
      above (octantCube v a) = true := by
  refine (and_iff_right he).trans ?_
  rw [Layout.split_neg_of_notMem hne]
  have hc := cubeOn_octantFace v a q
  have hd := (Layout.mem_split.1 he).resolve_left hne
  cases hs : a.side q <;> rw [hs] at hc <;> rw [hc] at hd ⊢
  · have ht : (octantFace v a q).cubeOn true ∈ slab := by simpa [ha] using hd
    simp [ht]
  · simp [ha]

/-- **The old faces near a point have the sign of the new sector.** -/
theorem isPureAt_refined_of_split (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w)
    (hstill : L.IsStillAt M slab (vertexNear K y))
    (h₀ : 0 < sectorValue K κ (L.split M slab above).sheets (vertexNear K y) (octantOf K y) y)
    (hpure : IsPureAt K κ (L.split M slab above) y b) :
    IsPureAt K κ (L.refined M) y b := by
  intro a q ha he hw hw'
  have hline := Layout.isExposed_refined_of_still (o := octantOf K y) (above := above) hstill
  rw [Layout.refined_sheets hM] at ha he hline
  obtain ⟨a', hs, heo, hen, hwa, hwa', hneg, hside⟩ :=
    exists_kept_face (neg := (L.refined M).neg) hM (hac _)
      (Layout.refined_sheets (L := L) hM ▸ Layout.subset_split)
      (fun s _ t t' ht ht' => (Layout.refined_keep (L := L) hM ht).1.trans
        (Layout.refined_keep hM ht').1.symm)
      hline h₀ ha he hw hw'
  rw [← hpure a' q hs hen hwa hwa', IsNegFace, IsNegFace, Layout.refined_sheets hM,
    and_iff_right he, and_iff_right hen, Layout.split_neg_of_mem, hneg, hside]
  rwa [Layout.refined_sheets hM]

/-- **The sign of `T - λ H` is that of the faces.**  At a point of the rounding of a new region off
the slab let `H` be the excess of the old indicator, let `λ` have the sign of the side of the slab
where `H` is positive, let `T` have the sign of the old faces where some are near and be smaller
than `|λ| H` where none is. -/
theorem sub_mul_sign_of_isPureAt (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w)
    (hstill : L.IsStillAt M slab (vertexNear K y))
    (hside : ∀ a b c, SameSector (L.refined M).sheets (vertexNear K y) c a →
      SameSector (L.refined M).sheets (vertexNear K y) c b →
        octantCube (vertexNear K y) c ∈ slab → octantCube (vertexNear K y) a ∉ slab →
          octantCube (vertexNear K y) b ∉ slab →
            above (octantCube (vertexNear K y) a) = above (octantCube (vertexNear K y) b))
    (hcube : cubeOf K y ∉ slab)
    (hu : sectorValue K κ (L.split M slab above).sheets (vertexNear K y) (octantOf K y) y =
      15 / 16)
    {T lam H : ℝ}
    (hH : H = sectorValue K κ (L.refined M).sheets (vertexNear K y) (octantOf K y) y - 15 / 16)
    (hlam : 0 < H → if above (cubeOf K y) = true then 0 < lam else lam < 0)
    (hsign : ∀ c, sectorValue K κ (L.refined M).sheets (vertexNear K y) (octantOf K y) y < 1 →
      IsPureAt K κ (L.refined M) y c → if c = true then T < 0 else 0 < T)
    (hsmall : sectorValue K κ (L.refined M).sheets (vertexNear K y) (octantOf K y) y = 1 →
      |T| < |lam| * H)
    (hpure : IsPureAt K κ (L.split M slab above) y b) :
    if b = true then T - lam * H < 0 else 0 < T - lam * H := by
  set v := vertexNear K y
  set o := octantOf K y
  set p := magnified K κ v y
  have h₀ : 0 < sectorFun (L.split M slab above).sheets v o p := by
    show 0 < sectorValue K κ _ v o y
    rw [hu]; norm_num
  have hold : sectorFun (L.refined M).sheets v o p < 1 → if b = true then T < 0 else 0 < T :=
    fun h => hsign b h (isPureAt_refined_of_split hM hac hstill h₀ hpure)
  have hle : sectorFun (L.split M slab above).sheets v o p ≤
      sectorFun (L.refined M).sheets v o p :=
    sectorFun_le_of_subset Layout.subset_split
  rcases hle.eq_or_lt with heq | hlt
  · -- only old faces are near, and the height vanishes
    have hH0 : H = 0 := by
      rw [hH]
      show sectorFun (L.refined M).sheets v o p - 15 / 16 = 0
      rw [← heq, sub_eq_zero]
      exact hu
    have := hold (heq ▸ (show sectorFun (L.split M slab above).sheets v o p < 1 by
      rw [show sectorFun (L.split M slab above).sheets v o p = 15 / 16 from hu]; norm_num))
    simpa only [hH0, mul_zero, sub_zero] using this
  · -- an added face is near, so the height is positive and the side of the slab decides
    have hH0 : 0 < H := by
      rw [hH]
      show 0 < sectorFun (L.refined M).sheets v o p - 15 / 16
      rw [← hu]
      exact sub_pos.2 hlt
    have hacr : IsAcuteAt (L.refined M).sheets v :=
      (hac _).refine hM (Layout.mem_refined hM)
    obtain ⟨a, q, hs, he, hne, hw, hw'⟩ :=
      exists_added_face_of_lt hacr Layout.subset_split h₀ hlt
    have hb : (above (cubeOf K y) = true) ↔ b = true := by
      rw [← hpure a q hs he hw hw', Layout.isNegFace_split_iff
        (fun h => hcube ((Layout.mem_slab_iff_of_sameRegion (SameSector.sameRegion hs)).1 h))
        he hne, Layout.above_eq_of_side hside hcube hs he hne]
      rfl
    have hl : if b = true then 0 < lam else lam < 0 := by
      have h := hlam hH0
      revert h hb
      cases above (cubeOf K y) <;> cases b <;> simp
    rcases lt_or_eq_of_le (sectorFun_le_one p : sectorFun (L.refined M).sheets v o p ≤ 1) with
      h1 | h1
    · have hT := hold h1
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT hl ⊢
      · nlinarith
      · nlinarith
    · have hs' := hsmall h1
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
      · rw [abs_of_neg hl] at hs'
        linarith [neg_abs_le T]
      · rw [abs_of_pos hl] at hs'
        linarith [le_abs_self T]

end FloerLinks.Lattice
