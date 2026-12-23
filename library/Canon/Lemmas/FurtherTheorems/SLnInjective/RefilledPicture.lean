/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BottomWord
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceBox
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanSlide
import Canon.Lemmas.FurtherTheorems.SLnInjective.FilledUnique
import Canon.Lemmas.FurtherTheorems.SLnInjective.Refilled

/-!
# The picture of a web over a whole face

Over a face with vertices at given places and a framed tangle above them, a web has one picture:
that of the vertices up to the distance `1/8` from the edges, and that of the tangle from there on.

## Main definitions

* `FurtherTheorems.SLnInjective.facePicture`: the picture.

## Main results

* `FurtherTheorems.SLnInjective.IsRefilled.hasPicture`, `isRefilled_of_hasPicture`: the webs with this
  picture are the webs with the vertices and the tangle over the face.
* `FurtherTheorems.SLnInjective.IsRefilled.exists_isotopic_of_class`: the tangle is replaced by another
  member of its class.
-/

open scoped Manifold ContDiff
open Set Skein Skein.WebPicture Skein.FramedWeb TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a c n : ℕ} {w : Fin 3 → List Bool} {P : List (ℝ × Bool)} {T : FramedTangleB a c}

/-- The picture over a face: vertices at the places of `P` below the distance `1/8` from the edges,
and the tangle `T` above it. -/
def facePicture (n : ℕ) (w : Fin 3 → List Bool) (P : List (ℝ × Bool)) (T : FramedTangleB a c) :
    Set (TangentPair (𝓡 3) Space) :=
  {y ∈ rowPicture n w P | y.1 0 < 1 / 8} ∪ shiftPair !₂[1 / 8, 3, 0] '' tanglePicture T

/-- Points can be moved back. -/
theorem bijective_shiftPair (s : Space) : Function.Bijective (shiftPair s) :=
  Function.bijective_iff_has_inverse.2 ⟨shiftPair (-s),
    fun _ => tangentPair_ext (add_neg_cancel_right _ _) rfl rfl,
    fun _ => tangentPair_ext (neg_add_cancel_right _ _) rfl rfl⟩

/-- The tangle begins at the distance `1/8` from the edges. -/
theorem le_of_mem_shiftPair_image {y : TangentPair (𝓡 3) Space}
    (h : y ∈ shiftPair !₂[1 / 8, 3, 0] '' tanglePicture T) : 1 / 8 ≤ y.1 0 := by
  obtain ⟨x, hx, rfl⟩ := h
  exact le_add_of_nonneg_left (nonneg_of_mem_tangleBox (tanglePicture_subset hx))

/-- The picture near the edges, if the tangle continues that of the vertices. -/
theorem mem_facePicture_iff (hT : IsOver n w P T) {y : TangentPair (𝓡 3) Space}
    (hy : y.1 0 < 3 / 16) : y ∈ facePicture n w P T ↔ y ∈ rowPicture n w P := by
  by_cases h8 : y.1 0 < 1 / 8
  · exact ⟨fun h => h.elim And.left fun h => absurd (le_of_mem_shiftPair_image h) h8.not_ge,
      fun h => Or.inl ⟨h, h8⟩⟩
  · obtain ⟨x, rfl⟩ := (bijective_shiftPair !₂[1 / 8, 3, 0]).2 y
    have h0 : (shiftPair !₂[1 / 8, 3, 0] x).1 0 = x.1 0 + 1 / 8 := rfl
    rw [h0] at hy h8
    have h1 := hT x (by linarith)
    rw [and_iff_right (by linarith), ← (bijective_shiftPair _).1.mem_set_image] at h1
    exact (or_iff_right fun h => h8 h.2).trans h1

/-- The vertices are at the distance `1/16` from the edges. -/
theorem eq_of_mem_rowVertices {p : Space} (h : p ∈ rowVertices P) : p 0 = 1 / 16 := by
  obtain ⟨a, -, rfl⟩ := h
  rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {W : FramedWeb (𝓡∂ 2) S n}

/-- A picture over two regions is a picture over both. -/
theorem hasPicture_union {φ : Space → S × ℝ} {B B' V : Set Space}
    {A : Set (TangentPair (𝓡 3) Space)} (h : W.HasPicture φ B A V fun _ => ∅)
    (h' : W.HasPicture φ B' A V fun _ => ∅) : W.HasPicture φ (B ∪ B') A V fun _ => ∅ := by
  have key : ∀ {Y : Set (S × ℝ)} {Z : Set Space}, Y ∩ φ '' B = φ '' (Z ∩ B) →
      Y ∩ φ '' B' = φ '' (Z ∩ B') → Y ∩ φ '' (B ∪ B') = φ '' (Z ∩ (B ∪ B')) := fun h h' => by
    rw [image_union, inter_union_distrib_left, inter_union_distrib_left, image_union, h, h']
  refine ⟨?_, key h.2.1 h'.2.1, fun k => key (h.2.2 k) (h'.2.2 k)⟩
  have h1 : (pairsOver (φ '' (B ∪ B')) : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))) =
      pairsOver (φ '' B) ∪ pairsOver (φ '' B') := by
    rw [image_union]
    rfl
  rw [h1, inter_union_distrib_left, h.1, h'.1, ← image_union, ← inter_union_distrib_left]
  rfl

/-- The picture over a face consists of that below the distance `1/8` and that above it. -/
theorem hasPicture_facePicture {φ : Space → S × ℝ}
    (hb : W.HasPicture φ {p | p 0 ∈ Ioo (0 : ℝ) (1 / 8)} (rowPicture n w P) (rowVertices P)
      fun _ => ∅)
    (ha : W.HasPicture φ {p | 1 / 8 ≤ p 0} (shiftPair !₂[1 / 8, 3, 0] '' tanglePicture T) ∅
      fun _ => ∅) :
    W.HasPicture φ {p | 0 < p 0} (facePicture n w P T) (rowVertices P) fun _ => ∅ := by
  have e : {p : Space | 0 < p 0} = {p | p 0 ∈ Ioo (0 : ℝ) (1 / 8)} ∪ {p | 1 / 8 ≤ p 0} := by
    ext p
    show 0 < p 0 ↔ (0 < p 0 ∧ p 0 < 1 / 8) ∨ 1 / 8 ≤ p 0
    rcases lt_or_ge (p 0) (1 / 8) with h | h
    · exact ⟨fun hp => Or.inl ⟨hp, h⟩, fun hp => hp.elim And.left fun h' => by linarith⟩
    · exact ⟨fun _ => Or.inr h, fun _ => by linarith⟩
  rw [e]
  refine hasPicture_union (hasPicture_congr hb ?_ rfl) (hasPicture_congr ha ?_ ?_)
  · ext y
    refine and_congr_left fun hy => ⟨fun h => Or.inl ⟨h, hy.2⟩, fun h => ?_⟩
    exact (h.resolve_right fun h => (le_of_mem_shiftPair_image h).not_gt hy.2).1
  · ext y
    exact and_congr_left fun hy => ⟨Or.inr, fun h => h.resolve_left fun h => not_lt.2 hy h.2⟩
  · rw [empty_inter, eq_comm, eq_empty_iff_forall_notMem]
    rintro p ⟨hp, hp'⟩
    have h1 : 1 / 8 ≤ p 0 := hp'
    rw [eq_of_mem_rowVertices hp] at h1
    norm_num at h1

variable {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S}

/-- The part of a web above the bottom of a face, in the coordinates of the box and in those of the
face. -/
theorem IsFaceCharts.hasPicture_boxChart_iff (hk : IsFaceCharts o lam κ) {f : F} {ε : Fin 3 → ℝ}
    {A : Set (TangentPair (𝓡 3) Space)} :
    W.HasPicture (boxChart (κ f) ε) {q | 0 ≤ q 0} A ∅ (fun _ => ∅) ↔
      W.HasPicture (thickChart (κ f) ε) {p | 1 / 8 ≤ p 0} (shiftPair !₂[1 / 8, 3, 0] '' A) ∅
        fun _ => ∅ := by
  have h1 : tangentPairMap (boxChart (κ f) ε) '' (A ∩ pairsOver {q | 0 ≤ q 0}) =
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ f) ε) ''
        (shiftPair !₂[1 / 8, 3, 0] '' A ∩ pairsOver {p | 1 / 8 ≤ p 0}) := by
    have h2 : ∀ y : TangentPair (𝓡 3) Space, 0 ≤ y.1 0 →
        tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (boxChart (κ f) ε) y =
          tangentPairMap (thickChart (κ f) ε) (shiftPair !₂[1 / 8, 3, 0] y) := fun y hy => by
      refine (hk.tangentPairMap_boxChart f ε hy _ _).trans (congrArg _ (tangentPair_ext ?_ rfl rfl))
      ext i
      fin_cases i <;> simp
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
      exact ⟨_, ⟨mem_image_of_mem _ hy, (le_add_of_nonneg_left hy0 : (1 / 8 : ℝ) ≤ y.1 0 + 1 / 8)⟩,
        (h2 y hy0).symm⟩
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hy0⟩, rfl⟩
      have hy0' : 0 ≤ y.1 0 := nonneg_of_le_add_left (show (1 / 8 : ℝ) ≤ y.1 0 + 1 / 8 from hy0)
      exact ⟨y, ⟨hy, hy0'⟩, h2 y hy0'⟩
  simp only [HasPicture, h1, image_boxChart, empty_inter, image_empty]

variable [DecidableEq F] {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool}
  {x : ∀ f, FaceTangle n (portWord (w f))} {f : F}

/-- The part of the web above the vertices. -/
theorem IsRefilled.hasPicture_above (hk : IsFaceCharts o lam κ)
    (h : IsRefilled lam κ ε w x f P T W) :
    W.HasPicture (thickChart (κ f) (ε f)) {p | 1 / 8 ≤ p 0}
      (shiftPair !₂[1 / 8, 3, 0] '' tanglePicture T) ∅ fun _ => ∅ :=
  hk.hasPicture_boxChart_iff.1
    (h.plugged.hasPicture (fun _ hq => nonneg_of_mem_tangleBox hq) h.inside)

omit [DecidableEq F] in
/-- Pictures over different regions agree where both are given. -/
theorem IsFaceCharts.mem_of_hasPicture (hk : IsFaceCharts o lam κ) {ε : Fin 3 → ℝ}
    {B B' V V' : Set Space} {A A' : Set (TangentPair (𝓡 3) Space)}
    (h : W.HasPicture (thickChart (κ f) ε) B A V fun _ => ∅)
    (h' : W.HasPicture (thickChart (κ f) ε) B' A' V' fun _ => ∅) (hB' : ∀ p ∈ B', 0 < p 0)
    {y : TangentPair (𝓡 3) Space} (hy : y ∈ A) (hyB : y.1 ∈ B) (hyB' : y.1 ∈ B') : y ∈ A' := by
  obtain ⟨y', hy', he⟩ := h'.1.subset ⟨(h.1.superset ⟨y, ⟨hy, hyB⟩, rfl⟩).1,
    mem_image_of_mem (thickChart (κ f) ε) hyB'⟩
  exact hk.eq_of_tangentPairMap_eq (hB' _ hy'.2) (hB' _ hyB') he ▸ hy'.1

/-- The tangle continues the picture of the vertices. -/
theorem IsRefilled.isOver (hk : IsFaceCharts o lam κ) (h : IsRefilled lam κ ε w x f P T W) :
    IsOver n (w f) P T := by
  intro y hy
  have h0 : (shiftPair !₂[1 / 8, 3, 0] y).1 0 = y.1 0 + 1 / 8 := rfl
  rw [← (bijective_shiftPair !₂[1 / 8, 3, 0]).1.mem_set_image]
  constructor
  · intro hyT
    have hy0 := le_of_mem_shiftPair_image hyT
    exact ⟨by linarith, hk.mem_of_hasPicture (h.hasPicture_above hk) h.bottom (fun p hp => hp.1)
      hyT hy0 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hy0, hyP⟩
    exact hk.mem_of_hasPicture h.bottom (h.hasPicture_above hk)
      (fun p hp => (by norm_num : (0 : ℝ) < 1 / 8).trans_le hp) hyP ⟨by linarith, by linarith⟩
      (show 1 / 8 ≤ (shiftPair !₂[1 / 8, 3, 0] y).1 0 by linarith)

/-- **The picture over the whole face.** -/
theorem IsRefilled.hasPicture (hk : IsFaceCharts o lam κ) (h : IsRefilled lam κ ε w x f P T W) :
    W.HasPicture (thickChart (κ f) (ε f)) {p | 0 < p 0} (facePicture n (w f) P T) (rowVertices P)
      fun _ => ∅ :=
  hasPicture_facePicture (h.bottom.mono (fun p hp q hq => hk.injOn_thickChart f (ε f) hp.1 hq.1)
    fun p hp => ⟨hp.1, hp.2.trans (by norm_num)⟩) (h.hasPicture_above hk)

/-- **Webs with a given picture over the whole face.** -/
theorem isRefilled_of_hasPicture (hk : IsFaceCharts o lam κ) (hT : IsPlain T)
    (hPT : IsOver n (w f) P T) {y : FaceTangle n (portWord (w f))} {W₀ : FramedWeb (𝓡∂ 2) S n}
    (hy : IsFilled lam κ ε w (Function.update x f y) W₀)
    (hW₀ : AgreeOutside (thickChart (κ f) (ε f) '' {p | 1 / 32 < p 0}) W₀ W)
    (h : W.HasPicture (thickChart (κ f) (ε f)) {p | 0 < p 0} (facePicture n (w f) P T)
      (rowVertices P) fun _ => ∅) : IsRefilled lam κ ε w x f P T W := by
  have hinj : InjOn (thickChart (κ f) (ε f)) {p | 0 < p 0} := fun p hp q hq =>
    hk.injOn_thickChart f (ε f) hp hq
  have h1 : W.HasPicture (thickChart (κ f) (ε f)) {p | 1 / 8 ≤ p 0}
      (shiftPair !₂[1 / 8, 3, 0] '' tanglePicture T) ∅ fun _ => ∅ := by
    refine hasPicture_congr (h.mono hinj fun p hp => ?_) ?_ ?_
    · exact (by norm_num : (0 : ℝ) < 1 / 8).trans_le hp
    · ext y
      refine and_congr_left fun hy => ⟨fun h => h.resolve_left fun h => ?_, Or.inr⟩
      exact absurd h.2 (not_lt.2 hy)
    · rw [empty_inter, eq_empty_iff_forall_notMem]
      rintro p ⟨hp, hp'⟩
      have h1 : 1 / 8 ≤ p 0 := hp'
      rw [eq_of_mem_rowVertices hp] at h1
      norm_num at h1
  obtain ⟨h2, h3⟩ := isPlugged_of_hasPicture (hk.injective_boxChart f (ε f))
    (fun _ hq => nonneg_of_mem_tangleBox hq) (hk.hasPicture_boxChart_iff.2 h1)
  refine ⟨⟨y, W₀, hy, hW₀⟩, hasPicture_congr (h.mono hinj fun p hp => hp.1) ?_ rfl, hT, h2, h3⟩
  ext y
  exact and_congr_left fun hy => mem_facePicture_iff hPT hy.2

variable {a' c' : ℕ} {T' : FramedTangleB a' c'}

/-- A web that differs only above the bottom of the face, where it is another framed tangle over the
same vertices. -/
theorem IsRefilled.of_agreeOutside (hk : IsFaceCharts o lam κ)
    (h : IsRefilled lam κ ε w x f P T W) {W' : FramedWeb (𝓡∂ 2) S n}
    (hW' : AgreeOutside (boxChart (κ f) (ε f) '' {q | 0 ≤ q 0}) W W') (hT' : IsPlain T')
    (hp : IsPlugged (boxChart (κ f) (ε f)) T' W')
    (hr : ∀ q, 0 ≤ q 0 → boxChart (κ f) (ε f) q ∈ W'.carrier → q ∈ tangleBox T'.width T'.height)
    (hPT' : IsOver n (w f) P T') : IsRefilled lam κ ε w x f P T' W' := by
  obtain ⟨y, W₀, hy, hW₀⟩ := h.outside
  rw [image_boxChart] at hW'
  have h5 := agreeOutside_mono hW' (image_mono fun p (hp : 1 / 8 ≤ p 0) =>
    (show (1 : ℝ) / 32 < p 0 by linarith))
  refine isRefilled_of_hasPicture hk hT' hPT' hy
    ⟨hW₀.1.trans h5.1, hW₀.2.1.trans h5.2.1, fun k => (hW₀.2.2 k).trans (h5.2.2 k)⟩
    (hasPicture_facePicture (hasPicture_of_agreeOutside (h.bottom.mono ?_ ?_) hW' ?_)
      (hk.hasPicture_boxChart_iff.1 (hp.hasPicture (fun _ hq => nonneg_of_mem_tangleBox hq) hr)))
  · exact fun p hp q hq => hk.injOn_thickChart f (ε f) hp.1 hq.1
  · exact fun p hp => ⟨hp.1, hp.2.trans (by norm_num)⟩
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have hq' : 1 / 8 ≤ q 0 := hq
    rw [hk.injOn_thickChart f (ε f) (show 0 < q 0 by linarith) hp.1 he] at hq'
    exact hq'.not_gt hp.2

/-- **The tangle may be replaced by another member of its class.** -/
theorem IsRefilled.exists_isotopic_of_class [T2Space S] (hk : IsFaceCharts o lam κ)
    (h : IsRefilled lam κ ε w x f P T W) {v : List Bool} {g : FT.of v ⟶ FT.of []}
    (hg : FT.IsMember g T) (hT' : IsPlain T') (hg' : FT.IsMember g T')
    (hPT' : IsOver n (w f) P T') :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ IsRefilled lam κ ε w x f P T' W' := by
  have hends : ∀ x : ℝ, (x, 0, 0) ∈ T.carrier ↔ (x, 0, 0) ∈ T'.carrier := fun x => by
    rw [mem_carrier_iff_mem_tanglePicture, mem_carrier_iff_mem_tanglePicture]
    refine exists_congr fun y => and_congr_left fun hy => ?_
    have hy0 : y.1 0 < 1 / 16 := by
      rw [hy]
      exact (by norm_num : (0 : ℝ) < 1 / 16)
    exact (h.isOver hk y hy0).trans (hPT' y hy0).symm
  obtain ⟨W', h1, h2, h3, -, h4⟩ := h.plugged.exists_isotopic_of_class
    (hk.isOrientedBall_boxChart f (ε f)) (hk.injective_boxChart f (ε f)) h.plain hT' hg hg' hends
    h.inside
  exact ⟨W', h1, h.of_agreeOutside hk h4 hT' h2 h3 hPT'⟩

end FurtherTheorems.SLnInjective
