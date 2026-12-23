/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EnlargedBox
import Canon.Lemmas.FurtherTheorems.SLnInjective.PluggedIsotopy
import Canon.Lemmas.Skein.SLnCounit.WallBox
import Canon.Lemmas.Skein.SLnCut.RelativePosition

/-!
# Tangles with all ends at the bottom, plugged into a web

In a coordinate ball in which a web is, above the bottom, a framed tangle without upper ends, this
tangle is replaced by any other member of its class with the same ends, in a box of any size.

## Main results

* `FurtherTheorems.SLnInjective.IsPlugged.mem_carrier_iff_of_nonneg`: the points of the web above the
  bottom.
* `FurtherTheorems.SLnInjective.IsPlugged.hasPicture`, `isPlugged_of_hasPicture`: the picture of the
  web above the bottom.
* `FurtherTheorems.SLnInjective.IsPlugged.exists_isotopic_of_class`: the theorem.
-/

open scoped Manifold ContDiff
open Set Function Skein TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Closed boxes of tangles grow with their width and height. -/
theorem closedBox_mono {w w' h h' : ℝ} (hw : w ≤ w') (hh : h ≤ h') :
    closedBox w h ⊆ closedBox w' h' := fun p hp => by
  rw [mem_closedBox] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans hw, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.trans hh⟩

/-- The box of a tangle is above the bottom. -/
theorem nonneg_of_mem_tangleBox {w h : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ tangleBox w h) :
    0 ≤ q 0 := by
  obtain ⟨p, hp, rfl⟩ := hq
  exact (mem_closedBox.1 hp).2.2.2.2.1

variable {a c : ℕ}

/-- The ends of a tangle without ends at the top are its points at the bottom. -/
theorem range_endPoint {T : TangleB a c} (hT : T.topWord = []) :
    range T.endPoint = {p | p ∈ T.carrier ∧ p.2 = 0} := by
  ext p
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨-, -, h1, h2⟩ := T.endPoint_mem_endLines e
    exact ⟨T.endPoint_mem_carrier e, Prod.ext h1 (h2.resolve_right (not_isTopEnd hT e))⟩
  · rintro ⟨hp | hp, h0⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      have ht' : t = 0 ∨ t = 1 := by
        by_contra hc
        rw [not_or] at hc
        obtain ⟨-, -, -, -, h5, -⟩ := T.arc_mem_openBox i t
          ⟨lt_of_le_of_ne ht.1 (Ne.symm hc.1), lt_of_le_of_ne ht.2 hc.2⟩
        exact h5.ne' (congrArg Prod.snd h0)
      rcases ht' with rfl | rfl
      exacts [⟨(i, false), rfl⟩, ⟨(i, true), rfl⟩]
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact absurd (congrArg Prod.snd h0) (T.circle_mem_openBox j t).2.2.2.2.1.ne'

variable {T : FramedTangleB a c}

/-- A framed tangle is in its closed box. -/
theorem mem_closedBox_of_mem_carrier {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    p ∈ closedBox T.width T.height := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact T.arc_mem_closedBox i ht
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact T.circle_mem_closedBox j t

/-- The picture of a framed tangle is in its box. -/
theorem tanglePicture_subset : tanglePicture T ⊆ pairsOver (tangleBox T.width T.height) := by
  rintro _ ⟨p, v, f, hv, -, b, r, -, rfl⟩
  exact mem_image_of_mem _
    (mem_closedBox_of_mem_carrier (T.toTangleB.mem_carrier_iff_exists.2 ⟨v, hv⟩))

/-- The points of a framed tangle are the points of its picture. -/
theorem mem_carrier_iff_mem_tanglePicture {p : ℝ × ℝ × ℝ} :
    p ∈ T.carrier ↔ ∃ x ∈ tanglePicture T, x.1 = boxCoord p := by
  constructor
  · intro hp
    obtain ⟨v, f, hv, hf⟩ : ∃ v f, (p, v) ∈ T.orientedCarrier ∧ (p, f) ∈ T.framing := by
      rcases hp with hp | hp
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, _, T.toTangleB.mem_orientedCarrier_arc i ht one_pos, T.mem_framing_arc i ht⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, _, T.toTangleB.mem_orientedCarrier_circle j t one_pos, T.mem_framing_circle j t⟩
    exact ⟨_, ⟨p, v, f, hv, hf, 1, 0, one_pos, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, v, f, hv, -, b, r, -, rfl⟩, h⟩
    obtain rfl := boxCoord.injective h
    exact T.toTangleB.mem_carrier_iff_exists.2 ⟨v, hv⟩

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {W : FramedWeb I S n} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- The points of a web in the box of a tangle which is plugged in are those of the tangle. -/
theorem IsPlugged.mem_carrier_iff (hφ : Injective φ) (h : IsPlugged φ T W) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ closedBox T.width T.height) : φ (boxCoord p) ∈ W.carrier ↔ p ∈ T.carrier := by
  rw [mem_carrier_iff_mem_tanglePicture]
  constructor
  · rintro ⟨y, hy, hyp⟩
    obtain ⟨x, hx, rfl⟩ := h.1.subset ⟨hy, boxCoord p, mem_image_of_mem _ hp, hyp.symm⟩
    exact ⟨x, hx.1, hφ hyp⟩
  · rintro ⟨x, hx, hxp⟩
    have hx' : x ∈ pairsOver (tangleBox T.width T.height) := by
      change x.1 ∈ tangleBox T.width T.height
      rw [hxp]
      exact mem_image_of_mem _ hp
    exact ⟨_, (h.1.symm.subset (mem_image_of_mem _ ⟨hx, hx'⟩)).1, congrArg φ hxp⟩

/-- A tangle which is plugged into a web is the picture of the web in every larger region in which
there is nothing else of the web. -/
theorem IsPlugged.hasPicture (h : IsPlugged φ T W) {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hB : tangleBox T.width T.height ⊆ B)
    (hr : ∀ q ∈ B, φ q ∈ W.carrier → q ∈ tangleBox T.width T.height) :
    W.HasPicture φ B (tanglePicture T) ∅ fun _ => ∅ := by
  have hpic : tanglePicture T ⊆ pairsOver B := fun x hx =>
    hB (show x.1 ∈ tangleBox T.width T.height from tanglePicture_subset hx)
  have hempty : ∀ {X : Set (S × ℝ)}, X ⊆ W.carrier →
      X ∩ φ '' tangleBox T.width T.height = φ '' (∅ ∩ tangleBox T.width T.height) →
      X ∩ φ '' B = φ '' (∅ ∩ B) := by
    intro X hX hXT
    rw [empty_inter, image_empty] at hXT ⊢
    rw [eq_empty_iff_forall_notMem] at hXT ⊢
    rintro _ ⟨hp, q, hq, rfl⟩
    exact hXT _ ⟨hp, mem_image_of_mem _ (hr q hq (hX hp))⟩
  refine ⟨?_, hempty W.vertices_subset_carrier h.2.1, fun k =>
    hempty (W.states_subset_carrier k) (h.2.2 k)⟩
  have h1 : W.frames ∩ pairsOver (φ '' B) =
      W.frames ∩ pairsOver (φ '' tangleBox T.width T.height) := by
    refine Subset.antisymm ?_ (inter_subset_inter_right _ fun x hx => image_mono hB hx)
    rintro x ⟨hx, q, hq, hqx⟩
    exact ⟨hx, q, hr q hq (hqx ▸ mem_image_of_mem _ hx), hqx⟩
  have h2 : tanglePicture T ∩ pairsOver B =
      tanglePicture T ∩ pairsOver (tangleBox T.width T.height) :=
    (inter_eq_left.2 hpic).trans (inter_eq_left.2 tanglePicture_subset).symm
  exact h1.trans (h.1.trans (congrArg (fun A => tangentPairMap φ '' A) h2.symm))

/-- Conversely, a tangle which is the picture of a web in a region that contains its box is plugged
into the web, and there is nothing else of the web in the region. -/
theorem isPlugged_of_hasPicture (hφ : Injective φ) {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hB : tangleBox T.width T.height ⊆ B)
    (h : W.HasPicture φ B (tanglePicture T) ∅ fun _ => ∅) :
    IsPlugged φ T W ∧ ∀ q ∈ B, φ q ∈ W.carrier → q ∈ tangleBox T.width T.height := by
  refine ⟨h.mono hφ.injOn hB, fun q hq hqW => ?_⟩
  obtain ⟨y, hy, hyq⟩ := hqW
  obtain ⟨x, hx, rfl⟩ := h.1.subset ⟨hy, q, hq, hyq.symm⟩
  exact hφ hyq ▸ tanglePicture_subset hx.1

/-- Above the bottom of the ball the points of the web are those of the tangle. -/
theorem IsPlugged.mem_carrier_iff_of_nonneg (hφ : Injective φ) (h : IsPlugged φ T W)
    (hr : ∀ q, 0 ≤ q 0 → φ q ∈ W.carrier → q ∈ tangleBox T.width T.height) {p : ℝ × ℝ × ℝ}
    (hp : 0 ≤ p.2.2) : φ (boxCoord p) ∈ W.carrier ↔ p ∈ T.carrier := by
  refine ⟨fun hpW => ?_, fun hpT => (h.mem_carrier_iff hφ (mem_closedBox_of_mem_carrier hpT)).2 hpT⟩
  obtain ⟨p', hp', he⟩ := hr _ hp hpW
  obtain rfl := boxCoord.injective he
  exact (h.mem_carrier_iff hφ hp').1 hpW

end General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **Replacing a tangle by another member of its class.**  Above the bottom of the ball `φ` the web
`W` is a framed tangle `T` without upper ends.  If `T'` is in the class of `T` and has the same
ends, in a box of any size, then `W` is isotopic to a web which is `T'` above the bottom of the ball
and agrees with `W` elsewhere. -/
theorem IsPlugged.exists_isotopic_of_class [T2Space S]
    (hφ : IsOrientedBall (thickenedOrientation o) φ) (hinj : Injective φ) {a' c' : ℕ}
    {T' : FramedTangleB a' c'} (hT : IsPlain T) (hT' : IsPlain T') {v : List Bool}
    {g : FT.of v ⟶ FT.of []} (hg : FT.IsMember g T) (hg' : FT.IsMember g T')
    (hends : ∀ x : ℝ, (x, 0, 0) ∈ T.carrier ↔ (x, 0, 0) ∈ T'.carrier) {W : FramedWeb (𝓡∂ 2) S n}
    (hW : IsPlugged φ T W) (hr : ∀ q, 0 ≤ q 0 → φ q ∈ W.carrier → q ∈ tangleBox T.width T.height) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ IsPlugged φ T' W' ∧
      (∀ q, 0 ≤ q 0 → φ q ∈ W'.carrier → q ∈ tangleBox T'.width T'.height) ∧
      (∀ k, W'.states k = W.states k) ∧ FramedWeb.AgreeOutside (φ '' {q | 0 ≤ q 0}) W W' := by
  obtain ⟨rfl, rfl⟩ := FramedHom.IsClassOf.components hg hg'
  have hiso := FramedHom.IsClassOf.freeEndIsotopic hg hg'
  obtain ⟨⟨-, ht⟩, -⟩ := hg
  obtain ⟨⟨-, ht'⟩, -⟩ := hg'
  -- both tangles in one box
  have hw := le_max_left T.width T'.width
  have hh := le_max_left T.height T'.height
  have hw' := le_max_right T.width T'.width
  have hh' := le_max_right T.height T'.height
  have hR : IsPlugged φ (enlarge T ht hw hh) W := hW.hasPicture (image_mono (closedBox_mono hw hh))
    fun q hq => hr q (nonneg_of_mem_tangleBox hq)
  have he : range T.endPoint = range T'.endPoint := by
    rw [range_endPoint ht, range_endPoint ht']
    ext ⟨x, y⟩
    refine and_congr_left fun hy => ?_
    obtain rfl : y = 0 := hy
    exact hends x
  obtain ⟨W', h1, h2, h3⟩ := IsPlugged.exists_isotopic (T := enlarge T ht hw hh)
    (T' := enlarge T' ht' hw' hh')
    ⟨isOpen_univ, hφ.1.contMDiffOn, fun p _ => hφ.2.1 p, hinj.injOn⟩ (subset_univ _)
    ⟨hT.1, hT.2, hT.3⟩ ⟨hT'.1, hT'.2, hT'.3⟩
    ((FramedTangleB.freeEndIsotopic_equivalence.trans
      (FramedTangleB.freeEndIsotopic_equivalence.symm (freeEndIsotopic_enlarge T ht hw hh))
      (FramedTangleB.freeEndIsotopic_equivalence.trans hiso
        (freeEndIsotopic_enlarge T' ht' hw' hh'))).fixedEndIsotopic_of_endPoints_eq rfl rfl he) hR
  refine ⟨W', h1, FramedWeb.HasPicture.mono h2 hinj.injOn (image_mono (closedBox_mono hw' hh')),
    fun q hq hqW => ?_, fun k => ?_,
    agreeOutside_mono h3 (image_mono fun q hq => nonneg_of_mem_tangleBox hq)⟩
  · by_cases hqR : q ∈ tangleBox (max T.width T'.width) (max T.height T'.height)
    · obtain ⟨p, hp, rfl⟩ := hqR
      exact mem_image_of_mem _ (mem_closedBox_of_mem_carrier ((h2.mem_carrier_iff hinj hp).1 hqW))
    · have h4 : FramedWeb.AgreeOutside _ W' W :=
        ⟨h3.1.symm, h3.2.1.symm, fun k => (h3.2.2 k).symm⟩
      refine absurd (image_mono (closedBox_mono hw hh) (hr q hq (h4.mem_carrier hqW ?_))) hqR
      rwa [hinj.mem_set_image]
  · have h4 := h2.2.2 k
    have h5 := hR.2.2 k
    rw [empty_inter, image_empty] at h4 h5
    exact (sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 h4)).symm.trans ((h3.2.2 k).symm.trans
      (sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 h5)))

end FurtherTheorems.SLnInjective
