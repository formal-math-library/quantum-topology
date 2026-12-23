/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanBraid
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanPass
import Canon.Lemmas.FurtherTheorems.SLnInjective.RefilledMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.WindowTangle

/-!
# Vertices over a face that move along a braid

If the tangle over the vertices of a face begins with a braid of their edges, the vertices can be
moved along this braid, by an isotopy of the web, to its upper ends, and back.

## Main results

* `FurtherTheorems.SLnInjective.IsFanBraid.exists_tangles`: a tangle that begins with the braid, and
  the same tangle without it.
* `FurtherTheorems.SLnInjective.IsFanBraid.exists_isotopic`, `exists_isotopic_left`: the isotopies.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.WebPicture Skein.FramedWeb TangleB CategoryTheory

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a c n : ℕ} {ι : Type*}

/-- Oriented framed points under a translation. -/
theorem tangentPairMap_levelShift_const (s : Space) (x : TangentPair (𝓡 3) Space) :
    tangentPairMap (J' := 𝓡 3) (levelShift fun _ => s) x = shiftPair s x := by
  have h : ∀ v : Space, (mfderiv (𝓡 3) (𝓡 3) (levelShift fun _ => s) x.1 :
      Space →L[ℝ] Space) v = v := fun v => by
    rw [mfderiv_eq_fderiv]
    refine (fderiv_levelShift (differentiable_const s) x.1 v).trans ?_
    rw [deriv_const, smul_zero, add_zero]
  exact tangentPair_ext rfl (h _) (h _)

/-- Where the vectors are constant, the points are moved by this vector. -/
theorem tangentPairMap_levelShift_of_eventuallyEq {g : ℝ → Space} {s : Space}
    {x : TangentPair (𝓡 3) Space} (h : g =ᶠ[𝓝 (x.1 0)] fun _ => s) :
    tangentPairMap (J' := 𝓡 3) (levelShift g) x = shiftPair s x := by
  rw [← tangentPairMap_levelShift_const]
  refine tangentPairMap_congr ?_
  have hc : ContinuousAt (fun p : Space => p 0) x.1 :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.continuousAt
  exact (hc.eventually h).mono fun p hp => congrArg (p + ·) hp

/-- The moved strands above the bottom, in the coordinates of the face. -/
theorem shiftPair_levelShift_sub {g : ℝ → Space} (hg : Differentiable ℝ g)
    (x : TangentPair (𝓡 3) Space) :
    shiftPair !₂[1 / 8, 3, 0]
        (tangentPairMap (J' := 𝓡 3) (levelShift fun z => g z - !₂[0, 3, 0]) x) =
      tangentPairMap (levelShift fun z => g (z - 1 / 8)) (shiftPair !₂[1 / 8, 0, 0] x) := by
  have hd : ∀ {g : ℝ → Space} (p : Space), Differentiable ℝ g →
      MDifferentiableAt (𝓡 3) (𝓡 3) (levelShift g) p := fun p hg =>
    ((differentiable_id.add (hg.comp
      (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).differentiable)) p).mdifferentiableAt
  have hg' : Differentiable ℝ fun z => g (z - 1 / 8) := hg.comp (differentiable_id.sub_const _)
  rw [← tangentPairMap_levelShift_const, ← tangentPairMap_levelShift_const,
    ← tangentPairMap_comp_apply (hd _ (differentiable_const _)) (hd _ (hg.sub_const _)),
    ← tangentPairMap_comp_apply (hd _ hg') (hd _ (differentiable_const _))]
  congr 1
  ext p i
  simp only [Function.comp_apply, levelShift, PiLp.add_apply, PiLp.sub_apply]
  fin_cases i <;> simp <;> ring

/-- The edges of a vertex above the bottom, in the coordinates of the face. -/
theorem mem_shiftPair_fanLegs {s : Bool} {y : TangentPair (𝓡 3) Space} :
    y ∈ shiftPair !₂[1 / 8, 0, 0] '' vertPicture 1 (fanLegs n s) ↔
      y.1 0 ∈ Icc (1 / 8 : ℝ) (9 / 8) ∧ y ∈ oriented (!s) (upFan n 0) := by
  obtain ⟨x, rfl⟩ := (bijective_shiftPair !₂[1 / 8, 0, 0]).2 y
  have h0 : (shiftPair !₂[1 / 8, 0, 0] x).1 0 = x.1 0 + 1 / 8 := rfl
  have h1 : x.1 0 ∈ Icc (0 : ℝ) 1 ↔ x.1 0 + 1 / 8 ∈ Icc (1 / 8 : ℝ) (9 / 8) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [(bijective_shiftPair _).1.mem_set_image, mem_vertPicture, h0, h1]
  refine and_congr_right fun h => ?_
  have e : ∀ j : Fin n, x ∈ upRay !₂[x.1 0, strandPos n j / 4, 0] (dirSign (!s) • !₂[1, 0, 0]) ↔
      shiftPair !₂[1 / 8, 0, 0] x ∈ upRay !₂[x.1 0 + 1 / 8, fanGraph n 0 j (x.1 0 + 1 / 8), 0]
        (dirSign (!s) • !₂[1, deriv (fanGraph n 0 j) (x.1 0 + 1 / 8), 0]) := fun j => by
    rw [fanGraph_of_le h.1, deriv_fanGraph_of_le h.1,
      ← (bijective_shiftPair !₂[1 / 8, 0, 0]).1.mem_set_image, shiftPair_image_upRay]
    congr! 2
    ext i
    fin_cases i <;> simp
  rw [oriented_upFan]
  constructor
  · rintro ⟨o, ho, hx⟩
    obtain ⟨j, rfl⟩ := mem_fanLegs.1 ho
    rw [neg_neg] at hx
    exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨⟨x.1 0 + 1 / 8, by
      show (1 / 16 : ℝ) ≤ x.1 0 + 1 / 8
      linarith [h.1]⟩, (e j).1 hx⟩⟩
  · intro hx
    obtain ⟨j, hx⟩ := mem_iUnion.1 hx
    obtain ⟨t, hx⟩ := mem_iUnion.1 hx
    have ht : x.1 0 + 1 / 8 = t := by
      rw [← h0, fst_of_mem_upRay hx]
      rfl
    refine ⟨_, mem_fanLegs.2 ⟨j, rfl⟩, ?_⟩
    rw [neg_neg]
    exact (e j).2 (ht ▸ hx)

/-- Vertical strands over the ends of the tangle, in the coordinates of the face. -/
theorem mem_shiftPair_rowPlaces {w : Fin 3 → List Bool} {P : List (ℝ × Bool)}
    {y : TangentPair (𝓡 3) Space} :
    y ∈ shiftPair !₂[1 / 8, 3, 0] '' vertPicture 1 (rowPlaces n w P) ↔
      y.1 0 ∈ Icc (1 / 8 : ℝ) (9 / 8) ∧ y ∈ rowPicture n w P := by
  obtain ⟨x, rfl⟩ := (bijective_shiftPair !₂[1 / 8, 3, 0]).2 y
  have h0 : (shiftPair !₂[1 / 8, 3, 0] x).1 0 = x.1 0 + 1 / 8 := rfl
  have h1 : x.1 0 ∈ Icc (0 : ℝ) 1 ↔ x.1 0 + 1 / 8 ∈ Icc (1 / 8 : ℝ) (9 / 8) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [(bijective_shiftPair _).1.mem_set_image, mem_vertPicture, h0, h1]
  refine and_congr_right fun h => ?_
  rw [mem_rowPicture_iff h.1]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  have e : (!₂[x.1 0, -p.1, 0] + !₂[1 / 8, 3, 0] : Space) = !₂[x.1 0 + 1 / 8, 3 - p.1, 0] := by
    ext i
    fin_cases i <;> simp
    ring
  rw [h0, ← e, ← shiftPair_image_upRay, (bijective_shiftPair _).1.mem_set_image]

/-- A vertex at another place. -/
theorem shiftPair_image_upFan (b : Bool) (n : ℕ) (a : ℝ) :
    shiftPair !₂[0, a, 0] '' oriented b (upFan n 0) = oriented b (upFan n a) := by
  simp only [oriented_upFan, image_iUnion, shiftPair_image_upRay]
  refine iUnion_congr fun j => iUnion_congr fun t => ?_
  have h : fanGraph n a j = fun t => a + fanGraph n 0 j t := funext fun t => by
    simp only [fanGraph, zero_add]
  rw [h, deriv_const_add]
  congr 1
  ext i
  fin_cases i <;> simp [add_comm]

variable {w : Fin 3 → List Bool} {R P P' : List (ℝ × Bool)} {s : ι → Bool} {g : ι → ℝ → Space}
  {X : FramedTangleB a c}

/-- Where the vertices are at their places at the time `e`, there is the picture of this row. -/
theorem mem_movedFans_union_iff (h0 : ∀ i t, g i t 0 = 0) {e : ℝ} (h2 : ∀ i, g i e 2 = 0)
    (hP : ∀ p, p ∈ P ↔ p ∈ R ∨ ∃ i, p = (g i e 1, s i)) {u : ℝ → ℝ} {y : TangentPair (𝓡 3) Space}
    (hu : u =ᶠ[𝓝 (y.1 0)] fun _ => e) :
    y ∈ movedFans n g u s ∪ rowPicture n w R ↔ y ∈ rowPicture n w P := by
  have h1 : y ∈ movedFans n g u s ↔ ∃ i, y ∈ oriented (!s i) (upFan n (g i e 1)) := by
    rw [movedFans, mem_iUnion]
    refine exists_congr fun i => ?_
    have h3 : (!₂[0, g i e 1, 0] : Space) = g i e := by
      ext k
      fin_cases k <;> simp [h0, h2]
    rw [← shiftPair_image_upFan _ _ (g i e 1), h3]
    refine ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, ?_⟩, fun ⟨x, hx, hxy⟩ => ⟨x, hx, ?_⟩⟩
    · have h4 : x.1 0 = y.1 0 := by
        rw [← hxy]
        show x.1 0 = x.1 0 + g i (u (x.1 0)) 0
        rw [h0, add_zero]
      rw [← tangentPairMap_levelShift_of_eventuallyEq (g := g i ∘ u), hxy]
      rw [h4]
      exact hu.mono fun z hz => congrArg (g i) hz
    · have h4 : x.1 0 = y.1 0 := by
        rw [← hxy]
        show x.1 0 = x.1 0 + g i e 0
        rw [h0, add_zero]
      rw [tangentPairMap_levelShift_of_eventuallyEq, hxy]
      rw [h4]
      exact hu.mono fun z hz => congrArg (g i) hz
  rw [mem_union, h1]
  constructor
  · rintro (⟨i, h⟩ | h | h)
    · exact Or.inr (mem_iUnion₂.2 ⟨_, (hP _).2 (Or.inr ⟨i, rfl⟩), h⟩)
    · exact Or.inl h
    · obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨p, (hP p).2 (Or.inl hp), h⟩)
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 h
      rcases (hP p).1 hp with hp | ⟨i, rfl⟩
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨p, hp, h⟩))
      · exact Or.inl ⟨i, h⟩

/-- **The picture of a braid of vertices** in the coordinates of the face. -/
theorem IsFanBraid.exists_mem_iff (hX : IsFanBraid n w R P P' s g X) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ z ≤ 3 / 8, u z = 0) ∧ (∀ z, 7 / 8 ≤ z → u z = 1) ∧
      ∀ y, y ∈ shiftPair !₂[1 / 8, 3, 0] '' tanglePicture X ↔ y.1 0 ∈ Icc (1 / 8 : ℝ) (9 / 8) ∧
        y ∈ movedFans n g u s ∪ rowPicture n w R := by
  obtain ⟨u, hu, hu0, hu1, h⟩ := hX.picture
  refine ⟨fun z => u (z - 1 / 8), hu.comp (contDiff_id.sub contDiff_const),
    fun z hz => hu0 _ (by linarith), fun z hz => hu1 _ (by linarith), fun y => ?_⟩
  rw [h, image_union, mem_union, mem_shiftPair_rowPlaces, or_comm, mem_union, and_or_left]
  refine or_congr_left ?_
  rw [image_iUnion, movedFans, mem_iUnion, mem_iUnion, ← exists_and_left]
  refine exists_congr fun i => ?_
  have hg : Differentiable ℝ fun z => g i (u z) :=
    ((hX.contDiff i).comp hu).differentiable (by simp)
  have h00 : ∀ x : TangentPair (𝓡 3) Space,
      (tangentPairMap (J' := 𝓡 3) (levelShift fun z => g i (u (z - 1 / 8))) x).1 0 = x.1 0 :=
    fun x => by
      show x.1 0 + g i _ 0 = x.1 0
      rw [hX.apply_zero, add_zero]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := mem_shiftPair_fanLegs.1 (mem_image_of_mem _ hx)
    rw [shiftPair_levelShift_sub hg, h00]
    exact ⟨h1, _, h2, rfl⟩
  · rintro ⟨hy, x, hx, rfl⟩
    have hy' : (tangentPairMap (J' := 𝓡 3) (levelShift fun z => g i (u (z - 1 / 8))) x).1 0 ∈
      Icc (1 / 8 : ℝ) (9 / 8) := hy
    rw [h00] at hy'
    obtain ⟨x', hx', rfl⟩ := mem_shiftPair_fanLegs.2 ⟨hy', hx⟩
    exact ⟨_, ⟨x', hx', rfl⟩, shiftPair_levelShift_sub hg x'⟩

/-- A tangle with a layer at the bottom, which continues the picture of the vertices. -/
theorem isOver_of_layer {a c : ℕ} {T : FramedTangleB a c} {A U D : Set (TangentPair (𝓡 3) Space)}
    (hT : tanglePicture T = A ∪ U) (hU : ∀ x ∈ U, 1 ≤ x.1 0)
    (hD : ∀ y, y ∈ shiftPair !₂[1 / 8, 3, 0] '' A ↔ y.1 0 ∈ Icc (1 / 8 : ℝ) (9 / 8) ∧ y ∈ D)
    (hP : ∀ y : TangentPair (𝓡 3) Space, y.1 0 < 3 / 16 → (y ∈ D ↔ y ∈ rowPicture n w P)) :
    IsOver n w P T ∧ ∀ y : TangentPair (𝓡 3) Space, y.1 0 < 9 / 8 →
      (y ∈ facePicture n w P T ↔ y ∈ D) := by
  have h1 : ∀ y : TangentPair (𝓡 3) Space, y.1 0 < 9 / 8 →
      (y ∈ shiftPair !₂[1 / 8, 3, 0] '' tanglePicture T ↔ 1 / 8 ≤ y.1 0 ∧ y ∈ D) := fun y hy => by
    rw [hT, image_union, mem_union, hD, or_iff_left]
    · exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hy.le⟩, h.2⟩⟩
    · rintro ⟨x, hx, rfl⟩
      have h2 : x.1 0 + 1 / 8 < 9 / 8 := hy
      linarith [hU x hx]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have h0 : (shiftPair !₂[1 / 8, 3, 0] y).1 0 = y.1 0 + 1 / 8 := rfl
    rw [← (bijective_shiftPair !₂[1 / 8, 3, 0]).1.mem_set_image, h1 _ (by linarith),
      hP _ (by linarith), h0]
    exact and_congr_left fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  · rcases lt_or_ge (y.1 0) (1 / 8) with h | h
    · rw [hP y (by linarith)]
      exact ⟨fun h2 => (h2.resolve_right fun h2 => (le_of_mem_shiftPair_image h2).not_gt h).1,
        fun h2 => Or.inl ⟨h2, h⟩⟩
    · exact (or_iff_right fun h2 => h.not_gt h2.2).trans ((h1 y hy).trans (and_iff_right h))

/-- **Tangles with and without the braid.**  A class of tangles has members `T₂`, over the vertices
at the end, and `T₁`, with the braid, over the vertices at the beginning, which agree above the
braid. -/
theorem IsFanBraid.exists_tangles (hX : IsFanBraid n w R P P' s g X) (hP' : IsVertexRow P')
    {v v' : List Bool} (hv' : portWord w ++ fans n (P'.map Prod.snd) = v') {m : FT.of v ⟶ FT.of v'}
    (hm : FT.IsMember m X) (k : FT.of v' ⟶ FT.of []) :
    ∃ (u : ℝ → ℝ) (a₁ c₁ a₂ c₂ : ℕ) (T₁ : FramedTangleB a₁ c₁) (T₂ : FramedTangleB a₂ c₂),
      ContDiff ℝ ∞ u ∧ (∀ z ≤ 3 / 8, u z = 0) ∧ (∀ z, 7 / 8 ≤ z → u z = 1) ∧
      IsPlain T₁ ∧ IsPlain T₂ ∧ FT.IsMember (m ≫ k) T₁ ∧ FT.IsMember k T₂ ∧
      IsOver n w P T₁ ∧ IsOver n w P' T₂ ∧
      (∀ y : TangentPair (𝓡 3) Space, y.1 0 < 9 / 8 →
        (y ∈ facePicture n w P T₁ ↔ y ∈ movedFans n g u s ∪ rowPicture n w R)) ∧
      (∀ y : TangentPair (𝓡 3) Space, y.1 0 < 9 / 8 →
        (y ∈ facePicture n w P' T₂ ↔ y ∈ rowPicture n w P')) ∧
      ∀ y : TangentPair (𝓡 3) Space, 9 / 8 ≤ y.1 0 →
        (y ∈ facePicture n w P T₁ ↔ y ∈ facePicture n w P' T₂) := by
  subst hv'
  obtain ⟨u, hu, hu0, hu1, h⟩ := hX.exists_mem_iff
  -- above the braid there are vertical strands
  have htop : ∀ y : TangentPair (𝓡 3) Space, 7 / 8 < y.1 0 →
      (y ∈ shiftPair !₂[1 / 8, 3, 0] '' tanglePicture X ↔
        y ∈ shiftPair !₂[1 / 8, 3, 0] '' vertPicture 1 (rowPlaces n w P')) := fun y hy => by
    rw [h, mem_shiftPair_rowPlaces, mem_movedFans_union_iff hX.apply_zero hX.right hX.mem_right
      (eventually_of_mem (Ioi_mem_nhds hy) fun z hz => hu1 z (mem_Ioi.1 hz).le)]
  have hbox : ∀ p ∈ rowPlaces n w P', 0 < p.1 ∧ p.1 < X.width := fun p hp => by
    let z : TangentPair (𝓡 3) Space :=
      ⟨boxCoord (p.1, 0, 1), dirSign (!p.2) • !₂[1, 0, 0], upVector⟩
    have hz : z ∈ vertPicture 1 (rowPlaces n w P') := mem_vertPicture.2
      ⟨⟨zero_le_one, le_rfl⟩, p, hp, 1, 1, 0, one_pos, one_pos, tangentPair_ext (by
        ext i
        fin_cases i <;> simp [z, boxCoord_apply]) (one_smul ℝ _).symm
          (by rw [one_smul, zero_smul, add_zero])⟩
    have h1 := (htop (shiftPair !₂[1 / 8, 3, 0] z) (by show (7 / 8 : ℝ) < 1 + 1 / 8; norm_num)).2
      (mem_image_of_mem _ hz)
    rw [(bijective_shiftPair _).1.mem_set_image] at h1
    obtain ⟨v, hv⟩ := X.toTangleB.mem_carrier_iff_exists.1
      (mem_carrier_iff_mem_tanglePicture.2 ⟨z, h1, rfl⟩)
    exact X.fst_mem_Ioo_of_mem_orientedCarrier hv
  obtain ⟨V, hV1, hV2, hV3, hV4, hV5⟩ :=
    exists_vertical_strands (pairwise_rowPlaces (n := n) (w := w) hP') X.width_pos one_pos hbox
  rw [map_snd_rowPlaces] at hV4
  have hends : ∀ x y, ((x, 0, 1), y) ∈ X.orientedCarrier ↔ ((x, 0, 1), y) ∈ V.orientedCarrier := by
    intro x y
    rw [mem_orientedCarrier_iff_exists, mem_orientedCarrier_iff_exists, hV5]
    refine exists_congr fun f => ?_
    have h1 := htop (shiftPair !₂[1 / 8, 3, 0] ⟨boxCoord (x, 0, 1), boxCoord y, f⟩)
      (by show (7 / 8 : ℝ) < 1 + 1 / 8; norm_num)
    rwa [(bijective_shiftPair _).1.mem_set_image, (bijective_shiftPair _).1.mem_set_image] at h1
  let A : Bool → Σ a c : ℕ, FramedTangleB a c := fun i => cond i ⟨_, _, X⟩ ⟨_, _, V⟩
  let B : Bool → Σ u : List Bool, (FT.of u ⟶ FT.of (portWord w ++ fans n (P'.map Prod.snd))) :=
    fun i => cond i ⟨v, m⟩ ⟨_, 𝟙 _⟩
  have hA : ∀ i, IsPlain (A i).2.2 := Bool.forall_bool.2 ⟨hV3, hX.plain⟩
  have hB : ∀ i, FT.IsMember (B i).2 (A i).2.2 := Bool.forall_bool.2 ⟨hV4, hm⟩
  have hw : ∀ i, (A i).2.2.width = X.width := Bool.forall_bool.2 ⟨hV1, rfl⟩
  have hh : ∀ i, (A i).2.2.height = 1 := Bool.forall_bool.2 ⟨hV2, hX.height⟩
  have ht : ∀ i j x y, ((x, 0, 1), y) ∈ (A i).2.2.orientedCarrier →
      ((x, 0, 1), y) ∈ (A j).2.2.orientedCarrier := by
    rintro (_ | _) (_ | _) x y
    exacts [id, (hends x y).2, (hends x y).1, id]
  obtain ⟨N, K, T, U, h', -, hU, hT⟩ := exists_above hA hB hw hh ht k
  obtain ⟨hT1, hT2, -, -, hT3⟩ := hT true
  obtain ⟨hT1', hT2', -, -, hT3'⟩ := hT false
  obtain ⟨h1, h2⟩ := isOver_of_layer (w := w) (P := P) hT3 hU h fun y hy =>
    mem_movedFans_union_iff hX.apply_zero hX.left hX.mem_left
      (eventually_of_mem (Iio_mem_nhds hy) fun z hz => hu0 z (by linarith [mem_Iio.1 hz]))
  obtain ⟨h1', h2'⟩ := isOver_of_layer (w := w) (P := P') hT3' hU
    (fun y => (iff_of_eq (congrArg (fun A => y ∈ shiftPair !₂[1 / 8, 3, 0] '' A) hV5)).trans
      mem_shiftPair_rowPlaces) fun y hy => Iff.rfl
  have hT2'' : FT.IsMember k (T false) := by
    rwa [show (B false).2 ≫ k = k from Category.id_comp k] at hT2'
  refine ⟨u, _, _, _, _, T true, T false, hu, hu0, hu1, hT1, hT1', hT2, hT2'', h1, h1', h2, h2',
    fun y hy => ?_⟩
  have h3 : ∀ {Q : List (ℝ × Bool)}, ¬ (y ∈ rowPicture n w Q ∧ y.1 0 < 1 / 8) := fun h3 => by
    linarith [h3.2]
  refine (or_iff_right h3).trans (Iff.trans ?_ (or_iff_right h3).symm)
  rw [hT3, hT3', image_union, image_union]
  exact or_congr_left ((htop y (by linarith)).trans
    (iff_of_eq (congrArg (fun A => y ∈ shiftPair !₂[1 / 8, 3, 0] '' A) hV5.symm)))

/-- The places of the vertices at the time `e`. -/
theorem rowVertices_eq (h0 : ∀ i t, g i t 0 = 0) {e : ℝ} (h2 : ∀ i, g i e 2 = 0)
    (hP : ∀ p, p ∈ P ↔ p ∈ R ∨ ∃ i, p = (g i e 1, s i)) {u : ℝ → ℝ} (hu : u (1 / 16) = e) :
    rowVertices P = (⋃ i, levelShift (g i ∘ u) '' {!₂[1 / 16, 0, 0]}) ∪ rowVertices R := by
  have h1 : ∀ i, levelShift (g i ∘ u) !₂[1 / 16, 0, 0] = !₂[1 / 16, g i e 1, 0] := fun i => by
    ext k
    rw [levelShift_apply]
    show _ + g i (u (1 / 16)) k = _
    rw [hu]
    fin_cases k <;> simp [h0, h2]
  simp only [image_singleton, h1]
  ext p
  simp only [rowVertices, mem_ofPred_eq, mem_union, mem_iUnion, mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases (hP a).1 ha with ha | ⟨i, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨_, (hP _).2 (Or.inr ⟨i, rfl⟩), rfl⟩
    · exact ⟨a, (hP a).2 (Or.inl ha), rfl⟩

/-- The moving vertices do not meet the strands that rest. -/
theorem IsFanBraid.isResting (hX : IsFanBraid n w R P P' s g X) :
    (∀ y ∈ rowPicture n w R, IsResting g y.1) ∧ ∀ p ∈ rowVertices R, IsResting g p := by
  have key : ∀ {b : ℝ} {p : Space}, |p 1 - b| ≤ 1 / 4 → p 2 = 0 →
      (∀ i t, 5 / 8 < |b - g i t 1| ∨ 1 / 8 < |g i t 2|) → IsResting g p := by
    intro b p h1 h2 h3 i t
    rcases h3 i t with h | h
    · left
      have h4 := abs_sub_abs_le_abs_sub (b - g i t 1) (b - p 1)
      rw [sub_sub_sub_cancel_left, abs_sub_comm b (p 1)] at h4
      linarith
    · right
      rwa [h2, zero_sub, abs_neg]
  constructor
  · rintro y (hy | hy)
    · obtain ⟨k, hy⟩ := mem_iUnion.1 hy
      obtain ⟨j, hy⟩ := mem_iUnion.1 hy
      rw [oriented_upLine] at hy
      obtain ⟨t, hy⟩ := mem_iUnion.1 hy
      refine key (b := portPlace k) ?_ ?_ (hX.port k)
      · rw [fst_of_mem_upRay hy]
        show |strandPlace k _ j - portPlace k| ≤ 1 / 4
        rw [strandPlace, add_sub_cancel_left]
        exact abs_strandPos_div_le j
      · rw [fst_of_mem_upRay hy]
        rfl
    · obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 hy
      obtain ⟨-, h1, h2⟩ := abs_sub_le_of_mem_upFan hy
      exact key h1 h2 (hX.rest a ha)
  · rintro _ ⟨a, ha, rfl⟩
    exact key (b := a.1) (by simp) rfl (hX.rest a ha)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [DecidableEq F] {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {x : ∀ f, FaceTangle n (portWord (w f))} {f : F}
  {a₁ c₁ a₂ c₂ : ℕ} {T : FramedTangleB a₁ c₁} {T' : FramedTangleB a₂ c₂}
  {W : FramedWeb (𝓡∂ 2) S n}

/-- **Vertices that move up a braid.**  If the tangle over the vertices `P` begins with the braid,
the web is isotopic to one with the vertices `P'` and the rest of the tangle. -/
theorem IsFanBraid.exists_isotopic [T2Space S] [Finite ι] (hX : IsFanBraid n (w f) R P P' s g X)
    (hk : IsFaceCharts o lam κ) (hP' : IsVertexRow P') {v v' : List Bool}
    (hv' : portWord (w f) ++ fans n (P'.map Prod.snd) = v') {m : FT.of v ⟶ FT.of v'}
    (hm : FT.IsMember m X) {k : FT.of v' ⟶ FT.of []} (h : IsRefilled lam κ ε w x f P T W)
    (hT : FT.IsMember (m ≫ k) T) (hT' : IsPlain T') (hkT' : FT.IsMember k T')
    (hPT' : IsOver n (w f) P' T') :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ IsRefilled lam κ ε w x f P' T' W' := by
  obtain ⟨u, _, _, _, _, T₁, T₂, hu, hu0, hu1, hT₁, hT₂, hm₁, hm₂, ho₁, ho₂, h₁, h₂, h₃⟩ :=
    hX.exists_tangles hP' hv' hm k
  obtain ⟨M, hM⟩ := hX.bounded
  obtain ⟨W₁, i₁, r₁⟩ := h.exists_isotopic_of_class hk hT hT₁ hm₁ ho₁
  obtain ⟨W₂, i₂, r₂⟩ := r₁.exists_isotopic_unbraid hk hX.contDiff hX.apply_zero hM hX.apart hu
    (u' := fun _ => 1) contDiff_const hu1 hX.isResting.1 hX.isResting.2 (fun y hy => h₁ y hy.2)
    (fun y hy => (h₂ y hy.2).trans
      (mem_movedFans_union_iff hX.apply_zero hX.right hX.mem_right .rfl).symm)
    (rowVertices_eq hX.apply_zero hX.left hX.mem_left (hu0 _ (by norm_num)))
    (rowVertices_eq hX.apply_zero hX.right hX.mem_right rfl) h₃ hT₂ ho₂
  obtain ⟨W₃, i₃, r₃⟩ := r₂.exists_isotopic_of_class hk hm₂ hT' hkT' hPT'
  exact ⟨W₃, .trans _ _ _ i₁ (.trans _ _ _ i₂ i₃), r₃⟩

/-- **Vertices that move down a braid.**  A web with the vertices `P'` is isotopic to one with the
vertices `P` and the braid below the tangle. -/
theorem IsFanBraid.exists_isotopic_left [T2Space S] [Finite ι]
    (hX : IsFanBraid n (w f) R P P' s g X) (hk : IsFaceCharts o lam κ) (hP' : IsVertexRow P')
    {v v' : List Bool} (hv' : portWord (w f) ++ fans n (P'.map Prod.snd) = v')
    {m : FT.of v ⟶ FT.of v'} (hm : FT.IsMember m X) {k : FT.of v' ⟶ FT.of []}
    (h : IsRefilled lam κ ε w x f P' T W) (hT : FT.IsMember k T) :
    ∃ (b d : ℕ) (T' : FramedTangleB b d) (W' : FramedWeb (𝓡∂ 2) S n), FT.IsMember (m ≫ k) T' ∧
      W.Isotopic W' ∧ IsRefilled lam κ ε w x f P T' W' := by
  obtain ⟨u, _, _, _, _, T₁, T₂, hu, hu0, hu1, hT₁, hT₂, hm₁, hm₂, ho₁, ho₂, h₁, h₂, h₃⟩ :=
    hX.exists_tangles hP' hv' hm k
  obtain ⟨M, hM⟩ := hX.bounded
  obtain ⟨W₁, i₁, r₁⟩ := h.exists_isotopic_of_class hk hT hT₂ hm₂ ho₂
  obtain ⟨W₂, i₂, r₂⟩ := r₁.exists_isotopic_unbraid hk hX.contDiff hX.apply_zero hM hX.apart
    (u := fun _ => 1) contDiff_const hu (fun z hz => (hu1 z hz).symm) hX.isResting.1 hX.isResting.2
    (fun y hy => (h₂ y hy.2).trans
      (mem_movedFans_union_iff hX.apply_zero hX.right hX.mem_right .rfl).symm)
    (fun y hy => h₁ y hy.2) (rowVertices_eq hX.apply_zero hX.right hX.mem_right rfl)
    (rowVertices_eq hX.apply_zero hX.left hX.mem_left (hu0 _ (by norm_num)))
    (fun y hy => (h₃ y hy).symm) hT₁ ho₁
  exact ⟨_, _, T₁, W₂, hm₁, .trans _ _ _ i₁ i₂, r₂⟩

end FurtherTheorems.SLnInjective
