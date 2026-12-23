/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RefilledPicture
import Canon.Lemmas.FurtherTheorems.SLnInjective.WindowTangle

/-!
# Tangles over a face with vertical strands above the vertices

Over the vertices of a face there are framed tangles which begin with vertical strands, or with
another framed tangle between vertical strands, and are the same above them.

## Main results

* `FurtherTheorems.SLnInjective.facePicture_eq`: the picture over the face.
* `FurtherTheorems.SLnInjective.isOver_of_eq`: the tangles fit over the vertices.
* `FurtherTheorems.SLnInjective.exists_tangles`: the framed tangles.
-/

open scoped Manifold ContDiff
open Set Skein TangleB CategoryTheory MonoidalCategory Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {w : Fin 3 → List Bool} {P : List (ℝ × Bool)}

/-- The vertical strands in the box over a face continue the picture at the bottom. -/
theorem shiftPair_image_vertPicture_rowPlaces (n : ℕ) (w : Fin 3 → List Bool)
    (P : List (ℝ × Bool)) :
    shiftPair !₂[1 / 8, 3, 0] '' vertPicture 1 (rowPlaces n w P) =
      {y ∈ rowPicture n w P | y.1 0 ∈ Icc (1 / 8) (9 / 8)} := by
  have e : ∀ (p : ℝ × Bool) (t : ℝ), (!₂[t, -p.1, 0] + !₂[1 / 8, 3, 0] : Space) =
      !₂[t + 1 / 8, 3 - p.1, 0] := fun p t => by
    ext i
    fin_cases i <;> simp
    ring
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h0, p, hp, h⟩ := mem_vertPicture.1 hz
    have hs : (shiftPair !₂[1 / 8, 3, 0] z).1 0 = z.1 0 + 1 / 8 := rfl
    have h1 : (shiftPair !₂[1 / 8, 3, 0] z).1 0 ∈ Icc (1 / 8 : ℝ) (9 / 8) := by
      rw [hs]
      constructor <;> linarith [h0.1, h0.2]
    refine ⟨(mem_rowPicture_iff h1.1).2 ⟨p, hp, ?_⟩, h1⟩
    rw [hs, ← e, ← shiftPair_image_upRay]
    exact mem_image_of_mem _ h
  · rintro ⟨hy, h0⟩
    obtain ⟨p, hp, h⟩ := (mem_rowPicture_iff h0.1).1 hy
    rw [← sub_add_cancel (y.1 0) (1 / 8), ← e, ← shiftPair_image_upRay] at h
    obtain ⟨z, hz, rfl⟩ := h
    have hs : (shiftPair !₂[1 / 8, 3, 0] z).1 0 - 1 / 8 = z.1 0 := add_sub_cancel_right _ _
    rw [hs] at hz
    exact ⟨z, mem_vertPicture.2 ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, p, hp, hz⟩, rfl⟩

/-- The picture over a face of a web with the vertices `P` and, above them, a tangle that begins
with vertical strands. -/
theorem facePicture_eq {a c : ℕ} {T : FramedTangleB a c} {X : Set (TangentPair (𝓡 3) Space)}
    (hT : tanglePicture T = vertPicture 1 (rowPlaces n w P) ∪ X) :
    facePicture n w P T =
      {y ∈ rowPicture n w P | y.1 0 ≤ 9 / 8} ∪ shiftPair !₂[1 / 8, 3, 0] '' X := by
  rw [facePicture, hT, image_union, shiftPair_image_vertPicture_rowPlaces, ← union_assoc]
  congr 1
  ext y
  constructor
  · rintro (h | h)
    exacts [⟨h.1, by linarith [h.2]⟩, ⟨h.1, h.2.2⟩]
  · rintro ⟨h, h'⟩
    exact (lt_or_ge (y.1 0) (1 / 8)).imp (⟨h, ·⟩) fun h0 => ⟨h, h0, h'⟩

/-- A tangle that begins with vertical strands continues the picture at the bottom of a face. -/
theorem isOver_of_eq {a c : ℕ} {T : FramedTangleB a c} {X : Set (TangentPair (𝓡 3) Space)}
    (hT : tanglePicture T = vertPicture 1 (rowPlaces n w P) ∪ X) (hX : ∀ y ∈ X, 1 / 16 ≤ y.1 0) :
    IsOver n w P T := by
  intro y hy
  have h0 : (shiftPair !₂[1 / 8, 3, 0] y).1 0 = y.1 0 + 1 / 8 := rfl
  rw [hT, mem_union, or_iff_left fun h => hy.not_ge (hX y h),
    ← (bijective_shiftPair !₂[1 / 8, 3, 0]).1.mem_set_image, shiftPair_image_vertPicture_rowPlaces]
  refine ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, ?_, ?_⟩⟩
  · linarith [h.2.1]
  · linarith [h.1]
  · linarith

/-- **Framed tangles with a common upper part.**  Let the framed tangles `C i` have the upper ends
`D` and no lower ends.  Each of them, between vertical strands at the places `L` and `R`, and
vertical strands at all places are the lower parts of framed tangles with the same upper part, which
is a member of `g`. -/
theorem exists_tangles {ι : Type*} [Nonempty ι] {a k : ι → ℕ} {C : ∀ i, FramedTangleB (a i) (k i)}
    (hC : ∀ i, IsPlain (C i)) {X Y : ℝ} (hX : 0 < X) (hw : ∀ i, X + (C i).width = Y)
    (hh : ∀ i, (C i).height = 1) {y : List Bool} {K : ι → (FT.of [] ⟶ FT.of y)}
    (hK : ∀ i, FT.IsMember (K i) (C i)) {L D R : List (ℝ × Bool)} (hD : D.map Prod.snd = y)
    (hLDR : (L ++ D ++ R).Pairwise fun a b => a.1 < b.1) (hL : ∀ a ∈ L, 0 < a.1 ∧ a.1 < X)
    (hDX : ∀ a ∈ D, X < a.1 ∧ a.1 < Y) (hR : ∀ a ∈ R, Y < a.1)
    (htop : ∀ i (z : TangentPair (𝓡 3) Space), z.1 0 = 1 →
      (z ∈ shiftPair (boxCoord (X, 0, 0)) '' tanglePicture (C i) ↔ z ∈ vertPicture 1 D))
    (g : (FT.of (L.map Prod.snd) ⊗ FT.of y) ⊗ FT.of (R.map Prod.snd) ⟶ FT.of []) :
    ∃ U : Set (TangentPair (𝓡 3) Space), (∀ z ∈ U, 1 ≤ z.1 0) ∧
      (∃ (a k : ℕ) (T : FramedTangleB a k), IsPlain T ∧ FT.IsMember g T ∧
        tanglePicture T = vertPicture 1 (L ++ D ++ R) ∪ U) ∧
      ∀ i, ∃ (a k : ℕ) (T : FramedTangleB a k), IsPlain T ∧
        FT.IsMember (((FT.of (L.map Prod.snd) ◁ K i) ▷ FT.of (R.map Prod.snd)) ≫ g) T ∧
        tanglePicture T = vertPicture 1 (L ++ R) ∪
          (shiftPair (boxCoord (X, 0, 0)) '' tanglePicture (C i) ∪ U) := by
  obtain ⟨W, hYW, hRW⟩ : ∃ W : ℝ, Y < W ∧ ∀ a ∈ R, a.1 < W := by
    obtain ⟨B, hB⟩ := (R.map Prod.fst).toFinset.bddAbove
    refine ⟨max Y B + 1, by linarith [le_max_left Y B], fun a ha => ?_⟩
    have := hB (List.mem_toFinset.2 (List.mem_map_of_mem ha))
    linarith [le_max_right Y B]
  obtain ⟨⟨hLp, -⟩, hRp, -⟩ := (List.pairwise_append.1 hLDR).imp List.pairwise_append.1 id
  have i₀ : ι := Classical.arbitrary ι
  have hXY : X < Y := by
    have := (C i₀).width_pos
    linarith [hw i₀]
  choose a' k' M hM1 hM2 hM3 hM4 hM5 using fun i => exists_beside (hC i) (hK i) hLp hRp hX hL
    (W := W) (by rw [hw]; exact hYW) fun a ha => ⟨by rw [hw]; exact hR a ha, hRW a ha⟩
  obtain ⟨V, hV1, hV2, hV3, hV4, hV5⟩ := exists_vertical_strands hLDR (hX.trans (hXY.trans hYW))
    one_pos fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact ⟨(hL a ha).1, by linarith [(hL a ha).2]⟩
        · exact ⟨by linarith [(hDX a ha).1], by linarith [(hDX a ha).2]⟩
      · exact ⟨by linarith [hR a ha], hRW a ha⟩
  subst hD
  rw [List.map_append, List.map_append] at hV4
  have hpic : ∀ i (z : TangentPair (𝓡 3) Space), z.1 0 = 1 →
      (z ∈ tanglePicture (M i) ↔ z ∈ tanglePicture V) := fun i z hz => by
    rw [hM5, hV5, hh, vertPicture_append, vertPicture_append, mem_union, mem_union, mem_union,
      mem_union, htop i z hz]
  have hends : ∀ i (x : ℝ) v, ((x, 0, 1), v) ∈ (M i).orientedCarrier ↔
      ((x, 0, 1), v) ∈ V.orientedCarrier := fun i x v => by
    rw [mem_orientedCarrier_iff_exists, mem_orientedCarrier_iff_exists]
    exact exists_congr fun f => hpic i _ rfl
  obtain ⟨N, N', T, U, h', -, hU, hT⟩ := exists_above (ι := Option ι) (W := W) (h := 1)
    (a := fun i => i.elim _ a') (c := fun i => i.elim _ k')
    (M := fun | none => V | some i => M i) (fun | none => hV3 | some i => hM3 i)
    (u := fun i => i.elim _ fun _ => _) (m := fun | none => 𝟙 _ | some i => _)
    (fun | none => hV4 | some i => hM4 i) (fun | none => hV1 | some i => hM1 i)
    (fun | none => hV2 | some i => (hM2 i).trans (hh i)) (fun i j x v => by
      rcases i with _ | i <;> rcases j with _ | j
      exacts [id, (hends j x v).2, (hends i x v).1, fun h => (hends j x v).2 ((hends i x v).1 h)]) g
  refine ⟨U, hU, ?_, fun i => ?_⟩
  · obtain ⟨h1, h2, -, -, h3⟩ := hT none
    have h4 : FT.IsMember (𝟙 _ ≫ g) (T none) := h2
    rw [Category.id_comp] at h4
    exact ⟨_, _, T none, h1, h4, h3.trans (congrArg (· ∪ U) hV5)⟩
  · obtain ⟨h1, h2, -, -, h3⟩ := hT (some i)
    refine ⟨_, _, T (some i), h1, h2, h3.trans ?_⟩
    show tanglePicture (M i) ∪ U = _
    rw [hM5, hh, vertPicture_append]
    ac_rfl

end FurtherTheorems.SLnInjective
