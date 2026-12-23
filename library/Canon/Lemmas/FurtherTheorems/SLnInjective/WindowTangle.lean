/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BottomLayer
import Canon.Lemmas.FurtherTheorems.SLnInjective.PluggedMember
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsEnds

/-!
# Framed tangles in a window

A class of framed tangles has a member between given vertical strands, over given places, which ends
in vertical strands below the rest of the tangle.

## Main results

* `FurtherTheorems.SLnInjective.exists_over`: a member of a class over given places.
* `FurtherTheorems.SLnInjective.exists_windowTangle`: a member of a class in a window, between vertical
  strands and below any other tangle.
-/

open scoped Manifold ContDiff
open Set Skein TangleB CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a c : ℕ}

/-- The oriented points of a framed tangle are those of its picture. -/
theorem mem_orientedCarrier_iff_exists {T : FramedTangleB a c} {p v : ℝ × ℝ × ℝ} :
    (p, v) ∈ T.orientedCarrier ↔ ∃ f : Space,
      (⟨boxCoord p, boxCoord v, f⟩ : TangentPair (𝓡 3) Space) ∈ tanglePicture T := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_mem_framing (mem_carrier_of_mem_orientedCarrier h)
    exact ⟨_, p, v, f, h, hf, 1, 0, one_pos, rfl⟩
  · rintro ⟨f, q, v', f', hv, -, b, r, -, e⟩
    obtain rfl := boxCoord.injective (congrArg Sigma.fst e)
    obtain rfl := boxCoord.injective (congrArg (fun z : TangentPair (𝓡 3) Space => z.2.1) e)
    exact hv

/-- The points of vertical strands. -/
theorem mem_vertPicture {H : ℝ} {L : List (ℝ × Bool)} {z : TangentPair (𝓡 3) Space} :
    z ∈ vertPicture H L ↔ z.1 0 ∈ Icc 0 H ∧
      ∃ a ∈ L, z ∈ upRay !₂[z.1 0, -a.1, 0] (dirSign (!a.2) • !₂[1, 0, 0]) := by
  simp only [vertPicture, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨a, ha, t, hz⟩
    have h0 : z.1 0 = t := by rw [fst_of_mem_upRay hz]; simp
    exact ⟨h0 ▸ t.2, a, ha, h0 ▸ hz⟩
  · rintro ⟨h0, a, ha, hz⟩
    exact ⟨a, ha, ⟨_, h0⟩, hz⟩

/-- Vertical strands are over their places. -/
theorem exists_fst_eq_of_mem_vertPicture {H x : ℝ} {L : List (ℝ × Bool)}
    {z : TangentPair (𝓡 3) Space} (h : z ∈ vertPicture H L) (hz : z.1 1 = -x) :
    ∃ a ∈ L, a.1 = x := by
  obtain ⟨-, a, ha, h1⟩ := mem_vertPicture.1 h
  rw [fst_of_mem_upRay h1] at hz
  exact ⟨a, ha, neg_injective hz⟩

/-- Vertical strands start at the bottom. -/
theorem exists_mem_vertPicture {H : ℝ} (hH : 0 ≤ H) {L : List (ℝ × Bool)} {a : ℝ × Bool}
    (ha : a ∈ L) : ∃ z ∈ vertPicture H L, z.1 = boxCoord (a.1, 0, 0) :=
  ⟨⟨boxCoord (a.1, 0, 0), dirSign (!a.2) • !₂[1, 0, 0], upVector⟩, mem_vertPicture.2
    ⟨⟨le_rfl, hH⟩, a, ha, 1, 1, 0, one_pos, one_pos, tangentPair_ext (by
      ext i
      fin_cases i <;> simp [boxCoord_apply]) (one_smul ℝ _).symm
        (by rw [one_smul, zero_smul, add_zero])⟩, rfl⟩

/-- The directions of vertical strands at the bottom. -/
theorem exists_mem_upRay_iff {x : ℝ} {s : Bool} {v : ℝ × ℝ × ℝ} :
    (∃ f : Space, (⟨boxCoord (x, 0, 0), boxCoord v, f⟩ : TangentPair (𝓡 3) Space) ∈
      upRay !₂[0, -x, 0] (dirSign (!s) • !₂[1, 0, 0])) ↔
        v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < if s = true then -v.2.2 else v.2.2 := by
  constructor
  · rintro ⟨f, α, β, γ, hα, -, e⟩
    have h : ∀ i, boxCoord v i = (α • dirSign (!s) • !₂[1, 0, 0] : Space) i := fun i =>
      congrArg (fun z : TangentPair (𝓡 3) Space => (show Space from z.2.1) i) e
    have h0 : v.2.2 = α * (dirSign (!s) * 1) := h 0
    have h1 : -v.1 = α * (dirSign (!s) * 0) := h 1
    have h2 : -v.2.1 = α * (dirSign (!s) * 0) := h 2
    refine ⟨by simpa using h1, by simpa using h2, ?_⟩
    rw [h0]
    cases s <;> simpa [dirSign] using hα
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨x', y', z'⟩ := v
    obtain rfl : x' = 0 := h1
    obtain rfl : y' = 0 := h2
    refine ⟨(1 : ℝ) • upVector + (0 : ℝ) • dirSign (!s) • !₂[1, 0, 0],
      if s = true then -z' else z', 1, 0, h3, one_pos, tangentPair_ext ?_ ?_ rfl⟩
    · ext i
      fin_cases i <;> simp [boxCoord_apply]
    · ext i
      cases s <;> fin_cases i <;> simp [boxCoord_apply, dirSign]

/-- **A member of a class over given places.**  Near the bottom it consists of vertical strands over
the places `D`, and it ends in vertical strands at the top. -/
theorem exists_over {D : List (ℝ × Bool)} {w : ℝ} (hw : 0 < w)
    (hD : D.Pairwise fun a b => a.1 < b.1) (hDw : ∀ a ∈ D, 0 < a.1 ∧ a.1 < w) {u y : List Bool}
    (hu : D.map Prod.snd = u) (K : FT.of u ⟶ FT.of y) :
    ∃ (a c : ℕ) (T : FramedTangleB a c) (D' : List (ℝ × Bool)) (h : ℝ), 0 < h ∧ T.width = w ∧
      T.height = h + 1 ∧ IsPlain T ∧ FT.IsMember K T ∧ D'.map Prod.snd = y ∧
      (D'.Pairwise fun a b => a.1 < b.1) ∧ (∀ a ∈ D', 0 < a.1 ∧ a.1 < w) ∧
      (∀ z : TangentPair (𝓡 3) Space, z.1 0 < 1 → (z ∈ tanglePicture T ↔ z ∈ vertPicture 1 D)) ∧
      ∀ z : TangentPair (𝓡 3) Space, h < z.1 0 →
        (z ∈ tanglePicture T ↔ z ∈ vertPicture (h + 1) D') := by
  subst hu
  obtain ⟨V, hV1, hV2, hV3, hV4, hV5⟩ := exists_vertical_strands hD hw one_pos hDw
  obtain ⟨N, k, T, U, h, hh, hU, hT⟩ := exists_above (ι := Unit) (M := fun _ => V) (fun _ => hV3)
    (m := fun _ => 𝟙 _) (fun _ => hV4) (fun _ => hV1) (fun _ => hV2) (fun _ _ _ _ h => h) K
  obtain ⟨hT1, hT2, hT3, hT4, hT5⟩ := hT ()
  obtain ⟨D', hD', hmem, hword⟩ := (T ()).toTangleB.exists_list_faceWord_eq_map_snd true
  obtain rfl : D'.map Prod.snd = y := hword.symm.trans hT2.1.2
  rw [Category.id_comp] at hT2
  have hDw' : ∀ a ∈ D', 0 < a.1 ∧ a.1 < w := by
    rintro ⟨x, s⟩ ha
    obtain ⟨i, hi⟩ := (hmem x s).1 ha
    have h1 : (T ()).arc i (if s = true then 0 else 1) ∈
        TangleB.endLines (T ()).width (T ()).height := by
      split_ifs
      exacts [(T ()).arc_zero_mem i, (T ()).arc_one_mem i]
    rw [hi, hT3] at h1
    exact ⟨h1.1, h1.2.1⟩
  obtain ⟨V', hV1', hV2', hV3', hV4', hV5'⟩ := exists_vertical_strands hD' hw one_pos hDw'
  have hends : ∀ x v, ((x, 0, 0), v) ∈ V'.orientedCarrier ↔
      ((x, 0, (T ()).height), v) ∈ (T ()).orientedCarrier := by
    intro x v
    have h1 := mem_face_iff hT1.vertical true x v
    simp only [if_true] at h1
    rw [h1, mem_orientedCarrier_iff_exists, hV5']
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨-, ⟨x', s⟩, ha, hf⟩ := mem_vertPicture.1 hf
      obtain rfl : x = x' := neg_injective
        (congrArg (fun p : Space => p 1) (fst_of_mem_upRay hf))
      exact ⟨s, (hmem x s).1 ha, exists_mem_upRay_iff.1 ⟨f, hf⟩⟩
    · rintro ⟨s, ha, hv⟩
      obtain ⟨f, hf⟩ := exists_mem_upRay_iff.2 hv
      exact ⟨f, mem_vertPicture.2 ⟨⟨le_rfl, zero_le_one⟩, (x, s), (hmem x s).2 ha, hf⟩⟩
  obtain ⟨N', k', T', hTs, hTb, hP⟩ := FramedTangleB.exists_isProduct (T₁ := V') (T₂ := T ())
    (hV1'.trans hT3.symm) hends hV3'.straight hT1.straight hV3'.blackboard hT1.blackboard
  have hpic := tanglePicture_of_isProduct hV3' hT1 hP
  refine ⟨N', k', T', D', h, zero_lt_one.trans hh, hP.1.width_right.trans hT3, ?_,
    hV3'.of_isProduct hT1 hP hTs hTb, ?_, rfl, hD', hDw', fun z hz => ?_, fun z hz => ?_⟩
  · rw [hP.1.height_eq, hV2', hT4, add_comm]
  · simpa using isMember_comp hT2 hV4' hP
  · rw [hpic, hT5, hV5, hV5']
    refine ⟨?_, fun h => .inl (.inl h)⟩
    rintro ((h | h) | ⟨z', hz', rfl⟩)
    · exact h
    · exact absurd hz (hU z h).not_gt
    · have h0 : z'.1 0 + (T ()).height < 1 := hz
      linarith [(mem_vertPicture.1 hz').1.1]
  · rw [hpic, hV5', hT4]
    have e : ∀ (t x : ℝ), (!₂[t, -x, 0] + boxCoord (0, 0, h) : Space) = !₂[t + h, -x, 0] :=
      fun t x => by
        ext i
        fin_cases i <;> simp [boxCoord_apply]
    constructor
    · rintro (⟨p, v, f, hv, -, b, r, -, rfl⟩ | ⟨z', hz', rfl⟩)
      · have h0 := ((T ()).snd_snd_mem_Icc_of_mem_orientedCarrier hv).2
        exact absurd hz (hT4 ▸ h0).not_gt
      · obtain ⟨h0, a, ha, h1⟩ := mem_vertPicture.1 hz'
        have e0 : (shiftPair (boxCoord (0, 0, h)) z').1 0 = z'.1 0 + h := rfl
        refine mem_vertPicture.2 ⟨⟨?_, ?_⟩, a, ha, ?_⟩
        · linarith [h0.1]
        · linarith [h0.2]
        · rw [e0, ← e, ← shiftPair_image_upRay]
          exact mem_image_of_mem _ h1
    · intro h0
      obtain ⟨h1, a, ha, h2⟩ := mem_vertPicture.1 h0
      rw [← sub_add_cancel (z.1 0) h, ← e, ← shiftPair_image_upRay] at h2
      obtain ⟨z', hz', rfl⟩ := h2
      refine .inr ⟨z', mem_vertPicture.2 ?_, rfl⟩
      have e0 : z'.1 0 = (shiftPair (boxCoord (0, 0, h)) z').1 0 - h := by
        rw [fst_of_mem_upRay hz']
        rfl
      exact ⟨⟨by linarith, by linarith [h1.2]⟩, a, ha, e0 ▸ hz'⟩

/-- **A framed tangle in a window.**  Between the vertical strands over the places `L` and `R` there
is, in the window from `X` to `Y`, a member of the class `K` over the places `D`.  At the heights
from `h` to `h + 1` there are only vertical strands, and above them a member of the class `g`. -/
theorem exists_windowTangle {L D R : List (ℝ × Bool)} {X Y : ℝ} (hX : 0 < X) (hXY : X < Y)
    (hL : L.Pairwise fun a b => a.1 < b.1) (hD : D.Pairwise fun a b => a.1 < b.1)
    (hR : R.Pairwise fun a b => a.1 < b.1) (hLX : ∀ a ∈ L, 0 < a.1 ∧ a.1 < X)
    (hDX : ∀ a ∈ D, X < a.1 ∧ a.1 < Y) (hRY : ∀ a ∈ R, Y < a.1) {y u : List Bool}
    (K : FT.of (D.map Prod.snd) ⟶ FT.of y)
    (g : (FT.of (L.map Prod.snd) ⊗ FT.of y) ⊗ FT.of (R.map Prod.snd) ⟶ FT.of u) :
    ∃ (a c : ℕ) (T : FramedTangleB a c) (D' : List (ℝ × Bool)) (h : ℝ), 0 < h ∧ IsPlain T ∧
      FT.IsMember (((FT.of (L.map Prod.snd) ◁ K) ▷ FT.of (R.map Prod.snd)) ≫ g) T ∧
      D'.map Prod.snd = y ∧ (D'.Pairwise fun a b => a.1 < b.1) ∧ (∀ a ∈ D', X < a.1 ∧ a.1 < Y) ∧
      (∀ x : ℝ, (x, 0, 0) ∈ T.carrier ↔ ∃ a ∈ L ++ D ++ R, a.1 = x) ∧
      (∀ p ∈ T.carrier, p.2.2 < h + 1 → (∃ a ∈ L ++ R, a.1 = p.1) ∨ p.1 ∈ Ioo X Y) ∧
      ∀ z : TangentPair (𝓡 3) Space, z.1 0 ∈ Ioo h (h + 1) → (z ∈ tanglePicture T ↔
        ∃ a ∈ L ++ D' ++ R, z ∈ upRay !₂[z.1 0, -a.1, 0] (dirSign (!a.2) • !₂[1, 0, 0])) := by
  -- the tangle in the window
  obtain ⟨a₀, c₀, T₀, D₀, h, hh, hT1, hT2, hT3, hT4, hD₀, hD₀s, hD₀w, hbot, htop⟩ := exists_over
    (D := D.map fun a => (a.1 - X, a.2)) (sub_pos.2 hXY)
    (List.pairwise_map.2 (hD.imp fun h => sub_lt_sub_right h _))
    (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact ⟨sub_pos.2 (hDX b hb).1, sub_lt_sub_right (hDX b hb).2 _⟩)
    (u := D.map Prod.snd) (by rw [List.map_map]; rfl) K
  -- the strands beside it
  obtain ⟨W, hW⟩ : ∃ W : ℝ, Y < W ∧ ∀ a ∈ R, a.1 < W := by
    obtain ⟨B, hB⟩ := (R.map Prod.fst).toFinset.bddAbove
    refine ⟨max Y B + 1, by linarith [le_max_left Y B], fun a ha => ?_⟩
    have := hB (List.mem_toFinset.2 (List.mem_map_of_mem ha))
    linarith [le_max_right Y B]
  obtain ⟨a₁, c₁, M, hM1, hM2, hM3, hM4, hM5⟩ := exists_beside hT3 hT4 hL hR hX hLX (W := W)
    (by rw [hT1]; linarith [hW.1]) fun a ha => ⟨by rw [hT1]; linarith [hRY a ha], hW.2 a ha⟩
  -- the upper part
  obtain ⟨N, k, T, U, h', hh', hU, hT⟩ := exists_above (ι := Unit) (M := fun _ => M)
    (fun _ => hM3) (m := fun _ => _) (fun _ => hM4) (fun _ => hM1) (fun _ => hM2.trans hT2)
    (fun _ _ _ _ h => h) g
  obtain ⟨hT1', hT2', hT3', hT4', hT5'⟩ := hT ()
  have key : ∀ z : TangentPair (𝓡 3) Space, z.1 0 < h + 1 → (z ∈ tanglePicture (T ()) ↔
      (z ∈ vertPicture (h + 1) L ∨ z ∈ vertPicture (h + 1) R) ∨
        ∃ z' ∈ tanglePicture T₀, shiftPair (boxCoord (X, 0, 0)) z' = z) := by
    intro z hz
    rw [hT5', hM5, hT2]
    constructor
    · rintro (((hz' | hz') | hz') | hz')
      exacts [.inl (.inl hz'), .inr hz', .inl (.inr hz'), absurd hz (hU z hz').not_gt]
    · rintro ((hz' | hz') | hz')
      exacts [.inl (.inl (.inl hz')), .inl (.inr hz'), .inl (.inl (.inr hz'))]
  refine ⟨_, _, T (), D₀.map fun a => (a.1 + X, a.2), h, hh, hT1', hT2', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_map, ← hD₀]
    exact List.map_congr_left fun _ _ => rfl
  · exact List.pairwise_map.2 (hD₀s.imp fun h => add_lt_add_left h _)
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    have := hD₀w b hb
    exact ⟨by linarith, by linarith⟩
  · intro x
    rw [mem_carrier_iff_mem_tanglePicture]
    simp only [List.mem_append]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hz0 : z.1 0 = 0 := by rw [hzx]; rfl
      have hz1 : z.1 1 = -x := by rw [hzx]; rfl
      rcases (key z (by linarith)).1 hz with (hz | hz) | ⟨z', hz', rfl⟩
      · obtain ⟨a, ha, h1⟩ := exists_fst_eq_of_mem_vertPicture hz hz1
        exact ⟨a, .inl (.inl ha), h1⟩
      · obtain ⟨a, ha, h1⟩ := exists_fst_eq_of_mem_vertPicture hz hz1
        exact ⟨a, .inr ha, h1⟩
      · have h2 : z'.1 0 + 0 = 0 := hz0
        have h3 : z'.1 1 + -X = -x := hz1
        obtain ⟨a, ha, h1⟩ := exists_fst_eq_of_mem_vertPicture ((hbot z' (by linarith)).1 hz')
          (show z'.1 1 = -(x - X) by linarith)
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact ⟨b, .inl (.inr hb), by simpa using h1⟩
    · rintro ⟨a, ha, rfl⟩
      have h0 : ∀ z : TangentPair (𝓡 3) Space, z.1 = boxCoord (a.1, 0, 0) → z.1 0 < h + 1 :=
        fun z hz => by
          rw [hz]
          show (0 : ℝ) < h + 1
          linarith
      rcases ha with (ha | ha) | ha
      · obtain ⟨z, hz, e⟩ := exists_mem_vertPicture (by linarith : 0 ≤ h + 1) ha
        exact ⟨z, (key z (h0 z e)).2 (.inl (.inl hz)), e⟩
      · obtain ⟨z, hz, e⟩ := exists_mem_vertPicture zero_le_one
          (List.mem_map_of_mem (f := fun a => (a.1 - X, a.2)) ha)
        have e' : (shiftPair (boxCoord (X, 0, 0)) z).1 = boxCoord (a.1, 0, 0) := by
          show z.1 + _ = _
          rw [e, ← map_add]
          simp
        exact ⟨_, (key _ (h0 _ e')).2 (.inr ⟨z, (hbot z (by rw [e]; exact zero_lt_one)).2 hz, rfl⟩),
          e'⟩
      · obtain ⟨z, hz, e⟩ := exists_mem_vertPicture (by linarith : 0 ≤ h + 1) ha
        exact ⟨z, (key z (h0 z e)).2 (.inl (.inr hz)), e⟩
  · intro p hp hph
    obtain ⟨z, hz, hzp⟩ := mem_carrier_iff_mem_tanglePicture.1 hp
    have hz0 : z.1 0 = p.2.2 := by rw [hzp]; rfl
    have hz1 : z.1 1 = -p.1 := by rw [hzp]; rfl
    simp only [List.mem_append]
    rcases (key z (by linarith)).1 hz with (hz | hz) | ⟨z', ⟨q, v, f, hv, -, b, r, -, rfl⟩, rfl⟩
    · obtain ⟨a, ha, h1⟩ := exists_fst_eq_of_mem_vertPicture hz hz1
      exact .inl ⟨a, .inl ha, h1⟩
    · obtain ⟨a, ha, h1⟩ := exists_fst_eq_of_mem_vertPicture hz hz1
      exact .inl ⟨a, .inr ha, h1⟩
    · have h1 := T₀.fst_mem_Ioo_of_mem_orientedCarrier hv
      have h2 : -q.1 + -X = -p.1 := hz1
      rw [hT1] at h1
      exact .inr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · intro z hz
    have h1 : (∃ z' ∈ tanglePicture T₀, shiftPair (boxCoord (X, 0, 0)) z' = z) ↔
        z ∈ vertPicture (h + 1) (D₀.map fun a => (a.1 + X, a.2)) := by
      rw [← shiftPair_image_vertPicture]
      refine exists_congr fun z' => and_congr_left fun e => htop z' ?_
      have h2 : z'.1 0 + 0 = z.1 0 := congrArg (fun z : TangentPair (𝓡 3) Space => z.1 0) e
      linarith [hz.1]
    have h2 : z.1 0 ∈ Icc 0 (h + 1) := ⟨hh.le.trans hz.1.le, hz.2.le⟩
    rw [key z hz.2, h1]
    simp only [mem_vertPicture, h2, true_and, List.mem_append, or_and_right, exists_or]
    exact or_right_comm

end FurtherTheorems.SLnInjective
