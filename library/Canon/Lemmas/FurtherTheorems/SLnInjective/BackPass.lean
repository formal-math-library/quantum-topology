/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanPass
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersPut
import Canon.Lemmas.FurtherNotions.KirbySteps.Layers

/-!
# Strands that pass behind others

Strands that move to the right behind vertical strands are a member of the inverse of the braiding:
above the braid in which the vertical strands pass in front of them to the right, they are isotopic
to vertical strands.

## Main definition

* `FurtherTheorems.SLnInjective.movedStrand`: the strands of such a braid.

## Main results

* `FurtherTheorems.SLnInjective.exists_back_pass`: the braid with its picture.
* `FurtherTheorems.SLnInjective.exists_backRow`: the same between vertical strands.
-/

open scoped ContDiff Manifold
open Set Skein CategoryTheory MonoidalCategory TangleB FurtherNotions.KirbySteps

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {D B : List (ℝ × Bool)} {δ W H : ℝ} {q : ℝ → ℝ × ℝ}

open Classical in
/-- The strands of `B` are moved along the plane curve `q`, other strands are vertical. -/
def movedStrand (B : List (ℝ × Bool)) (q : ℝ → ℝ × ℝ) (a : ℝ × Bool) (z : ℝ) : ℝ × ℝ :=
  if a ∈ B then (a.1 + (q z).1, (q z).2) else (a.1, 0)

/-- A moved strand. -/
theorem movedStrand_of_mem {a : ℝ × Bool} (ha : a ∈ B) :
    movedStrand B q a = fun z => (a.1 + (q z).1, (q z).2) :=
  funext fun _ => if_pos ha

/-- A vertical strand. -/
theorem movedStrand_of_notMem {a : ℝ × Bool} (ha : a ∉ B) :
    movedStrand B q a = fun _ => (a.1, 0) :=
  funext fun _ => if_neg ha

/-- Strands that move to the right behind vertical strands form a braid in layers. -/
theorem isLayered_movedStrand (hD : D.Pairwise fun a b => a.1 < b.1)
    (hB : B.Pairwise fun a b => a.1 < b.1) (hW : 0 < W) (hH : 0 < H)
    (hDW : ∀ a ∈ D, 0 < a.1 ∧ a.1 < W) (hBW : ∀ p ∈ B, 0 < p.1 ∧ p.1 + δ < W)
    (hBD : ∀ p ∈ B, ∀ a ∈ D, p.1 < a.1 ∧ a.1 < p.1 + δ) (hq : ContDiff ℝ ∞ q)
    (hx : ∀ z ∈ Icc 0 H, (q z).1 ∈ Icc 0 δ) (hy : ∀ z ∈ Icc 0 H, (q z).2 ∈ Ico 0 1)
    (h0 : (q 0).2 = 0) (h1 : (q H).2 = 0)
    (hb : ∀ z ∈ Icc 0 H, (q z).1 ∈ Ioo 0 δ → 0 < (q z).2) :
    IsLayered W H (D ++ B) (movedStrand B q) := by
  have hDB : ∀ a ∈ D, a ∉ B := fun a ha ha' => lt_irrefl _ (hBD a ha' a ha).1
  have hpD : ∀ a ∈ D, movedStrand B q a = fun _ => (a.1, 0) := fun a ha =>
    movedStrand_of_notMem (hDB a ha)
  have hpB : ∀ a ∈ B, movedStrand B q a = fun z => (a.1 + (q z).1, (q z).2) := fun a ha =>
    movedStrand_of_mem ha
  refine ⟨hW, hH, fun a ha => ?_, fun a ha z hz => ?_, fun a ha => ?_, fun a ha => ?_,
    fun z hz => List.pairwise_append.2 ⟨?_, ?_, fun a ha b hb' e => ?_⟩⟩
  · rcases List.mem_append.1 ha with ha | ha
    · rw [hpD a ha]
      exact contDiff_const
    · rw [hpB a ha]
      exact (contDiff_const.add hq.fst).prodMk hq.snd
  · rcases List.mem_append.1 ha with ha | ha
    · rw [hpD a ha]
      exact ⟨(hDW a ha).1, (hDW a ha).2, by norm_num, by norm_num⟩
    · rw [hpB a ha]
      have h2 := hBW a ha
      have h3 := hx z hz
      have h4 := hy z hz
      refine ⟨?_, ?_, ?_, h4.2⟩ <;> simp only <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1]
  · rcases List.mem_append.1 ha with ha | ha
    · rw [hpD a ha]
    · rw [hpB a ha, h0]
  · rcases List.mem_append.1 ha with ha | ha
    · rw [hpD a ha]
    · rw [hpB a ha, h1]
  · refine hD.imp_of_mem fun {a b} ha hb' h e => absurd e ?_
    rw [hpD a ha, hpD b hb']
    exact h.ne
  · refine hB.imp_of_mem fun {a b} ha hb' h e => absurd e ?_
    rw [hpB a ha, hpB b hb']
    simpa using h.ne
  · rw [hpD a ha, hpB b hb'] at e ⊢
    simp only at e ⊢
    have := hBD b hb' a ha
    exact hb z hz ⟨by linarith, by linarith⟩

section

variable (hD : D.Pairwise fun a b => a.1 < b.1) (hB : B.Pairwise fun a b => a.1 < b.1)
  (hBD : ∀ p ∈ B, ∀ a ∈ D, p.1 < a.1 ∧ a.1 < p.1 + δ) {z : ℝ} (hz : (q z).1 = 0 ∨ (q z).1 = δ)
include hD hB hBD hz

/-- Before and after they pass, the strands have different abscissas. -/
theorem movedStrand_injective (i k : Fin (D ++ B).length)
    (h : (movedStrand B q ((D ++ B).get i) z).1 = (movedStrand B q ((D ++ B).get k) z).1) :
    i = k := by
  have hDB : ∀ a ∈ D, a ∉ B := fun a ha ha' => lt_irrefl _ (hBD a ha' a ha).1
  have hp : (D ++ B).Pairwise fun a b => (movedStrand B q a z).1 ≠ (movedStrand B q b z).1 := by
    refine List.pairwise_append.2 ⟨hD.imp_of_mem fun {a b} ha hb h => ?_,
      hB.imp_of_mem fun {a b} ha hb h => ?_, fun a ha b hb => ?_⟩
    · rw [movedStrand_of_notMem (hDB a ha), movedStrand_of_notMem (hDB b hb)]
      exact h.ne
    · rw [movedStrand_of_mem ha, movedStrand_of_mem hb]
      simpa using h.ne
    · rw [movedStrand_of_notMem (hDB a ha), movedStrand_of_mem hb]
      have h1 := hBD b hb a ha
      rcases hz with hz | hz <;> simp only [hz]
      · rw [add_zero]
        exact h1.1.ne'
      · exact h1.2.ne
  by_contra hik
  rcases lt_or_gt_of_ne hik with h1 | h1
  · exact List.pairwise_iff_get.1 hp i k h1 h
  · exact List.pairwise_iff_get.1 hp k i h1 h.symm

omit hD hB hz in
/-- The places of the strands. -/
theorem mem_places_iff (a : ℝ × Bool) : a ∈ D ++ B.map (fun p => (p.1 + (q z).1, p.2)) ↔
    ∃ i : Fin (D ++ B).length,
      a = ((movedStrand B q ((D ++ B).get i) z).1, ((D ++ B).get i).2) := by
  have hDB : ∀ a ∈ D, a ∉ B := fun a ha ha' => lt_irrefl _ (hBD a ha' a ha).1
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (ha | ⟨p, hp, rfl⟩)
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (List.mem_append_left B ha)
      exact ⟨i, by rw [hi, movedStrand_of_notMem (hDB a ha)]⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (List.mem_append_right D hp)
      exact ⟨i, by rw [hi, movedStrand_of_mem hp]⟩
  · rintro ⟨i, rfl⟩
    rcases List.mem_append.1 (List.get_mem (D ++ B) i) with h | h
    · rw [movedStrand_of_notMem (hDB _ h)]
      exact Or.inl h
    · rw [movedStrand_of_mem h]
      exact Or.inr ⟨_, h, rfl⟩

end

/-- **Strands that pass behind others.** The strands of `B` move along the curve `q` to the right,
behind the vertical strands of `D`. -/
theorem exists_back_pass (hD : D.Pairwise fun a b => a.1 < b.1)
    (hB : B.Pairwise fun a b => a.1 < b.1) (hW : 0 < W) (hDW : ∀ a ∈ D, 0 < a.1 ∧ a.1 < W)
    (hBW : ∀ p ∈ B, 0 < p.1 ∧ p.1 + δ < W) (hBD : ∀ p ∈ B, ∀ a ∈ D, p.1 < a.1 ∧ a.1 < p.1 + δ)
    (hq : ContDiff ℝ ∞ q) (h0 : ∀ z ≤ 1 / 4, q z = 0) (h1 : ∀ z, 7 / 8 ≤ z → q z = (δ, 0))
    (hx : ∀ z, (q z).1 ∈ Icc 0 δ) (hy : ∀ z, (q z).2 ∈ Icc 0 (1 / 2))
    (hb : ∀ z, (q z).1 ∈ Ioo 0 δ → 0 < (q z).2) :
    ∃ (a c : ℕ) (X : FramedTangleB a c), X.width = W ∧ X.height = 1 ∧ IsPlain X ∧
      FT.IsMember (back (D.map Prod.snd) (B.map Prod.snd)) X ∧
      tanglePicture X = vertPicture 1 D ∪ ⋃ p ∈ B, ⋃ z : Icc (0 : ℝ) 1,
        upRay (boxCoord (p.1 + (q z).1, (q z).2, z))
          (dirSign (!p.2) • boxCoord ((deriv q z).1, (deriv q z).2, 1)) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin (D ++ B).length → Bool, d = fun i => ((D ++ B).get i).2 := ⟨_, rfl⟩
  have hX : IsLayered W 1 (D ++ B) (movedStrand B q) :=
    isLayered_movedStrand hD hB hW one_pos hDW hBW hBD hq (fun z _ => hx z)
      (fun z _ => ⟨(hy z).1, (hy z).2.trans_lt (by norm_num)⟩) (by rw [h0 0 (by norm_num)]; rfl)
      (by rw [h1 1 (by norm_num)]) fun z _ => hb z
  -- the braid in which the vertical strands pass in front
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ × ℝ, r = fun z => q (z - 1) + q (1 - z) := ⟨_, rfl⟩
  have hr0 : ∀ z ≤ 1, r z = q (1 - z) := fun z hz => by
    rw [hr]
    simp only
    rw [h0 (z - 1) (by linarith), zero_add]
  have hr1 : ∀ z, 1 ≤ z → r z = q (z - 1) := fun z hz => by
    rw [hr]
    simp only
    rw [h0 (1 - z) (by linarith), add_zero]
  have hrq : ∀ z, ∃ t, r z = q t := fun z => (le_total z 1).elim (fun h => ⟨_, hr0 z h⟩)
    fun h => ⟨_, hr1 z h⟩
  have hrc : ContDiff ℝ ∞ r := by
    rw [hr]
    exact (hq.comp (contDiff_id.sub contDiff_const)).add (hq.comp (contDiff_const.sub contDiff_id))
  have hr00 : r 0 = (δ, 0) := by rw [hr0 0 zero_le_one, h1 _ (by norm_num)]
  have hr11 : r 1 = 0 := by rw [hr0 1 le_rfl, h0 _ (by norm_num)]
  have hr22 : r (1 + 1) = (δ, 0) := by rw [hr1 _ (by norm_num), h1 _ (by norm_num)]
  have hrx : ∀ z, (r z).1 ∈ Icc 0 δ := fun z => by
    obtain ⟨t, ht⟩ := hrq z
    exact ht ▸ hx t
  have hry : ∀ z, (r z).2 ∈ Icc 0 (1 / 2) := fun z => by
    obtain ⟨t, ht⟩ := hrq z
    exact ht ▸ hy t
  have hrb : ∀ z, (r z).1 ∈ Ioo 0 δ → 0 < (r z).2 := fun z => by
    obtain ⟨t, ht⟩ := hrq z
    exact ht ▸ hb t
  have hY : IsLayered W 1 (D ++ B) (movedStrand B r) :=
    isLayered_movedStrand hD hB hW one_pos hDW hBW hBD hrc (fun z _ => hrx z)
      (fun z _ => ⟨(hry z).1, (hry z).2.trans_lt (by norm_num)⟩) (by rw [hr00]) (by rw [hr11]; rfl)
      fun z _ => hrb z
  have hZ : IsLayered W (1 + 1) (D ++ B) (movedStrand B r) :=
    isLayered_movedStrand hD hB hW (by norm_num) hDW hBW hBD hrc (fun z _ => hrx z)
      (fun z _ => ⟨(hry z).1, (hry z).2.trans_lt (by norm_num)⟩) (by rw [hr00]) (by rw [hr22])
      fun z _ => hrb z
  have hprod := FramedTangleB.isProduct_graphBraid hX.isGraphBraid hY.isGraphBraid hZ.isGraphBraid
    (isGraphFraming_zero 1) (isGraphFraming_zero 1) (isGraphFraming_zero (1 + 1)) d
    (fun _ _ _ => rfl) (fun i z hz => ?_) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    fun _ _ _ => rfl
  swap
  · have h2 : r (z + 1) = q z := by rw [hr1 _ (by linarith [hz.1]), add_sub_cancel_right]
    simp only [movedStrand, h2]
  -- the words at the ends
  have hmap : ∀ x : ℝ, (B.map fun p => (p.1 + x, p.2)).map Prod.snd = B.map Prod.snd := fun x => by
    rw [List.map_map]
    rfl
  have hpB : ∀ x : ℝ, (B.map fun p => (p.1 + x, p.2)).Pairwise fun a b => a.1 < b.1 := fun x =>
    List.pairwise_map.2 (hB.imp fun h => add_lt_add_left h _)
  have hl0 : (B.map (fun p => (p.1 + (0 : ℝ), p.2)) ++ D).Pairwise fun a b => a.1 < b.1 :=
    List.pairwise_append.2 ⟨hpB 0, hD, fun a ha b hb => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      simpa using (hBD p hp b hb).1⟩
  have hl1 : (D ++ B.map fun p => (p.1 + δ, p.2)).Pairwise fun a b => a.1 < b.1 :=
    List.pairwise_append.2 ⟨hD, hpB δ, fun a ha b hb => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      exact (hBD p hp a ha).2⟩
  have hXb : (FramedTangleB.graphBraid hX.isGraphBraid (isGraphFraming_zero 1) d).botWord =
      B.map Prod.snd ++ D.map Prod.snd := by
    have hz : (q 0).1 = 0 := by rw [h0 0 (by norm_num)]; rfl
    refine (hX.isGraphBraid.isLevelWord_tangle_of_list d ⟨le_rfl, zero_le_one⟩
      (movedStrand_injective hD hB hBD (.inl hz)) hl0 fun a => ?_).eq_botWord.symm.trans ?_
    · rw [hd, ← mem_places_iff hBD, hz, List.mem_append, List.mem_append, or_comm]
    · rw [List.map_append, hmap]
  have hXt : (FramedTangleB.graphBraid hX.isGraphBraid (isGraphFraming_zero 1) d).topWord =
      D.map Prod.snd ++ B.map Prod.snd := by
    have hz : (q 1).1 = δ := by rw [h1 1 (by norm_num)]
    refine (hX.isGraphBraid.isLevelWord_tangle_of_list d ⟨zero_le_one, le_rfl⟩
      (movedStrand_injective hD hB hBD (.inr hz)) hl1 fun a => ?_).eq_topWord.symm.trans ?_
    · rw [hd, ← mem_places_iff hBD, hz]
    · rw [List.map_append, hmap]
  have hDB : ∀ a ∈ D, a ∉ B := fun a ha ha' => lt_irrefl _ (hBD a ha' a ha).1
  have hpD : ∀ z, D.Pairwise fun a b => (movedStrand B r a z).1 < (movedStrand B r b z).1 :=
    fun z => hD.imp_of_mem fun {a b} ha hb h => by
      rwa [movedStrand_of_notMem (hDB a ha), movedStrand_of_notMem (hDB b hb)]
  have hpB' : ∀ z, B.Pairwise fun a b => (movedStrand B r a z).1 < (movedStrand B r b z).1 :=
    fun z => hB.imp_of_mem fun {a b} ha hb h => by
      rw [movedStrand_of_mem ha, movedStrand_of_mem hb]
      exact add_lt_add_left h _
  have hYm : FT.IsMember (front (D.map Prod.snd) (B.map Prod.snd))
      (FramedTangleB.graphBraid hY.isGraphBraid (isGraphFraming_zero 1) d) := by
    have hp : Autonomous.WordCat.IsPath (D.map Prod.snd ++ B.map Prod.snd)
        (RibbonCat.braidSlabs [] (D.map Prod.snd) (B.map Prod.snd) [])
        (B.map Prod.snd ++ D.map Prod.snd) :=
      RibbonCat.isPath_cast (RibbonCat.isPath_braidSlabs _ _ _ _) (by simp) (by simp)
    have hb : front (D.map Prod.snd) (B.map Prod.snd) = FramedHom.stacking.wordClass _ hp :=
      (FT.classFunctor_map_braiding_hom _ _).symm.trans (FramedHom.stacking.real_ofWord _ hp)
    have h := IsLayered.isClassOf_braidSlabs FramedHom.stacking (L := []) (K := D) (B := B)
      (R := []) (P := movedStrand B r) (H := 1) (W := W) (by simpa using hY) ?_ ?_
      (FramedTangleB.graphBraid_isBlackboard hY.isGraphBraid d) rfl rfl
      (fun p => by simpa using hY.mem_carrier_tangle d) ?_ ?_
    · show FramedHom.IsClassOf (front _ _) _
      rw [hb]
      exact FramedHom.stacking.isClassOf_wordClass_cast _ _ rfl
        (by rw [List.map_nil, List.nil_append, List.append_nil])
        (by rw [List.map_nil, List.nil_append, List.append_nil]) h
    · rw [List.nil_append, List.append_nil]
      refine List.pairwise_append.2 ⟨hpD 0, hpB' 0, fun a ha b hb => ?_⟩
      rw [movedStrand_of_notMem (hDB a ha), movedStrand_of_mem hb]
      simp only [hr00]
      exact (hBD b hb a ha).2
    · rw [List.nil_append, List.append_nil]
      refine List.pairwise_append.2 ⟨hpB' 1, hpD 1, fun a ha b hb => ?_⟩
      rw [movedStrand_of_notMem (hDB b hb), movedStrand_of_mem ha]
      simp only [hr11]
      simpa using (hBD a ha b hb).1
    · have hz : (r 0).1 = δ := by rw [hr00]
      refine (hY.isGraphBraid.isLevelWord_tangle_of_list d ⟨le_rfl, zero_le_one⟩
        (movedStrand_injective hD hB hBD (.inr hz)) hl1 fun a => ?_).eq_botWord.symm.trans ?_
      · rw [hd, ← mem_places_iff hBD, hz]
      · rw [List.map_append, hmap]
        simp
    · have hz : (r 1).1 = 0 := by rw [hr11]; rfl
      refine (hY.isGraphBraid.isLevelWord_tangle_of_list d ⟨zero_le_one, le_rfl⟩
        (movedStrand_injective hD hB hBD (.inl hz)) hl0 fun a => ?_).eq_topWord.symm.trans ?_
      · rw [hd, ← mem_places_iff hBD, hz, List.mem_append, List.mem_append, or_comm]
      · rw [List.map_append, hmap]
        simp
  -- both braids together are isotopic to vertical strands
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ × ℝ, f = fun u z =>
    ((1 - u) * (r z).1 + u * δ, (r z).2 + u * (z * (2 - z) / 4)) := ⟨_, rfl⟩
  have hfc : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2 := by
    rw [hf]
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => r p.2 := hrc.comp contDiff_snd
    exact (((contDiff_const.sub contDiff_fst).mul h2.fst).add
      (contDiff_fst.mul contDiff_const)).prodMk (h2.snd.add (contDiff_fst.mul
        ((contDiff_snd.mul (contDiff_const.sub contDiff_snd)).div_const _)))
  have hfu : ∀ u ∈ Icc (0 : ℝ) 1, IsLayered W (1 + 1) (D ++ B) (movedStrand B (f u)) := by
    intro u hu
    refine isLayered_movedStrand hD hB hW (by norm_num) hDW hBW hBD
      (hfc.comp (contDiff_const.prodMk contDiff_id)) (fun z _ => ?_) (fun z hz => ?_) ?_ ?_
      fun z hz h => ?_
    · have h2 := hrx z
      simp only [hf]
      constructor <;> nlinarith [hu.1, hu.2, h2.1, h2.2]
    · have h2 := hry z
      have h3 : 0 ≤ z * (2 - z) := mul_nonneg hz.1 (by linarith [hz.2])
      have h4 : z * (2 - z) ≤ 1 := by nlinarith [sq_nonneg (z - 1)]
      simp only [hf]
      constructor <;> nlinarith [hu.1, hu.2, h2.1, h2.2]
    · simp [hf, hr00]
    · simp only [hf, hr22]
      norm_num
    · have h2 := hry z
      simp only [hf] at h ⊢
      rcases hu.1.eq_or_lt with rfl | hu0
      · have := hrb z (by simpa using h)
        simpa using this
      · have h3 : z ≠ 0 := by
          rintro rfl
          have := h.2
          rw [hr00] at this
          simp only at this
          linarith
        have h4 : z ≠ 1 + 1 := by
          rintro rfl
          have := h.2
          rw [hr22] at this
          simp only at this
          linarith
        have h5 : 0 < z := lt_of_le_of_ne hz.1 h3.symm
        have h6 : 0 < 2 - z := by
          have := lt_of_le_of_ne hz.2 h4
          linarith
        have h7 : 0 < u * (z * (2 - z) / 4) := by positivity
        linarith [h2.1]
  have hiso := FramedTangleB.freeEndIsotopic_graphBraid
    (fun u i => movedStrand B (f u) ((D ++ B).get i)) (fun _ _ _ => 0) (fun i => ?_)
    (fun _ => contDiff_const) (fun u hu => (hfu u hu).isGraphBraid)
    (fun _ _ => isGraphFraming_zero (1 + 1)) d (hfu 0 ⟨le_rfl, zero_le_one⟩).isGraphBraid
    (isGraphFraming_zero (1 + 1)) (hfu 1 ⟨zero_le_one, le_rfl⟩).isGraphBraid
    (isGraphFraming_zero (1 + 1))
  swap
  · by_cases hi : (D ++ B).get i ∈ B
    · simp only [movedStrand_of_mem hi]
      exact (contDiff_const.add hfc.fst).prodMk hfc.snd
    · simp only [movedStrand_of_notMem hi]
      exact contDiff_const
  have hf0 : f 0 = r := by
    funext z
    simp [hf]
  have hf1 : ∀ z, (f 1 z).1 = δ := fun z => by simp [hf]
  simp only [hf0] at hiso
  have hid := isMember_id_graphBraid (hfu 1 ⟨zero_le_one, le_rfl⟩).isGraphBraid d
    (fun z _ => movedStrand_injective hD hB hBD (.inr (hf1 z))) hl1 fun a => by
      rw [hd, ← mem_places_iff hBD, hf1]
  rw [List.map_append, hmap] at hid
  have hZid : FT.IsMember (𝟙 (FT.of (D.map Prod.snd ++ B.map Prod.snd)))
      (FramedTangleB.graphBraid hZ.isGraphBraid (isGraphFraming_zero (1 + 1)) d) :=
    FramedHom.IsClassOf.of_freeEndIsotopic hid hiso.symm
  obtain ⟨m, hm⟩ : ∃ m : FT.of (B.map Prod.snd ++ D.map Prod.snd) ⟶
      FT.of (D.map Prod.snd ++ B.map Prod.snd), FT.IsMember m
        (FramedTangleB.graphBraid hX.isGraphBraid (isGraphFraming_zero 1) d) :=
    ⟨_, FramedHom.isClassOf_mk _ ⟨hXb, hXt⟩⟩
  have hfm : front (D.map Prod.snd) (B.map Prod.snd) ≫ m = 𝟙 _ :=
    FramedHom.IsClassOf.eq (isMember_comp hYm hm hprod) hZid
  have hmb : m = back (D.map Prod.snd) (B.map Prod.snd) := by
    rw [← Category.id_comp m, ← back_front, Category.assoc, hfm, Category.comp_id]
  refine ⟨_, _, FramedTangleB.graphBraid hX.isGraphBraid (isGraphFraming_zero 1) d, rfl, rfl,
    isPlain_graphBraid hX.isGraphBraid d (ε := 1 / 8) (by norm_num) (fun i z hz => ?_)
      (fun i z hz => ?_), hmb ▸ hm, ?_⟩
  · simp only [movedStrand, h0 z (by linarith), h0 0 (by norm_num)]
  · simp only [movedStrand, h1 z (by linarith), h1 1 (by norm_num)]
  · rw [tanglePicture_graphBraid, hd]
    have hqd := hq.differentiable (by simp)
    have hdD : ∀ a ∈ D, ∀ z, deriv (movedStrand B q a) z = 0 := fun a ha z => by
      rw [movedStrand_of_notMem (hDB a ha), deriv_const]
    have hdB : ∀ p ∈ B, ∀ z, deriv (movedStrand B q p) z = deriv q z := fun p hp z => by
      have h2 : movedStrand B q p = fun z => (p.1, 0) + q z := by
        rw [movedStrand_of_mem hp]
        funext z
        exact Prod.ext rfl (zero_add _).symm
      rw [h2, deriv_const_add]
    ext y
    simp only [mem_union, mem_iUnion, exists_prop, vertPicture]
    constructor
    · rintro ⟨i, z, hy⟩
      rcases List.mem_append.1 (List.get_mem (D ++ B) i) with h | h
      · rw [hdD _ h, movedStrand_of_notMem (hDB _ h)] at hy
        exact Or.inl ⟨_, h, z, by simpa [boxCoord_apply] using hy⟩
      · rw [hdB _ h, movedStrand_of_mem h] at hy
        exact Or.inr ⟨_, h, z, hy⟩
    · rintro (⟨a, ha, z, hy⟩ | ⟨p, hp, z, hy⟩)
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (List.mem_append_left B ha)
        refine ⟨i, z, ?_⟩
        rw [hdD _ ha, movedStrand_of_notMem (hDB _ ha)]
        simpa [boxCoord_apply] using hy
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (List.mem_append_right D hp)
        refine ⟨i, z, ?_⟩
        rw [hdB _ hp, movedStrand_of_mem hp]
        exact hy

/-- A level between two finite sets of places. -/
theorem exists_between_places {l r : List ℝ} (h : ∀ a ∈ l, ∀ b ∈ r, a < b) :
    ∃ X, (∀ a ∈ l, a < X) ∧ ∀ b ∈ r, X < b := by
  classical
  obtain ⟨X, h1, h2⟩ := Order.exists_between_finsets l.toFinset r.toFinset
    fun a ha b hb => h a (List.mem_toFinset.1 ha) b (List.mem_toFinset.1 hb)
  exact ⟨X, fun a ha => h1 a (List.mem_toFinset.2 ha), fun b hb => h2 b (List.mem_toFinset.2 hb)⟩

/-- **Strands that pass behind others, between vertical strands.** -/
theorem exists_backRow {L R : List (ℝ × Bool)}
    (h : (L ++ (B ++ D) ++ R).Pairwise fun a b => a.1 < b.1)
    (h' : (L ++ (D ++ B.map fun p => (p.1 + δ, p.2)) ++ R).Pairwise fun a b => a.1 < b.1)
    (hL : ∀ a ∈ L ++ (B ++ D) ++ R, 0 < a.1) (hW : 0 < W)
    (hRW : ∀ a ∈ L ++ (D ++ B.map fun p => (p.1 + δ, p.2)) ++ R, a.1 < W)
    (hq : ContDiff ℝ ∞ q) (h0 : ∀ z ≤ 1 / 4, q z = 0) (h1 : ∀ z, 7 / 8 ≤ z → q z = (δ, 0))
    (hx : ∀ z, (q z).1 ∈ Icc 0 δ) (hy : ∀ z, (q z).2 ∈ Icc 0 (1 / 2))
    (hb : ∀ z, (q z).1 ∈ Ioo 0 δ → 0 < (q z).2) :
    ∃ (a c : ℕ) (M : FramedTangleB a c), M.width = W ∧ M.height = 1 ∧ IsPlain M ∧
      FT.IsMember ((FT.of (L.map Prod.snd) ◁ back (D.map Prod.snd) (B.map Prod.snd)) ▷
        FT.of (R.map Prod.snd)) M ∧
      tanglePicture M = vertPicture 1 (L ++ D ++ R) ∪ ⋃ p ∈ B, ⋃ z : Icc (0 : ℝ) 1,
        upRay (boxCoord (p.1 + (q z).1, (q z).2, z))
          (dirSign (!p.2) • boxCoord ((deriv q z).1, (deriv q z).2, 1)) := by
  simp only [List.pairwise_append, List.mem_append, List.mem_map, or_imp, forall_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h h' hL hRW
  obtain ⟨⟨hLs, ⟨hBs, hDs, hBD⟩, hLB, hLD⟩, hRs, hLR, hBR, hDR⟩ := h
  obtain ⟨⟨-, ⟨-, -, hDB⟩, -, -⟩, -, -, -, hBR'⟩ := h'
  obtain ⟨⟨hL0, hB0, hD0⟩, hR0⟩ := hL
  obtain ⟨⟨hLW, hDW, hBW⟩, hRW⟩ := hRW
  -- a box around the strands of `B` and of `D`
  obtain ⟨X, hX, hX'⟩ := exists_between_places (l := 0 :: L.map Prod.fst)
    (r := W :: (B ++ D ++ R).map Prod.fst) (by
      simp only [List.forall_mem_cons, List.forall_mem_map, List.forall_mem_append]
      exact ⟨⟨hW, ⟨hB0, hD0⟩, hR0⟩,
        fun a ha => ⟨hLW a ha, ⟨hLB a ha, hLD a ha⟩, hLR a ha⟩⟩)
  simp only [List.forall_mem_cons, List.forall_mem_map, List.forall_mem_append] at hX hX'
  obtain ⟨Y, hY, hY'⟩ := exists_between_places
    (l := X :: (D.map Prod.fst ++ B.map fun p => p.1 + δ)) (r := W :: R.map Prod.fst) (by
      simp only [List.forall_mem_cons, List.forall_mem_map, List.forall_mem_append]
      exact ⟨⟨hX'.1, hX'.2.2⟩, fun a ha => ⟨hDW a ha, hDR a ha⟩, fun a ha => ⟨hBW a ha, hBR' a ha⟩⟩)
  simp only [List.forall_mem_cons, List.forall_mem_map, List.forall_mem_append] at hY hY'
  obtain ⟨_, _, T, hTw, hTh, hT, hTm, hTp⟩ := exists_back_pass (D := D.map fun a => (a.1 - X, a.2))
    (B := B.map fun a => (a.1 - X, a.2)) (δ := δ) (W := Y - X)
    (List.pairwise_map.2 (hDs.imp fun h => sub_lt_sub_right h _))
    (List.pairwise_map.2 (hBs.imp fun h => sub_lt_sub_right h _)) (sub_pos.2 hY.1)
    (List.forall_mem_map.2 fun a ha =>
      ⟨sub_pos.2 (hX'.2.1.2 a ha), sub_lt_sub_right (hY.2.1 a ha) _⟩)
    (List.forall_mem_map.2 fun a ha => ⟨sub_pos.2 (hX'.2.1.1 a ha), by
      show a.1 - X + δ < Y - X
      linarith [hY.2.2 a ha]⟩)
    (List.forall_mem_map.2 fun p hp => List.forall_mem_map.2 fun a ha =>
      ⟨sub_lt_sub_right (hBD p hp a ha) _, by
        show a.1 - X < p.1 - X + δ
        linarith [hDB a ha p hp]⟩) hq h0 h1 hx hy hb
  have hmap : ∀ l : List (ℝ × Bool),
      (l.map fun a => (a.1 - X, a.2)).map Prod.snd = l.map Prod.snd := fun l => by
    rw [List.map_map]
    rfl
  rw [hmap, hmap] at hTm
  have hXY : X + T.width = Y := by
    rw [hTw]
    ring
  obtain ⟨a, c, M, hMw, hMh, hM, hMm, hMp⟩ := exists_beside hT hTm hLs hRs hX.1
    (fun a ha => ⟨hL0 a ha, hX.2 a ha⟩) (W := W) (by rw [hXY]; exact hY'.1) fun a ha =>
      ⟨by rw [hXY]; exact hY'.2 a ha, hRW a ha⟩
  refine ⟨a, c, M, hMw, hMh.trans hTh, hM, hMm, ?_⟩
  have hDX : (D.map fun a => (a.1 - X, a.2)).map (fun a => (a.1 + X, a.2)) = D := by
    rw [List.map_map]
    refine (List.map_congr_left fun a _ => ?_).trans (List.map_id D)
    exact Prod.ext (sub_add_cancel _ _) rfl
  have hBX : shiftPair (boxCoord (X, 0, 0)) '' (⋃ p ∈ B.map fun a => (a.1 - X, a.2),
      ⋃ z : Icc (0 : ℝ) 1, upRay (boxCoord (p.1 + (q z).1, (q z).2, z))
        (dirSign (!p.2) • boxCoord ((deriv q z).1, (deriv q z).2, 1))) =
      ⋃ p ∈ B, ⋃ z : Icc (0 : ℝ) 1, upRay (boxCoord (p.1 + (q z).1, (q z).2, z))
        (dirSign (!p.2) • boxCoord ((deriv q z).1, (deriv q z).2, 1)) := by
    simp only [image_iUnion, shiftPair_image_upRay, ← map_add, List.mem_map, iUnion_exists,
      biUnion_and', iUnion_iUnion_eq_right, Prod.mk_add_mk, add_zero]
    refine iUnion₂_congr fun p _ => iUnion_congr fun z => ?_
    rw [show p.1 - X + (q z).1 + X = p.1 + (q z).1 by ring]
  rw [hMp, hTp, hTh, image_union, shiftPair_image_vertPicture, hDX, hBX, vertPicture_append,
    vertPicture_append]
  ac_rfl

end FurtherTheorems.SLnInjective
