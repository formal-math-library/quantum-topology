/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BottomWord
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanSlide
import Canon.Lemmas.FurtherTheorems.SLnInjective.Refilled
import Canon.Lemmas.Tangle.Ribbon.CablePass
import Canon.Tangle.FramedRibbon

/-!
# The braids of moving vertices

The edges of a vertex that moves in front of other strands are a cable in a braid of graphs. The
braid is a member of the braiding, and it is the image of vertical strands under the motion.  If all
strands move over without meeting, the braid is a member of the identity.

## Main results

* `FurtherTheorems.SLnInjective.exists_fan_pass`: the edges of a vertex in front of other strands.
* `FurtherTheorems.SLnInjective.exists_slide`: strands that move over at once.
-/

open scoped Manifold ContDiff
open Set Real Skein Skein.WebPicture TangleB CategoryTheory

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Rays moved by a vector that depends on the distance from the bottom. -/
theorem levelShift_image_upRay {g : ℝ → Space} (hg : Differentiable ℝ g) (p d : Space) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (levelShift g) '' upRay p d =
      upRay (levelShift g p) (d + d 0 • deriv g (p 0)) := by
  rw [tangentPairMap_image_upRay one_pos (c := 0) (by rw [fderiv_levelShift hg]; simp),
    fderiv_levelShift hg]

/-- A strand of a braid of graphs is the image of a vertical strand. -/
theorem levelShift_image_vertPicture {P : ℝ → ℝ × ℝ} (hP : Differentiable ℝ P) {g : ℝ → Space}
    {a : ℝ × Bool} (hg : ∀ z, g z = boxCoord ((P z).1 - a.1, (P z).2, 0)) (H : ℝ) :
    tangentPairMap (J' := 𝓡 3) (levelShift g) '' vertPicture H [a] =
      ⋃ z : Icc (0 : ℝ) H, upRay (boxCoord ((P z).1, (P z).2, z))
        (dirSign (!a.2) • boxCoord ((deriv P z).1, (deriv P z).2, 1)) := by
  have hd : ∀ z, HasDerivAt g (boxCoord ((deriv P z).1, (deriv P z).2, 0)) z := fun z => by
    have h1 : HasDerivAt (fun z => (P z).1) (deriv P z).1 z :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z (hP z).hasDerivAt
    have h2 : HasDerivAt (fun z => (P z).2) (deriv P z).2 z :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z (hP z).hasDerivAt
    rw [funext hg]
    exact boxCoord.hasFDerivAt.comp_hasDerivAt z
      ((h1.sub_const a.1).prodMk (h2.prodMk (hasDerivAt_const z (0 : ℝ))))
  simp only [vertPicture, List.mem_singleton, iUnion_iUnion_eq_left, image_iUnion]
  refine iUnion_congr fun z => ?_
  rw [levelShift_image_upRay fun z => (hd z).differentiableAt]
  congr 1
  · ext i
    rw [levelShift_apply]
    fin_cases i <;> simp [hg, boxCoord_apply]
    ring
  · ext i
    fin_cases i <;> simp [(hd _).deriv, boxCoord_apply]

/-- A cable in a braid of graphs is the image of vertical strands. -/
theorem levelShift_image_cable {q : ℝ → ℝ × ℝ} (hq : Differentiable ℝ q) {g : ℝ → Space}
    (hg : ∀ z, g z = boxCoord ((q z).1, (q z).2, 0)) (H : ℝ) (K : List (ℝ × Bool)) :
    tangentPairMap (J' := 𝓡 3) (levelShift g) '' vertPicture H K =
      ⋃ j : Fin K.length, ⋃ z : Icc (0 : ℝ) H,
        upRay (boxCoord ((cablePaths K q j z).1, (cablePaths K q j z).2, z))
          (dirSign (!(K.get j).2) •
            boxCoord ((deriv (cablePaths K q j) z).1, (deriv (cablePaths K q j) z).2, 1)) := by
  have h : vertPicture H K = ⋃ j : Fin K.length, vertPicture H [K.get j] := by
    simp only [vertPicture, List.mem_singleton, iUnion_iUnion_eq_left]
    ext x
    simp only [mem_iUnion, List.exists_mem_iff_get, exists_prop]
  rw [h, image_iUnion]
  refine iUnion_congr fun j => levelShift_image_vertPicture ?_ (fun z => ?_) H
  · exact fun z => ((hq z).fst.add_const _).prodMk (hq z).snd
  · rw [hg]
    simp [cablePaths]

/-- **A cable that passes in front of other strands** is the image of vertical strands. -/
theorem tanglePicture_of_isCablePass {W H : ℝ} {B K : List (ℝ × Bool)} {q : ℝ → ℝ × ℝ}
    (hq : IsCablePass W H B K q) {g : ℝ → Space} (hg : ∀ z, g z = boxCoord ((q z).1, (q z).2, 0)) :
    tanglePicture (FramedTangleB.graphBraid hq.isCable.isGraphBraid (isGraphFraming_zero H)
        (cableDirs B fun j => (K.get j).2)) =
      vertPicture H B ∪ tangentPairMap (J' := 𝓡 3) (levelShift g) '' vertPicture H K := by
  have h : vertPicture H B = ⋃ j : Fin B.length, ⋃ z : Icc (0 : ℝ) H,
      upRay (boxCoord ((B.get j).1, 0, z)) (dirSign (!(B.get j).2) • boxCoord (0, 0, 1)) := by
    ext x
    simp only [vertPicture, boxCoord_apply, neg_zero, mem_iUnion, List.exists_mem_iff_get,
      exists_prop]
  rw [tanglePicture_graphBraid, levelShift_image_cable (hq.contDiff.differentiable (by simp)) hg,
    h, ← finSumFinEquiv.surjective.iUnion_comp, iUnion_sum, union_comm]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, cableStrands_castAdd,
    cableDirs_castAdd, cableStrands_natAdd, cableDirs_natAdd, deriv_const, Prod.fst_zero,
    Prod.snd_zero]

/-- The entries of the list of the edges of a vertex. -/
theorem mem_fanLegs {n : ℕ} {s : Bool} {o : ℝ × Bool} :
    o ∈ fanLegs n s ↔ ∃ j, (-(strandPos n j / 4), s) = o := by
  rw [fanLegs, List.mem_reverse, List.mem_ofFn]

/-- The edges of a vertex stand from left to right. -/
theorem pairwise_fanLegs (n : ℕ) (s : Bool) : (fanLegs n s).Pairwise fun a b => a.1 < b.1 := by
  rw [fanLegs, List.pairwise_reverse, List.pairwise_ofFn]
  exact fun i j hij => neg_lt_neg (div_lt_div_of_pos_right (strictMono_strandPos n hij) four_pos)

/-- The edges of a vertex have the same direction. -/
theorem map_snd_fanLegs (n : ℕ) (s : Bool) :
    (fanLegs n s).map Prod.snd = List.replicate n s := by
  rw [fanLegs, List.map_reverse, List.map_ofFn, ← List.reverse_replicate, ← List.ofFn_const]
  rfl

/-- The class of a cable that passes in front of all other strands. -/
theorem isMember_braid_of_isCablePass {W H : ℝ} {B K : List (ℝ × Bool)} {q : ℝ → ℝ × ℝ}
    (hq : IsCablePass W H B K q) (hpe : (q 0).1 < (q H).1)
    (hlt : ∀ a ∈ B, ∀ o ∈ K, (q 0).1 + o.1 < a.1 ∧ a.1 < (q H).1 + o.1) :
    FT.IsMember (FT.braid true (K.map Prod.snd) (B.map Prod.snd))
      (FramedTangleB.graphBraid hq.isCable.isGraphBraid (isGraphFraming_zero H)
        (cableDirs B fun j => (K.get j).2)) := by
  have hp : Autonomous.WordCat.IsPath (K.map Prod.snd ++ B.map Prod.snd)
      (RibbonCat.braidSlabs [] (K.map Prod.snd) (B.map Prod.snd) [])
      (B.map Prod.snd ++ K.map Prod.snd) :=
    RibbonCat.isPath_cast (RibbonCat.isPath_braidSlabs _ _ _ _) (by simp) (by simp)
  have hb : FT.braid true (K.map Prod.snd) (B.map Prod.snd) = FramedHom.stacking.wordClass _ hp :=
    (FT.classFunctor_map_braiding_hom _ _).symm.trans (FramedHom.stacking.real_ofWord _ hp)
  have h := FramedHom.stacking.isClassOf_braidSlabs (L := []) (R := []) (B := B) (K := K) (q := q)
    (FramedTangleB.graphBraid_isBlackboard hq.isCable.isGraphBraid
      (cableDirs B fun j => (K.get j).2)) (by rwa [List.nil_append, List.append_nil])
    (fun P => by rw [List.nil_append, List.append_nil]; exact hq.mem_carrier_tangle _) hpe
    (fun a ha => absurd ha List.not_mem_nil) hlt (fun a ha => absurd ha List.not_mem_nil) ?_ ?_
  · show FramedHom.IsClassOf (FT.braid true _ _) _
    rw [hb]
    exact FramedHom.stacking.isClassOf_wordClass_cast _ _ rfl
      (by rw [List.map_nil, List.nil_append, List.append_nil]; rfl)
      (by rw [List.map_nil, List.nil_append, List.append_nil]; rfl) h
  · refine (hq.isCable.botWord_tangle_of_list _
      (l := (K.map fun o => ((q 0).1 + o.1, o.2)) ++ B) ?_ fun x => ?_).trans
        (by simp [Function.comp_def])
    · refine List.pairwise_append.2 ⟨pairwise_map_add hq.cable_sorted _, hq.sorted,
        fun p hp a ha => ?_⟩
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
      exact (hlt a ha o ho).1
    · simp only [cablePaths, List.mem_append, List.mem_map, List.exists_mem_iff_get,
        eq_comm (a := x)]
      exact or_comm
  · refine (hq.isCable.topWord_tangle_of_list _
      (l := B ++ K.map fun o => ((q H).1 + o.1, o.2)) ?_ fun x => ?_).trans
        (by simp [Function.comp_def])
    · refine List.pairwise_append.2 ⟨hq.sorted, pairwise_map_add hq.cable_sorted _,
        fun a ha p hp => ?_⟩
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
      exact (hlt a ha o ho).2
    · simp only [cablePaths, List.mem_append, List.mem_map, List.exists_mem_iff_get,
        eq_comm (a := x)]

/-- **A vertex passes in front of other strands.** The edges of the vertex, moved along the path
from `-x₀` to `-x₁` in front of the strands over the entries of `B`, are with these strands a member
of the braiding. -/
theorem exists_fan_pass (n : ℕ) (s : Bool) {B : List (ℝ × Bool)}
    (hB : B.Pairwise fun p q => p.1 < q.1) {x₀ x₁ W : ℝ} (h0 : 1 / 4 ≤ x₀) (h01 : x₀ < x₁)
    (h1 : x₁ + 1 / 4 ≤ W) (hx : ∀ p ∈ B, x₀ + 1 / 2 ≤ p.1 ∧ p.1 + 1 / 2 ≤ x₁) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu0 : ∀ z ≤ 1 / 4, u z = 0) (hu1 : ∀ z, 3 / 4 ≤ z → u z = 1) :
    ∃ (a c : ℕ) (X : FramedTangleB a c), X.width = W ∧ X.height = 1 ∧ IsPlain X ∧
      FT.IsMember (FT.braid true (List.replicate n s) (B.map Prod.snd)) X ∧
      tanglePicture X = vertPicture 1 B ∪
        tangentPairMap (J' := 𝓡 3) (levelShift (passPath (-x₀) (-x₁) ∘ u)) ''
          vertPicture 1 (fanLegs n s) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ × ℝ, r = fun t => (x₀ + (x₁ - x₀) * smoothTransition (3 * t - 1),
    -(smoothTransition (3 * t) * smoothTransition (3 - 3 * t)) / 2) := ⟨_, rfl⟩
  have hrc : ContDiff ℝ ∞ r := by
    rw [hr]
    have h : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => smoothTransition (f t) :=
      fun hf => smoothTransition.contDiff.comp hf
    exact (contDiff_const.add (contDiff_const.mul (h (by fun_prop)))).prodMk
      (((h (by fun_prop)).mul (h (by fun_prop))).neg.div_const 2)
  have hr0 : r 0 = (x₀, 0) := by
    simp [hr, smoothTransition.zero_of_nonpos]
  have hr1 : r 1 = (x₁, 0) := by
    simp [hr, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)]
  have hrx : ∀ t, x₀ ≤ (r t).1 ∧ (r t).1 ≤ x₁ ∧ -1 < (r t).2 ∧ (r t).2 ≤ 0 := fun t => by
    have h2 := smoothTransition.nonneg (3 * t - 1)
    have h3 := smoothTransition.le_one (3 * t - 1)
    have h4 := mul_nonneg (smoothTransition.nonneg (3 * t)) (smoothTransition.nonneg (3 - 3 * t))
    have h5 := mul_le_one₀ (smoothTransition.le_one (3 * t)) (smoothTransition.nonneg (3 - 3 * t))
      (smoothTransition.le_one (3 - 3 * t))
    rw [hr]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> nlinarith
  have hrf : ∀ t, x₀ < (r t).1 → (r t).1 < x₁ → (r t).2 < 0 := fun t h2 h3 => by
    rw [hr] at h2 h3 ⊢
    dsimp only at h2 h3 ⊢
    have h4 : 0 < 3 * t - 1 := by
      by_contra h
      rw [smoothTransition.zero_of_nonpos (not_lt.1 h)] at h2
      linarith
    have h5 : 3 * t - 1 < 1 := by
      by_contra h
      rw [smoothTransition.one_of_one_le (not_lt.1 h)] at h3
      linarith
    have h6 := mul_pos (smoothTransition.pos_of_pos (show 0 < 3 * t by linarith))
      (smoothTransition.pos_of_pos (show 0 < 3 - 3 * t by linarith))
    linarith
  have ho : ∀ o ∈ fanLegs n s, |o.1| < 1 / 4 := fun o ho => by
    obtain ⟨j, rfl⟩ := mem_fanLegs.1 ho
    rw [abs_neg, abs_div, abs_of_pos (four_pos (α := ℝ))]
    exact div_lt_div_of_pos_right (abs_strandPos_lt j) four_pos
  have hq : IsCablePass W 1 B (fanLegs n s) (r ∘ u) :=
    { width_pos := by linarith
      height_pos := one_pos
      sorted := hB
      strand_mem := fun a ha => ⟨by linarith [(hx a ha).1], by linarith [(hx a ha).2]⟩
      cable_sorted := pairwise_fanLegs n s
      contDiff := hrc.comp hu
      mem := fun z _ o ho' => by
        have h2 := hrx (u z)
        have h3 := abs_lt.1 (ho o ho')
        rw [Function.comp_apply]
        exact ⟨by linarith [h2.1, h3.1], by linarith [h2.2.1, h3.2], h2.2.2.1,
          h2.2.2.2.trans_lt one_pos⟩
      bot := by
        show (r (u 0)).2 = 0
        rw [hu0 0 (by norm_num), hr0]
      top := by
        show (r (u 1)).2 = 0
        rw [hu1 1 (by norm_num), hr1]
      front := fun z _ a ha o ho' h2 => by
        have h3 := abs_lt.1 (ho o ho')
        rw [Function.comp_apply] at h2
        exact hrf (u z) (by linarith [(hx a ha).1]) (by linarith [(hx a ha).2]) }
  have e0 : ∀ z, z < 1 / 4 → (r ∘ u) z = (r ∘ u) 0 := fun z hz => by
    rw [Function.comp_apply, Function.comp_apply, hu0 z hz.le, hu0 0 (by norm_num)]
  have e1 : ∀ z, 1 - 1 / 4 < z → (r ∘ u) z = (r ∘ u) 1 := fun z hz => by
    rw [Function.comp_apply, Function.comp_apply, hu1 z (by linarith), hu1 1 (by norm_num)]
  refine ⟨_, _, FramedTangleB.graphBraid hq.isCable.isGraphBraid (isGraphFraming_zero 1)
    (cableDirs B fun j => ((fanLegs n s).get j).2), rfl, rfl,
    isPlain_graphBraid _ _ (ε := 1 / 4) (by norm_num) (fun i z hz => ?_) (fun i z hz => ?_), ?_,
    tanglePicture_of_isCablePass hq fun z => ?_⟩
  · induction i using Fin.addCases with
    | left j => rw [cableStrands_castAdd, cablePaths, cablePaths, e0 z hz]
    | right j => rw [cableStrands_natAdd]
  · induction i using Fin.addCases with
    | left j => rw [cableStrands_castAdd, cablePaths, cablePaths, e1 z hz]
    | right j => rw [cableStrands_natAdd]
  · rw [← map_snd_fanLegs n s]
    have h2 : ((r ∘ u) 0).1 = x₀ := by
      rw [Function.comp_apply, hu0 0 (by norm_num), hr0]
    have h3 : ((r ∘ u) 1).1 = x₁ := by
      rw [Function.comp_apply, hu1 1 (by norm_num), hr1]
    refine isMember_braid_of_isCablePass hq (by rw [h2, h3]; exact h01) fun a ha o ho' => ?_
    have h4 := abs_lt.1 (ho o ho')
    rw [h2, h3]
    exact ⟨by linarith [(hx a ha).1], by linarith [(hx a ha).2]⟩
  · rw [Function.comp_apply, Function.comp_apply, hr, passPath, boxCoord_apply]
    ext i
    fin_cases i <;> simp <;> ring

/-- **Strands that move over at once.** Strands from the places `p.1` to the places `p.2.1`, both in
the same order, for the entries `p` of `Z`, are a member of the identity. -/
theorem exists_slide {Z : List (ℝ × ℝ × Bool)} {W : ℝ}
    (hZ : Z.Pairwise fun p q => p.1 < q.1 ∧ p.2.1 < q.2.1) (hW : 0 < W)
    (hZW : ∀ p ∈ Z, 0 < p.1 ∧ p.1 < W ∧ 0 < p.2.1 ∧ p.2.1 < W) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hu0 : ∀ z ≤ 1 / 4, u z = 0) (hu1 : ∀ z, 3 / 4 ≤ z → u z = 1)
    (hu01 : ∀ z, u z ∈ Icc (0 : ℝ) 1) :
    ∃ (a c : ℕ) (X : FramedTangleB a c), X.width = W ∧ X.height = 1 ∧ IsPlain X ∧
      FT.IsMember (𝟙 (FT.of (Z.map fun p => p.2.2))) X ∧
      tanglePicture X = ⋃ p ∈ Z, tangentPairMap (J' := 𝓡 3)
        (levelShift fun z => u z • (p.1 - p.2.1) • EuclideanSpace.single 1 1) ''
          vertPicture 1 [(p.1, p.2.2)] := by
  obtain ⟨P, hP⟩ : ∃ P : Fin Z.length → ℝ → ℝ × ℝ,
      P = fun i z => ((Z.get i).1 + u z * ((Z.get i).2.1 - (Z.get i).1), 0) := ⟨_, rfl⟩
  have hPi : ∀ i z, P i z = ((Z.get i).1 + u z * ((Z.get i).2.1 - (Z.get i).1), 0) := fun i z => by
    rw [hP]
  have hc : ∀ i, ContDiff ℝ ∞ (P i) := fun i => by
    rw [funext (hPi i)]
    exact (contDiff_const.add (hu.mul contDiff_const)).prodMk contDiff_const
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ z, 0 < a + u z * (b - a) := fun {a b} ha hb z => by
    rcases le_total a b with h | h
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg (hu01 z).1 (sub_nonneg.2 h))
    · nlinarith [(hu01 z).2]
  have hlt : ∀ i k, i < k → ∀ z, (P i z).1 < (P k z).1 := fun i k hik z => by
    obtain ⟨h1, h2⟩ := List.pairwise_iff_get.1 hZ i k hik
    rw [hPi, hPi]
    dsimp only
    linarith [key (sub_pos.2 h1) (sub_pos.2 h2) z]
  have hinj : ∀ z, ∀ i k, (P i z).1 = (P k z).1 → i = k := fun z i k h =>
    (lt_trichotomy i k).elim (fun h1 => absurd h (hlt i k h1 z).ne) fun h1 =>
      h1.elim id fun h2 => absurd h (hlt k i h2 z).ne'
  have h : IsGraphBraid W 1 P :=
    { width_pos := hW
      height_pos := one_pos
      contDiff := hc
      mem := fun i z _ => by
        obtain ⟨h1, h2, h3, h4⟩ := hZW _ (Z.get_mem i)
        rw [hPi]
        exact ⟨key h1 h3 z, by linarith [key (sub_pos.2 h2) (sub_pos.2 h4) z], by norm_num,
          by norm_num⟩
      bot := fun i => by rw [hPi]
      top := fun i => by rw [hPi]
      inj := fun i k z _ e => hinj z i k (congrArg Prod.fst e) }
  refine ⟨_, _, FramedTangleB.graphBraid h (isGraphFraming_zero 1) fun i => (Z.get i).2.2, rfl, rfl,
    isPlain_graphBraid h _ (ε := 1 / 4) (by norm_num) (fun i z hz => ?_) fun i z hz => ?_, ?_, ?_⟩
  · rw [hPi, hPi, hu0 z hz.le, hu0 0 (by norm_num)]
  · rw [hPi, hPi, hu1 z (by linarith), hu1 1 (by norm_num)]
  · have h1 := isMember_id_graphBraid h (fun i => (Z.get i).2.2) (fun z _ => hinj z)
      (L := Z.map fun p => (p.1, p.2.2)) (List.pairwise_map.2 (hZ.imp fun h => h.1)) fun a => ?_
    · rwa [List.map_map] at h1
    · simp only [List.mem_map, List.exists_mem_iff_get, hPi, hu0 0 (by norm_num), zero_mul,
        add_zero, eq_comm (a := a)]
  · rw [tanglePicture_graphBraid]
    have h1 : ∀ i, _ = _ := fun i => levelShift_image_vertPicture
      (g := fun z => u z • ((Z.get i).1 - (Z.get i).2.1) • EuclideanSpace.single 1 1)
      (a := ((Z.get i).1, (Z.get i).2.2)) ((hc i).differentiable (by simp)) (fun z => by
        rw [hPi, boxCoord_apply]
        ext i
        fin_cases i <;> simp
        ring) 1
    simp only [← h1]
    ext x
    simp only [mem_iUnion, List.exists_mem_iff_get, exists_prop]

end FurtherTheorems.SLnInjective
