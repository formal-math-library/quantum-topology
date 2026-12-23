/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanPass
import Canon.Lemmas.FurtherTheorems.SLnInjective.WindowTangle
import Canon.Lemmas.Tangle.Ribbon.AlternatingTensor

/-!
# Strands that pass behind others

The mirror image of the braid in which some strands pass in front of others is the braid in which
they pass behind.  So strands that move over behind vertical strands are, with these, a member of
this braid.

## Main definition

* `FurtherTheorems.SLnInjective.mirrorHom`: the mirror image of a morphism of framed tangles.

## Main results

* `FurtherTheorems.SLnInjective.mirrorHom_braid`: the mirror image of a braiding.
* `FurtherTheorems.SLnInjective.exists_pass_behind`: strands that pass behind others.
-/

open scoped Manifold ContDiff Topology
open Set Real Skein Skein.WebPicture TangleB CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherTheorems.SLnInjective

section Mirror

/-- The mirror image of a class of framed tangles, as a morphism. -/
def mirrorHom {v w : FT} (f : v ⟶ w) : v ⟶ w :=
  FramedHom.mirrorClass f

variable {u v w : FT}

/-- The mirror image of a composite. -/
theorem mirrorHom_comp (f : u ⟶ v) (g : v ⟶ w) :
    mirrorHom (f ≫ g) = mirrorHom f ≫ mirrorHom g :=
  FramedHom.mirrorClass_comp f g

/-- Vertical strands to the left of a mirror image. -/
theorem mirrorHom_whiskerLeft (u : FT) (f : v ⟶ w) : mirrorHom (u ◁ f) = u ◁ mirrorHom f :=
  (FramedHom.mirrorClass_tensor _ f).trans
    (congrArg (FramedHom.tensor · (FramedHom.mirrorClass f)) (FramedHom.mirrorClass_strands u))

/-- Vertical strands to the right of a mirror image. -/
theorem mirrorHom_whiskerRight (f : v ⟶ w) (u : FT) : mirrorHom (f ▷ u) = mirrorHom f ▷ u :=
  (FramedHom.mirrorClass_tensor f _).trans
    (congrArg (FramedHom.tensor (FramedHom.mirrorClass f)) (FramedHom.mirrorClass_strands u))

/-- Vertical strands are their own mirror image. -/
theorem mirrorHom_eqToHom (h : v = w) : mirrorHom (eqToHom h) = eqToHom h := by
  subst h
  exact FramedHom.mirrorClass_strands v

/-- The mirror image of a crossing. -/
theorem mirrorHom_crossing (p s t : Bool) :
    mirrorHom (FramedHom.crossing p s t : FT.of [s] ⊗ FT.of [t] ⟶ FT.of [t] ⊗ FT.of [s]) =
      (FramedHom.crossing (!p) s t : FT.of [s] ⊗ FT.of [t] ⟶ FT.of [t] ⊗ FT.of [s]) := by
  have h : (FramedTangleB.crossing p (!s) (!t)).mirror = FramedTangleB.crossing (!p) (!s) (!t) :=
    FramedTangleB.ext_of (TangleB.mirror_crossing p _ _)
      (fun _ _ => by
        show FramedTangleB.mirrorVec (0, -1, 0) = (0, -1, 0)
        simp [FramedTangleB.mirrorVec]) fun j => j.elim0
  show FramedHom.mk _ _ = FramedHom.mk _ _
  congr 1

/-- The associators are their own mirror images. -/
theorem mirrorHom_associator (u v w : FT) : mirrorHom (α_ u v w).hom = (α_ u v w).hom ∧
    mirrorHom (α_ u v w).inv = (α_ u v w).inv :=
  ⟨mirrorHom_eqToHom (List.append_assoc u v w), mirrorHom_eqToHom (List.append_assoc u v w).symm⟩

/-- The unitors are their own mirror images. -/
theorem mirrorHom_unitor (u : FT) : (mirrorHom (λ_ u).hom = (λ_ u).hom ∧
    mirrorHom (λ_ u).inv = (λ_ u).inv) ∧ mirrorHom (ρ_ u).hom = (ρ_ u).hom ∧
      mirrorHom (ρ_ u).inv = (ρ_ u).inv :=
  ⟨⟨mirrorHom_eqToHom (w := u) rfl, mirrorHom_eqToHom (w := u) rfl⟩,
    mirrorHom_eqToHom (List.append_nil u), mirrorHom_eqToHom (List.append_nil u).symm⟩

/-- **The mirror image of a strand that crosses others**: it crosses them on the other side. -/
theorem mirrorHom_strandBraid (p s : Bool) (w : List Bool) :
    mirrorHom (FT.strandBraid p s w) = FT.strandBraid (!p) s w := by
  induction w with
  | nil => simp only [FT.strandBraid, mirrorHom_comp, mirrorHom_unitor]
  | cons t w ih =>
    have h := (mirrorHom_whiskerRight (FramedHom.crossing p s t :
      FT.of [s] ⊗ FT.of [t] ⟶ FT.of [t] ⊗ FT.of [s]) (FT.of w)).trans
        (congrArg (· ▷ FT.of w) (mirrorHom_crossing p s t))
    simp only [FT.strandBraid, mirrorHom_comp, mirrorHom_associator, mirrorHom_whiskerLeft, ih]
    rw [h]

/-- **The mirror image of strands that cross others**: they cross them on the other side. -/
theorem mirrorHom_braid (p : Bool) (v w : List Bool) :
    mirrorHom (FT.braid p v w) = FT.braid (!p) v w := by
  induction v with
  | nil => simp only [FT.braid, mirrorHom_comp, mirrorHom_unitor]
  | cons s v ih =>
    simp only [FT.braid, mirrorHom_comp, mirrorHom_associator, mirrorHom_whiskerLeft,
      mirrorHom_whiskerRight, ih, mirrorHom_strandBraid]

end Mirror

section Pass

variable {n : ℕ} {W H : ℝ}

/-- The mirror image of a braid of graphs. -/
theorem isGraphBraid_mirror {P : Fin n → ℝ → ℝ × ℝ} (h : IsGraphBraid W H P) :
    IsGraphBraid W H fun i z => ((P i z).1, -(P i z).2) where
  width_pos := h.width_pos
  height_pos := h.height_pos
  contDiff i := (h.contDiff i).fst.prodMk (h.contDiff i).snd.neg
  mem i z hz := by
    obtain ⟨h1, h2, h3, h4⟩ := h.mem i z hz
    exact ⟨h1, h2, neg_lt_neg h4, by linarith⟩
  bot i := by rw [h.bot, neg_zero]
  top i := by rw [h.top, neg_zero]
  inj i j z hz e := h.inj i j z hz (Prod.ext (Prod.mk.inj e).1 (neg_injective (Prod.mk.inj e).2))

/-- The framed tangle of the mirror image is the mirror image. -/
theorem mirror_graphBraid {P : Fin n → ℝ → ℝ × ℝ} (h : IsGraphBraid W H P) (d : Fin n → Bool) :
    (FramedTangleB.graphBraid h (isGraphFraming_zero H) d).mirror =
      FramedTangleB.graphBraid (isGraphBraid_mirror h) (isGraphFraming_zero H) d := by
  refine FramedTangleB.ext_of (TangleB.ext_of rfl rfl (fun i t => ?_) fun j => j.elim0)
    (fun i t => ?_) fun j => j.elim0
  · show TangleB.mirrorPoint ((h.tangle d).arc i t) = ((isGraphBraid_mirror h).tangle d).arc i t
    rfl
  · show FramedTangleB.mirrorVec (Real.sin 0, -Real.cos 0, 0) = (Real.sin 0, -Real.cos 0, 0)
    simp [FramedTangleB.mirrorVec]

/-- **Strands that pass behind others.**  The strands over the entries of `K` move to the right by
`c` behind the vertical strands over the entries of `B`. They are at their old places or at the new
ones, or else behind. -/
theorem exists_pass_behind {B K : List (ℝ × Bool)} (hB : B.Pairwise fun p q => p.1 < q.1)
    (hK : K.Pairwise fun p q => p.1 < q.1) {c : ℝ} (hc : 0 < c) (hW : 0 < W)
    (hBW : ∀ a ∈ B, 0 < a.1 ∧ a.1 < W) (hKW : ∀ o ∈ K, 0 < o.1 ∧ o.1 + c < W)
    (hBK : ∀ a ∈ B, ∀ o ∈ K, o.1 < a.1 ∧ a.1 < o.1 + c) :
    ∃ (m m' : ℕ) (X : FramedTangleB m m') (C : Set (TangentPair (𝓡 3) Space)), X.width = W ∧
      X.height = 1 ∧ IsPlain X ∧ FT.IsMember (FT.braid false (K.map Prod.snd) (B.map Prod.snd)) X ∧
      tanglePicture X = vertPicture 1 B ∪ C ∧
      (∀ y, y.1 0 < 1 / 4 → (y ∈ C ↔ y ∈ vertPicture 1 K)) ∧
      (∀ y, 3 / 4 < y.1 0 → (y ∈ C ↔ y ∈ vertPicture 1 (K.map fun o => (o.1 + c, o.2)))) ∧
      ∀ y ∈ C, (∃ o ∈ K, y.1 1 = -o.1 ∧ y.1 2 ≤ 0) ∨ y.1 2 = -1 / 2 ∨
        ∃ o ∈ K, y.1 1 = -(o.1 + c) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun z => smoothTransition (2 * z - 1 / 2) := ⟨_, rfl⟩
  have hu0 : ∀ z ≤ 1 / 4, u z = 0 := fun z hz => by
    rw [hu]
    exact smoothTransition.zero_of_nonpos (by linarith)
  have hu1 : ∀ z, 3 / 4 ≤ z → u z = 1 := fun z hz => by
    rw [hu]
    exact smoothTransition.one_of_one_le (by linarith)
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ × ℝ, r = fun t => (c * smoothTransition (3 * t - 1),
    -(smoothTransition (3 * t) * smoothTransition (3 - 3 * t)) / 2) := ⟨_, rfl⟩
  have hst : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => smoothTransition (f t) :=
    fun hf => smoothTransition.contDiff.comp hf
  have hrc : ContDiff ℝ ∞ r := by
    rw [hr]
    exact (contDiff_const.mul (hst (by fun_prop))).prodMk
      (((hst (by fun_prop)).mul (hst (by fun_prop))).neg.div_const 2)
  have huc : ContDiff ℝ ∞ u := by
    rw [hu]
    exact hst (by fun_prop)
  have hr0 : r 0 = (0, 0) := by
    simp [hr, smoothTransition.zero_of_nonpos]
  have hr1 : r 1 = (c, 0) := by
    simp [hr, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)]
  -- the path goes back first, then over and to the front
  have hrx : ∀ t, (0 ≤ (r t).1 ∧ (r t).1 ≤ c ∧ -1 < (r t).2 ∧ (r t).2 ≤ 0) ∧
      ((r t).1 = 0 ∨ (r t).2 = -1 / 2 ∨ (r t).1 = c) := fun t => by
    have h2 := smoothTransition.nonneg (3 * t - 1)
    have h3 := smoothTransition.le_one (3 * t - 1)
    have h4 := mul_nonneg (smoothTransition.nonneg (3 * t)) (smoothTransition.nonneg (3 - 3 * t))
    have h5 := mul_le_one₀ (smoothTransition.le_one (3 * t)) (smoothTransition.nonneg (3 - 3 * t))
      (smoothTransition.le_one (3 - 3 * t))
    rw [hr]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact mul_nonneg hc.le h2
    · exact mul_le_of_le_one_right hc.le h3
    · dsimp only
      linarith
    · dsimp only
      linarith
    · dsimp only
      rcases le_or_gt (3 * t) 1 with h | h
      · exact .inl (by rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero])
      rcases le_or_gt 2 (3 * t) with h' | h'
      · exact .inr (.inr (by rw [smoothTransition.one_of_one_le (by linarith), mul_one]))
      · refine .inr (.inl ?_)
        rw [smoothTransition.one_of_one_le h.le, smoothTransition.one_of_one_le (by linarith)]
        norm_num
  have hq : IsCablePass W 1 B K (r ∘ u) :=
    { width_pos := hW
      height_pos := one_pos
      sorted := hB
      strand_mem := hBW
      cable_sorted := hK
      contDiff := hrc.comp huc
      mem := fun z _ o ho => by
        have h2 := (hrx (u z)).1
        have h3 := hKW o ho
        rw [Function.comp_apply]
        exact ⟨by linarith [h2.1], by linarith [h2.2.1], h2.2.2.1, h2.2.2.2.trans_lt one_pos⟩
      bot := by rw [Function.comp_apply, hu0 0 (by norm_num), hr0]
      top := by rw [Function.comp_apply, hu1 1 (by norm_num), hr1]
      front := fun z _ a ha o ho h2 => by
        have h3 := hBK a ha o ho
        rw [Function.comp_apply] at h2 ⊢
        rcases (hrx (u z)).2 with h4 | h4 | h4
        · rw [h4] at h2
          linarith
        · rw [h4]
          norm_num
        · rw [h4] at h2
          linarith }
  have hg := hq.isCable.isGraphBraid
  set d := cableDirs B fun j => (K.get j).2 with hd
  -- near the bottom and near the top the path is constant
  have e0 : ∀ z, z < 1 / 4 → (r ∘ u) z = 0 ∧ deriv (r ∘ u) z = 0 := fun z hz => by
    have h : r ∘ u =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hz] with t ht
      rw [Function.comp_apply, hu0 t (le_of_lt ht), hr0]
      rfl
    exact ⟨h.eq_of_nhds, by rw [h.deriv_eq, deriv_const]⟩
  have e1 : ∀ z, 3 / 4 < z → (r ∘ u) z = (c, 0) ∧ deriv (r ∘ u) z = 0 := fun z hz => by
    have h : r ∘ u =ᶠ[𝓝 z] fun _ => (c, 0) := by
      filter_upwards [Ioi_mem_nhds hz] with t ht
      rw [Function.comp_apply, hu1 t (le_of_lt ht), hr1]
    exact ⟨h.eq_of_nhds, by rw [h.deriv_eq, deriv_const]⟩
  have hm : FT.IsMember (FT.braid true (K.map Prod.snd) (B.map Prod.snd))
      (FramedTangleB.graphBraid hg (isGraphFraming_zero 1) d) := by
    refine isMember_braid_of_isCablePass hq ?_ fun a ha o ho => ?_
    · rw [(e0 0 (by norm_num)).1, (e1 1 (by norm_num)).1]
      exact hc
    · have h3 := hBK a ha o ho
      rw [(e0 0 (by norm_num)).1, (e1 1 (by norm_num)).1]
      exact ⟨by simpa using h3.1, by linarith [h3.2]⟩
  have hm' : FT.IsMember (FT.braid false (K.map Prod.snd) (B.map Prod.snd))
      (FramedTangleB.graphBraid (isGraphBraid_mirror hg) (isGraphFraming_zero 1) d) := by
    obtain ⟨h, e⟩ := hm
    have h1 := mirrorHom_braid true (K.map Prod.snd) (B.map Prod.snd)
    rw [← mirror_graphBraid]
    refine ⟨h.mirror, ?_⟩
    rw [Bool.not_true] at h1
    rw [← h1, e]
    rfl
  refine ⟨_, _, FramedTangleB.graphBraid (isGraphBraid_mirror hg) (isGraphFraming_zero 1) d,
    ⋃ j : Fin K.length, ⋃ z : Icc (0 : ℝ) 1, upRay
      (boxCoord (((r ∘ u) z).1 + (K.get j).1, -((r ∘ u) z).2, z))
      (dirSign (!(K.get j).2) • boxCoord ((deriv (r ∘ u) z).1, -(deriv (r ∘ u) z).2, 1)), rfl, rfl,
    isPlain_graphBraid _ _ (ε := 1 / 4) (by norm_num) (fun i z hz => ?_) (fun i z hz => ?_), hm',
    ?_, ?_, ?_, ?_⟩
  · induction i using Fin.addCases with
    | left j => rw [cableStrands_castAdd, cablePaths, cablePaths, (e0 z hz).1,
        (e0 0 (by norm_num)).1]
    | right j => rw [cableStrands_natAdd]
  · induction i using Fin.addCases with
    | left j => rw [cableStrands_castAdd, cablePaths, cablePaths, (e1 z (by linarith)).1,
        (e1 1 (by norm_num)).1]
    | right j => rw [cableStrands_natAdd]
  · have h1 : vertPicture 1 B = ⋃ j : Fin B.length, ⋃ z : Icc (0 : ℝ) 1,
        upRay (boxCoord ((B.get j).1, 0, z)) (dirSign (!(B.get j).2) • boxCoord (0, 0, 1)) := by
      ext x
      simp only [vertPicture, boxCoord_apply, neg_zero, mem_iUnion, List.exists_mem_iff_get,
        exists_prop]
    have h2 : ∀ (a z : ℝ), deriv (fun z => (((r ∘ u) z).1 + a, -((r ∘ u) z).2)) z =
        ((deriv (r ∘ u) z).1, -(deriv (r ∘ u) z).2) := fun a z => by
      have h := ((hrc.comp huc).differentiable (by simp) z).hasDerivAt
      exact ((hasFDerivAt_fst.comp_hasDerivAt z h).add_const a |>.prodMk
        (hasFDerivAt_snd.comp_hasDerivAt z h).neg).deriv
    rw [tanglePicture_graphBraid, h1, ← finSumFinEquiv.surjective.iUnion_comp, iUnion_sum,
      union_comm]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, cableStrands_castAdd, hd,
      cableDirs_castAdd, cableStrands_natAdd, cableDirs_natAdd, deriv_const, Prod.fst_zero,
      Prod.snd_zero, neg_zero, cablePaths, h2]
  · intro y hy
    rw [mem_vertPicture]
    simp only [mem_iUnion, List.exists_mem_iff_get]
    constructor
    · rintro ⟨j, z, h⟩
      have h1 : y.1 0 = z := by
        rw [fst_of_mem_upRay h, boxCoord_apply]
        rfl
      rw [(e0 z (h1 ▸ hy)).1, (e0 z (h1 ▸ hy)).2, boxCoord_apply, boxCoord_apply] at h
      refine ⟨h1 ▸ z.2, j, ?_⟩
      rw [h1]
      simpa using h
    · rintro ⟨h1, j, h⟩
      refine ⟨j, ⟨_, h1⟩, ?_⟩
      rw [(e0 _ hy).1, (e0 _ hy).2, boxCoord_apply, boxCoord_apply]
      simpa using h
  · intro y hy
    rw [mem_vertPicture]
    simp only [mem_iUnion, List.mem_map, exists_exists_and_eq_and]
    simp only [List.exists_mem_iff_get]
    constructor
    · rintro ⟨j, z, h⟩
      have h1 : y.1 0 = z := by
        rw [fst_of_mem_upRay h, boxCoord_apply]
        rfl
      rw [(e1 z (h1 ▸ hy)).1, (e1 z (h1 ▸ hy)).2, boxCoord_apply, boxCoord_apply] at h
      refine ⟨h1 ▸ z.2, j, ?_⟩
      rw [h1]
      simpa [add_comm] using h
    · rintro ⟨h1, j, h⟩
      refine ⟨j, ⟨_, h1⟩, ?_⟩
      rw [(e1 _ hy).1, (e1 _ hy).2, boxCoord_apply, boxCoord_apply]
      simpa [add_comm] using h
  · intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨j, z, h⟩ := hy
    rw [fst_of_mem_upRay h, boxCoord_apply]
    obtain ⟨⟨-, -, -, h2⟩, h3⟩ := hrx (u z)
    refine h3.imp (fun h3 => ⟨_, K.get_mem j, ?_, ?_⟩) (Or.imp (fun h3 => ?_) fun h3 =>
      ⟨_, K.get_mem j, ?_⟩)
    · simp [h3]
    · simpa using h2
    · simpa using h3
    · simp [h3, add_comm]

end Pass

end FurtherTheorems.SLnInjective
