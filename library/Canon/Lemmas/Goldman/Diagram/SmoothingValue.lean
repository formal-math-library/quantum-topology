/-
Class functions on the two smoothings of a crossing of two different curves.
-/
import Canon.Lemmas.Skein.Homotopy.TraceStates

/-!
# The smoothings of a crossing of two curves

At a crossing of two different oriented curves, the upper one running along the first axis, each
smoothing joins them to one curve.  Its free class is that of the first curve followed by the
second or by the reverse of the second, according to the direction of the second curve along the
second axis.

## Main results

* `Skein.Homotopy.IsCrossingCores.prod_smoothing_eq`: the products of a class function over the
  two smoothings.
* `Skein.Homotopy.IsCrossingCores.prod_smoothing_sub`: their difference.
-/

open Set Function unitInterval

noncomputable section

namespace Skein.Homotopy.IsCrossingCores

open Skein.KauffmanSphere (E3 smoothingArcs)
open FundamentalGroup Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {κ : Fin n → C(ℝ, X)} {φ : C(E3, X)}
  {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

/-- A track of a curve along a strand is the track of the chart along the core of the strand. -/
theorem track_strand {f : C(ℝ, X)} {core : C(ℝ, E3)} {t c : ℝ}
    (hf : ∀ x ∈ Icc (-3 : ℝ) 3, f (t + c * x) = φ (core x)) {x y : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3)
    (hy : y ∈ Icc (-3 : ℝ) 3) {P Q : X} (hP : f (t + c * x) = P) (hQ : f (t + c * y) = Q) :
    track f (t + c * x) (t + c * y) hP hQ =
      track φ (core x) (core y) ((hf x hx).symm.trans hP) ((hf y hy).symm.trans hQ) := by
  refine track_eq_track f φ hP hQ _ _ (Path.segment (t + c * x) (t + c * y))
    ((Path.segment x y).push core rfl rfl) fun s => ?_
  have hs : Path.segment x y s ∈ Icc (-3 : ℝ) 3 := by
    have : Path.segment x y s ∈ segment ℝ x y := by
      rw [← Path.range_segment]
      exact ⟨s, rfl⟩
    exact (convex_Icc (-3 : ℝ) 3).segment_subset hx hy this
  rw [Path.push_apply, ← hf _ hs]
  congr 1
  simp only [Path.segment_apply, AffineMap.lineMap_apply_ring']
  ring

/-- A curve of period one has the same tracks one period later. -/
theorem track_add_one {f : C(ℝ, X)} (hf : ∀ s, f (s + 1) = f s) {a b : ℝ} {P Q : X}
    (hP : f a = P) (hQ : f b = Q) :
    track f (a + 1) (b + 1) ((hf a).trans hP) ((hf b).trans hQ) = track f a b hP hQ :=
  track_eq_track f f _ _ hP hQ (Path.segment (a + 1) (b + 1)) (Path.segment a b) fun s => by
    rw [← hf (Path.segment a b s)]
    congr 1
    simp only [Path.segment_apply, AffineMap.lineMap_apply_ring']
    ring

variable [T2Space X] [PathConnectedSpace X] {x : X} {R : Type*} [CommMonoid R]
  {f : FundamentalGroup X x → R} {d : Fin n → C(Circle, X)} {δ : Fin n → FundamentalGroup X x}
  {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁] {a : ι₀ → C(Circle, X)} {b : ι₁ → C(Circle, X)}
  {α : ι₀ → FundamentalGroup X x} {β : ι₁ → FundamentalGroup X x}

/-- The class of the loop of the upper curve at the crossing. -/
def overLoop (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) :
    Path.Homotopic.Quotient (κ i₁ t₁) (κ i₁ t₁) :=
  track (κ i₁) t₁ (t₁ + 1) rfl (h.periodic i₁ t₁)

/-- The class of the loop of the lower curve at the crossing, joined to the upper one through
the chart. -/
def underLoop (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) :
    Path.Homotopic.Quotient (κ i₁ t₁) (κ i₁ t₁) :=
  (track φ (overCore 0) (underCore 0)
      (by rw [← h.over 0 (by norm_num), mul_zero, add_zero]) rfl).trans
    ((track (κ i₂) t₂ (t₂ + 1)
        (by rw [← h.under 0 (by norm_num), mul_zero, add_zero])
        (by rw [h.periodic, ← h.under 0 (by norm_num), mul_zero, add_zero])).trans
      (track φ (underCore 0) (overCore 0) rfl
        (by rw [← h.over 0 (by norm_num), mul_zero, add_zero])))

/-- **The two smoothings of a crossing of two curves.**  With the first curve running forwards
along the upper strand, the `0`-smoothing is the first curve followed by the second in the
direction of the lower strand, and the `∞`-smoothing the first followed by the second in the
opposite direction. -/
theorem prod_smoothing_eq (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hne : i₁ ≠ i₂)
    (hc₁ : 0 < c₁) (hconj : ∀ a g, f (a * g * a⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g)
    (hd : ∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s)
    (hδ : ∀ j, RepresentsLoop (δ j) (d j)) (ha : ∀ i, Injective (a i))
    (had : Pairwise (Disjoint on fun i => range (a i)))
    (haV : ⋃ i, range (a i) =
      ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' (smoothingArcs 1 ∩ standardBall))
    (hα : ∀ i, RepresentsLoop (α i) (a i)) (hb : ∀ i, Injective (b i))
    (hbd : Pairwise (Disjoint on fun i => range (b i)))
    (hbV : ⋃ i, range (b i) =
      ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' (smoothingArcs (-1) ∩ standardBall))
    (hβ : ∀ i, RepresentsLoop (β i) (b i)) :
    ∏ i, f (α i) =
        loopValue f (h.overLoop.trans (if 0 < c₂ then h.underLoop else h.underLoop.symm)) *
          ∏ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, f (δ j) ∧
      ∏ i, f (β i) =
        loopValue f (h.overLoop.trans (if 0 < c₂ then h.underLoop.symm else h.underLoop)) *
          ∏ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, f (δ j) := by
  have m3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have m3' : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have m0 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have hO0 : φ (overCore 0) = κ i₁ t₁ := by rw [← h.over 0 m0, mul_zero, add_zero]
  have hU0 : κ i₂ t₂ = φ (underCore 0) := by rw [← h.under 0 m0, mul_zero, add_zero]
  have hp₁ : κ i₁ (t₁ + c₁ * 3) = φ (overCore 3) := h.over 3 m3
  have hq₁ : κ i₁ (t₁ + c₁ * (-3) + 1) = φ (overCore (-3)) := (h.periodic _ _).trans (h.over _ m3')
  -- the first curve
  have hA : h.overLoop = (track φ (overCore 0) (overCore 3) hO0 rfl).trans
      ((track (κ i₁) (t₁ + c₁ * 3) (t₁ + c₁ * (-3) + 1) hp₁ hq₁).trans
        (track φ (overCore (-3)) (overCore 0) rfl hO0)) := by
    have e0 : κ i₁ (t₁ + c₁ * 0) = κ i₁ t₁ := by rw [mul_zero, add_zero]
    rw [← track_strand (core := overCore) h.over m0 m3 e0 hp₁,
      ← track_strand (core := overCore) h.over m3' m0 (h.over _ m3') e0,
      ← track_add_one (h.periodic i₁) (h.over _ m3') e0, track_trans, track_trans]
    simp only [mul_zero, add_zero]
    rfl
  -- the outer arcs, the second one in the direction of the lower strand
  obtain ⟨u₁, u₃, hO, hu₁, hu₃⟩ : ∃ (u₁ : Path (φ (overCore 3)) (φ (overCore (-3))))
      (u₃ : Path (φ (underCore 3)) (φ (underCore (-3)))),
      IsOuterPair (range (κ i₁) ∪ range (κ i₂)) (φ '' standardBall) u₁ u₃ ∧
      Path.Homotopic.Quotient.mk u₁ =
        track (κ i₁) (t₁ + c₁ * 3) (t₁ + c₁ * (-3) + 1) hp₁ hq₁ ∧
      (if 0 < c₂ then h.underLoop else h.underLoop.symm) =
        (track φ (overCore 0) (underCore 3) hO0 rfl).trans
          ((Path.Homotopic.Quotient.mk u₃).trans
            (track φ (underCore (-3)) (overCore 0) rfl hO0)) := by
    have e₁ : κ i₁ (t₁ + 3 * |c₁|) = φ (overCore 3) := by
      rw [← hp₁, abs_of_pos hc₁, mul_comm 3 c₁]
    have e₁' : κ i₁ (t₁ - 3 * |c₁| + 1) = φ (overCore (-3)) := by
      rw [← hq₁, abs_of_pos hc₁]; congr 1; ring
    have e0 : κ i₂ (t₂ + c₂ * 0) = φ (underCore 0) := h.under 0 m0
    have hmk : Path.Homotopic.Quotient.mk
        ((Path.segment (t₁ + 3 * |c₁|) (t₁ - 3 * |c₁| + 1)).push (κ i₁) e₁ e₁') =
        track (κ i₁) (t₁ + c₁ * 3) (t₁ + c₁ * (-3) + 1) hp₁ hq₁ := by
      rw [mk_push]
      congr 1
      · rw [abs_of_pos hc₁, mul_comm 3 c₁]
      · rw [abs_of_pos hc₁]; ring
    rcases lt_or_gt_of_ne h.ne₂ with hc₂ | hc₂
    · have e₃ : κ i₂ (t₂ + 3 * |c₂|) = φ (underCore (-3)) := by
        rw [← h.under _ m3', abs_of_neg hc₂]; congr 1; ring
      have e₃' : κ i₂ (t₂ - 3 * |c₂| + 1) = φ (underCore 3) := by
        rw [h.periodic, ← h.under _ m3, abs_of_neg hc₂]; congr 1; ring
      refine ⟨_, _, (h.isOuterPair_of_ne hne e₁ e₁' e₃ e₃').symm₃, hmk, ?_⟩
      have hb' : κ i₂ (t₂ + c₂ * 3 + 1) = φ (underCore 3) := (h.periodic _ _).trans (h.under _ m3)
      have hm : Path.Homotopic.Quotient.mk
          ((Path.segment (t₂ + 3 * |c₂|) (t₂ - 3 * |c₂| + 1)).push (κ i₂) e₃ e₃') =
          track (κ i₂) (t₂ + c₂ * (-3)) (t₂ + c₂ * 3 + 1) (h.under _ m3') hb' := by
        rw [mk_push]
        congr 1
        · rw [abs_of_neg hc₂]; ring
        · rw [abs_of_neg hc₂]; ring
      have hB : track (κ i₂) t₂ (t₂ + 1) hU0 ((h.periodic _ _).trans hU0) =
          (track φ (underCore 0) (underCore (-3)) rfl rfl).trans
            ((track (κ i₂) (t₂ + c₂ * (-3)) (t₂ + c₂ * 3 + 1) (h.under _ m3') hb').trans
              (track φ (underCore 3) (underCore 0) rfl rfl)) := by
        rw [← track_strand (core := underCore) h.under m0 m3' e0 (h.under _ m3'),
          ← track_strand (core := underCore) h.under m3 m0 (h.under _ m3) e0,
          ← track_add_one (h.periodic i₂) (h.under _ m3) e0, track_trans, track_trans]
        simp only [mul_zero, add_zero]
      rw [if_neg hc₂.not_gt, mk_symm, hm, underLoop, hB]
      simp only [symm_of_trans, track_symm, trans_assoc, track_trans_assoc, track_trans]
    · have e₃ : κ i₂ (t₂ + 3 * |c₂|) = φ (underCore 3) := by
        rw [← h.under _ m3, abs_of_pos hc₂, mul_comm 3 c₂]
      have e₃' : κ i₂ (t₂ - 3 * |c₂| + 1) = φ (underCore (-3)) := by
        rw [h.periodic, ← h.under _ m3', abs_of_pos hc₂]; congr 1; ring
      refine ⟨_, _, h.isOuterPair_of_ne hne e₁ e₁' e₃ e₃', hmk, ?_⟩
      have hb' : κ i₂ (t₂ + c₂ * (-3) + 1) = φ (underCore (-3)) :=
        (h.periodic _ _).trans (h.under _ m3')
      have hm : Path.Homotopic.Quotient.mk
          ((Path.segment (t₂ + 3 * |c₂|) (t₂ - 3 * |c₂| + 1)).push (κ i₂) e₃ e₃') =
          track (κ i₂) (t₂ + c₂ * 3) (t₂ + c₂ * (-3) + 1) (h.under _ m3) hb' := by
        rw [mk_push]
        congr 1
        · rw [abs_of_pos hc₂]; ring
        · rw [abs_of_pos hc₂]; ring
      have hB : track (κ i₂) t₂ (t₂ + 1) hU0 ((h.periodic _ _).trans hU0) =
          (track φ (underCore 0) (underCore 3) rfl rfl).trans
            ((track (κ i₂) (t₂ + c₂ * 3) (t₂ + c₂ * (-3) + 1) (h.under _ m3) hb').trans
              (track φ (underCore (-3)) (underCore 0) rfl rfl)) := by
        rw [← track_strand (core := underCore) h.under m0 m3 e0 (h.under _ m3),
          ← track_strand (core := underCore) h.under m3' m0 (h.under _ m3') e0,
          ← track_add_one (h.periodic i₂) (h.under _ m3') e0, track_trans, track_trans]
        simp only [mul_zero, add_zero]
      rw [if_pos hc₂, hm, underLoop, hB]
      simp only [trans_assoc, track_trans_assoc, track_trans]
  have hu₃' : (if 0 < c₂ then h.underLoop.symm else h.underLoop) =
      (if 0 < c₂ then h.underLoop else h.underLoop.symm).symm := by
    split_ifs with hc
    · rfl
    · rw [underLoop]
      simp only [symm_of_trans, track_symm, trans_assoc]
  constructor
  · rw [h.prod_eq_of_cycle hconj hinv hd hδ hO isInnerPair_zero rfl rfl rfl rfl ha had haV hα,
      hu₃, hA, ← hu₁]
    congr 1
    simp only [trans_assoc, track_trans_assoc]
    rw [loopValue_trans_comm hconj (track φ (overCore 0) (overCore 3) hO0 rfl)]
    simp only [trans_assoc, track_trans]
  · rw [h.prod_eq_of_cycle hconj hinv hd hδ hO.symm₃ isInnerPair_infty.swap.symm.symm'
      rfl rfl rfl rfl hb hbd hbV hβ, hu₃', hu₃, hA, ← hu₁]
    congr 1
    simp only [mk_symm, symm_of_trans, track_symm, trans_assoc, track_trans_assoc]
    rw [loopValue_trans_comm hconj (track φ (overCore 0) (overCore 3) hO0 rfl)]
    simp only [trans_assoc, track_trans]

/-- **The difference of the two smoothings** for the negative of a function invariant under
conjugation and inversion. -/
theorem prod_smoothing_sub {S : Type*} [CommRing S] {F : FundamentalGroup X x → S}
    (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hne : i₁ ≠ i₂) (hc₁ : 0 < c₁)
    (hconj : ∀ a g, F (a * g * a⁻¹) = F g) (hinv : ∀ g, F g⁻¹ = F g)
    (hd : ∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s)
    (hδ : ∀ j, RepresentsLoop (δ j) (d j)) (ha : ∀ i, Injective (a i))
    (had : Pairwise (Disjoint on fun i => range (a i)))
    (haV : ⋃ i, range (a i) =
      ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' (smoothingArcs 1 ∩ standardBall))
    (hα : ∀ i, RepresentsLoop (α i) (a i)) (hb : ∀ i, Injective (b i))
    (hbd : Pairwise (Disjoint on fun i => range (b i)))
    (hbV : ⋃ i, range (b i) =
      ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' (smoothingArcs (-1) ∩ standardBall))
    (hβ : ∀ i, RepresentsLoop (β i) (b i)) :
    ∏ i, -F (α i) - ∏ i, -F (β i) =
      (if 0 < c₂ then (-1 : S) else 1) *
        (loopValue F (h.overLoop.trans h.underLoop) -
          loopValue F (h.overLoop.trans h.underLoop.symm)) *
        ∏ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, -F (δ j) := by
  obtain ⟨e₀, e₁⟩ := h.prod_smoothing_eq (f := fun g => -F g) hne hc₁
    (fun a g => congrArg Neg.neg (hconj a g)) (fun g => congrArg Neg.neg (hinv g)) hd hδ ha had
    haV hα hb hbd hbV hβ
  rw [e₀, e₁]
  simp only [loopValue_neg]
  split_ifs <;> ring

end Skein.Homotopy.IsCrossingCores
