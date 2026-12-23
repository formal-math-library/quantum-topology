/-
Balls given by the saddle model in a slab, and the shifts exchanging the order of the saddles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Model
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Shift

/-!
# Exchanging the saddles of a slab

A ball may follow the model in a slab of any width. A shift exchanging the saddles moves the
column over the first box down and the one over the second up, each by three units, keeping the
vertical lines and resting outside the slab.

## Main definitions and results

* `HandleCalculus.Gamma4.SaddlePair.IsSlabBall`: balls given by the model up to a height.
* `HandleCalculus.Gamma4.SaddlePair.bandLevels`: the levels used in the exchange.
* `HandleCalculus.Gamma4.SaddlePair.IsExchangeShift`, `exists_isExchangeShift`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4.SaddlePair

variable (X : SaddlePair)

/-- In the slab of relative half width `h` the set is given by the model. -/
def IsSlabBall (h r r' : ℝ) (B : Set (ℂ × ℝ)) : Prop :=
  IsBall B ∧ ∀ p, |X.relHeight p| ≤ h → (p ∈ B ↔ X.slabFun r r' p ≤ 0)

/-- The band balls are the slab balls of half width four. -/
theorem isBandBall_iff {r r' : ℝ} {B : Set (ℂ × ℝ)} :
    X.IsBandBall r r' B ↔ X.IsSlabBall 4 r r' B :=
  Iff.rfl

/-- The middle of the slab, its sides and two levels outside these. -/
def bandLevels : Finset ℝ :=
  X.levels ∪ {X.level - 7 / 2 * X.unit, X.level + 7 / 2 * X.unit}

/-- A path of shifts exchanging the heights of the saddles. -/
structure IsExchangeShift (V : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop where
  isDiffeoPath : IsDiffeoPath V
  zero : ∀ p, V 0 p = p
  fst_eq : ∀ u p, (V u p).1 = p.1
  strictMono : ∀ u v, StrictMono fun z => (V u (v, z)).2
  eq_self : ∀ u p, (∀ i, p.1 ∉ X.chart i '' ball 0 2) ∨ 14 / 5 ≤ |X.relHeight p| → V u p = p
  shift_first : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ X.chart 0 '' closedBall 0 1, ∀ ζ ∈ Icc (1 : ℝ) 2,
    V u (v, X.level + X.unit * ζ) = (v, X.level + X.unit * (ζ - 3 * u))
  shift_second : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ X.chart 1 '' closedBall 0 1, ∀ ζ ∈ Icc (-2 : ℝ) (-1),
    V u (v, X.level + X.unit * ζ) = (v, X.level + X.unit * (ζ + 3 * u))

/-- There is a path of shifts exchanging the saddles. -/
theorem exists_isExchangeShift : ∃ V, X.IsExchangeShift V := by
  have hcol : ∀ i, IsCompact (X.chart i '' closedBall 0 1) ∧ IsOpen (X.chart i '' ball 0 2) ∧
      X.chart i '' closedBall 0 1 ⊆ X.chart i '' ball 0 2 := fun i =>
    ⟨(isCompact_closedBall _ _).image (X.chart i).continuous,
      (X.chart i).toHomeomorph.isOpenMap _ isOpen_ball,
      image_mono (closedBall_subset_ball one_lt_two)⟩
  obtain ⟨S, hS, hS0, hS1, hSm, hSf, hSs⟩ := exists_columnShift (hcol 0).1 (hcol 0).2.1
    (hcol 0).2.2 (l := -14 / 5) (a := -2) (b := 2) (u := 14 / 5) (by norm_num) (by norm_num)
    (-3) X.level X.unit_ne_zero
  obtain ⟨T, hT, hT0, hT1, hTm, hTf, hTs⟩ := exists_columnShift (hcol 1).1 (hcol 1).2.1
    (hcol 1).2.2 (l := -14 / 5) (a := -2) (b := 2) (u := 14 / 5) (by norm_num) (by norm_num)
    3 X.level X.unit_ne_zero
  have hd : Disjoint (X.chart 0 '' ball 0 2) (X.chart 1 '' ball 0 2) :=
    X.disjoint_chart.mono (image_mono ball_subset_closedBall) (image_mono ball_subset_closedBall)
  have hh : ∀ p : ℂ × ℝ, 14 / 5 ≤ |X.relHeight p| →
      (p.2 - X.level) / X.unit ∉ Ioo (-14 / 5) (14 / 5) := fun p hp hmem => by
    have h1 : |X.relHeight p| < 14 / 5 :=
      abs_lt.2 ⟨by unfold relHeight; linarith [hmem.1], by unfold relHeight; linarith [hmem.2]⟩
    linarith
  refine ⟨fun u => (S u).trans (T u), hS.trans hT, fun p => ?_, fun u p => ?_, fun u v => ?_,
    fun u p hp => ?_, fun u hu v hv ζ hζ => ?_, fun u hu v hv ζ hζ => ?_⟩
  · show T 0 (S 0 p) = p
    rw [hS0, hT0]
  · show (T u (S u p)).1 = p.1
    rw [hT1, hS1]
  · intro z z' hz
    have h := hSm u v hz
    have e : ∀ z, S u (v, z) = (v, (S u (v, z)).2) := fun z => Prod.ext (hS1 u _) rfl
    show (T u (S u (v, z))).2 < (T u (S u (v, z'))).2
    rw [e z, e z']
    exact hTm u v h
  · show T u (S u p) = p
    rw [hSf u p (hp.imp (fun h => h 0) (hh p)), hTf u p (hp.imp (fun h => h 1) (hh p))]
  · show T u (S u (v, X.level + X.unit * ζ)) = _
    rw [hSs u hu v hv ζ ⟨by linarith [hζ.1], hζ.2⟩
      ⟨by linarith [hζ.1, hu.2], by linarith [hζ.2, hu.1]⟩,
      hTf u _ (.inl (disjoint_left.1 hd ((hcol 0).2.2 hv)))]
    exact Prod.ext rfl (by ring)
  · show T u (S u (v, X.level + X.unit * ζ)) = _
    rw [hSf u _ (.inl (disjoint_right.1 hd ((hcol 1).2.2 hv))),
      hTs u hu v hv ζ ⟨hζ.1, by linarith [hζ.2]⟩
        ⟨by linarith [hζ.1, hu.1], by linarith [hζ.2, hu.2]⟩]
    exact Prod.ext rfl (by ring)

end HandleCalculus.Gamma4.SaddlePair

end
