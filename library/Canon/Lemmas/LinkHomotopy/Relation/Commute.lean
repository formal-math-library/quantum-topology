/-
The relation in the group of classes: a small loop of one strand about a neighbour commutes with
its conjugates by the loops of the neighbour.
-/
import Canon.Lemmas.Braid.DiscMotion.Follow
import Canon.Lemmas.LinkHomotopy.Relation.Switch

/-!
# A meridian commutes with its conjugates

Let two points of a string link be so close that the affine chart carrying `-1` and `0` to them
carries the disc of radius `4` into the open disc off the other points.  The zigzag shows that
the class in which the first strand loops about the second commutes with its conjugate by any
class in which the second strand moves along a loop of the model.

## Main definitions and results

* `LinkHomotopy.Relation.chart`, `LinkHomotopy.Relation.IsClosePair`: the chart.
* `LinkHomotopy.Relation.commute_lasso`: the relation.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres cylinder)

noncomputable section

namespace LinkHomotopy.Relation

variable {n : ℕ} {p : Fin n ↪ openDisc} {j k : Fin n}

/-- The affine chart with `-1` at the `j`-th and `0` at the `k`-th point. -/
def chart (p : Fin n ↪ openDisc) (j k : Fin n) (z : ℂ) : ℂ :=
  centres p k + z * (centres p k - centres p j)

/-- The chart is continuous. -/
theorem continuous_chart : Continuous (chart p j k) := by
  unfold chart
  fun_prop

/-- The image of `-1`. -/
theorem chart_neg_one : chart p j k (-1) = centres p j := by
  simp [chart]

/-- The image of `0`. -/
theorem chart_zero : chart p j k 0 = centres p k := by
  simp [chart]

/-- The `j`-th and `k`-th points are close: the chart carries the disc of radius `4` into the
open disc off the other points. -/
structure IsClosePair (p : Fin n ↪ openDisc) (j k : Fin n) : Prop where
  ne : j ≠ k
  chart_mem : ∀ z : ℂ, ‖z‖ < 4 → ‖chart p j k z‖ < 1
  chart_ne : ∀ z : ℂ, ‖z‖ < 4 → ∀ i, i ≠ j → i ≠ k → chart p j k z ≠ centres p i

/-- The difference of the two points. -/
theorem sub_ne_zero_of_ne (h : j ≠ k) : centres p k - centres p j ≠ 0 :=
  sub_ne_zero.2 fun e => h (centres_injective p e).symm

/-- The chart is injective. -/
theorem chart_injective (h : j ≠ k) : Injective (chart p j k) := fun _ _ e =>
  mul_right_cancel₀ (sub_ne_zero_of_ne h) (add_left_cancel e)

/-- The points of the chart over the closed disc off the other points. -/
def room (p : Fin n ↪ openDisc) (j k : Fin n) : Set ℂ :=
  {z | chart p j k z ∈ Metric.closedBall 0 1 ∧ ∀ i, i ≠ j → i ≠ k → chart p j k z ≠ centres p i}

/-- The room holds the disc of radius `4`. -/
theorem IsClosePair.ball_subset (h : IsClosePair p j k) : Metric.ball 0 4 ⊆ room p j k :=
  fun _ hz => ⟨mem_closedBall_zero_iff.2 (h.chart_mem _ (mem_ball_zero_iff.1 hz)).le,
    h.chart_ne _ (mem_ball_zero_iff.1 hz)⟩

/-- The chart on points of space. -/
def spaceChart (p : Fin n ↪ openDisc) (j k : Fin n) (x : ℂ × ℝ) : ℂ × ℝ :=
  (chart p j k x.1, x.2)

/-- The chart on points of space is continuous. -/
theorem continuous_spaceChart : Continuous (spaceChart p j k) :=
  (continuous_chart.comp continuous_fst).prodMk continuous_snd

/-- A path over `-1` as a path over the `j`-th point. -/
def liftLeft (p : Fin n ↪ openDisc) (j k : Fin n) (q : Path (((-1 : ℂ), (0 : ℝ))) (-1, 1)) :
    Path ((centres p j, 0) : ℂ × ℝ) (centres p j, 1) :=
  (q.map (continuous_spaceChart (p := p) (j := j) (k := k))).cast
    (by simp [spaceChart, chart_neg_one]) (by simp [spaceChart, chart_neg_one])

/-- A path over `0` as a path over the `k`-th point. -/
def liftRight (p : Fin n ↪ openDisc) (j k : Fin n) (N : Path (((0 : ℂ), (0 : ℝ))) (0, 1)) :
    Path ((centres p k, 0) : ℂ × ℝ) (centres p k, 1) :=
  (N.map (continuous_spaceChart (p := p) (j := j) (k := k))).cast
    (by simp [spaceChart, chart_zero]) (by simp [spaceChart, chart_zero])

/-- A loop at `-1` as a loop at the `j`-th point. -/
def loopLeft (p : Fin n ↪ openDisc) (j k : Fin n) (l : Path (-1 : ℂ) (-1)) :
    Path (centres p j) (centres p j) :=
  (l.map (continuous_chart (p := p) (j := j) (k := k))).cast chart_neg_one.symm chart_neg_one.symm

/-- A loop at `0` as a loop at the `k`-th point. -/
def loopRight (p : Fin n ↪ openDisc) (j k : Fin n) (l : Path (0 : ℂ) 0) :
    Path (centres p k) (centres p k) :=
  (l.map (continuous_chart (p := p) (j := j) (k := k))).cast chart_zero.symm chart_zero.symm

/-- Loops of the room off `0` give loops of the `j`-th point off the others. -/
theorem loopLeft_mem (h : j ≠ k) {l : Path (-1 : ℂ) (-1)} (hl : ∀ t, l t ∈ room p j k \ {0})
    (t : I) : loopLeft p j k l t ∈ otherFree p j := by
  refine ⟨(hl t).1.1, ?_⟩
  rintro ⟨i, hi, e⟩
  rcases eq_or_ne i k with rfl | hik
  · exact (hl t).2 (chart_injective h (chart_zero.trans e)).symm
  · exact (hl t).1.2 i hi hik e.symm

/-- A pair in the chart: a path over `-1` and a path over `0` that are apart. -/
structure IsChartPair (p : Fin n ↪ openDisc) (j k : Fin n)
    (q : Path (((-1 : ℂ), (0 : ℝ))) (-1, 1)) (N : Path (((0 : ℂ), (0 : ℝ))) (0, 1)) : Prop where
  ne : j ≠ k
  left : ∀ t, q t ∈ offSpace (room p j k) N
  right : ∀ t, N t ∈ room p j k ×ˢ Icc (0 : ℝ) 1
  left_height : ∀ t, t ≠ 0 → t ≠ 1 → (q t).2 ∈ Ioo (0 : ℝ) 1
  right_height : ∀ t, t ≠ 0 → t ≠ 1 → (N t).2 ∈ Ioo (0 : ℝ) 1

variable {q q' : Path (((-1 : ℂ), (0 : ℝ))) (-1, 1)} {N N' : Path (((0 : ℂ), (0 : ℝ))) (0, 1)}

/-- The chart carries the space off a path into the strand space. -/
theorem mapsTo_strandSpace (h : j ≠ k) :
    MapsTo (spaceChart p j k) (offSpace (room p j k) N)
        (strandSpace p j k (liftRight p j k N)) ∧
      MapsTo (spaceChart p j k) (offSpace (room p j k) q)
        (strandSpace p k j (liftLeft p j k q)) := by
  have hinj : ∀ x y, spaceChart p j k x = spaceChart p j k y → x = y := fun _ _ e =>
    Prod.ext (chart_injective h (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  refine ⟨fun x hx => ⟨⟨hx.1.1.1, hx.1.2⟩, hx.1.1.2, ?_⟩,
    fun x hx => ⟨⟨hx.1.1.1, hx.1.2⟩, fun i hk hj => hx.1.1.2 i hj hk, ?_⟩⟩
  all_goals
    rintro ⟨t, e⟩
    exact hx.2 ⟨t, hinj _ _ e⟩

/-- A pair in the chart gives a pair of strands. -/
theorem IsChartPair.isPair (h : IsChartPair p j k q N) :
    IsPair p j k (liftLeft p j k q) (liftRight p j k N) where
  ne := h.ne
  left t := (mapsTo_strandSpace (q := q) h.ne).1 (h.left t)
  right t := ⟨⟨(h.right t).1.1, (h.right t).2⟩, (h.right t).1.2⟩
  left_height := h.left_height
  right_height := h.right_height

/-- The class of a pair in the chart. -/
def IsChartPair.cls (h : IsChartPair p j k q N) : ConfigClass p :=
  h.isPair.cls

/-- Moving the path over `-1` off the other does not change the class. -/
theorem IsChartPair.cls_left (h : IsChartPair p j k q N) (h' : IsChartPair p j k q' N)
    (hq : q.HomotopicIn (offSpace (room p j k) N) q') : h.cls = h'.cls :=
  h.isPair.cls_congr_left h'.isPair
    ((hq.map continuous_spaceChart (mapsTo_strandSpace (q := q) h.ne).1).cast _ _)

/-- Moving the path over `0` off the other does not change the class. -/
theorem IsChartPair.cls_right (h : IsChartPair p j k q N) (h' : IsChartPair p j k q N')
    (hN : N.HomotopicIn (offSpace (room p j k) q) N') : h.cls = h'.cls :=
  h.isPair.cls_congr_right h'.isPair
    ((hN.map continuous_spaceChart (mapsTo_strandSpace (N := N) h.ne).2).cast _ _)

/-- A loop low on the path over `-1`, over the straightened strand: the product of two classes. -/
theorem cls_bottom {γ : Path Complex.I Complex.I} {l : Path (-1 : ℂ) (-1)}
    (h : IsChartPair p j k (up ((l.trans (Path.refl _)).trans (Path.refl _)) 0 1) (straightened γ))
    (hl : ∀ t, loopLeft p j k l t ∈ otherFree p j)
    (hγ : ∀ t, loopRight p j k (foldLoop γ) t ∈ otherFree p k) :
    h.cls = loopConfigClass j (loopLeft p j k l) hl *
      loopConfigClass k (loopRight p j k (foldLoop γ)) hγ := by
  refine Eq.trans ?_ (mul_one _)
  rw [loopConfigClass, loopConfigClass, ConfigClass.one_def, ConfigClass.mk_mul_mk,
    ConfigClass.mk_mul_mk]
  refine IsPair.cls_eq h.isPair ?_ ?_ fun i hj hk t => ?_
  · refine Path.ext (funext fun t => ?_)
    show Config.stackPath _ _ j t = spaceChart p j k (up _ 0 1 t)
    simp only [Config.stackPath_apply, Config.stack, spaceChart, up_apply, Path.trans_apply,
      loopConfig_path_self, loopConfig_path_of_ne _ _ h.ne]
    split_ifs <;> refine Prod.ext ?_ ?_ <;>
      simp [Config.lower, Config.upper, straightConfig, Config.straight, loopLeft, chart_neg_one]
    all_goals ring
  · refine Path.ext (funext fun t => ?_)
    show Config.stackPath _ _ k t = spaceChart p j k (straightened γ t)
    simp only [Config.stackPath_apply, Config.stack, spaceChart, straightened, up_apply,
      Path.trans_apply, loopConfig_path_self, loopConfig_path_of_ne _ _ h.ne.symm]
    split_ifs <;> refine Prod.ext ?_ ?_ <;>
      simp [Config.lower, Config.upper, straightConfig, Config.straight, loopRight, chart_zero]
    all_goals ring
  · show Config.stackPath _ _ i t = _
    simp only [Config.stackPath_apply, Config.stack, loopConfig_path_of_ne _ _ hj,
      loopConfig_path_of_ne _ _ hk]
    split_ifs <;> refine Prod.ext ?_ ?_ <;>
      simp [Config.lower, Config.upper, straightConfig, Config.straight]
    all_goals ring

/-- A loop high on the path over `-1`, over the straightened strand. -/
theorem cls_top {γ : Path Complex.I Complex.I} {l : Path (-1 : ℂ) (-1)}
    (h : IsChartPair p j k (up (((Path.refl _).trans (Path.refl _)).trans l) 0 1) (straightened γ))
    (hl : ∀ t, loopLeft p j k l t ∈ otherFree p j)
    (hγ : ∀ t, loopRight p j k (foldLoop γ) t ∈ otherFree p k) :
    h.cls = loopConfigClass k (loopRight p j k (foldLoop γ)) hγ *
      loopConfigClass j (loopLeft p j k l) hl := by
  refine Eq.trans ?_ (congrArg (· * _) (one_mul _))
  rw [loopConfigClass, loopConfigClass, ConfigClass.one_def, ConfigClass.mk_mul_mk,
    ConfigClass.mk_mul_mk]
  refine IsPair.cls_eq h.isPair ?_ ?_ fun i hj hk t => ?_
  · refine Path.ext (funext fun t => ?_)
    show Config.stackPath _ _ j t = spaceChart p j k (up _ 0 1 t)
    simp only [Config.stackPath_apply, Config.stack, spaceChart, up_apply, Path.trans_apply,
      loopConfig_path_self, loopConfig_path_of_ne _ _ h.ne]
    split_ifs <;> refine Prod.ext ?_ ?_ <;>
      simp [Config.lower, Config.upper, straightConfig, Config.straight, loopLeft, chart_neg_one]
    all_goals ring
  · refine Path.ext (funext fun t => ?_)
    show Config.stackPath _ _ k t = spaceChart p j k (straightened γ t)
    simp only [Config.stackPath_apply, Config.stack, spaceChart, straightened, up_apply,
      Path.trans_apply, loopConfig_path_self, loopConfig_path_of_ne _ _ h.ne.symm]
    split_ifs <;> refine Prod.ext ?_ ?_ <;>
      simp [Config.lower, Config.upper, straightConfig, Config.straight, loopRight, chart_zero]
    all_goals ring
  · show Config.stackPath _ _ i t = _
    simp only [Config.stackPath_apply, Config.stack, loopConfig_path_of_ne _ _ hj,
      loopConfig_path_of_ne _ _ hk]
    split_ifs <;> refine Prod.ext ?_ ?_ <;>
      simp [Config.lower, Config.upper, straightConfig, Config.straight]
    all_goals ring

/-- Heights inside the zigzag. -/
theorem zigzag_height (u : ℝ) (γ : Path Complex.I Complex.I) {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    (zigzag u γ t).2 ∈ Ioo (0 : ℝ) 1 := by
  have ht0 : (0 : ℝ) < t := t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm)
  have ht1 : (t : ℝ) < 1 := t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)
  simp only [zigzag, Path.trans_apply]
  split_ifs with h h'
  · simp only [up_apply, mem_Ioo]
    constructor <;> nlinarith
  · exact Icc_subset_Ioo (by norm_num) (by norm_num) (fold_height u γ _)
  · simp only [up_apply, mem_Ioo]
    constructor <;> nlinarith

/-- The inner heights of the straightened strand. -/
theorem straightened_height (γ : Path Complex.I Complex.I) {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    (straightened γ t).2 ∈ Ioo (0 : ℝ) 1 := by
  rw [straightened_apply]
  exact ⟨t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm),
    t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)⟩

variable {γ : Path Complex.I Complex.I}

/-- Loops at levels away from the ends, and their products. -/
theorem levels_height {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (l : Path (-1 : ℂ) (-1)) (t : I) :
    (levelLoop (1 / 20) h l t).2 ∈ Ioo (0 : ℝ) 1 :=
  levelLoop_mem (X := {x : ℂ × ℝ | x.2 ∈ Ioo (0 : ℝ) 1})
    (fun _ hy => (convex_Ioo 0 1).segment_subset (by norm_num) hh hy) (fun _ => hh) t

/-- A loop at a level lies over `-1` or at that level. -/
theorem levels_cases {h : ℝ} (l : Path (-1 : ℂ) (-1)) (t : I) :
    (levelLoop (1 / 20) h l t).1 = -1 ∨ (levelLoop (1 / 20) h l t).2 = h :=
  levelLoop_mem (X := {x : ℂ × ℝ | x.1 = -1 ∨ x.2 = h}) (fun _ _ => Or.inl rfl)
    (fun _ => Or.inr rfl) t

/-- Loops low on the path stay off the straightened strand. -/
theorem low_mem {z : ℂ} (hz : z ∈ room p j k \ {0}) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 4)) :
    (z, y) ∈ offSpace (room p j k) (straightened γ) := by
  refine ⟨⟨hz.1, hy.1, by linarith [hy.2]⟩, fun ⟨t, e⟩ => ?_⟩
  rw [straightened_apply, Prod.mk.injEq] at e
  rw [clamp_of_le_zero (by linarith [hy.2]), Path.source] at e
  exact hz.2 e.1.symm

/-- Loops high on the path stay off the straightened strand. -/
theorem high_mem {z : ℂ} (hz : z ∈ room p j k \ {0}) {y : ℝ} (hy : y ∈ Icc (1 / 2 : ℝ) 1) :
    (z, y) ∈ offSpace (room p j k) (straightened γ) := by
  refine ⟨⟨hz.1, by linarith [hy.1], hy.2⟩, fun ⟨t, e⟩ => ?_⟩
  rw [straightened_apply, Prod.mk.injEq] at e
  rw [clamp_of_one_le (by linarith [hy.1]), Path.target] at e
  exact hz.2 e.1.symm

/-- The zigzag's neighbourhood data of a model loop. -/
structure IsModelLoop (p : Fin n ↪ openDisc) (j k : Fin n) (γ : Path Complex.I Complex.I) :
    Prop where
  close : IsClosePair p j k
  far : ∀ t, 13 / 10 ≤ ‖γ t + 1‖
  mem : ∀ t, ‖chart p j k (γ t)‖ < 1
  ne : ∀ t i, i ≠ j → i ≠ k → chart p j k (γ t) ≠ centres p i

namespace IsModelLoop

variable (hm : IsModelLoop p j k γ)
include hm

/-- The loop lies in the room. -/
theorem mem_room (t : I) : γ t ∈ room p j k :=
  ⟨mem_closedBall_zero_iff.2 (hm.mem t).le, hm.ne t⟩

/-- The column over `-1` is off the zigzag. -/
theorem column {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ y ∈ Icc (0 : ℝ) 1, ((-1 : ℂ), y) ∈ offSpace (room p j k) (zigzag u γ) :=
  fun _ hy => column_mem hm.close.ball_subset hm.mem_room hm.far hu0 hu1 hy

/-- The column over `-1` is off the straightened strand. -/
theorem column_straight :
    ∀ y ∈ Icc (0 : ℝ) 1, ((-1 : ℂ), y) ∈ offSpace (room p j k) (straightened γ) := by
  refine fun y hy => ⟨⟨hm.close.ball_subset (by simp), hy⟩, fun ⟨t, e⟩ => ?_⟩
  have := (straightened_spec hm.close.ball_subset hm.mem_room hm.far t).1.2
  rw [e] at this
  exact this rfl

/-- A path with inserted loops over the zigzag is a pair. -/
theorem pair_zigzag {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {ω : Path (((-1 : ℂ), (1 / 20 : ℝ))) (-1, 1 / 20)} (hh : ∀ t, (ω t).2 ∈ Ioo (0 : ℝ) 1)
    (hω : ∀ t, ω t ∈ offSpace (room p j k) (zigzag u γ)) :
    IsChartPair p j k (jPath ω) (zigzag u γ) where
  ne := hm.close.ne
  left := jPath_mem (hm.column hu0 hu1) hω
  right t := ⟨(zigzag_spec hm.close.ball_subset hm.mem_room hm.far hu0 hu1 t).1.1,
    (zigzag_spec hm.close.ball_subset hm.mem_room hm.far hu0 hu1 t).2⟩
  left_height _ := jPath_height hh
  right_height _ := zigzag_height u γ

/-- A path over the straightened strand is a pair. -/
theorem pair_straight {q : Path (((-1 : ℂ), (0 : ℝ))) (-1, 1)}
    (hq : ∀ t, q t ∈ offSpace (room p j k) (straightened γ))
    (hh : ∀ t, t ≠ 0 → t ≠ 1 → (q t).2 ∈ Ioo (0 : ℝ) 1) :
    IsChartPair p j k q (straightened γ) where
  ne := hm.close.ne
  left := hq
  right t := ⟨(straightened_spec hm.close.ball_subset hm.mem_room hm.far t).1.1,
    (straightened_spec hm.close.ball_subset hm.mem_room hm.far t).2⟩
  left_height := hh
  right_height _ := straightened_height γ

/-- The small lasso lies in the room off `0`. -/
theorem lassoA_room (t : I) : lassoA (1 / 10) t ∈ room p j k \ {0} := by
  have h := lassoA_mem (show (0 : ℝ) < 1 / 10 by norm_num) (by norm_num) t
  refine ⟨hm.close.ball_subset (mem_ball_zero_iff.2 ?_), fun e => h.2 (Or.inl e)⟩
  linarith [(near_of_mem_closedBall h.1).1]

/-- Following the straightened strand by an isotopy slides the high lasso to a low loop. -/
theorem exists_pushed :
    ∃ r : Path (-1 : ℂ) (-1), (∀ t, r t ∈ room p j k \ {0}) ∧
      (levelLoop (1 / 20) (3 / 4) (lassoA (1 / 10))).HomotopicIn
        (offSpace (room p j k) (straightened γ)) (levelLoop (1 / 20) (1 / 8) r) := by
  classical
  have hne := hm.close.ne
  let D' : Set ℂ := {z | ‖chart p j k z‖ < 1 ∧ ∀ i, i ≠ j → i ≠ k → chart p j k z ≠ centres p i}
  have hfold : ∀ s, foldLoop γ s ∈ D' \ {-1} := fun s => by
    have hs := straightened_spec (D := D') (γ := γ)
      (fun z hz => ⟨hm.close.chart_mem z (mem_ball_zero_iff.1 hz),
        hm.close.chart_ne z (mem_ball_zero_iff.1 hz)⟩) (fun t => ⟨hm.mem t, hm.ne t⟩) hm.far
      ⟨(1 + s) / 4, by linarith [s.2.1], by linarith [s.2.2]⟩
    rw [straightened_apply, show (4 : ℝ) * ((1 + s) / 4) - 1 = s by ring, clamp_coe] at hs
    exact hs.1
  let c : I → Fin n → ℂ := fun s =>
    Function.update (centres p) k (chart p j k (foldLoop γ s))
  have hck : ∀ s, c s k = chart p j k (foldLoop γ s) := fun s => update_self ..
  have hci : ∀ s i, i ≠ k → c s i = centres p i := fun s i hi => update_of_ne hi ..
  have hc0 : ∀ i, c 0 i = centres p i := fun i => by
    rcases eq_or_ne i k with rfl | hi
    · rw [hck, Path.source, chart_zero]
    · exact hci 0 i hi
  have hoff : ∀ s i, i ≠ k → centres p i ≠ c s k := fun s i hi e => by
    rw [hck] at e
    rcases eq_or_ne i j with rfl | hij
    · exact (hfold s).2 (chart_injective hne (e.symm.trans chart_neg_one.symm))
    · exact (hfold s).1.2 i hij hi e.symm
  obtain ⟨φ, hφ, hφc⟩ := Braid.exists_followsTo_one (c := c)
    (continuous_pi fun i => by
      rcases eq_or_ne i k with rfl | hi
      · simp only [hck]
        exact continuous_chart.comp (foldLoop γ).continuous
      · simp only [hci _ i hi]
        exact continuous_const)
    (fun s a b e => by
      rcases eq_or_ne a k with rfl | ha <;> rcases eq_or_ne b a with rfl | hb
      · rfl
      · rw [hci s b hb] at e
        exact absurd e.symm (hoff s b hb)
      · rfl
      · rcases eq_or_ne b k with rfl | hbk
        · rw [hci s a ha] at e
          exact absurd e (hoff s a ha)
        · rw [hci s a ha, hci s b hbk] at e
          exact centres_injective p e)
    (fun s i => by
      rcases eq_or_ne i k with rfl | hi
      · rw [hck]
        exact (hfold s).1.1
      · rw [hci s i hi]
        exact mem_ball_zero_iff.1 (centres_mem_ball p i))
  have hφc' : ∀ s i (z : Metric.closedBall (0 : ℂ) 1), (z : ℂ) = centres p i →
      (φ s z : ℂ) = c s i := fun s i z hz => by
    have := hφc s i z (hz.trans (hc0 i).symm)
    rwa [min_eq_left unitInterval.le_one'] at this
  -- the lasso, pulled back to the start
  have hA := hm.lassoA_room
  let a : I → Metric.closedBall (0 : ℂ) 1 := fun t =>
    (φ 1).symm ⟨chart p j k (lassoA (1 / 10) t), (hA t).1.1⟩
  have ha : ∀ t i, (a t : ℂ) = centres p i → chart p j k (lassoA (1 / 10) t) = c 1 i :=
    fun t i e => by simpa [a] using hφc' 1 i (a t) e
  have haj : ∀ t, lassoA (1 / 10) t = -1 → (a t : ℂ) = centres p j := by
    intro t e
    let zj : Metric.closedBall (0 : ℂ) 1 :=
      ⟨centres p j, Metric.ball_subset_closedBall (centres_mem_ball p j)⟩
    have h2 : φ 1 zj = ⟨chart p j k (lassoA (1 / 10) t), (hA t).1.1⟩ := by
      refine Subtype.ext ((hφc' 1 j zj rfl).trans ((hci 1 j hne).trans ?_))
      exact chart_neg_one.symm.trans (congrArg (chart p j k) e.symm)
    exact congrArg Subtype.val ((φ 1).symm_apply_eq.2 h2.symm)
  let f : I × I → ℂ := fun z =>
    ((φ z.1 (a z.2) : ℂ) - centres p k) / (centres p k - centres p j)
  have hchart : ∀ z, chart p j k (f z) = φ z.1 (a z.2) := fun z => by
    simp only [chart, f]
    rw [div_mul_cancel₀ _ (sub_ne_zero_of_ne hne)]
    ring
  have hac : Continuous a := (φ 1).symm.continuous.comp
    ((continuous_chart.comp (lassoA (1 / 10)).continuous).subtype_mk _)
  have hf : Continuous f :=
    ((continuous_subtype_val.comp (hφ.continuous.comp
      (continuous_fst.prodMk (hac.comp continuous_snd)))).sub continuous_const).div_const _
  have hfend : ∀ s t, lassoA (1 / 10) t = -1 → f (s, t) = -1 := fun s t e =>
    chart_injective hne (by rw [hchart, hφc' s j _ (haj t e), hci s j hne, chart_neg_one])
  let L : I → Path (-1 : ℂ) (-1) := fun s =>
    { toFun := fun t => f (s, t)
      continuous_toFun := hf.comp (by fun_prop)
      source' := hfend s 0 (Path.source _)
      target' := hfend s 1 (Path.target _) }
  have hLroom : ∀ s t, L s t ∈ room p j k ∧ L s t ≠ foldLoop γ s := fun s t => by
    refine ⟨⟨by rw [show L s t = f (s, t) from rfl, hchart]; exact (φ s _).2, fun i hij hik e => ?_⟩,
      fun e => ?_⟩
    · rw [show L s t = f (s, t) from rfl, hchart] at e
      have hpre : (a t : ℂ) = centres p i :=
        congrArg Subtype.val ((φ s).injective (Subtype.ext (e.trans ((hφc' s i
          ⟨centres p i, Metric.ball_subset_closedBall (centres_mem_ball p i)⟩ rfl).trans
            (hci s i hik)).symm)) : a t = ⟨centres p i, _⟩)
      exact (hA t).1.2 i hij hik ((ha t i hpre).trans (hci 1 i hik))
    · have e' : chart p j k (f (s, t)) = chart p j k (foldLoop γ s) := congrArg _ e
      rw [hchart, ← hck] at e'
      have hpre : (a t : ℂ) = centres p k :=
        congrArg Subtype.val ((φ s).injective (Subtype.ext (e'.trans (hφc' s k
          ⟨centres p k, Metric.ball_subset_closedBall (centres_mem_ball p k)⟩ rfl).symm)) :
            a t = ⟨centres p k, _⟩)
      have := ha t k hpre
      rw [hck, Path.target] at this
      exact (hA t).2 (chart_injective hne this)
  have hL1 : L 1 = lassoA (1 / 10) := Path.ext (funext fun t => chart_injective hne (by
    show chart p j k (f (1, t)) = _
    rw [hchart]
    simp [a]))
  refine ⟨L 0, fun t => ⟨(hLroom 0 t).1, fun e => (hLroom 0 t).2 (by rw [Path.source]; exact e)⟩,
    ?_⟩
  let H : I → ℝ := fun v => 1 / 8 + 5 / 8 * (v : ℝ)
  have hH : ∀ v, H v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨by simp only [H]; linarith [v.2.1], by simp only [H]; linarith [v.2.2]⟩
  have h := levelLoop_slide (c := (-1 : ℂ)) (h₀ := 1 / 20) (H := H)
    (X := offSpace (room p j k) (straightened γ)) (L := fun v => L (clamp (4 * H v - 1)))
    (show Continuous fun z : I × I => f (clamp (4 * H z.1 - 1), z.2) by fun_prop)
    (by fun_prop)
    (fun v y hy => hm.column_straight y (segment_mem_Icc (by norm_num) (hH v) hy))
    fun v t => ⟨⟨(hLroom _ t).1, hH v⟩, fun ⟨s, e⟩ => by
      rw [straightened_apply, Prod.mk.injEq] at e
      rw [e.2] at e
      exact (hLroom _ t).2 e.1.symm⟩
  simp only [show clamp (4 * H 0 - 1) = 0 from clamp_of_le_zero (by norm_num [H]),
    show clamp (4 * H 1 - 1) = 1 from clamp_of_one_le (by norm_num [H])] at h
  rw [hL1, show H 0 = 1 / 8 by simp [H], show H 1 = 3 / 4 by norm_num [H]] at h
  exact h.symm

/-- **A meridian commutes with its conjugate.** -/
theorem commute_lasso
    (hl : ∀ t, loopLeft p j k (lassoA (1 / 10)) t ∈ otherFree p j)
    (hγ : ∀ t, loopRight p j k (foldLoop γ) t ∈ otherFree p k) :
    Commute (loopConfigClass j (loopLeft p j k (lassoA (1 / 10))) hl)
      (loopConfigClass k (loopRight p j k (foldLoop γ)) hγ *
        loopConfigClass j (loopLeft p j k (lassoA (1 / 10))) hl *
          (loopConfigClass k (loopRight p j k (foldLoop γ)) hγ)⁻¹) := by
  have hD := hm.close.ball_subset
  have hγD := hm.mem_room
  obtain ⟨hW, hW'⟩ := zigzag_slide hD hγD hm.far
  have hT := twisted_slide hD hγD hm.far
  have hA := hm.lassoA_room
  obtain ⟨r, hr, hpush⟩ := hm.exists_pushed
  have hrl : ∀ t, loopLeft p j k r t ∈ otherFree p j := loopLeft_mem hm.close.ne hr
  have hbot : ∀ y ∈ segment ℝ (1 / 20 : ℝ) (1 / 8),
      ((-1 : ℂ), y) ∈ offSpace (room p j k) (straightened γ) :=
    fun y hy => hm.column_straight y (segment_mem_Icc (by norm_num) (by norm_num) hy)
  have hlo : ∀ {l : Path (-1 : ℂ) (-1)}, (∀ t, l t ∈ room p j k \ {0}) → ∀ t,
      (l t, (1 / 8 : ℝ)) ∈ offSpace (room p j k) (straightened γ) :=
    fun h t => low_mem (h t) (by norm_num)
  -- the two inserted words
  set ω₁ := (levelLoop (1 / 20) (33 / 100) (lassoC (1 / 10))).trans
    (levelLoop (1 / 20) (2 / 5) (lassoA (1 / 10))) with hω₁
  set ω₂ := levelLoop (1 / 20) (2 / 5) ((lassoA (1 / 10)).trans (lassoC (1 / 10))) with hω₂
  set ωA := (levelLoop (1 / 20) (3 / 4) (lassoA (1 / 10))).trans
    (levelLoop (1 / 20) (1 / 8) (lassoA (1 / 10))) with hωA
  set ωB := (levelLoop (1 / 20) (1 / 8) (lassoA (1 / 10))).trans
    (levelLoop (1 / 20) (3 / 4) (lassoA (1 / 10))) with hωB
  have lh := fun (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) (l : Path (-1 : ℂ) (-1)) => levels_height hh l
  have h1h : ∀ t, (ω₁ t).2 ∈ Ioo (0 : ℝ) 1 :=
    Path.trans_mem (s := {x : ℂ × ℝ | x.2 ∈ Ioo (0 : ℝ) 1}) (lh _ (by norm_num) _)
      (lh _ (by norm_num) _)
  have h2h : ∀ t, (ω₂ t).2 ∈ Ioo (0 : ℝ) 1 := lh _ (by norm_num) _
  have hAh : ∀ t, (ωA t).2 ∈ Ioo (0 : ℝ) 1 :=
    Path.trans_mem (s := {x : ℂ × ℝ | x.2 ∈ Ioo (0 : ℝ) 1}) (lh _ (by norm_num) _)
      (lh _ (by norm_num) _)
  have hBh : ∀ t, (ωB t).2 ∈ Ioo (0 : ℝ) 1 :=
    Path.trans_mem (s := {x : ℂ × ℝ | x.2 ∈ Ioo (0 : ℝ) 1}) (lh _ (by norm_num) _)
      (lh _ (by norm_num) _)
  -- the levels of the words
  let T : Set (ℂ × ℝ) := {x | x.1 = -1 ∨ x.2 ≤ 34 / 100 ∨ 39 / 100 ≤ x.2}
  let S : Set (ℂ × ℝ) := {x | x.1 = -1 ∨ x.2 < 1 / 4 ∨ 1 / 2 < x.2}
  have inT : ∀ {h : ℝ}, h ≤ 34 / 100 ∨ 39 / 100 ≤ h → ∀ l t, levelLoop (1 / 20) h l t ∈ T :=
    fun hh l t => (levels_cases l t).imp id fun e => by rw [e]; exact hh
  have inS : ∀ {h : ℝ}, h < 1 / 4 ∨ 1 / 2 < h → ∀ l t, levelLoop (1 / 20) h l t ∈ S :=
    fun hh l t => (levels_cases l t).imp id fun e => by rw [e]; exact hh
  have h1T : ∀ t, jPath ω₁ t ∈ T := jPath_mem (fun _ _ => Or.inl rfl)
    (Path.trans_mem (inT (by norm_num) _) (inT (by norm_num) _))
  have h2T : ∀ t, jPath ω₂ t ∈ T := jPath_mem (fun _ _ => Or.inl rfl) (inT (by norm_num) _)
  have hAS : ∀ t, jPath ωA t ∈ S := jPath_mem (fun _ _ => Or.inl rfl)
    (Path.trans_mem (inS (by norm_num) _) (inS (by norm_num) _))
  have hBS : ∀ t, jPath ωB t ∈ S := jPath_mem (fun _ _ => Or.inl rfl)
    (Path.trans_mem (inS (by norm_num) _) (inS (by norm_num) _))
  -- the pairs
  have c0 := hm.column le_rfl zero_le_one
  have c1 := hm.column zero_le_one le_rfl
  have P11 := hm.pair_zigzag zero_le_one le_rfl h1h hT.mem_left
  have P21 := hm.pair_zigzag zero_le_one le_rfl h2h hT.mem_right
  have P10 := hm.pair_zigzag le_rfl zero_le_one h1h hW.mem_left
  have P20 := hm.pair_zigzag le_rfl zero_le_one h2h hW'.mem_left
  have PA0 := hm.pair_zigzag le_rfl zero_le_one hAh hW.mem_right
  have PB0 := hm.pair_zigzag le_rfl zero_le_one hBh hW'.mem_right
  have e12 : P11.cls = P21.cls := P11.cls_left P21 (jPath_congr c1 hT)
  have e1 : P11.cls = P10.cls := P11.cls_right P10 (zigzag_switch hD hγD hm.far P10.left h1T)
  have e2 : P21.cls = P20.cls := P21.cls_right P20 (zigzag_switch hD hγD hm.far P20.left h2T)
  have eA : P10.cls = PA0.cls := P10.cls_left PA0 (jPath_congr c0 hW)
  have eB : P20.cls = PB0.cls := P20.cls_left PB0 (jPath_congr c0 hW')
  have sA := zigzag_straighten hD hγD hm.far PA0.left hAS
  have sB := zigzag_straighten hD hγD hm.far PB0.left hBS
  have hsymm : ∀ {q : Path (((-1 : ℂ), (0 : ℝ))) (-1, 1)},
      (∀ t, straightened γ t ∈ offSpace (room p j k) q) → (∀ t, q t ∈ room p j k ×ˢ Icc (0 : ℝ) 1) →
      ∀ t, q t ∈ offSpace (room p j k) (straightened γ) :=
    fun hN hq t => ⟨hq t, fun ⟨s, e⟩ => (hN s).2 ⟨t, e.symm⟩⟩
  have PA : IsChartPair p j k (jPath ωA) (straightened γ) :=
    hm.pair_straight (hsymm sA.mem_right fun t => (PA0.left t).1) fun _ => jPath_height hAh
  have PB : IsChartPair p j k (jPath ωB) (straightened γ) :=
    hm.pair_straight (hsymm sB.mem_right fun t => (PB0.left t).1) fun _ => jPath_height hBh
  have key : PA.cls = PB.cls := by
    rw [← PA0.cls_right PA sA, ← PB0.cls_right PB sB, ← eA, ← eB, ← e1, ← e2]
    exact e12
  -- the classes over the straightened strand
  have cs := hm.column_straight
  have hlow : (levelLoop (1 / 20) (1 / 8) (lassoA (1 / 10))).HomotopicIn
      (offSpace (room p j k) (straightened γ)) (levelLoop (1 / 20) (1 / 8) (lassoA (1 / 10))) :=
    Path.HomotopicIn.refl (levelLoop_mem hbot (hlo hA))
  have fA := jPath_congr cs ((hpush.hcomp hlow).trans (levelLoop_trans hbot (hlo hr) (hlo hA)))
  have fB := jPath_congr cs ((hlow.hcomp hpush).trans (levelLoop_trans hbot (hlo hA) (hlo hr)))
  have gA := fA.trans (jPath_bottom (A := room p j k \ {0}) cs (fun z hz y hy => low_mem hz hy)
    (Path.trans_mem hr hA))
  have gB := fB.trans (jPath_bottom (A := room p j k \ {0}) cs (fun z hz y hy => low_mem hz hy)
    (Path.trans_mem hA hr))
  have gt := jPath_top (A := room p j k \ {0}) cs (fun z hz y hy => high_mem hz hy) hA
  have gr := (jPath_congr cs hpush).trans (jPath_bottom (A := room p j k \ {0}) cs
    (fun z hz y hy => low_mem hz hy) hr)
  have hup : ∀ (l : Path (-1 : ℂ) (-1)) t, t ≠ 0 → t ≠ 1 → (up l 0 1 t).2 ∈ Ioo (0 : ℝ) 1 :=
    fun l t h0 h1 => by
      have e : (up l 0 1 t).2 = (t : ℝ) := by simp [up_apply]
      rw [e]
      exact ⟨t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm),
        t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)⟩
  have QA := hm.pair_straight gA.mem_right (hup _)
  have QB := hm.pair_straight gB.mem_right (hup _)
  have Qt := hm.pair_straight gt.mem_right (hup _)
  have Qr := hm.pair_straight gr.mem_right (hup _)
  have Pt : IsChartPair p j k (jPath (levelLoop (1 / 20) (3 / 4) (lassoA (1 / 10))))
      (straightened γ) :=
    hm.pair_straight gt.mem_left fun _ => jPath_height (lh _ (by norm_num) _)
  set G := loopConfigClass k (loopRight p j k (foldLoop γ)) hγ
  set X := loopConfigClass j (loopLeft p j k (lassoA (1 / 10))) hl
  set R := loopConfigClass j (loopLeft p j k r) hrl
  have htrans : ∀ {l l' : Path (-1 : ℂ) (-1)} (h : ∀ t, loopLeft p j k l t ∈ otherFree p j)
      (h' : ∀ t, loopLeft p j k l' t ∈ otherFree p j)
      (h'' : ∀ t, loopLeft p j k (l.trans l') t ∈ otherFree p j),
      loopConfigClass j (loopLeft p j k (l.trans l')) h'' =
        loopConfigClass j (loopLeft p j k l) h * loopConfigClass j (loopLeft p j k l') h' := by
    intro l l' h h' h''
    rw [← loopConfigClass_trans h h']
    congr 1
    refine Path.ext (funext fun t => ?_)
    simp only [loopLeft, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;> rfl
  have tG : G * X = R * G := by
    rw [← cls_top Qt hl hγ, ← Pt.cls_left Qt gt, Pt.cls_left Qr gr, cls_bottom Qr hrl hγ]
  have tA : PA.cls = R * X * G := by
    rw [PA.cls_left QA gA, cls_bottom QA (loopLeft_mem hm.close.ne (Path.trans_mem hr hA)) hγ,
      htrans hrl hl]
  have tB : PB.cls = X * R * G := by
    rw [PB.cls_left QB gB, cls_bottom QB (loopLeft_mem hm.close.ne (Path.trans_mem hA hr)) hγ,
      htrans hl hrl]
  rw [show G * X * G⁻¹ = R by rw [tG, mul_inv_cancel_right]]
  exact mul_right_cancel ((tB.symm.trans key.symm).trans tA)

end IsModelLoop

end LinkHomotopy.Relation

end
