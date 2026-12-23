import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Order.ProjIcc

/-!
# The mapping fibre of a map of spaces

The mapping fibre, or homotopy fibre, of a map `f : X → Y` over a point `y₀` is the space of
pairs of a point `x` of `X` and a path in `Y` from `f x` to `y₀`.  It receives the loop space of
`Y` at `y₀` and projects to `X`.  This file proves, on the level of cubes, that the sequence

`Ω X → Ω Y → F → X → Y`

is exact: a cube of `X` whose image in `Y` is null-homotopic lifts to `F`; a cube of `F` whose
projection to `X` is null-homotopic is homotopic to a cube of loops of `Y`; a cube of loops of
`Y` that is null-homotopic in `F` is homotopic to the image of a cube of loops of `X`; and the
composites of two consecutive maps are null-homotopic.
-/

open scoped unitInterval Topology
open Set

noncomputable section

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homotopy fibre of a map `f : X → Y` over a point `y₀`: the space of pairs of a point `x`
of `X` and a path in `Y` from `f x` to `y₀`. -/
abbrev MappingFiber (f : C(X, Y)) (y₀ : Y) : Type _ :=
  {q : X × C(I, Y) // q.2 0 = f q.1 ∧ q.2 1 = y₀}

namespace MappingFiber

variable (f : C(X, Y)) {y₀ : Y} {x₀ : X} (hx₀ : f x₀ = y₀) {N : Type*}

/-- The projection of the homotopy fibre to the source of the map. -/
def proj : C(f.MappingFiber y₀, X) :=
  ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The path of a point of the homotopy fibre. -/
def path : C(f.MappingFiber y₀, C(I, Y)) :=
  ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The path of a point of the homotopy fibre starts at the image of its projection. -/
theorem path_zero (q : f.MappingFiber y₀) : path f q 0 = f (proj f q) := q.2.1

/-- The path of a point of the homotopy fibre ends at the base point. -/
theorem path_one (q : f.MappingFiber y₀) : path f q 1 = y₀ := q.2.2

variable {f} in
/-- Two points of the homotopy fibre with the same projection and the same path are equal. -/
theorem ext {q q' : f.MappingFiber y₀} (h₁ : proj f q = proj f q')
    (h₂ : ∀ r, path f q r = path f q' r) : q = q' :=
  Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

/-- The base point of the homotopy fibre: a point over `y₀` with the constant path. -/
def base : f.MappingFiber y₀ :=
  ⟨(x₀, ContinuousMap.const I y₀), hx₀.symm, rfl⟩

/-- The inclusion of the loop space of `Y` in the homotopy fibre: a loop at `y₀` is a path from
the image of `x₀` to `y₀`. -/
def ofLoop : C(Path y₀ y₀, f.MappingFiber y₀) :=
  ⟨fun p => ⟨(x₀, p.toContinuousMap), p.source.trans hx₀.symm, p.target⟩,
    Continuous.subtype_mk (continuous_const.prodMk continuous_induced_dom) _⟩

/-- The constant loop goes to the base point of the homotopy fibre. -/
theorem ofLoop_refl : ofLoop f hx₀ (Path.refl y₀) = base f hx₀ := rfl

/-- A cube of `X` with a null-homotopy of its image in `Y` lifts to a cube of the homotopy
fibre: the paths are the tracks of the null-homotopy. -/
def liftGenLoop (γ : GenLoop N X x₀)
    (H : HomotopyRel (f.comp γ.1) (const _ y₀) (Cube.boundary N)) :
    GenLoop N (f.MappingFiber y₀) (base f hx₀) :=
  ⟨⟨fun y => ⟨(γ y, (⟨fun p : (N → I) × I => H (p.2, p.1),
        H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩ : C((N → I) × I, Y)).curry y),
        H.apply_zero y, H.apply_one y⟩,
      Continuous.subtype_mk (γ.1.continuous.prodMk (ContinuousMap.continuous _)) _⟩,
    fun y hy => ext (γ.2 y hy) fun r =>
      (H.eq_fst r hy).trans ((congrArg f (γ.2 y hy)).trans hx₀)⟩

/-- The lift of a cube of `X` to the homotopy fibre projects to the cube. -/
theorem proj_liftGenLoop (γ : GenLoop N X x₀)
    (H : HomotopyRel (f.comp γ.1) (const _ y₀) (Cube.boundary N)) (y : N → I) :
    proj f (liftGenLoop f hx₀ γ H y) = γ y := rfl

/-- The image in `Y` of the projection of a cube of the homotopy fibre is null-homotopic: the
paths of the points of the cube contract it. -/
def projHomotopy (δ : GenLoop N (f.MappingFiber y₀) (base f hx₀)) :
    HomotopyRel (f.comp ((proj f).comp δ.1)) (const _ y₀) (Cube.boundary N) where
  toFun q := path f (δ q.2) q.1
  continuous_toFun := continuous_eval.comp
    (((path f).continuous.comp (δ.1.continuous.comp continuous_snd)).prodMk continuous_fst)
  map_zero_left y := path_zero f (δ y)
  map_one_left y := path_one f (δ y)
  prop' t y hy := by
    have h : δ y = base f hx₀ := δ.2 y hy
    show path f (δ y) t = f (proj f (δ y))
    rw [h]
    exact hx₀.symm

section ExactAtFiber

variable (δ : GenLoop N (f.MappingFiber y₀) (base f hx₀))
  (K : HomotopyRel ((proj f).comp δ.1) (const _ x₀) (Cube.boundary N))

/-- For a cube `δ` of the homotopy fibre and a null-homotopy `K` of its projection to `X`, the
path over a point `y` of the cube, with real parameter `s`, that runs backwards through the image
of the track of `K` for `s ≤ 0` and through the path of `δ y` for `s ≥ 0`. -/
def glue (q : (N → I) × ℝ) : Y :=
  if q.2 ≤ 0 then f (K (projIcc 0 1 zero_le_one (-q.2), q.1))
  else path f (δ q.1) (projIcc 0 1 zero_le_one q.2)

/-- The glued path depends continuously on the point of the cube and the parameter. -/
theorem continuous_glue : Continuous (glue f hx₀ δ K) := by
  have h₁ : Continuous fun q : (N → I) × ℝ => f (K (projIcc 0 1 zero_le_one (-q.2), q.1)) :=
    f.continuous.comp (K.continuous.comp
      ((continuous_projIcc.comp continuous_snd.neg).prodMk continuous_fst))
  have h₂ : Continuous fun q : (N → I) × ℝ =>
      path f (δ q.1) (projIcc 0 1 zero_le_one q.2) := by
    have e : Continuous fun p : C(I, Y) × I => p.1 p.2 := continuous_eval
    have c : Continuous fun q : (N → I) × ℝ =>
        (path f (δ q.1), projIcc (0 : ℝ) 1 zero_le_one q.2) :=
      ((path f).continuous.comp (δ.1.continuous.comp continuous_fst)).prodMk
        (continuous_projIcc.comp continuous_snd)
    exact e.comp c
  refine Continuous.if_le h₁ h₂ continuous_snd continuous_const fun q hq => ?_
  rw [hq, neg_zero, projIcc_left]
  exact (congrArg f (K.apply_zero q.1)).trans (path_zero f (δ q.1)).symm

/-- At the parameter `-t` the glued path is the image of the null-homotopy at time `t`. -/
theorem glue_neg (y : N → I) (t : I) : glue f hx₀ δ K (y, -(t : ℝ)) = f (K (t, y)) := by
  have h : -(t : ℝ) ≤ 0 := neg_nonpos.2 t.2.1
  exact (if_pos h).trans (by rw [neg_neg, projIcc_val])

/-- At a parameter `r` in the unit interval the glued path is the path of the cube. -/
theorem glue_coe (y : N → I) (r : I) : glue f hx₀ δ K (y, (r : ℝ)) = path f (δ y) r := by
  by_cases h : (r : ℝ) ≤ 0
  · have hr : r = 0 := Subtype.ext (le_antisymm h r.2.1)
    have h₀ : (0 : ℝ) = -((0 : I) : ℝ) := by norm_num
    rw [hr, Icc.coe_zero, h₀, glue_neg]
    exact (congrArg f (K.apply_zero y)).trans (path_zero f (δ y)).symm
  · exact (if_neg h).trans (by rw [projIcc_val])

/-- Over a point of the boundary of the cube the glued path is constant. -/
theorem glue_boundary {y : N → I} (hy : y ∈ Cube.boundary N) (s : ℝ) :
    glue f hx₀ δ K (y, s) = y₀ := by
  have h : δ y = base f hx₀ := δ.2 y hy
  by_cases hs : s ≤ 0
  · exact (if_pos hs).trans ((congrArg f ((K.eq_fst _ hy).trans (congrArg (proj f) h))).trans hx₀)
  · refine (if_neg hs).trans ?_
    rw [h]
    rfl

/-- The cube of loops of `Y` defined by a cube `δ` of the homotopy fibre and a null-homotopy
`K` of its projection to `X`: the loop over a point `y` runs backwards through the image of the
track of `K` and then through the path of `δ y`. -/
def loopOfNullHomotopy : GenLoop N (Path y₀ y₀) (Path.refl y₀) :=
  ⟨⟨fun y =>
      { toFun := fun r => glue f hx₀ δ K (y, 2 * (r : ℝ) - 1)
        continuous_toFun := (continuous_glue f hx₀ δ K).comp
          (continuous_const.prodMk (by fun_prop))
        source' := by
          have h : 2 * ((0 : I) : ℝ) - 1 = -((1 : I) : ℝ) := by norm_num
          rw [h, glue_neg, K.apply_one]
          exact hx₀
        target' := by
          have h : 2 * ((1 : I) : ℝ) - 1 = ((1 : I) : ℝ) := by norm_num
          rw [h, glue_coe, path_one] },
      Path.continuous_uncurry_iff.1 ((continuous_glue f hx₀ δ K).comp
        (continuous_fst.prodMk (by fun_prop)))⟩,
    fun y hy => Path.ext (funext fun _ => glue_boundary f hx₀ δ K hy _)⟩

/-- A cube of the homotopy fibre whose projection to `X` is null-homotopic is homotopic to the
image of a cube of loops of `Y`: the homotopy moves the projection along the null-homotopy and
lengthens the paths by the images of the tracks. -/
def homotopyToLoop :
    HomotopyRel δ.1 ((ofLoop f hx₀).comp (loopOfNullHomotopy f hx₀ δ K).1) (Cube.boundary N) where
  toFun q := ⟨(K q, (⟨fun p : (I × (N → I)) × I =>
      glue f hx₀ δ K (p.1.2, -(p.1.1 : ℝ) + p.2 * (1 + p.1.1)),
      (continuous_glue f hx₀ δ K).comp ((continuous_snd.comp continuous_fst).prodMk
        (by fun_prop))⟩ : C((I × (N → I)) × I, Y)).curry q),
    by
      show glue f hx₀ δ K (q.2, -(q.1 : ℝ) + ((0 : I) : ℝ) * (1 + q.1)) = f (K q)
      rw [Icc.coe_zero, zero_mul, add_zero, glue_neg],
    by
      show glue f hx₀ δ K (q.2, -(q.1 : ℝ) + ((1 : I) : ℝ) * (1 + q.1)) = y₀
      have h : -(q.1 : ℝ) + ((1 : I) : ℝ) * (1 + q.1) = ((1 : I) : ℝ) := by
        rw [Icc.coe_one]
        ring
      rw [h, glue_coe, path_one]⟩
  continuous_toFun := Continuous.subtype_mk
    (K.continuous.prodMk (ContinuousMap.continuous _)) _
  map_zero_left y := ext (K.apply_zero y) fun r => by
    show glue f hx₀ δ K (y, -((0 : I) : ℝ) + r * (1 + ((0 : I) : ℝ))) = path f (δ y) r
    rw [Icc.coe_zero, neg_zero, zero_add, add_zero, mul_one, glue_coe]
  map_one_left y := ext (K.apply_one y) fun r => by
    show glue f hx₀ δ K (y, -((1 : I) : ℝ) + r * (1 + ((1 : I) : ℝ))) =
      glue f hx₀ δ K (y, 2 * (r : ℝ) - 1)
    rw [Icc.coe_one]
    ring_nf
  prop' t y hy := ext (K.eq_fst t hy) fun r => by
    have h : δ y = base f hx₀ := δ.2 y hy
    show glue f hx₀ δ K (y, _) = path f (δ y) r
    rw [glue_boundary f hx₀ δ K hy, h]
    rfl

end ExactAtFiber

section ExactAtLoops

variable (Φ : C(Path x₀ x₀, Path y₀ y₀)) (hΦ : ∀ (p : Path x₀ x₀) (t : I), Φ p t = f (p t))

include hΦ in
/-- The image in the homotopy fibre of a cube of loops of `Y` that comes from a cube `κ` of
loops of `X` is null-homotopic: the homotopy moves the point along the loop of `X` and keeps the
rest of its image as the path. -/
def ofLoopMapHomotopy (κ : GenLoop N (Path x₀ x₀) (Path.refl x₀)) :
    HomotopyRel ((ofLoop f hx₀).comp (Φ.comp κ.1)) (const _ (base f hx₀)) (Cube.boundary N) where
  toFun q := ⟨(κ q.2 q.1, (⟨fun p : (I × (N → I)) × I =>
      f (κ p.1.2 (projIcc 0 1 zero_le_one ((p.1.1 : ℝ) + p.2 * (1 - p.1.1)))),
      f.continuous.comp (by
        have e : Continuous fun p : Path x₀ x₀ × I => p.1 p.2 := continuous_eval
        have c : Continuous fun p : (I × (N → I)) × I =>
            (κ p.1.2, projIcc (0 : ℝ) 1 zero_le_one ((p.1.1 : ℝ) + p.2 * (1 - p.1.1))) :=
          (κ.1.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_projIcc.comp (by fun_prop))
        exact e.comp c)⟩ : C((I × (N → I)) × I, Y)).curry q),
    by
      show f (κ q.2 (projIcc 0 1 zero_le_one ((q.1 : ℝ) + ((0 : I) : ℝ) * (1 - q.1)))) =
        f (κ q.2 q.1)
      rw [Icc.coe_zero, zero_mul, add_zero, projIcc_val],
    by
      show f (κ q.2 (projIcc 0 1 zero_le_one ((q.1 : ℝ) + ((1 : I) : ℝ) * (1 - q.1)))) = y₀
      have h : (q.1 : ℝ) + ((1 : I) : ℝ) * (1 - q.1) = 1 := by
        rw [Icc.coe_one]
        ring
      rw [h, projIcc_right]
      exact (congrArg f (κ q.2).target).trans hx₀⟩
  continuous_toFun := by
    have e : Continuous fun p : Path x₀ x₀ × I => p.1 p.2 := continuous_eval
    have c : Continuous fun q : I × (N → I) => (κ q.2, q.1) :=
      (κ.1.continuous.comp continuous_snd).prodMk continuous_fst
    exact Continuous.subtype_mk ((e.comp c).prodMk (ContinuousMap.continuous _)) _
  map_zero_left y := ext (κ y).source fun r => by
    show f (κ y (projIcc 0 1 zero_le_one (((0 : I) : ℝ) + r * (1 - ((0 : I) : ℝ))))) =
      Φ (κ y) r
    rw [Icc.coe_zero, zero_add, sub_zero, mul_one, projIcc_val, hΦ]
  map_one_left y := ext (κ y).target fun r => by
    show f (κ y (projIcc 0 1 zero_le_one (((1 : I) : ℝ) + r * (1 - ((1 : I) : ℝ))))) = y₀
    rw [Icc.coe_one, sub_self, mul_zero, add_zero, projIcc_right]
    exact (congrArg f (κ y).target).trans hx₀
  prop' t y hy := by
    have h : κ y = Path.refl x₀ := κ.2 y hy
    refine ext ?_ fun r => ?_
    · show κ y t = x₀
      rw [h]
      rfl
    · show f (κ y _) = Φ (κ y) r
      rw [hΦ, h]
      rfl

variable (ω : GenLoop N (Path y₀ y₀) (Path.refl y₀))
  (L : HomotopyRel ((ofLoop f hx₀).comp ω.1) (const _ (base f hx₀)) (Cube.boundary N))

/-- The cube of loops of `X` defined by a null-homotopy, in the homotopy fibre, of the image of
a cube of loops of `Y`: the loop over a point of the cube is the track of the projection of the
null-homotopy. -/
def loopOfFiberNullHomotopy : GenLoop N (Path x₀ x₀) (Path.refl x₀) :=
  ⟨⟨fun y =>
      { toFun := fun t => proj f (L (t, y))
        continuous_toFun := (proj f).continuous.comp
          (L.continuous.comp (continuous_id.prodMk continuous_const))
        source' := congrArg (proj f) (L.apply_zero y)
        target' := congrArg (proj f) (L.apply_one y) },
      Path.continuous_uncurry_iff.1 ((proj f).continuous.comp
        (L.continuous.comp (continuous_snd.prodMk continuous_fst)))⟩,
    fun y hy => Path.ext (funext fun t => by
      have h : ω y = Path.refl y₀ := ω.2 y hy
      show proj f (L (t, y)) = x₀
      rw [L.eq_fst t hy]
      rfl)⟩

/-- The paths of a null-homotopy in the homotopy fibre form, over each point of the cube, a
square in `Y`; its values along the segments from the corner `(0, 0)` to the points of the
opposite two edges depend continuously on all the parameters. -/
theorem continuous_path_segment :
    Continuous fun p : (I × (N → I)) × I =>
      path f (L (projIcc 0 1 zero_le_one ((p.2 : ℝ) * min 1 (2 * (1 - (p.1.1 : ℝ)))), p.1.2))
        (projIcc 0 1 zero_le_one ((p.2 : ℝ) * min 1 (2 * (p.1.1 : ℝ)))) := by
  have e : Continuous fun p : C(I, Y) × I => p.1 p.2 := continuous_eval
  have c : Continuous fun p : (I × (N → I)) × I =>
      (path f (L (projIcc 0 1 zero_le_one ((p.2 : ℝ) * min 1 (2 * (1 - (p.1.1 : ℝ)))), p.1.2)),
        projIcc (0 : ℝ) 1 zero_le_one ((p.2 : ℝ) * min 1 (2 * (p.1.1 : ℝ)))) :=
    ((path f).continuous.comp (L.continuous.comp ((continuous_projIcc.comp
      (by fun_prop)).prodMk (continuous_snd.comp continuous_fst)))).prodMk
        (continuous_projIcc.comp (by fun_prop))
  exact e.comp c

include hΦ in
/-- A cube of loops of `Y` whose image in the homotopy fibre is null-homotopic is homotopic to
the image of a cube of loops of `X`: the paths of the null-homotopy form, over each point of the
cube, a square whose bottom edge is the image of the loop of `X`, whose left edge is the loop of
`Y` and whose other two edges are constant; the homotopy turns the bottom edge into the left
one. -/
def loopMapHomotopy :
    HomotopyRel (Φ.comp (loopOfFiberNullHomotopy f hx₀ ω L).1) ω.1 (Cube.boundary N) where
  toFun q :=
    { toFun := fun u => path f (L (projIcc 0 1 zero_le_one
          ((u : ℝ) * min 1 (2 * (1 - (q.1 : ℝ)))), q.2))
        (projIcc 0 1 zero_le_one ((u : ℝ) * min 1 (2 * (q.1 : ℝ))))
      continuous_toFun := (continuous_path_segment f hx₀ ω L).comp
        (continuous_const.prodMk continuous_id)
      source' := by
        rw [Icc.coe_zero, zero_mul, zero_mul, projIcc_left]
        exact (congrArg (fun z => path f z 0) (L.apply_zero q.2)).trans (ω q.2).source
      target' := by
        rw [Icc.coe_one, one_mul, one_mul]
        by_cases hs : (q.1 : ℝ) ≤ 1 / 2
        · rw [min_eq_left (by linarith), projIcc_right]
          exact congrArg (fun z => path f z _) (L.apply_one q.2)
        · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * q.1), projIcc_right]
          exact path_one f _ }
  continuous_toFun := Path.continuous_uncurry_iff.1 (continuous_path_segment f hx₀ ω L)
  map_zero_left y := Path.ext (funext fun u => by
    show path f (L (projIcc 0 1 zero_le_one ((u : ℝ) * min 1 (2 * (1 - ((0 : I) : ℝ)))), y))
      (projIcc 0 1 zero_le_one ((u : ℝ) * min 1 (2 * ((0 : I) : ℝ)))) =
        Φ (loopOfFiberNullHomotopy f hx₀ ω L y) u
    rw [Icc.coe_zero, sub_zero, mul_one, mul_zero,
      min_eq_left (by norm_num : (1 : ℝ) ≤ 2), min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
      mul_one, mul_zero, projIcc_val, projIcc_left, hΦ]
    exact path_zero f _)
  map_one_left y := Path.ext (funext fun u => by
    show path f (L (projIcc 0 1 zero_le_one ((u : ℝ) * min 1 (2 * (1 - ((1 : I) : ℝ)))), y))
      (projIcc 0 1 zero_le_one ((u : ℝ) * min 1 (2 * ((1 : I) : ℝ)))) = ω y u
    rw [Icc.coe_one, sub_self, mul_zero, mul_one,
      min_eq_right (by norm_num : (0 : ℝ) ≤ 1), min_eq_left (by norm_num : (1 : ℝ) ≤ 2),
      mul_zero, mul_one, projIcc_left, projIcc_val]
    exact congrArg (fun z => path f z u) (L.apply_zero y))
  prop' s y hy := Path.ext (funext fun u => by
    have h : ω y = Path.refl y₀ := ω.2 y hy
    show path f (L (_, y)) _ = Φ (loopOfFiberNullHomotopy f hx₀ ω L y) u
    rw [L.eq_fst _ hy, hΦ]
    show path f (ofLoop f hx₀ (ω y)) _ = f (proj f (L (u, y)))
    rw [L.eq_fst _ hy, h]
    exact hx₀.symm)

end ExactAtLoops

end MappingFiber

end ContinuousMap
