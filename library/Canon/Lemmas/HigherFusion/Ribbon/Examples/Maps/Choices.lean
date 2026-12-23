import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Grids
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Pullback
import Mathlib.Topology.Homotopy.Contractible

/-!
# Grids inside boxes

For an operator of cells `e : J ⟶ N` a choice consists of a parameter of `N`, for each interval of
`J` in the first two directions a point of the interval of `N` of its image, and a height in the
box.  It places the grid of simplices of `J` in the box of `N` by affine extension, so that it
turns maps of `N` into maps of grids.  The choices form a contractible space, and they follow
operators on either side strictly.

## Main definitions and results

* `HigherFusion.MapsExample.Choice e`: the choices.
* `HigherFusion.MapsExample.evaluate e`: maps of cells as maps of grids.
* `HigherFusion.MapsExample.evaluate_push`, `HigherFusion.MapsExample.evaluate_pull`: naturality.
-/

open CategoryTheory Opposite Set HigherBord Simplicial
open scoped unitInterval

noncomputable section

namespace HigherFusion.MapsExample

variable {J K N : BoxCell}

/-- The data of a choice: a parameter, points for the intervals and a height. -/
abbrev ChoiceData (J N : BoxCell) : Type :=
  ExtSimplex N.cell.dim × (∀ i : Fin 2, Fin (J.cell.len i.castSucc + 1) → ℝ) × ℝ

/-- The conditions on a choice. -/
abbrev choiceSet (e : J ⟶ N) : Set (ChoiceData J N) :=
  {q | (∀ i : Fin 2, ∀ j, q.2.1 i j ∈ Ioo ((N.cell.I i.castSucc).a (e.1.2 i.castSucc j) q.1)
      ((N.cell.I i.castSucc).b (e.1.2 i.castSucc j) q.1)) ∧
    q.2.2 ∈ Ioo ((N.cell.I 2).a 0 q.1) ((N.cell.I 2).b (Fin.last _) q.1)}

/-- The space of choices for an operator. -/
abbrev Choice (e : J ⟶ N) : Type := choiceSet e

/-- The height lies in a non-empty interval. -/
theorem height_lt (N : BoxCell) (i : Fin 3) (s : ExtSimplex N.cell.dim) :
    (N.cell.I i).a 0 s < (N.cell.I i).b (Fin.last _) s :=
  ((N.cell.I i).lt 0 s).trans_le ((N.cell.I i).b_mono _ _ (Fin.le_last _) s)

/-- The line between two points of a simplex of parameters. -/
def paramLine {n : ℕ} (r : ℝ) (s s' : ExtSimplex n) : ExtSimplex n :=
  ⟨(1 - r) • s.1 + r • s'.1, by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, ExtSimplex.sum_eq_one]⟩

/-- The point at a relative position in an interval. -/
def atRatio (a b r : ℝ) : ℝ := (1 - r) * a + r * b

/-- The relative position of a point in an interval. -/
def ratio (a b x : ℝ) : ℝ := (x - a) / (b - a)

/-- A relative position inside gives a point inside. -/
theorem atRatio_mem {a b r : ℝ} (h : a < b) (hr : r ∈ Ioo (0 : ℝ) 1) :
    atRatio a b r ∈ Ioo a b := by
  rw [atRatio]
  constructor <;> nlinarith [hr.1, hr.2]

/-- A point inside has a relative position inside. -/
theorem ratio_mem {a b x : ℝ} (hx : x ∈ Ioo a b) : ratio a b x ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (sub_pos.2 hx.1) (sub_pos.2 (hx.1.trans hx.2)),
    (div_lt_one (sub_pos.2 (hx.1.trans hx.2))).2 (sub_lt_sub_right hx.2 a)⟩

/-- A point inside is at its relative position. -/
theorem atRatio_ratio {a b x : ℝ} (h : a < b) : atRatio a b (ratio a b x) = x := by
  have : b - a ≠ 0 := (sub_pos.2 h).ne'
  rw [atRatio, ratio]
  field_simp
  ring

/-- The parameter moved towards the first vertex, with the relative positions moved to the
middle. -/
def contractData (e : J ⟶ N) (r : ℝ) (q : ChoiceData J N) : ChoiceData J N :=
  let s := paramLine r q.1 (ExtSimplex.vertex 0)
  let a : ∀ i : Fin 2, Fin (J.cell.len i.castSucc + 1) → ExtSimplex N.cell.dim → ℝ :=
    fun i j => (N.cell.I i.castSucc).a (e.1.2 i.castSucc j)
  let b : ∀ i : Fin 2, Fin (J.cell.len i.castSucc + 1) → ExtSimplex N.cell.dim → ℝ :=
    fun i j => (N.cell.I i.castSucc).b (e.1.2 i.castSucc j)
  (s, fun i j => atRatio (a i j s) (b i j s)
      (atRatio (ratio (a i j q.1) (b i j q.1) (q.2.1 i j)) (1 / 2) r),
    atRatio ((N.cell.I 2).a 0 s) ((N.cell.I 2).b (Fin.last _) s)
      (atRatio (ratio ((N.cell.I 2).a 0 q.1) ((N.cell.I 2).b (Fin.last _) q.1) q.2.2) (1 / 2) r))

/-- The moved data are choices. -/
theorem contractData_mem (e : J ⟶ N) (r : I) {q : ChoiceData J N} (hq : q ∈ choiceSet e) :
    contractData e r q ∈ choiceSet e := by
  have hr : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → atRatio x (1 / 2) r ∈ Ioo (0 : ℝ) 1 := fun {x} hx => by
    rw [atRatio]
    rcases r.2.1.eq_or_lt with h | h
    · rw [← h]
      simpa using hx
    · constructor <;> nlinarith [hx.1, hx.2, r.2.2]
  exact ⟨fun i j => atRatio_mem ((N.cell.I i.castSucc).lt _ _) (hr (ratio_mem (hq.1 i j))),
    atRatio_mem (height_lt N 2 _) (hr (ratio_mem hq.2))⟩

/-- The choice in the middle at a parameter. -/
def middleData (e : J ⟶ N) (s : ExtSimplex N.cell.dim) : ChoiceData J N :=
  (s, fun i j => atRatio ((N.cell.I i.castSucc).a (e.1.2 i.castSucc j) s)
      ((N.cell.I i.castSucc).b (e.1.2 i.castSucc j) s) (1 / 2),
    atRatio ((N.cell.I 2).a 0 s) ((N.cell.I 2).b (Fin.last _) s) (1 / 2))

/-- The middle is a choice, continuously in the parameter. -/
def middleAt (e : J ⟶ N) : C(ExtSimplex N.cell.dim, Choice e) :=
  ⟨fun s => ⟨middleData e s, fun i _ => atRatio_mem ((N.cell.I i.castSucc).lt _ _) (by norm_num),
      atRatio_mem (height_lt N 2 _) (by norm_num)⟩, by
    refine Continuous.subtype_mk (continuous_id.prodMk (Continuous.prodMk
      (continuous_pi fun i => continuous_pi fun j => ?_) ?_)) _
    · exact (continuous_const.mul (Cell.continuous_of_isSmooth
        ((N.cell.I i.castSucc).smooth_a _))).add (continuous_const.mul
          (Cell.continuous_of_isSmooth ((N.cell.I i.castSucc).smooth_b _)))
    · exact (continuous_const.mul (Cell.continuous_of_isSmooth ((N.cell.I 2).smooth_a _))).add
        (continuous_const.mul (Cell.continuous_of_isSmooth ((N.cell.I 2).smooth_b _)))⟩

/-- The middle at the first vertex. -/
abbrev middle (e : J ⟶ N) : Choice e :=
  middleAt e (ExtSimplex.vertex 0)

/-- The choices move continuously to the middle. -/
theorem continuous_contractData (e : J ⟶ N) :
    Continuous fun p : I × Choice e => contractData e p.1 p.2.1 := by
  have hr : Continuous fun p : I × Choice e => (p.1 : ℝ) := by fun_prop
  have hq : Continuous fun p : I × Choice e => p.2.1.1 := by fun_prop
  have hs : Continuous fun p : I × Choice e =>
      paramLine (p.1 : ℝ) p.2.1.1 (ExtSimplex.vertex 0) :=
    Continuous.subtype_mk (((continuous_const.sub hr).smul (continuous_subtype_val.comp' hq)).add
      (hr.smul continuous_const)) _
  have key : ∀ {f g : ExtSimplex N.cell.dim → ℝ}, Continuous f → Continuous g →
      (∀ s, f s < g s) → ∀ {x : I × Choice e → ℝ}, Continuous x →
      Continuous fun p : I × Choice e => atRatio
        (f (paramLine p.1 p.2.1.1 (ExtSimplex.vertex 0)))
        (g (paramLine p.1 p.2.1.1 (ExtSimplex.vertex 0)))
        (atRatio (ratio (f p.2.1.1) (g p.2.1.1) (x p)) (1 / 2) p.1) :=
    fun {f g} hf hg h {x} hx => by
      have hd : Continuous fun p : I × Choice e => ratio (f p.2.1.1) (g p.2.1.1) (x p) :=
        (hx.sub (hf.comp' hq)).div₀ ((hg.comp' hq).sub (hf.comp' hq))
          fun p => (sub_pos.2 (h _)).ne'
      have hm : Continuous fun p : I × Choice e =>
          atRatio (ratio (f p.2.1.1) (g p.2.1.1) (x p)) (1 / 2) p.1 :=
        ((continuous_const.sub hr).mul hd).add (hr.mul continuous_const)
      exact ((continuous_const.sub hm).mul (hf.comp' hs)).add (hm.mul (hg.comp' hs))
  refine hs.prodMk (Continuous.prodMk (continuous_pi fun i => continuous_pi fun j => ?_) ?_)
  · exact key (Cell.continuous_of_isSmooth ((N.cell.I i.castSucc).smooth_a _))
      (Cell.continuous_of_isSmooth ((N.cell.I i.castSucc).smooth_b _))
      (fun s => (N.cell.I i.castSucc).lt _ s) (by fun_prop)
  · exact key (Cell.continuous_of_isSmooth ((N.cell.I 2).smooth_a _))
      (Cell.continuous_of_isSmooth ((N.cell.I 2).smooth_b _)) (height_lt N 2) (by fun_prop)

/-- **The choices form a contractible space.** -/
instance contractibleSpace_choice (e : J ⟶ N) : ContractibleSpace (Choice e) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨middle e, ⟨{
    toFun := fun p => ⟨contractData e p.1 p.2.1, contractData_mem e p.1 p.2.2⟩
    continuous_toFun := (continuous_contractData e).subtype_mk _
    map_zero_left := fun q => ?_
    map_one_left := fun q => ?_ }⟩⟩
  · have hs : paramLine 0 q.1.1 (ExtSimplex.vertex 0) = q.1.1 :=
      Subtype.ext (by simp [paramLine])
    refine Subtype.ext (Prod.ext hs (Prod.ext (funext fun i => funext fun j => ?_) ?_))
    · simp only [contractData, hs, Icc.coe_zero]
      rw [show ∀ x : ℝ, atRatio x (1 / 2) 0 = x from fun x => by simp [atRatio]]
      exact atRatio_ratio ((N.cell.I i.castSucc).lt _ _)
    · simp only [contractData, hs, Icc.coe_zero]
      rw [show ∀ x : ℝ, atRatio x (1 / 2) 0 = x from fun x => by simp [atRatio]]
      exact atRatio_ratio (height_lt N 2 _)
  · have hs : paramLine 1 q.1.1 (ExtSimplex.vertex 0) = ExtSimplex.vertex 0 :=
      Subtype.ext (by simp [paramLine])
    refine Subtype.ext (Prod.ext hs (Prod.ext (funext fun i => funext fun j => ?_) ?_))
    · simp only [contractData, middle, middleAt, middleData, hs, Icc.coe_one,
        ContinuousMap.const_apply, ContinuousMap.coe_mk]
      rw [show ∀ x : ℝ, atRatio x (1 / 2) 1 = 1 / 2 from fun x => by simp [atRatio]]
    · simp only [contractData, middle, middleAt, middleData, hs, Icc.coe_one,
        ContinuousMap.const_apply, ContinuousMap.coe_mk]
      rw [show ∀ x : ℝ, atRatio x (1 / 2) 1 = 1 / 2 from fun x => by simp [atRatio]]

/-! ### The grid in the box -/

/-- The two simplices of the grid of a cell. -/
abbrev GridPoint (J : BoxCell) : Type := Simplex (J.cell.len 0) × Simplex (J.cell.len 1)

/-- The points of the box of a choice. -/
def placeData (q : ChoiceData J N) (p : GridPoint J) : SpacePoint N.cell.dim :=
  (![∑ j, p.1 j * q.2.1 0 j, ∑ j, p.2 j * q.2.1 1 j, q.2.2], q.1)

/-- A weighted mean of points of an interval lies in it. -/
theorem sum_mul_mem_Ioo {n : ℕ} (p : Simplex n) {c : Fin (n + 1) → ℝ} {a b : ℝ}
    (h : ∀ j, c j ∈ Ioo a b) : ∑ j, p j * c j ∈ Ioo a b := by
  have := (convex_Ioo a b).sum_mem (t := Finset.univ) (w := fun j => p j) (z := c)
    (fun j _ => stdSimplex.zero_le p j) (stdSimplex.sum_eq_one p) fun j _ => h j
  simpa using this

/-- The weighted mean at a vertex. -/
theorem sum_vertex_mul {n : ℕ} (j₀ : Fin (n + 1)) (c : Fin (n + 1) → ℝ) :
    ∑ j, (stdSimplex.vertex (S := ℝ) j₀) j * c j = c j₀ := by
  rw [Finset.sum_eq_single j₀ (fun j _ h => by simp [h]) (by simp)]
  simp

/-- The placed points lie in the box. -/
theorem placeData_mem {e : J ⟶ N} {q : ChoiceData J N} (hq : q ∈ choiceSet e) (p : GridPoint J) :
    placeData q p ∈ boxFamily N.cell.I := by
  have h : ∀ (i : Fin 2) (j : Fin (J.cell.len i.castSucc + 1)), q.2.1 i j ∈
      Ioo ((N.cell.I i.castSucc).a 0 q.1) ((N.cell.I i.castSucc).b (Fin.last _) q.1) :=
    fun i j => ⟨((N.cell.I i.castSucc).a_mono _ _ (Fin.zero_le _) _).trans_lt (hq.1 i j).1,
      (hq.1 i j).2.trans_le ((N.cell.I i.castSucc).b_mono _ _ (Fin.le_last _) _)⟩
  intro i
  fin_cases i
  · exact sum_mul_mem_Ioo p.1 (h 0)
  · exact sum_mul_mem_Ioo p.2 (h 1)
  · exact hq.2

/-- The grid in the box, for all choices. -/
def place (e : J ⟶ N) : C(Choice e × GridPoint J, Box N.cell) :=
  ⟨fun z => ⟨placeData z.1.1 z.2, placeData_mem z.1.2 z.2⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_) (by fun_prop)) _
    fin_cases i
    · change Continuous fun z : Choice e × GridPoint J => ∑ j, z.2.1 j * z.1.1.2.1 0 j
      refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ (by fun_prop)
      exact (continuous_apply j).comp' (continuous_subtype_val.comp'
        (continuous_fst.comp continuous_snd))
    · change Continuous fun z : Choice e × GridPoint J => ∑ j, z.2.2 j * z.1.1.2.1 1 j
      refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ (by fun_prop)
      exact (continuous_apply j).comp' (continuous_subtype_val.comp'
        (continuous_snd.comp continuous_snd))
    · change Continuous fun z : Choice e × GridPoint J => z.1.1.2.2
      fun_prop⟩

/-- The grid over the vertices lies outside the strand region. -/
theorem place_mem_outside (e : J ⟶ N) (q : Choice e) (p : GridPoint J)
    (hp : p ∈ overVertices _ (vertices (J.cell.len 1))) :
    place e (q, p) ∈ outside N.cell := by
  intro hx
  rcases hp with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine hx.2.1 ⟨e.1.2 0 j, ?_⟩
    change _ ≤ ∑ i, p.1 i * q.1.2.1 0 i ∧ ∑ i, p.1 i * q.1.2.1 0 i ≤ _
    rw [← hj, sum_vertex_mul]
    exact ⟨(q.2.1 0 j).1.le, (q.2.1 0 j).2.le⟩
  · refine hx.2.2 ⟨e.1.2 1 j, ?_⟩
    change _ ≤ ∑ i, p.2 i * q.1.2.1 1 i ∧ ∑ i, p.2 i * q.1.2.1 1 i ≤ _
    rw [← hj, sum_vertex_mul]
    exact ⟨(q.2.1 1 j).1.le, (q.2.1 1 j).2.le⟩

variable {X : Type} [TopologicalSpace X]

/-- Maps of a cell as maps of grids, for all choices. -/
def evaluate (o : X) (e : J ⟶ N) :
    C(CellMaps X o N.cell × Choice e, GridMaps X o ⦋J.cell.len 0⦌ ⦋J.cell.len 1⦌) :=
  PointedMaps.family (place e) fun q p hp => place_mem_outside e q p hp

/-- A choice stays one in a larger cell. -/
theorem pushData_mem {e : J ⟶ K} (u : K ⟶ N) {f : J ⟶ N} (h : e ≫ u = f) {q : ChoiceData J K}
    (hq : q ∈ choiceSet e) :
    ((ExtSimplex.map u.1.1 q.1, q.2) : ChoiceData J N) ∈ choiceSet f := by
  subst h
  exact ⟨fun i j => ⟨((u.2 i.castSucc _ q.1).1).trans_lt (hq.1 i j).1,
      (hq.1 i j).2.trans_le (u.2 i.castSucc _ q.1).2⟩,
    (((N.cell.I 2).a_mono _ _ (Fin.zero_le _) _).trans (u.2 2 0 q.1).1).trans_lt hq.2.1,
    hq.2.2.trans_le ((u.2 2 _ q.1).2.trans ((N.cell.I 2).b_mono _ _ (Fin.le_last _) _))⟩

/-- A choice restricts along operators. -/
theorem pullData_mem {e : K ⟶ N} (d : J ⟶ K) {f : J ⟶ N} (h : d ≫ e = f) {q : ChoiceData K N}
    (hq : q ∈ choiceSet e) :
    ((q.1, fun i j => q.2.1 i (d.1.2 i.castSucc j), q.2.2) : ChoiceData J N) ∈ choiceSet f := by
  subst h
  exact ⟨fun i j => hq.1 i _, hq.2⟩

/-- A choice carried to a larger cell. -/
def push {e : J ⟶ K} (u : K ⟶ N) {f : J ⟶ N} (h : e ≫ u = f) : C(Choice e, Choice f) :=
  ⟨fun q => ⟨(ExtSimplex.map u.1.1 q.1.1, q.1.2), pushData_mem u h q.2⟩,
    Continuous.subtype_mk (((ExtSimplex.continuous_map _).comp' (by fun_prop)).prodMk
      (by fun_prop)) _⟩

/-- A choice restricted along an operator. -/
def pull {e : K ⟶ N} (d : J ⟶ K) {f : J ⟶ N} (h : d ≫ e = f) : C(Choice e, Choice f) :=
  ⟨fun q => ⟨(q.1.1, fun i j => q.1.2.1 i (d.1.2 i.castSucc j), q.1.2.2), pullData_mem d h q.2⟩,
    Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.prodMk
      (continuous_pi fun i => continuous_pi fun j => by fun_prop) (by fun_prop))) _⟩

variable {o : X}

/-- **Evaluation follows pullback along operators.** -/
theorem evaluate_push {e : J ⟶ K} (u : K ⟶ N) {f : J ⟶ N} (h : e ≫ u = f)
    (g : CellMaps X o N.cell) (q : Choice e) :
    evaluate o f (g, push u h q) =
      evaluate o e (pullback o (Picture.tube (BoxCell.toPicture.map u)) g, q) := by
  refine PointedMaps.ext fun p => ?_
  let y := place e (q, p)
  change g.eval (place f (push u h q, p)) = pulledValue (CellOperator.tube u) g y
  have hy : (place f (push u h q, p)).1 = (y.1.1, ExtSimplex.map u.1.1 y.1.2) := rfl
  by_cases hm : y.1 ∈ (CellOperator.tube u).U
  · rw [pulledValue_of_mem _ _ hm]
    refine congrArg g.eval (Subtype.ext (hy.trans (Prod.ext ?_ rfl)))
    exact (Set.indicator_of_mem hm Prod.fst).symm
  · rw [pulledValue_of_notMem _ _ hm]
    refine g.eval_of_mem fun ht => hm ⟨y.2, ?_⟩
    rwa [hy] at ht

/-- A mean over a pushed point is the mean of the pulled back values. -/
theorem sum_map_mul {a b : ℕ} (φ : Fin (a + 1) → Fin (b + 1)) (p : Simplex a)
    (c : Fin (b + 1) → ℝ) : ∑ j, stdSimplex.map φ p j * c j = ∑ i, p i * c (φ i) := by
  classical
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ φ fun i => p i * c (φ i)]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi =>
    by rw [(Finset.mem_filter.1 hi).2]

/-- **Evaluation follows restriction of grids.** -/
theorem evaluate_pull {e : K ⟶ N} (d : J ⟶ K) {f : J ⟶ N} (h : d ≫ e = f)
    (g : CellMaps X o N.cell) (q : Choice e) :
    evaluate o f (g, pull d h q) =
      restrictGrid o (BoxCell.toIndex.map d 0) (BoxCell.toIndex.map d 1) (evaluate o e (g, q)) := by
  refine PointedMaps.ext fun p => congrArg g.eval (Subtype.ext (Prod.ext ?_ rfl))
  funext i
  fin_cases i
  · exact (sum_map_mul (d.1.2 0) p.1 (q.1.2.1 0)).symm
  · exact (sum_map_mul (d.1.2 1) p.2 (q.1.2.1 1)).symm
  · rfl

end HigherFusion.MapsExample

end
