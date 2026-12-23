/-
Points of the realisation with marks and simplices with degeneracies.
-/
import Canon.Lemmas.FurtherTheorems.SemisimplicialRealisation.Marked
import Canon.Topology.Homotopy.Basic

/-!
# Marked points and simplices

The points of the realisation of a semisimplicial space with `n + 1` marks in order form a space
homotopy equivalent to that of the `n`-simplices of the simplicial space with degeneracies: a point
slides within its simplex to the barycentre of the vertices chosen by the marks.

## Main definitions

* `FurtherTheorems.SemisimplicialRealisation.vertexMap`: the simplex of the vertices chosen by marks.
* `FurtherTheorems.SemisimplicialRealisation.evaluate`: the points of the simplices with degeneracies.
* `FurtherTheorems.SemisimplicialRealisation.slide`: the segment from a marked point to a point of the
  simplex of the vertices chosen by the marks.

## Main results

* `FurtherTheorems.SemisimplicialRealisation.isHomotopyEquiv_vertexMap`.
-/

open CategoryTheory Limits Opposite SemiSimplexCategory unitInterval

noncomputable section

namespace FurtherTheorems.SemisimplicialRealisation

variable {A : SemiSimplicialObject TopCat.{0}} {m n : SimplexCategory} {q r : SemiSimplexCategory}

/-- The simplices of the vertices chosen by marks. -/
theorem exists_vertexMap (n : SimplexCategory) : ∃ G : C(Marked A n, Degenerate A n),
    ∀ {r : SemiSimplexCategory} (φ : n ⟶ toSimplexCategory.obj r) (a : A.obj (op r))
      (u : stdSimplex ℝ (Fin (r.len + 1))) (p : Marked A n), point a u = p.1.1 →
        InParts u p.1.2 φ → G p = along φ a := by
  obtain ⟨G, hG⟩ := exists_continuousMap (n := n) (A := A) (T := Unit) (fun φ a _ _ ↦ along φ a)
    (fun ε φ a _ _ ↦ along_map φ ε a) fun φ ↦ (continuous_along φ).comp continuous_fst.fst
  exact ⟨⟨fun p ↦ G (p, ()), by fun_prop⟩, fun φ a u p h hφ ↦ hG φ a u p () h hφ⟩

/-- The simplex of the vertices chosen by marks. -/
def vertexMap (n : SimplexCategory) : C(Marked A n, Degenerate A n) :=
  (exists_vertexMap n).choose

/-- The simplex of the vertices chosen by the marks on the class of a point. -/
theorem vertexMap_eq {φ : n ⟶ toSimplexCategory.obj r} {a : A.obj (op r)}
    {u : stdSimplex ℝ (Fin (r.len + 1))} {p : Marked A n} (h : point a u = p.1.1)
    (hφ : InParts u p.1.2 φ) : vertexMap n p = along φ a :=
  (exists_vertexMap n).choose_spec φ a u p h hφ

/-- The segments from marked points to points of the simplex of the chosen vertices. -/
theorem exists_slide (n : SimplexCategory) :
    ∃ G : C(Marked A n × I × stdSimplex ℝ (Fin (n.len + 1)), realisation A),
      ∀ {r : SemiSimplexCategory} (φ : n ⟶ toSimplexCategory.obj r) (a : A.obj (op r))
        (u : stdSimplex ℝ (Fin (r.len + 1))) (p : Marked A n)
        (t : I × stdSimplex ℝ (Fin (n.len + 1))), point a u = p.1.1 → InParts u p.1.2 φ →
          G (p, t) = point a (mix t.1 u (stdSimplex.map φ.toOrderHom t.2)) := by
  refine exists_continuousMap (T := I × stdSimplex ℝ (Fin (n.len + 1)))
    (fun φ a u t ↦ point a (mix t.1 u (stdSimplex.map φ.toOrderHom t.2)))
    (fun ε φ a u t ↦ ?_) fun {r} φ ↦ ?_
  · rw [point_map, map_mix]
    exact congrArg (fun v ↦ point a (mix t.1 _ v)) (stdSimplex.map_comp_apply _ _ _)
  · exact (continuous_point r).comp (continuous_fst.fst.prodMk (continuous_mix.comp
      (continuous_snd.fst.prodMk (continuous_fst.snd.prodMk
        ((stdSimplex.continuous_map _).comp continuous_snd.snd)))))

/-- The segment from a marked point to a point of the simplex of the chosen vertices. -/
def slide (n : SimplexCategory) :
    C(Marked A n × I × stdSimplex ℝ (Fin (n.len + 1)), realisation A) :=
  (exists_slide n).choose

/-- The segment from the class of a point with marks. -/
theorem slide_eq {φ : n ⟶ toSimplexCategory.obj r} {a : A.obj (op r)}
    {u : stdSimplex ℝ (Fin (r.len + 1))} {p : Marked A n} (h : point a u = p.1.1)
    (hφ : InParts u p.1.2 φ) (τ : I) (t : stdSimplex ℝ (Fin (n.len + 1))) :
    slide n (p, τ, t) = point a (mix τ u (stdSimplex.map φ.toOrderHom t)) :=
  (exists_slide n).choose_spec φ a u p (τ, t) h hφ

/-- The segments from a marked point to the simplex of some of the chosen vertices. -/
theorem slide_pullMarks (α : m ⟶ n) (p : Marked A n) (τ : I) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    slide m (pullMarks α p, τ, t) = slide n (p, τ, stdSimplex.map α.toOrderHom t) := by
  obtain ⟨r, φ, a, u, h, hφ⟩ := exists_point_inParts p
  rw [slide_eq h hφ, slide_eq (φ := α ≫ φ) (a := a) (u := u) h fun i ↦ hφ _]
  exact congrArg (fun v ↦ point a (mix τ u v))
    (stdSimplex.map_comp_apply α.toOrderHom φ.toOrderHom t).symm

/-- The simplex of some of the vertices chosen by marks. -/
theorem vertexMap_pullMarks (α : m ⟶ n) (p : Marked A n) : vertexMap m (pullMarks α p) =
    along (α ≫ (vertexMap n p).1.2.1) (vertexMap n p).2 := by
  obtain ⟨r, φ, a, u, h, hφ⟩ := exists_point_inParts p
  rw [vertexMap_eq h hφ, along_along]
  exact vertexMap_eq h fun i ↦ hφ _

/-- The points of the simplices with degeneracies. -/
def evaluate (n : SimplexCategory) :
    C(Degenerate A n × stdSimplex ℝ (Fin (n.len + 1)), realisation A) where
  toFun p := point p.1.2 (stdSimplex.map p.1.1.2.1.toOrderHom p.2)
  continuous_toFun := Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff'.1 (continuous_sigma
    fun i ↦ (continuous_point i.1).comp (continuous_fst.prodMk
      ((stdSimplex.continuous_map i.2.1.toOrderHom).comp continuous_snd)))

/-- The points of the simplex with some vertices. -/
theorem evaluate_along (φ : n ⟶ toSimplexCategory.obj r) (a : A.obj (op r))
    (t : stdSimplex ℝ (Fin (n.len + 1))) :
    evaluate n (along φ a, t) = point a (stdSimplex.map φ.toOrderHom t) := by
  obtain ⟨p, f, δ, hf, rfl⟩ := exists_comp_eq φ
  rw [along_comp_eq_mk f hf]
  exact (point_map _ _ _).trans (congrArg (point a) (stdSimplex.map_comp_apply _ _ _))

/-- The points of the simplex with some of the vertices of a simplex with degeneracies. -/
theorem evaluate_along_comp (α : m ⟶ n) (x : Degenerate A n) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    evaluate m (along (α ≫ x.1.2.1) x.2, t) =
      evaluate n (x, stdSimplex.map α.toOrderHom t) := by
  rw [evaluate_along]
  exact congrArg (point x.2)
    (stdSimplex.map_comp_apply α.toOrderHom x.1.2.1.toOrderHom t).symm

/-- A simplex with degeneracies as a point with marks: the barycentre of the vertices. -/
def markedBarycentre (n : SimplexCategory) : C(Degenerate A n, Marked A n) where
  toFun p := ⟨(evaluate n (p, stdSimplex.barycenter), middle n.len), monotone_middle n.len,
    fun i ↦ isMark_point_iff.2 ⟨_, (inPart_middle i).map p.1.2.1.toOrderHom.monotone⟩⟩
  continuous_toFun := by fun_prop

/-- The barycentre of some vertices of a simplex. -/
theorem vertexMap_markedBarycentre (p : Degenerate A n) :
    vertexMap n (markedBarycentre n p) = p := by
  refine (vertexMap_eq (φ := p.1.2.1) rfl fun i ↦ ?_).trans (along_eq_mk _ p.1.2.2 p.2)
  exact (inPart_middle i).map p.1.2.1.toOrderHom.monotone

/-- Marked points slide to the barycentres of the vertices chosen by the marks. -/
def slideHomotopy (n : SimplexCategory) : (ContinuousMap.id (Marked A n)).Homotopy
    ((markedBarycentre n).comp (vertexMap n)) where
  toFun x := ⟨(slide n (x.2, x.1, stdSimplex.barycenter),
    fun i ↦ (1 - x.1.1) * x.2.1.2 i + x.1.1 * middle n.len i), by
      obtain ⟨r, φ, a, u, h, hφ⟩ := exists_point_inParts x.2
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · exact add_le_add (mul_le_mul_of_nonneg_left (x.2.2.1 hij) (sub_nonneg.2 x.1.2.2))
          (mul_le_mul_of_nonneg_left (monotone_middle n.len hij) x.1.2.1)
      · rw [slide_eq h hφ]
        exact isMark_point_iff.2 ⟨_, (hφ i).mix
          ((inPart_middle i).map φ.toOrderHom.monotone) x.1⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  map_zero_left p := by
    obtain ⟨r, φ, a, u, h, hφ⟩ := exists_point_inParts p
    refine Subtype.ext (Prod.ext ((slide_eq h hφ 0 _).trans ?_) (funext fun i ↦ ?_))
    · rw [mix_zero, h]
      rfl
    · change (1 - 0) * p.1.2 i + 0 * middle n.len i = p.1.2 i
      ring
  map_one_left p := by
    obtain ⟨r, φ, a, u, h, hφ⟩ := exists_point_inParts p
    refine Subtype.ext (Prod.ext ((slide_eq h hφ 1 _).trans ?_) (funext fun i ↦ ?_))
    · change _ = evaluate n (vertexMap n p, _)
      rw [mix_one, vertexMap_eq h hφ, evaluate_along]
    · change (1 - 1) * p.1.2 i + 1 * middle n.len i = middle n.len i
      ring

/-- **The marked points are homotopy equivalent to the simplices with degeneracies.** -/
theorem isHomotopyEquiv_vertexMap (n : SimplexCategory) :
    (vertexMap n : C(Marked A n, Degenerate A n)).IsHomotopyEquiv := by
  refine ⟨markedBarycentre n, ⟨(slideHomotopy n).symm⟩, ?_⟩
  rw [show (vertexMap n).comp (markedBarycentre n) = ContinuousMap.id (Degenerate A n) from
    ContinuousMap.ext vertexMap_markedBarycentre]

end FurtherTheorems.SemisimplicialRealisation
