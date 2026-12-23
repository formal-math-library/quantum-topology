/-
Bordisms given by a model at the two ends of its parameter lie in one component.
-/
import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Torus.ModelTuple
import Canon.Lemmas.Tangle.Higher.PointIntervals

/-!
# Paths of bordisms given by models

A model over intervals that move along segments is an edge of the space of structured bordisms,
in any number of directions.  So the bordisms that it gives at the parameters `0` and `1` lie in
one path component.

## Main results

* `HigherBord.Model.π₀_mk_single_eq`: the two ends of a model lie in one component.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat
open scoped ContDiff

namespace HigherBord.Model

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n r d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (m : Model F E n r d V)

/-- The parameter of an edge: a smooth step of the second barycentric coordinate. -/
noncomputable def stepParam (x : Fin (1 + 1) → ℝ) : ℝ := Real.smoothTransition (x 1)

/-- The parameter of an edge is smooth. -/
theorem contDiff_stepParam : ContDiff ℝ ∞ stepParam :=
  Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin (1 + 1)))

/-- The parameter of an edge lies in the unit interval. -/
theorem stepParam_mem (x : Fin (1 + 1) → ℝ) : stepParam x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

omit [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] in
/-- The graph of a model depends on the parameter only on the simplex. -/
theorem graph_congr {k : Fin d → ℕ} {I : ∀ i, IntSimplex (k i) 0}
    {μ μ' : (Fin (0 + 1) → ℝ) → ℝ} (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hμI' : ∀ x, μ' x ∈ Icc (0 : ℝ) 1) (h : ∀ s : ExtSimplex 0, μ s.1 = μ' s.1) :
    m.graph I μ hμI = m.graph I μ' hμI' := by
  have key : ∀ (v : m.M) (s : ExtSimplex 0) (u : tangentSpace m.M (v : V)) (q q' : Icc (0 : ℝ) 1),
      q = q' → ((((extendZero r (m.map ((v : V), q.1)).1, (m.map ((v : V), q.1)).2, s),
        (extendZero r (fderiv ℝ (fun w => m.map (w, q.1)) (v : V) u).1,
          (fderiv ℝ (fun w => m.map (w, q.1)) (v : V) u).2)),
        TotalSpace.mk' F (m.base (v, q)) (m.triv (v, q) u)) : GraphInf F E d 0) =
      (((extendZero r (m.map ((v : V), q'.1)).1, (m.map ((v : V), q'.1)).2, s),
        (extendZero r (fderiv ℝ (fun w => m.map (w, q'.1)) (v : V) u).1,
          (fderiv ℝ (fun w => m.map (w, q'.1)) (v : V) u).2)),
        TotalSpace.mk' F (m.base (v, q')) (m.triv (v, q') u)) := by
    rintro v s u q q' rfl
    rfl
  ext z
  constructor <;> rintro ⟨v, s, u, hbox, rfl⟩
  · exact ⟨v, s, u, by rwa [← h], key v s u ⟨μ s.1, hμI _⟩ ⟨μ' s.1, hμI' _⟩ (Subtype.ext (h s))⟩
  · exact ⟨v, s, u, by rwa [h], key v s u ⟨μ' s.1, hμI' _⟩ ⟨μ s.1, hμI _⟩ (Subtype.ext (h s).symm)⟩

/-- **The bordisms of a model at the parameters `0` and `1` lie in one path component**, over
intervals that may move, when the model fits the moving intervals. -/
theorem π₀_mk_single_eq {K : Fin d → SimplexCategory} {I₀ I₁ : ∀ i, IntSimplex (K i).len 0}
    (hfit : m.Fits (fun i => IntSimplex.segment (I₀ i) (I₁ i)) stepParam)
    (h₀ : m.Fits I₀ fun _ => 0) (h₁ : m.Fits I₁ fun _ => 1)
    (hI : ∀ _ : Fin (0 + 1) → ℝ, (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (hI' : ∀ _ : Fin (0 + 1) → ℝ, (1 : ℝ) ∈ Icc (0 : ℝ) 1) :
    SSet.π₀.mk (X := ((PBordStrGamma F E n d).obj (1 : ℕ)).obj (op K))
        (m.single I₀ (fun _ => 0) contDiff_const hI h₀) =
      SSet.π₀.mk (X := ((PBordStrGamma F E n d).obj (1 : ℕ)).obj (op K))
        (m.single I₁ (fun _ => 1) contDiff_const hI' h₁) := by
  let e : (((PBordStrGamma F E n d).obj (1 : ℕ)).obj (op K)) _⦋1⦌ :=
    m.single _ stepParam contDiff_stepParam stepParam_mem hfit
  refine SSet.π₀.sound (SSet.Edge.mk e ?_ ?_)
  · change StableStrTuple.spatial (SimplexCategory.δ (1 : Fin 2)).toOrderHom _ = _
    have hf : ((SimplexCategory.δ (1 : Fin 2)).toOrderHom : Fin 1 → Fin 2) = fun _ => 0 := by
      funext j
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      rfl
    rw [hf, m.spatial_single]
    refine m.single_eq_of_graph_eq m (funext fun i => IntSimplex.segment_spatial_zero _ _) ?_
    rw [funext fun i => IntSimplex.segment_spatial_zero (I₀ i) (I₁ i)]
    exact m.graph_congr _ _ fun s => by simp [stepParam, ExtSimplex.pushforward]
  · change StableStrTuple.spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom _ = _
    have hf : ((SimplexCategory.δ (0 : Fin 2)).toOrderHom : Fin 1 → Fin 2) = fun _ => 1 := by
      funext j
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      rfl
    rw [hf, m.spatial_single]
    refine m.single_eq_of_graph_eq m (funext fun i => IntSimplex.segment_spatial_one _ _) ?_
    rw [funext fun i => IntSimplex.segment_spatial_one (I₀ i) (I₁ i)]
    refine m.graph_congr _ _ fun s => ?_
    have hs : s.1 0 = 1 := by simpa [Fin.sum_univ_succ] using s.2
    simp [stepParam, ExtSimplex.pushforward, hs]

end HigherBord.Model
