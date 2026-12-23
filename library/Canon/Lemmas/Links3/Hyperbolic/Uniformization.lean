/-
Lifts of singular simplices of a hyperbolic manifold and their straightening.
-/
import Canon.Lemmas.Links3.Hyperbolic.StraightSimplex
import Canon.Lemmas.Topology.TwoPointFibres

/-!
# Hyperbolic manifolds and lifts of singular simplices

Hyperbolic space `Hⁿ`, the sheet of the hyperboloid, covers a complete hyperbolic manifold `M`.
Every singular simplex of `M` lifts to `Hⁿ`, two lifts differ by an isometry of `Hⁿ`, and the
straightening of the simplex is the projection of the straight simplex on the vertices of any lift.
-/

open CategoryTheory Simplicial Hyperboloid
open scoped Matrix

universe u

namespace Published3.Hyperbolic

/-- A map of standard simplices that sends all vertices to one vertex is constant. -/
theorem stdSimplex_map_const {k m : ℕ} (i : Fin (m + 1)) (t : stdSimplex ℝ (Fin (k + 1))) :
    stdSimplex.map (fun _ => i) t = stdSimplex.vertex i := by
  have h := stdSimplex.map_comp_apply (S := ℝ) (fun _ : Fin (k + 1) => (0 : Fin 1)) (fun _ => i) t
  rw [Subsingleton.elim (stdSimplex.map _ t) (stdSimplex.vertex (0 : Fin 1)),
    stdSimplex.map_vertex] at h
  exact h.symm

/-- Hyperbolic space as a hyperbolic manifold, covered by itself. -/
def identityUniformization (n : ℕ) : Uniformization n (TopCat.of (sheet n)) where
  cover := ContinuousMap.id _
  isCoveringMap := isCoveringMap_id
  surjective := Function.surjective_id
  exists_deck _ _ h := ⟨1, id, fun v => by rw [Matrix.one_mulVec],
    fun z => (Matrix.one_mulVec _).symm, h, rfl⟩

variable {n k : ℕ} {M : TopCat.{u}} (U : Uniformization n M)

/-- Two lifts of one singular simplex differ by an isometry over `M`. -/
theorem exists_deck_of_lifts {σ ρ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)}
    (h : ∀ t, U.cover (σ t) = U.cover (ρ t)) :
    ∃ (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (φ : sheet n → sheet n),
      (∀ z, (φ z : Fin (n + 1) → ℝ) = g *ᵥ z) ∧ (∀ z, U.cover (φ z) = U.cover z) ∧
        ∀ t, φ (σ t) = ρ t := by
  obtain ⟨g, φ, -, hφ, h0, h1⟩ := U.exists_deck _ _ (h (stdSimplex.vertex 0))
  have hφc : Continuous φ := continuous_induced_rng.2 (by
    rw [show Subtype.val ∘ φ = fun z : sheet n => g *ᵥ (z : Fin (n + 1) → ℝ) from funext hφ]
    exact Continuous.matrix_mulVec continuous_const continuous_subtype_val)
  refine ⟨g, φ, hφ, fun z => congrFun h1 z, fun t => ?_⟩
  refine congrFun (U.isCoveringMap.eq_of_comp_eq (hφc.comp σ.continuous) ρ.continuous
    (funext fun t => ?_) (stdSimplex.vertex 0) h0) t
  exact (congrFun h1 _).trans (h t)

/-- The straightening of a singular simplex is the projection of the straight simplex on the
vertices of some lift. -/
theorem exists_lift_straightenSimplex (τ : (TopCat.toSSet.obj M) _⦋k⦌) :
    ∃ σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n), (∀ t, U.cover (σ t) = M.toSSetObjEquiv _ τ t) ∧
      M.toSSetObjEquiv _ (U.straightenSimplex τ) =
        U.cover.comp (Hyperboloid.straightSimplex fun i => σ (stdSimplex.vertex i)) := by
  have := (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ (0 : Fin (k + 1))⟩
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin (k + 1))) := inferInstance
  have := (convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  have h := (U.isCoveringMap.existsUnique_continuousMap_lifts (M.toSSetObjEquiv _ τ)
    (stdSimplex.vertex 0) _ (U.surjective _).choose_spec).exists
  exact ⟨h.choose, fun t => congrFun h.choose_spec.2 t, rfl⟩

/-- Every singular simplex lifts to hyperbolic space. -/
theorem exists_lift (τ : C(stdSimplex ℝ (Fin (k + 1)), M)) :
    ∃ σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n), ∀ t, U.cover (σ t) = τ t :=
  (exists_lift_straightenSimplex U ((M.toSSetObjEquiv _).symm τ)).imp fun _ h => h.1

/-- The straightening of a singular simplex is the projection of the straight simplex on the
vertices of any lift. -/
theorem straightenSimplex_eq_of_lift {τ : (TopCat.toSSet.obj M) _⦋k⦌}
    {σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)} (h : ∀ t, U.cover (σ t) = M.toSSetObjEquiv _ τ t) :
    M.toSSetObjEquiv _ (U.straightenSimplex τ) =
      U.cover.comp (Hyperboloid.straightSimplex fun i => σ (stdSimplex.vertex i)) := by
  obtain ⟨ρ, hρ, h1⟩ := exists_lift_straightenSimplex U τ
  obtain ⟨g, φ, hφ, hc, h2⟩ := exists_deck_of_lifts U fun t => (h t).trans (hρ t).symm
  rw [h1]
  ext1 t
  have h3 := map_straightSimplex_eq (Matrix.toLin' g) φ hφ (fun i => σ (stdSimplex.vertex i)) t
  rw [show φ ∘ (fun i => σ (stdSimplex.vertex i)) = fun i => ρ (stdSimplex.vertex i) from
    funext fun i => h2 _] at h3
  exact (congrArg U.cover h3.symm).trans (hc _)

/-- The straightening of singular simplices commutes with the maps of the simplex category, in
particular with taking faces. -/
theorem map_straightenSimplex {a b : SimplexCategory} (θ : a ⟶ b)
    (τ : (TopCat.toSSet.obj M).obj (.op b)) :
    (TopCat.toSSet.obj M).map θ.op (U.straightenSimplex (k := b.len) τ) =
      U.straightenSimplex (k := a.len) ((TopCat.toSSet.obj M).map θ.op τ) := by
  obtain ⟨σ, hσ⟩ := exists_lift U (M.toSSetObjEquiv _ τ)
  refine (M.toSSetObjEquiv _).injective (ContinuousMap.ext fun t => ?_)
  have h1 := DFunLike.congr_fun (straightenSimplex_eq_of_lift U (k := b.len) (τ := τ) hσ)
    (stdSimplex.map θ t)
  have h2 := DFunLike.congr_fun (straightenSimplex_eq_of_lift U (k := a.len)
    (τ := (TopCat.toSSet.obj M).map θ.op τ)
    (σ := σ.comp ⟨stdSimplex.map θ, stdSimplex.continuous_map θ⟩) fun s => hσ _) t
  refine h1.trans (Eq.trans (congrArg U.cover ?_) h2.symm)
  rw [straightSimplex_map_eq]
  refine congrArg (fun v => Hyperboloid.straightSimplex v t) (funext fun i => ?_)
  exact congrArg σ (stdSimplex.map_vertex θ i).symm

/-- The geodesic segments from the points of a lift to the points of the straight simplex with the
same vertices do not depend on the lift after the projection to `M`. Along a map of standard
simplices that carries vertices to vertices they are natural. -/
theorem cover_segment_eq {m : ℕ} {σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)}
    {ρ : C(stdSimplex ℝ (Fin (m + 1)), sheet n)} (f : Fin (m + 1) → Fin (k + 1))
    (h : ∀ t, U.cover (ρ t) = U.cover (σ (stdSimplex.map f t))) (t : stdSimplex ℝ (Fin (m + 1)))
    (s : stdSimplex ℝ (Fin 2)) :
    U.cover (Hyperboloid.straightSimplex
        ![ρ t, Hyperboloid.straightSimplex (fun i => ρ (stdSimplex.vertex i)) t] s) =
      U.cover (Hyperboloid.straightSimplex ![σ (stdSimplex.map f t),
        Hyperboloid.straightSimplex (fun i => σ (stdSimplex.vertex i))
          (stdSimplex.map f t)] s) := by
  obtain ⟨g, φ, hφ, hc, h2⟩ := exists_deck_of_lifts U
    (ρ := σ.comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩) h
  have h3 := map_straightSimplex_eq (Matrix.toLin' g) φ hφ (fun i => ρ (stdSimplex.vertex i)) t
  rw [show φ ∘ (fun i => ρ (stdSimplex.vertex i)) = (fun i => σ (stdSimplex.vertex i)) ∘ f from
    funext fun i => (h2 _).trans (congrArg σ (stdSimplex.map_vertex f i)),
    ← straightSimplex_map_eq] at h3
  have h4 := map_straightSimplex_eq (Matrix.toLin' g) φ hφ
    ![ρ t, Hyperboloid.straightSimplex (fun i => ρ (stdSimplex.vertex i)) t] s
  rw [show φ ∘ ![ρ t, Hyperboloid.straightSimplex (fun i => ρ (stdSimplex.vertex i)) t] =
    ![σ (stdSimplex.map f t), Hyperboloid.straightSimplex (fun i => σ (stdSimplex.vertex i))
      (stdSimplex.map f t)] from funext (Fin.forall_fin_two.2 ⟨h2 t, h3⟩)] at h4
  exact (hc _).symm.trans (congrArg U.cover h4)

end Published3.Hyperbolic
