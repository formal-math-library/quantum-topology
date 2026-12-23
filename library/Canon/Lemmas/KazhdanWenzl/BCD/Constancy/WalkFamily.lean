/-
Continuous families of walk rules on one graph and the towers with corner rules along them.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.TraceContinuity
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.Components

/-!
# Families of walk rules

* `TubaWenzl.WalkFamily`: walk rules for a continuous family of parameters on one graph, with
  eigenvalues that depend continuously on the point.
* `TubaWenzl.WalkFamily.Model`: a generated nondegenerate tower with a corner rule at a point.
-/

namespace TubaWenzl

universe u v w

variable {k : Type u} [Field k] [TopologicalSpace k] {G : Type w} [TopologicalSpace G]

/-- Walk rules for the parameters of a family on one graph: at each point the vertices are
renamed by `vertex`, and the eigenvalue of each step is continuous. -/
structure WalkFamily (F : ParamFamily k G) where
  /-- The vertices. -/
  V : Type
  /-- The neighbours of a vertex. -/
  nbr : V → Finset V
  /-- The root. -/
  root : V
  /-- The number of strands at which a vertex first occurs. -/
  deg : V → ℕ
  /-- The rule at a point. -/
  rule : ∀ t, WalkRule (F.par t)
  /-- The vertices of the rule at a point. -/
  vertex : ∀ t, V ≃ (rule t).V
  map_nbr : ∀ t a, (nbr a).map (vertex t).toEmbedding = (rule t).nbr (vertex t a)
  vertex_root : ∀ t, vertex t root = (rule t).root
  deg_eq : ∀ t a, (rule t).deg (vertex t a) = deg a
  continuous_val : ∀ a b, b ∈ nbr a →
    Continuous fun t => (rule t).val (vertex t a) (vertex t b)

namespace WalkFamily

variable {F : ParamFamily k G} (W : WalkFamily F)

/-- A vertex occurs at a level. -/
def AtLevel (n : ℕ) (a : W.V) : Prop :=
  W.deg a ≤ n ∧ W.deg a % 2 = n % 2

variable {W}

/-- A vertex of a level occurs there in the rule at every point. -/
theorem AtLevel.vertex {n : ℕ} {a : W.V} (h : W.AtLevel n a) (t : G) :
    (W.rule t).AtLevel n (W.vertex t a) := by
  rw [WalkRule.AtLevel, W.deg_eq]
  exact h

/-- The neighbours at a point are those of the family. -/
theorem mem_nbr {a b : W.V} (t : G) :
    W.vertex t b ∈ (W.rule t).nbr (W.vertex t a) ↔ b ∈ W.nbr a := by
  rw [← W.map_nbr t a]
  exact Finset.mem_map' _

/-- The degrees of neighbours differ by one. -/
theorem deg_nbr [Nonempty G] {a b : W.V} (h : b ∈ W.nbr a) :
    W.deg b = W.deg a + 1 ∨ W.deg a = W.deg b + 1 := by
  obtain ⟨t⟩ := ‹Nonempty G›
  simpa only [W.deg_eq] using (W.rule t).deg_nbr ((mem_nbr t).2 h)

variable (W)

/-- A generated nondegenerate tower at a point with a corner rule along the rule there. -/
structure Model (t : G) where
  /-- The levels. -/
  A : ℕ → Type v
  /-- The levels are rings. -/
  [ring : ∀ n, Ring (A n)]
  /-- The levels are algebras. -/
  [algebra : ∀ n, Algebra k (A n)]
  /-- The tower. -/
  tower : Tower (F.par t) A
  /-- The idempotents of the vertices. -/
  corners : tower.CornerRule (W.rule t)
  isNondegenerate : tower.IsNondegenerate
  generated : ∀ n, Function.Surjective (tower.genHom n)

/-- The levels of a model are rings. -/
instance {t : G} (M : W.Model t) (n : ℕ) : Ring (M.A n) := M.ring n

/-- The levels of a model are algebras. -/
instance {t : G} (M : W.Model t) (n : ℕ) : Algebra k (M.A n) := M.algebra n

variable {W} {t : G} (M : W.Model t)

/-- The trace of a model, as a scalar. -/
noncomputable def Model.tau (n : ℕ) : M.A n →ₗ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (M.A 0)) M.isNondegenerate.1).symm.toLinearMap ∘ₗ
    M.tower.trace n

/-- The scalar trace vanishes only where the trace does. -/
theorem Model.tau_eq_zero_iff {n : ℕ} {x : M.A n} : M.tau n x = 0 ↔ M.tower.trace n x = 0 := by
  simp [Model.tau]

variable [IsTopologicalRing k] [ContinuousInv₀ k]

/-- The value of an element of the algebra of the family in a model. -/
noncomputable def Model.eval {n : ℕ} (x : F.BWM n) : M.A n :=
  F.evalTower M.tower n x

/-- The idempotent of a vertex in a model. -/
def Model.unit (n : ℕ) (a : W.V) : M.A n :=
  M.corners.unit n (W.vertex t a)

/-- Every element of a level of a model is a value. -/
theorem Model.eval_surjective (n : ℕ) : Function.Surjective (M.eval (n := n)) :=
  F.evalTower_surjective M.tower (M.generated n)

/-- A function of the family that gives the traces gives the scalar traces. -/
theorem Model.tau_eval {n : ℕ} {x : F.BWM n} {c : C(G, k)}
    (h : ParamFamily.HasTrace.{u, v} F n x c) (M : W.Model.{u, v} t) :
    M.tau n (M.eval x) = c t := by
  rw [Model.tau, LinearMap.comp_apply, Model.eval, h t M.A M.tower]
  exact (AlgEquiv.ofBijective (Algebra.ofId k (M.A 0)) M.isNondegenerate.1).symm_apply_apply (c t)

end WalkFamily

end TubaWenzl
