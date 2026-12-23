/-
The space of the orthants on the cliques of a graph.
-/
import Canon.Lemmas.Geometry.Metric.GluedLength
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Orthant spaces

For a graph on a set of vertices each finite clique has an orthant, in which a point gives a
non-negative weight to every vertex of the clique. The orthant space is glued from these orthants
along common faces and carries the length metric. It is the cone at a vertex of a cube complex
whose link is the flag complex of the graph.

## Main definitions

* `Geometry.OrthantSpace G S`: the orthant space of the graph `G` on the vertices in `S`, with its
  length metric.
* `Geometry.OrthantSpace.Joined p q`: an orthant contains both points.
* `Geometry.OrthantSpace.vec p`: the weights as a vector of `ℓ²`.

## Main results

* `Geometry.OrthantSpace.norm_vec_sub_le_dist`: the weights are `1`-Lipschitz.
* `Geometry.OrthantSpace.dist_eq_of_joined`: in an orthant the distance is Euclidean.
-/

noncomputable section

open Set Function Metric.Glued

namespace Geometry

variable {V : Type*}

/-- The orthant space of a graph `G` on the vertices in `S`: a point is a non-negative weight on
the vertices whose support is a finite clique in `S`. -/
@[ext]
structure OrthantSpace (G : SimpleGraph V) (S : Set V) where
  /-- The weights of the vertices. -/
  weight : V → ℝ
  finite : (support weight).Finite
  subset : support weight ⊆ S
  isClique : G.IsClique (support weight)
  nonneg : ∀ v, 0 ≤ weight v

namespace OrthantSpace

variable {G : SimpleGraph V} {S : Set V}

/-- Two points lie in one orthant: their supports together form a clique. -/
def Joined (p q : OrthantSpace G S) : Prop :=
  G.IsClique (support p.weight ∪ support q.weight)

theorem Joined.symm {p q : OrthantSpace G S} (h : Joined p q) : Joined q p := by
  rwa [Joined, union_comm]

theorem joined_self (p : OrthantSpace G S) : Joined p p := by
  rw [Joined, union_self]
  exact p.isClique

/-- The apex, without weight. -/
instance : Zero (OrthantSpace G S) where
  zero := ⟨0, by simp, by simp, by simp, fun _ => le_rfl⟩

@[simp] theorem zero_weight : (0 : OrthantSpace G S).weight = 0 := rfl

theorem joined_zero (p : OrthantSpace G S) : Joined p 0 := by
  simpa [Joined] using p.isClique

/-- The weights as a vector of `ℓ²`. -/
def vec (p : OrthantSpace G S) : lp (fun _ : V => ℝ) 2 :=
  ⟨p.weight, (memℓp_zero p.finite).of_exponent_ge bot_le⟩

@[simp] theorem vec_apply (p : OrthantSpace G S) (v : V) : vec p v = p.weight v := rfl

@[simp] theorem vec_zero : vec (0 : OrthantSpace G S) = 0 := rfl

/-- The squared distance of the weights is a finite sum. -/
theorem sq_norm_vec_sub {p q : OrthantSpace G S} {s : Finset V}
    (h : support p.weight ∪ support q.weight ⊆ s) :
    ‖vec p - vec q‖ ^ 2 = ∑ v ∈ s, (p.weight v - q.weight v) ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (vec p - vec q)
  rw [tsum_eq_sum (s := s)] at this
  · simpa using this
  · intro v hv
    have hp : p.weight v = 0 := by_contra fun h0 => hv (h (.inl h0))
    have hq : q.weight v = 0 := by_contra fun h0 => hv (h (.inr h0))
    simp [hp, hq]

/-- The closed orthant of a set of vertices, as a subset of `ℓ²`. -/
abbrev Orthant (T : Set V) : Type _ :=
  {f : lp (fun _ : V => ℝ) 2 // (support f).Finite ∧ support f ⊆ T ∧ ∀ v, 0 ≤ f v}

/-- The orthant of a clique as a part of the space. -/
def ofOrthant (T : {T : Set V // G.IsClique T ∧ T ⊆ S}) (f : Orthant T.1) : OrthantSpace G S :=
  ⟨f.1, f.2.1, f.2.2.1.trans T.2.2, T.2.1.subset f.2.2.1, f.2.2.2⟩

/-- The distance in an orthant is that of the weights. -/
theorem dist_orthant (T : {T : Set V // G.IsClique T ∧ T ⊆ S}) (f g : Orthant T.1) :
    dist f g = ‖vec (ofOrthant T f) - vec (ofOrthant T g)‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]
  rfl

/-- There is a broken line from `p` to `q` with segments in orthants and length `L`. -/
abbrev Broken (p q : OrthantSpace G S) (L : ℝ) : Prop :=
  Chain (ofOrthant (G := G) (S := S)) p q L

theorem Broken.step {o p q : OrthantSpace G S} {L : ℝ} (h : Broken o p L) (hj : Joined p q) :
    Broken o q (L + ‖vec p - vec q‖) := by
  let T : {T : Set V // G.IsClique T ∧ T ⊆ S} :=
    ⟨support p.weight ∪ support q.weight, hj, union_subset p.subset q.subset⟩
  let f : Orthant T.1 := ⟨vec p, p.finite, subset_union_left, p.nonneg⟩
  let g : Orthant T.1 := ⟨vec q, q.finite, subset_union_right, q.nonneg⟩
  have := Chain.step (κ := ofOrthant) T f g h
  rwa [dist_orthant] at this

/-- The segment between two points of one orthant. -/
theorem Broken.single {p q : OrthantSpace G S} (h : Joined p q) : Broken p q ‖vec p - vec q‖ := by
  simpa using Broken.step .refl h

/-- Induction along broken lines. -/
theorem Broken.induction {p : OrthantSpace G S}
    {motive : ∀ (q : OrthantSpace G S) (L : ℝ), Broken p q L → Prop} (refl : motive p 0 .refl)
    (step : ∀ (q q' : OrthantSpace G S) (L : ℝ) (h : Broken p q L) (hj : Joined q q'),
      motive q L h → motive q' (L + ‖vec q - vec q'‖) (h.step hj))
    {q : OrthantSpace G S} {L : ℝ} (h : Broken p q L) : motive q L h := by
  induction h with
  | refl => exact refl
  | step T f g h ih =>
    have := step _ (ofOrthant T g) _ h (T.2.1.subset (union_subset f.2.2.1 g.2.2.1)) ih
    convert this using 2
    exact dist_orthant T f g

theorem exists_broken (p q : OrthantSpace G S) : ∃ L, Broken p q L :=
  ⟨_, (Broken.single (joined_zero p)).step (joined_zero q).symm⟩

/-- The length metric of the orthant space. -/
instance instPseudoMetricSpace : PseudoMetricSpace (OrthantSpace G S) :=
  pseudoMetricSpace ofOrthant exists_broken

theorem dist_le_of_broken {p q : OrthantSpace G S} {L : ℝ} (h : Broken p q L) : dist p q ≤ L :=
  gluedDist_le h

theorem le_dist_of_forall_broken {p q : OrthantSpace G S} {c : ℝ} (h : ∀ L, Broken p q L → c ≤ L) :
    c ≤ dist p q :=
  le_gluedDist (exists_broken p q) h

theorem exists_broken_lt {p q : OrthantSpace G S} {c : ℝ} (h : dist p q < c) :
    ∃ L < c, Broken p q L :=
  exists_chain_lt_of_gluedDist (exists_broken p q) h

/-- The weights are `1`-Lipschitz. -/
theorem norm_vec_sub_le_dist (p q : OrthantSpace G S) : ‖vec p - vec q‖ ≤ dist p q :=
  le_dist_of_forall_broken fun L h => by
    induction h using Broken.induction with
    | refl => simp
    | step _ _ _ _ _ ih =>
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add_left ih _)

/-- In an orthant the distance is the Euclidean one. -/
theorem dist_eq_of_joined {p q : OrthantSpace G S} (h : Joined p q) :
    dist p q = ‖vec p - vec q‖ :=
  le_antisymm (dist_le_of_broken (.single h)) (norm_vec_sub_le_dist p q)

theorem abs_weight_sub_le_dist (p q : OrthantSpace G S) (v : V) :
    |p.weight v - q.weight v| ≤ dist p q :=
  (lp.norm_apply_le_norm two_ne_zero (vec p - vec q) v).trans (norm_vec_sub_le_dist p q)

theorem continuous_weight (v : V) : Continuous fun p : OrthantSpace G S => p.weight v :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by
    simpa [Real.dist_eq] using abs_weight_sub_le_dist p q v).continuous

instance : MetricSpace (OrthantSpace G S) where
  eq_of_dist_eq_zero {p q} h := OrthantSpace.ext <| funext fun v => sub_eq_zero.1 <|
    abs_nonpos_iff.1 <| (abs_weight_sub_le_dist p q v).trans h.le

end OrthantSpace

end Geometry
