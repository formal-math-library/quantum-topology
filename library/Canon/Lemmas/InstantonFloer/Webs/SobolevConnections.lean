/-
Marked connections of a Sobolev class on a bifold.
-/
import Canon.InstantonFloer.Webs.FloerComplex

/-!
# Critical points of class `L²_k`

The configuration space of a closed bifold consists of the marked connections `A₀ + a` for which
`A₀` is smooth and `a` is of class `L²_k`, for a `k ≥ 3`, up to isomorphisms of class `L²_{k+1}`.
The gradient `*F + V` of the perturbed Chern-Simons functional is extended by continuity from the
smooth connections to these, with values in `L²`.  The critical points are its zeros.

The norms are taken over the compact subsets of the charts.

## Main definitions

* `InstantonWeb.IsLocalLimit`: limits of smooth functions in `L²_k`.
* `InstantonWeb.SobolevConnection`: marked connections of class `L²_k`, and their isomorphisms
  `InstantonWeb.SobolevConnection.IsIso`.
* `InstantonWeb.sobolevCriticalSet`: **the critical points of class `L²_k`.**
-/

open scoped ContDiff Topology
open Filter MeasureTheory

noncomputable section

namespace InstantonWeb

/-- The smooth functions `f m` on the open set `O` tend to the function `u` in the space `L²_k` of
each compact subset: they do so pointwise, and their derivatives up to the order `k` form Cauchy
sequences in square mean there. -/
structure IsLocalLimit {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (O : Set (Coord n)) (k : ℕ) (f : ℕ → Coord n → F) (u : Coord n → F) : Prop where
  contDiffOn (m : ℕ) : ContDiffOn ℝ ∞ (f m) O
  tendsto_apply {x : Coord n} : x ∈ O → Tendsto (fun m => f m x) atTop (𝓝 (u x))
  tendsto_sub {C : Set (Coord n)} : IsCompact C → C ⊆ O → ∀ j ≤ k, Tendsto (fun m : ℕ × ℕ =>
    eLpNorm (iteratedFDeriv ℝ j (f m.1 - f m.2)) 2 (volume.restrict C)) atTop (𝓝 0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}

section Connections

variable {n : ℕ} {A : BifoldAtlas n I M S}

/-- The smooth connections `β m` on the bundle `P` tend to the connection `B` in `A₀ + L²_k`. -/
structure BifoldBundle.IsConnectionLimit (P : BifoldBundle A) (k : ℕ) (β : ℕ → FrameOneForm A)
    (B : FrameOneForm A) : Prop where
  isConnection (m : ℕ) : P.IsConnection (β m)
  isLocalLimit (i : A.Index) : IsLocalLimit (A.domain i) k (fun m => β m i) (B i)
  eq_zero {i : A.Index} {x : Coord n} : x ∉ A.domain i → B i x = 0

/-- A marked connection of class `L²_k`: a bifold bundle with a marking and a connection
`B = A₀ + a`, where `A₀` is smooth and the one-form `a` lies in the completion `L²_k` of the smooth
ones.  In dimension three, and for `k ≥ 2`, it is continuous, so it has components at each point of
the charts. -/
structure SobolevConnection (A : BifoldAtlas n I M S) (U w : Set M) (k : ℕ) where
  /-- The bundle. -/
  bundle : BifoldBundle A
  /-- The connection. -/
  form : FrameOneForm A
  /-- It is the limit of smooth connections. -/
  exists_isConnectionLimit : ∃ β, bundle.IsConnectionLimit k β form
  /-- The marking. -/
  spin : SpinLift bundle (U \ (S ∪ w))
  /-- It has monodromy `-1` around `w`. -/
  isMarking : spin.IsMarking U w

variable {k : ℕ}

/-- The rotations `τ` of the frames are an isomorphism of class `L²_{k+1}` between marked
connections of class `L²_k`: they are continuously differentiable, and their derivatives are of
class `L²_k`. -/
structure SobolevConnection.IsIso (c c' : SobolevConnection A U w k) (τ : FrameZeroForm A) :
    Prop where
  contDiffOn (i : A.Index) : ContDiffOn ℝ 1 (τ i) (A.domain i)
  exists_isLocalLimit (i : A.Index) : ∃ f, IsLocalLimit (A.domain i) k f (fderiv ℝ (τ i))
  isRotation {i : A.Index} {x : Coord n} : x ∈ A.domain i → IsRotation (τ i x)
  transition_mul {i j : A.Index} {x y : Coord n} : A.IsRegularPoint i x → A.IsRegularPoint j y →
    A.chart i x = A.chart j y →
      c'.bundle.transition i j x y * τ i x = τ j y * c.bundle.transition i j x y
  carries : Carries τ c.form c'.form
  isCompatible : c.spin.IsCompatible c'.spin (U \ (S ∪ w)) τ

/-- A smooth marked connection as one of class `L²_k`. -/
def MarkedConnection.toSobolev (c : MarkedConnection A U w) (k : ℕ) :
    SobolevConnection A U w k where
  bundle := c.bundle
  form := c.form
  exists_isConnectionLimit := ⟨fun _ => c.form, fun _ => c.isConnection, fun i =>
    ⟨fun _ => contDiffOn_pi.2 (c.isConnection.1 i), fun _ => tendsto_const_nhds, fun _ _ j _ => by
      simp⟩, fun hx => c.isConnection.2.1 _ _ hx⟩
  spin := c.spin
  isMarking := c.isMarking

end Connections

variable {A : BifoldAtlas 3 I M S} (g : BifoldMetric A) (π : Perturbation A U w) {k : ℕ}

/-- The connection of class `L²_k` is a critical point of the perturbed Chern-Simons functional: the
gradient tends to zero in `L²` along the smooth connections which tend to it. -/
def SobolevConnection.IsCritical (c : SobolevConnection A U w k) : Prop :=
  ∀ β, c.bundle.IsConnectionLimit k β c.form → ∀ i C, IsCompact C → C ⊆ A.domain i →
    Tendsto (fun m => eLpNorm (vectorField g π c.spin (β m) i) 2 (volume.restrict C)) atTop (𝓝 0)

/-- **The critical points of class `L²_k`** of the perturbed Chern-Simons functional, up to
isomorphisms of class `L²_{k+1}`. -/
def sobolevCriticalSet (k : ℕ) : Type _ :=
  Quot fun c c' : {c : SobolevConnection A U w k // c.IsCritical g π} => ∃ τ, c.1.IsIso c'.1 τ

end InstantonWeb
