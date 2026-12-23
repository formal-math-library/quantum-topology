import Canon.Lemmas.FurtherNotions.SingularManifold.SlideFrames

/-!
# The walls of the cut-open strata

The strata and walls of the cut-open form of a manifold with singularities.  A stratum is cut open
at the distance `a / 2` from the deeper strata, and the distances from `a / 2` on are stretched to
those from `0` on; so every point and vector of the cut-open stratum is given by one tangent vector
of the stratum.  The walls are identified with the pulled back links by the cones at the distance
`a / 2`.

## Main definitions

* `ConeMaps.CollarSystem.graph C β r j`: the cut-open stratum `j` with its structure.
* `ConeMaps.CollarSystem.wallGraph C β r h`: the identification of a wall.
-/

open Bundle HigherBord Set Function Real

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

/-- Stretches the distances from `a / 2` to `a` to those from `0` to `a`. -/
noncomputable def stretch (a t : ℝ) : ℝ := min t (2 * t - a)

/-- The inverse of `stretch`. -/
noncomputable def squeeze (a t : ℝ) : ℝ := max t ((t + a) / 2)

variable {a t : ℝ}

/-- Squeezed distances are stretched to the old ones. -/
theorem stretch_squeeze : stretch a (squeeze a t) = t := by
  unfold stretch squeeze
  rcases le_total t a with h | h
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]

/-- Stretched distances are squeezed to the old ones. -/
theorem squeeze_stretch : squeeze a (stretch a t) = t := by
  unfold stretch squeeze
  rcases le_total t a with h | h
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]

/-- Distances from `a` on are not stretched. -/
theorem stretch_of_le (h : a ≤ t) : stretch a t = t := min_eq_left (by linarith)

/-- Distances from `a` on are not squeezed. -/
theorem squeeze_of_le (h : a ≤ t) : squeeze a t = t := max_eq_left (by linarith)

/-- Distances up to `a` are moved half way to `a`. -/
theorem squeeze_of_ge (h : t ≤ a) : squeeze a t = (t + a) / 2 := max_eq_right (by linarith)

/-- The wall is moved to the distance `a / 2`. -/
theorem squeeze_zero (ha : 0 ≤ a) : squeeze a 0 = a / 2 := by rw [squeeze_of_ge ha, zero_add]

/-- Distances less than `a` stay less than it. -/
theorem squeeze_lt (ha : t < a) : squeeze a t < a := max_lt ha (by linarith)

/-- Squeezed distances are at least `a / 2`. -/
theorem half_le_squeeze (h : 0 ≤ t) : a / 2 ≤ squeeze a t := le_max_of_le_right (by linarith)

/-- The function `squeeze` is continuous. -/
theorem continuous_squeeze : Continuous (squeeze a) := by unfold squeeze; fun_prop

/-- The function `stretch` is continuous. -/
theorem continuous_stretch : Continuous (stretch a) := by unfold stretch; fun_prop

/-- Applies a function to the first `c` coordinates. -/
def mapFirst (f : ℝ → ℝ) (c : ℕ) (e : ℕ → ℝ) (q : ℕ) : ℝ := if q < c then f (e q) else e q

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable (C : S.CollarSystem)

/-- The part of a stratum at the distance `a / 2` at least from all deeper strata. -/
def core (j : Fin (k + 1)) : Set (S.Stratum j) :=
  {y | ∀ i : Fin k, (j : ℕ) ≤ i → C.a / 2 ≤ C.height i j y}

/-- The point and the vector of the cut-open stratum given by a tangent vector of the stratum: the
distances from `a / 2` on are stretched. -/
noncomputable def cut (β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ) (r : ℕ) (j : Fin (k + 1))
    (w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)) : PointVector :=
  (mapFirst (stretch C.a) (k - j) (C.profile β j w.1),
    extendZero r (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, Fin r → ℝ) (C.coords β r j) w.1 w.2))

/-- The cut-open stratum with its structure. -/
def graph (β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ) (r : ℕ) (j : Fin (k + 1)) :
    Set (X.toStructuredShape.Graph j 0) :=
  {g | ∃ w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j), w.1 ∈ C.core j ∧
    g = ((((C.cut β r j w).1, (fun _ => 1 / 2, ExtSimplex.vertex 0)), ((C.cut β r j w).2, 0)),
      S.frame j w)}

/-- A point with `c` radial coordinates moved off the walls. -/
noncomputable def offWalls (c : ℕ) (e : ℕ → ℝ) : ℕ → ℝ := mapFirst (squeeze C.a) c e

/-- The tangent vector `w` of the stratum `j` is the one on the cones at the distance `a / 2` that
is given by the tangent vector `v` of the deeper stratum of codimension `i + 1` and by the point and
vector `q` of the link, moved off the walls. -/
def IsWallVector {i : Fin k} {j : Fin (k + 1)} (h : (j : ℕ) ≤ i)
    (v : TangentBundle (𝓡 (n - (i.succ : ℕ))) (S.Stratum i.succ)) (q : PointVector)
    (w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)) : Prop :=
  (∃ hq : (C.offWalls (i - j) q.1, v.1) ∈ S.linkPoints i (linkIdx h),
    (w.1 : M) = S.cone i (C.a / 2, .mk (linkIdx h) ⟨_, hq⟩)) ∧
  (((C.offWalls (i - j) q.1, q.2), (0, S.frame i.succ v)), S.frame j w) ∈ X.link i (linkIdx h)

/-- The identification of the wall of codimension `i + 1` of the stratum `j` with the pulled back
links. -/
def wallGraph (β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ) (r : ℕ) {i : Fin k} {j : Fin (k + 1)}
    (h : (j : ℕ) ≤ i) : Set (WallGraph n 0) :=
  {g | ∃ v q w, v.1 ∈ C.core i.succ ∧
    (S.label v.1, q) ∈ X.toStructuredShape.linkVectors i (linkIdx h) ∧ C.IsWallVector h v q w ∧
    g = (((((C.cut β r i.succ v).1, (fun _ => 1 / 2, ExtSimplex.vertex 0)),
      ((C.cut β r i.succ v).2, 0)), q), C.cut β r j w)}

end ConeMaps.CollarSystem

end CobordismSingularities
