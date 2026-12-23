/-
Convergence of discs at all points, to one disc or to a building of two levels.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Setting

/-!
# Convergence of discs

Discs with moving punctures converge at all points when they converge uniformly away from the
punctures and, after translations that carry punctures to punctures, near these too.  They converge
to a building of two levels when half discs that shrink to some punctures of the upper disc contain
the lower discs, zoomed in.

## Main definitions

* `KnotContact.Compactness.IsEndDisc`: discs of the setting, with their punctures and cylinders.
* `KnotContact.Compactness.TendstoDisc`: convergence to one disc at all points.
* `KnotContact.Compactness.TendstoStar`: convergence to a building of two levels.
* `KnotContact.Compactness.StarLimit`: a subsequence of discs with such a limit, and the limit.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι κ : Type*}

/-- A disc for the target `T` with the punctures `b i`, which tends to translates of the cylinder
`c` at infinity and of `e i` at `b i`. -/
def IsEndDisc (T : Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) (b : κ → ℝ) (c : ι)
    (e : κ → ι) (w : ℂ → Phase) : Prop :=
  Function.Injective b ∧ ∃ (Z : Finset ℝ) (e' : ℝ → ι), range b = Z ∧ (∀ i, e' (b i) = e i) ∧
    HasCylinderEnds T L R V Z c e' w

/-- On the parts `D n` of the half plane the maps `u n` converge to `w`, uniformly away from the
points `b i`, and near them after the translations that carry `b i` to `a n i`. -/
structure TendstoDisc (D : ℕ → Set ℂ) (a : ℕ → κ → ℝ) (u : ℕ → ℂ → Phase) (b : κ → ℝ)
    (w : ℂ → Phase) : Prop where
  tendsto_point : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i))
  near : ∀ t > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ D n, (∀ i, t ≤ ‖z - b i‖) →
    relDist (u n z) (w z) ≤ ε
  near_point : ∃ t > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, ∀ z ∈ D n, ‖z - a n i‖ ≤ t →
    relDist (u n z) (w (z - a n i + b i)) ≤ ε

/-- The discs `u n` with the punctures `a n` converge to a building with the disc `w` on top and the
discs `w' i` at its punctures `b i`, where `i` is in `A`; the puncture `j` comes from the puncture
`f j` of `w`.  The half circles of radius `r n i` about `q n i` separate the levels; inside, the
coordinate is `(z - q n i) / t n i` and the covectors are multiplied by `s n i`.  For `i` not in `A`
there is one puncture, `q n i` is its place and `r n i` is zero. -/
structure TendstoStar {κ₁ : Type*} (f : κ → κ₁) (A : Set κ₁) (a : ℕ → κ → ℝ) (u : ℕ → ℂ → Phase)
    (b : κ₁ → ℝ) (w : ℂ → Phase) (b' : κ → ℝ) (w' : κ₁ → ℂ → Phase) (q t s r : ℕ → κ₁ → ℝ) :
    Prop where
  pos : ∀ n, ∀ i ∈ A, 0 < t n i ∧ 0 < s n i ∧ 0 < r n i
  tendsto_radius : ∀ i ∈ A, Tendsto (fun n => r n i) atTop (𝓝 0) ∧
    Tendsto (fun n => r n i / t n i) atTop atTop
  existsUnique : ∀ i ∉ A, ∃! j, f j = i
  free : ∀ j, f j ∉ A → ∀ n, q n (f j) = a n j ∧ r n (f j) = 0
  top : TendstoDisc (fun n => {z | z ∈ upperHalf ∧ ∀ i, z ≠ q n i ∧ r n i ≤ ‖z - q n i‖}) q u b w
  lower : ∀ i ∈ A, TendstoDisc
    (fun n => {z | z ∈ upperHalf ∧ t n i * ‖z‖ ≤ r n i ∧ ∀ j, f j = i → q n i + t n i * z ≠ a n j})
    (fun n (j : {j // f j = i}) => (a n j - q n i) / t n i)
    (fun n z => scaleFibre (s n i) (u n (q n i + t n i * z))) (fun j => b' j) (w' i)

/-- A subsequence of the discs `u n`, affine coordinates and scalings in which it converges to a
building of at most two levels, and this building.  None of its discs is a cylinder. -/
structure StarLimit (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) {k : ℕ}
    (T : ℕ → Target) (a : ℕ → Fin k → ℝ) (u : ℕ → ℂ → Phase) (c : ι) (e : Fin k → ι) where
  /-- The subsequence. -/
  index : ℕ → ℕ
  /-- It is a subsequence. -/
  strictMono_index : StrictMono index
  /-- The points with the coordinate zero. -/
  shift : ℕ → ℝ
  /-- The units of length. -/
  unit : ℕ → ℝ
  /-- The factors of the covectors. -/
  factor : ℕ → ℝ
  /-- Units and factors are positive. -/
  pos : ∀ n, 0 < unit n ∧ 0 < factor n
  /-- The target of the upper disc. -/
  target : Target
  /-- It is in the family. -/
  mem_target : target ∈ 𝒯
  /-- It is the limit of the scaled targets. -/
  tendsto_target : TendstoTarget (fun n => (T (index n)).scale (factor n)⁻¹) target
  /-- The number of finite punctures of the upper disc. -/
  arity : ℕ
  /-- Its punctures. -/
  point : Fin arity → ℝ
  /-- They are listed along the boundary. -/
  strictMono_point : StrictMono point
  /-- Its cylinders. -/
  chord : Fin arity → ι
  /-- The upper disc. -/
  map : ℂ → Phase
  /-- It is a disc with these ends. -/
  isEndDisc : IsEndDisc target L R V point c chord map
  /-- It is not a cylinder. -/
  action_lt : arity = 1 → ∑ i, V.action (chord i) < V.action c
  /-- The puncture of the upper disc from which a puncture comes. -/
  source : Fin k → Fin arity
  /-- It respects the order. -/
  monotone_source : Monotone source
  /-- The punctures at which lower discs hang. -/
  broken : Set (Fin arity)
  /-- At the others the cylinder stays. -/
  chord_source : ∀ j, source j ∉ broken → chord (source j) = e j
  /-- The punctures of the lower discs. -/
  lowerPoint : Fin k → ℝ
  /-- The targets of the lower discs. -/
  lowerTarget : Fin arity → Target
  /-- The lower discs. -/
  lower : Fin arity → ℂ → Phase
  /-- They are discs with these ends. -/
  isEndDisc_lower : ∀ i ∈ broken, lowerTarget i ∈ 𝒯 ∧
    IsEndDisc (lowerTarget i) L R V (fun j : {j // source j = i} => lowerPoint j) (chord i)
      (fun j => e j) (lower i)
  /-- They are no cylinders. -/
  action_lt_lower : ∀ i ∈ broken, ∀ j, (∀ j', source j' = i ↔ j' = j) →
    V.action (e j) < V.action (chord i)
  /-- The places of the lower discs. -/
  place : ℕ → Fin arity → ℝ
  /-- Their units of length. -/
  size : ℕ → Fin arity → ℝ
  /-- The factors of the covectors there. -/
  lowerFactor : ℕ → Fin arity → ℝ
  /-- The radii of the half circles between the levels. -/
  radius : ℕ → Fin arity → ℝ
  /-- The targets of the lower discs are the limits of the scaled targets. -/
  tendsto_lowerTarget : ∀ i ∈ broken, TendstoTarget
    (fun n => ((T (index n)).scale (factor n)⁻¹).scale (lowerFactor n i)⁻¹) (lowerTarget i)
  /-- The subsequence converges to the building. -/
  tendstoStar : TendstoStar source broken (fun n j => (a (index n) j - shift n) / unit n)
    (fun n z => scaleFibre (factor n) (u (index n) (shift n + unit n * z))) point map lowerPoint
    lower place size lowerFactor radius

end KnotContact.Compactness
