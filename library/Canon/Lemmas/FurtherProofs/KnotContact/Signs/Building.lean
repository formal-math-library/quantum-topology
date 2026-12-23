/-
Linear problems with punctures that are glued from others.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarCalculus

/-!
# Buildings of linear problems

The linear problem of a disc near a building of two levels is near that of the upper disc away from the
clusters of its punctures, and near those of the lower discs there.  Its added unknowns and equations are
those of all these problems.

## Main definitions

* `KnotContact.DiscProblem.IsNearOn P X O t η a F B`: the boundary condition `F` and the term `B` are
  near those of the problem `P`.
* `KnotContact.DiscProblem.Gluing P m`: problems and their places at punctures of `P`.
* `KnotContact.DiscProblem.Gluing.problem`, `KnotContact.DiscProblem.Gluing.IsGlued`: the problems that
  are near all of them.
-/

noncomputable section

namespace KnotContact

/-- The equation `q` reads values where `f` does, in the coordinate `(z - y) / lam`, with coefficients
within `η` of those of `f`. -/
def IsNearForm (η : ℝ) (f : ℂ →₀ (Vec →L[ℝ] ℝ)) (y lam : ℝ) (q : (ℂ → Vec) → ℝ) : Prop :=
  ∃ f' : ℂ →₀ (Vec →L[ℝ] ℝ), f'.support ⊆ f.support ∧ (∀ z, ‖f' z - f z‖ ≤ η) ∧
    ∀ ξ, q ξ = f'.sum fun z ℓ => ℓ (ξ (y + lam * z))

/-- The image `φ` of an added unknown is, up to a positive factor, within `η` of `ψ`, and vanishes where
`ψ` does. -/
def IsNearImage (η : ℝ) (ψ φ : ℂ → Vec) : Prop :=
  ∃ b > (0 : ℝ), ∀ z, ‖b • φ z - ψ z‖ ≤ η ∧ (ψ =ᶠ[nhds z] 0 → φ z = 0)

namespace DiscProblem

/-- On the part `O` of the half plane the boundary condition `F` and the term of order zero `B` are
within `η` of the problem `P`: away from its punctures, and near these after the translations that carry
them to the points `a i`. -/
structure IsNearOn (P : DiscProblem) (X : Finset ℂ) (O : Set ℂ) (t η : ℝ) (a : Fin P.arity → ℝ)
    (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec) : Prop where
  abs_sub_le : ∀ i, |a i - P.puncture i| ≤ η
  away : IsClose X (O ∩ {z | ∀ i, t ≤ ‖z - P.puncture i‖}) η P.frame F P.potential B
  near : ∀ i, IsClose {0} {z | ‖z‖ ≤ 2 * t ∧ z + a i ∈ O} η (fun s => P.frame (s + P.puncture i))
    (fun s => F (s + a i)) (fun z => P.potential (z + P.puncture i)) fun z => B (z + a i)

theorem IsNearOn.mono {P : DiscProblem} {X : Finset ℂ} {O : Set ℂ} {t η η' : ℝ}
    {a : Fin P.arity → ℝ} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    (h : P.IsNearOn X O t η a F B) (hη : η ≤ η') : P.IsNearOn X O t η' a F B :=
  ⟨fun i => (h.abs_sub_le i).trans hη, h.away.mono subset_rfl hη,
    fun i => (h.near i).mono subset_rfl hη⟩

/-- Problems `lower i` that hang at the punctures `place i` of the problem `P`, and the order of the
punctures that remain: the puncture `j` comes from the puncture `source j` of `P`, and it is the puncture
`l` of the problem `lower i` if `j = index i l`. -/
structure Gluing (P : DiscProblem) (m : ℕ) where
  /-- The lower problems. -/
  lower : Fin m → DiscProblem
  /-- The punctures where they hang. -/
  place : Fin m → Fin P.arity
  /-- The number of punctures. -/
  arity : ℕ
  /-- Where they come from. -/
  source : Fin arity → Fin P.arity
  /-- The punctures of the lower problems. -/
  index : ∀ i, Fin (lower i).arity → Fin arity
  place_strictMono : StrictMono place
  source_monotone : Monotone source
  existsUnique : ∀ j ∉ Set.range place, ∃! l, source l = j
  index_strictMono : ∀ i, StrictMono (index i)
  range_index : ∀ i, Set.range (index i) = {l | source l = place i}

namespace Gluing

variable {P : DiscProblem} {m : ℕ} (G : Gluing P m)

/-- The problem with the punctures `a`, the boundary condition `F` and the term of order zero `B`, and
with added unknowns for `P` and for the lower problems, whose images are `φ` and `ψ`. -/
def problem (a : Fin G.arity → ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec)
    (φ : Fin P.unknowns → ℂ → Vec) (ψ : ∀ i, Fin (G.lower i).unknowns → ℂ → Vec) : DiscProblem where
  arity := G.arity
  puncture := a
  frame := F
  potential := B
  radial := P.radial
  unknowns := P.unknowns + ∑ i, (G.lower i).unknowns
  image := Fin.append φ fun j => ψ (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2

/-- The data of the problem are within `η` of those of `P` outside the half circles of radius `ρ i` about
the points `q (G.place i)`, and within `η` of those of the lower problems inside, in the coordinates
`(z - q (G.place i)) / lam i`; `X` and `Y i` are markings of these problems. -/
structure IsGlued (X : Finset ℂ) (Y : Fin m → Finset ℂ) (t η : ℝ) (q : Fin P.arity → ℝ)
    (lam ρ : Fin m → ℝ) (a : Fin G.arity → ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec)
    (φ : Fin P.unknowns → ℂ → Vec) (ψ : ∀ i, Fin (G.lower i).unknowns → ℂ → Vec) : Prop where
  strictMono : StrictMono a
  pos : ∀ i, 0 < lam i
  lam_le : ∀ i, lam i ≤ η * ρ i
  radius_le : ∀ i, ρ i ≤ η
  eq_puncture : ∀ l, G.source l ∉ Set.range G.place → q (G.source l) = a l
  upper : P.IsNearOn X {z | ∀ i, ρ i ≤ ‖z - q (G.place i)‖} t η q F B
  lower : ∀ i, (G.lower i).IsNearOn (Y i) {z | lam i * ‖z‖ ≤ ρ i} t η
    (fun l => (a (G.index i l) - q (G.place i)) / lam i) (fun s => F (q (G.place i) + lam i * s))
    fun z => lam i • B (q (G.place i) + lam i * z)
  image : ∀ j, IsNearImage η (P.image j) (φ j)
  image_lower : ∀ i l, IsNearImage η ((G.lower i).image l) fun z => ψ i l (q (G.place i) + lam i * z)

end Gluing

end DiscProblem

end KnotContact

end
