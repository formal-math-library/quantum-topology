/-
Terms of the equation over a cobordism, carried to a bundle which is the same at some times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Regular
import Canon.Lemmas.FurtherProofs.SingularCobordism.PathForm
import Canon.Lemmas.FurtherProofs.SingularCobordism.Solutions

/-!
# Carried terms of the equation over a cobordism

Two bundles over the orbifold of a cobordism are the same near the slices at the times of a set `Θ`.
A family of perturbations which only depends on the connection at these times is carried from one to
the other.  If its term is the term of an equation over the cobordism which vanishes at all other
times, then so is the carried one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.carryFamily_term_congr`: at each time the
  carried term depends on the connection at this time alone.
* `FurtherProofs.Orbifold.IsCobordism.isPathTermOf_carryFamily`: it is the term of the equation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter SingularInstanton
open FurtherProofs.InstantonKnot (component readPath readValue)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {T T' : MetricFrame I X 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Q : Family F Λ}
  {l : Λ} {r : X → ℝ × ℍ[ℝ]} {Θ : Set ℝ}

/-- **The carried term at one time** depends on the connection at this time alone, if the given one
does. -/
theorem QuaternionBundle.IsRelative.carryFamily_term_congr
    (hF : F'.IsRelative F {x | (r x).1 ∈ Θ}) (hC : IsClosed {x | (r x).1 ∈ Θ})
    (hQ : Q.IsWithin {x | (r x).1 ∈ Θ})
    (hQt : ∀ ⦃a a' : X → FormSpace⦄, F.IsConnection a → F.IsConnection a' → ∀ ⦃x⦄,
      (∀ y, (r y).1 = (r x).1 → a y = a' y) → Q.term l a x = Q.term l a' x) :
    ∀ ⦃a a' : X → FormSpace⦄, F'.IsConnection a → F'.IsConnection a' → ∀ ⦃x⦄,
      (∀ y, (r y).1 = (r x).1 → a y = a' y) → (hF.carryFamily hC hQ).term l a x =
        (hF.carryFamily hC hQ).term l a' x := by
  intro a a' ha ha' x hx
  obtain ⟨χ, hχ, h1⟩ := hF.exists_cutoff hC
  have h2 {b : X → FormSpace} (hb : F'.IsConnection b) :=
    hF.term_carryFamily hC hQ (h1 b hb) hb (fun y hy => by simp [hχ y hy]) l
  rw [h2 ha, h2 ha']
  exact hQt (h1 a ha) (h1 a' ha') fun y hy => by simp [hx y hy]

/-- **The carried term of an equation over a cobordism** is the term of this equation, if it
vanishes at the times at which the bundles differ. -/
theorem IsCobordism.isPathTermOf_carryFamily {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A A' : PairPath}
    {P : ℝ → Form → Form} (h : IsCobordism W G A R F r) (hF : F'.IsRelative F {x | (r x).1 ∈ Θ})
    (hC : IsClosed {x | (r x).1 ∈ Θ}) (hQ : Q.IsWithin {x | (r x).1 ∈ Θ})
    (hA : ∀ t ∈ Θ, ∀ x ∈ W t, ∀ μ, component A' μ t x = component A μ t x)
    (hP : ∀ t ∉ Θ, ∀ B, P t B = 0) (hQP : IsPathTermOf F W R A r P (Q.term l)) :
    IsPathTermOf F' W R A' r P ((hF.carryFamily hC hQ).term l) := by
  classical
  intro A₁ a ha h1 x hx
  obtain ⟨χ, hχ, h2⟩ := hF.exists_cutoff hC
  set b : X → FormSpace := fun y => χ y • a y
  have hb : ∀ y, (r y).1 ∈ Θ → b y = a y := fun y hy => by simp [b, hχ y hy]
  rw [hF.term_carryFamily hC hQ (h2 a ha) ha hb l]
  -- the path of the connection, chosen at each time
  let A₂ : PairPath := fun t => if t ∈ Θ then A₁ t else (A + ofPath W R r b) t
  have h3 {u : PairPath} {t : ℝ} (hu : A₂ t = u t) (ν : Fin 4) (q : ℍ[ℝ]) :
      component (A₂ - A) ν t q = component u ν t q - component A ν t q := by
    refine ν.cases ?_ fun k => ?_ <;> simp [component, hu]
  have h4 {u v : PairPath} {y : X} (huv : ∀ ν,
      component u ν (r y).1 (r y).2 = component v ν (r y).1 (r y).2) :
      readPath R r u y = readPath R r v y := by simp [readPath, huv]
  refine (hQP A₂ b (h2 a ha) (fun y hy => ?_) x hx).trans ?_
  · by_cases hy' : (r y).1 ∈ Θ
    · refine (hb y hy').trans ((h1 y hy).trans (h4 fun ν => ?_))
      rw [h3 (if_pos hy'), ← hA _ hy' _ hy ν]
      refine ν.cases ?_ fun k => ?_ <;> rfl
    · refine (h.eq_readPath_ofPath b y hy).trans (h4 fun ν => ?_)
      rw [h3 (if_neg hy')]
      refine ν.cases ?_ fun k => ?_ <;> rfl
  · have h3 : P (r x).1 (A₂ (r x).1).2 = P (r x).1 (A₁ (r x).1).2 := by
      by_cases hx' : (r x).1 ∈ Θ
      · rw [show A₂ (r x).1 = A₁ (r x).1 from if_pos hx']
      · rw [hP _ hx', hP _ hx']
    simp only [readValue, h3]

end FurtherProofs.Orbifold
