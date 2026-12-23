/-
The series of open Jacobi diagrams with coloured legs.
-/
import Canon.Lemmas.Links2.Proofs.GradedCompletion.Completions
import Canon.Lemmas.Links2.Proofs.Jacobi.Degree
import Canon.Lemmas.Links2.Proofs.Jacobi.Stack
import Canon.Lemmas.Links2.Proofs.Jacobi.Wheeling
import Canon.Other.Proofs.FiniteType.Wheeling.WheelsElement
import Canon.Published2.OpenJacobi.ColouredSeries
import Canon.Published2.WheelsLogarithm

/-!
# Series of open Jacobi diagrams with coloured legs

The series of the open diagrams, with legs of any set of colours, form an algebra for the disjoint
union.  The algebra of the proofs, `Canon.FiniteType.OpenJacobiSeries`, is the official one,
`Published2.OpenJacobi.ColouredSeries`, over every commutative ring.  For one colour, over a field
of characteristic zero, the isomorphism takes the series `∑ b_n w_n` of wheels, weighted by the
modified Bernoulli numbers, to the official series, and its exponential `Ω` to the official wheels
element.

## Main statements

* `Published2.Links.Jacobi.colouredSpaceEquiv`: the isomorphism of the algebras of diagrams.
* `Published2.Links.Jacobi.colouredSeriesEquiv`: the isomorphism of the algebras of series, with
  `colouredSeriesEquiv_component`.
* `Published2.Links.Jacobi.colouredSeriesEquiv_wheelsLogSeries`: the series of wheels.
* `Published2.Links.Jacobi.colouredSeriesEquiv_wheelsElement`: the wheels element.
-/

noncomputable section

open Function Jacobi Jacobi.TangleSpace Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

variable (R : Type*) [CommRing R] (C : Type)

/-- The sites of open diagrams with coloured legs are the colours. -/
def colourSites : C ≃ (Skeleton.strands 0).Component ⊕ C :=
  (Equiv.emptySum _ C).symm

/-- Naming the sites in another way keeps the products of diagrams on strands. -/
theorem embedSites_stack {S T : Type} {κT : T → SiteKind} {κ : S → SiteKind} {e : T → S}
    {r : S → Option T} (h : IsPartialInv e r) (hκ : ∀ t, κ (e t) = κT t)
    (hT : ∀ t, κT t = .interval ∨ κT t = .asterisk) (hS : ∀ s, κ s = .interval ∨ κ s = .asterisk)
    (x y : TangleSpace R κT) :
    embedSites R κT κ h hκ (stack R κT hT x y) =
      stack R κ hS (embedSites R κT κ h hκ x) (embedSites R κT κ h hκ y) := by
  have : Fact (∀ t, κT t = SiteKind.interval ∨ κT t = SiteKind.asterisk) := ⟨hT⟩
  have : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk) := ⟨hS⟩
  exact embedSites_mul R κT κ h hκ x y

/-- The linear isomorphism of the spaces of open diagrams with coloured legs. -/
def colouredSpaceLinearEquiv :
    StarredSpace R (Skeleton.strands 0) C ≃ₗ[R] OpenJacobi.ColouredSpace R C :=
  spaceEquiv R (colourSites C) fun _ => rfl

theorem colouredSpaceLinearEquiv_mul (a b : StarredSpace R (Skeleton.strands 0) C) :
    colouredSpaceLinearEquiv R C (a * b) =
      colouredSpaceLinearEquiv R C a * colouredSpaceLinearEquiv R C b := by
  refine (embedSites_bijective R _ (kinds (Skeleton.strands 0) C false) (fun _ => rfl)
    (isPartialInv_equiv (colourSites C)) (Equiv.surjective _)).1 ?_
  rw [mul_comm (colouredSpaceLinearEquiv R C a)]
  refine (embedSites_spaceEquiv R _ _ _).trans <|
    (JacobiStack.tangleSpaceEquiv_stackProduct R a b).trans <| Eq.trans ?_
      (embedSites_stack R _ _ (fun _ => .inr rfl) JacobiStack.kinds_strands _ _).symm
  exact congrArg₂ (fun x y => stack R _ JacobiStack.kinds_strands x y)
    (embedSites_spaceEquiv R _ _ b).symm (embedSites_spaceEquiv R _ _ a).symm

/-- The isomorphism of the algebras of open diagrams with coloured legs. -/
def colouredSpaceEquiv :
    StarredSpace R (Skeleton.strands 0) C ≃ₐ[R] OpenJacobi.ColouredSpace R C :=
  AlgEquiv.ofLinearEquiv (colouredSpaceLinearEquiv R C) (by
    obtain ⟨x, hx⟩ := (colouredSpaceLinearEquiv R C).surjective 1
    rw [← mul_one (colouredSpaceLinearEquiv R C 1), ← hx, ← colouredSpaceLinearEquiv_mul, one_mul])
    (colouredSpaceLinearEquiv_mul R C)

/-- A class of diagrams has degree `n` in the proofs exactly if it has officially. -/
theorem colouredSpaceEquiv_mem_degreePart_iff (n : ℕ) (x : StarredSpace R (Skeleton.strands 0) C) :
    colouredSpaceEquiv R C x ∈ OpenJacobi.ColouredSpace.degreePart R C n ↔
      x ∈ JacobiModule.degreePart R (fun D : JacobiDiagram (Skeleton.strands 0) C =>
        D.HasNoClosedComponent) n := by
  have key : (JacobiModule.degreePart R (fun D : JacobiDiagram (Skeleton.strands 0) C =>
      D.HasNoClosedComponent) n).map (colouredSpaceLinearEquiv R C).toLinearMap =
        OpenJacobi.ColouredSpace.degreePart R C n := by
    rw [JacobiModule.degreePart, Submodule.map_span]
    refine congrArg (Submodule.span R) (Set.ext fun v => ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨D, h, rfl, rfl⟩, rfl⟩
      obtain ⟨T, ⟨m⟩⟩ := exists_matching_embedSites (colourSites C) D h
      exact ⟨T, m.degree_eq, spaceEquiv_mk R _ m h⟩
    · rintro ⟨T, rfl, rfl⟩
      obtain ⟨D, ⟨m⟩⟩ := exists_matching (T.embedSites (isPartialInv_equiv (colourSites C)))
      exact ⟨_, ⟨D, m.hasNoClosedComponent, m.degree_eq.symm, rfl⟩, spaceEquiv_mk R _ m _⟩
  rw [← key]
  exact (colouredSpaceLinearEquiv R C).injective.mem_set_image

/-- **The algebras of series of open diagrams with coloured legs are isomorphic.** -/
def colouredSeriesEquiv : OpenJacobiSeries R C ≃ₐ[R] OpenJacobi.ColouredSeries R C :=
  Completion.equiv (colouredSpaceEquiv R C) (colouredSpaceEquiv_mem_degreePart_iff R C)

/-- The isomorphism of series acts on each term. -/
theorem colouredSeriesEquiv_component (n : ℕ) (x : OpenJacobiSeries R C) :
    GradedCompletion.component _ n (colouredSeriesEquiv R C x) =
      colouredSpaceEquiv R C (Canon.GradedCompletion.component n x) :=
  Completion.component_equiv n x

variable (k : Type*) [Field k] [CharZero k]

/-- **The series of wheels agree**: `∑ b_n w_n` is the official logarithm of the wheels element. -/
theorem colouredSeriesEquiv_wheelsLogSeries :
    colouredSeriesEquiv k Unit (wheelsLogSeries k) = WheelsLogarithm.series k := by
  refine GradedCompletion.ext fun n => (colouredSeriesEquiv_component k Unit n _).trans ?_
  have h : colouredSpaceLinearEquiv k Unit
      (JacobiModule.mk (wheel n) (hasNoClosedComponent_wheel n)) = Jacobi.wheel k n :=
    spaceEquiv_mk k _ (matchingWheel n) _
  rw [wheelsLogSeries, Canon.GradedCompletion.component_mk]
  refine (map_smul (colouredSpaceLinearEquiv k Unit) _ _).trans ?_
  rw [h, DufloOperator.modifiedBernoulli_eq]
  exact (PowerSeries.coeff_mk n fun m => algebraMap ℚ k (_root_.modifiedBernoulli m) •
    (Jacobi.wheel k m : OpenJacobi.ColouredSpace k Unit)).symm

/-- The wheels elements `Ω` agree. -/
theorem colouredSeriesEquiv_wheelsElement :
    colouredSeriesEquiv k Unit (Canon.FiniteType.wheelsElement k) = Jacobi.wheelsElement k := by
  refine (Completion.equiv_exp _ (component_zero_wheelsLogSeries k)).trans ?_
  exact congrArg GradedCompletion.exp (colouredSeriesEquiv_wheelsLogSeries k)

end Published2.Links.Jacobi
