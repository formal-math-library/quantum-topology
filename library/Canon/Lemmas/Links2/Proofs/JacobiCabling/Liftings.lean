/-
The cabling of Jacobi diagrams with rational coefficients is the general cabling.
-/
import Canon.Lemmas.FiniteTypeFoundations.Join.Cabling
import Canon.Published2.JacobiCabling.Cabling

/-!
# Cabling of Jacobi diagrams with rational coefficients

Replacing each component of a skeleton by the components over it sends a Jacobi diagram to the sum
of all its liftings, which move each leg to a component over its own. The proofs use this sum with
rational coefficients and write it as a sum over all ways of moving the legs, where a way that is no
lifting counts as zero. It is the sum of the liftings. Hence the linear maps agree, on skeletons of
intervals and free legs, where the proofs have them.

## Main results

* `Published2.Links.JacobiCabling.cableSum_eq_liftSum`: the sums agree.
* `Published2.Links.JacobiCabling.cableSpace_eq_cabling`: the linear maps agree.
* `Published2.Links.JacobiCabling.openCabling_eq_cabling`: the case of free legs.
-/

noncomputable section

namespace Published2.Links.JacobiCabling

open FiniteTypeFoundations Jacobi Published2.JacobiCabling

variable {S T : Type} [DecidableEq T] (f : T → Option S)

omit [DecidableEq T] in
/-- A leg of a Jacobi diagram is under a component exactly when that component lies over the
component of the leg. -/
theorem mem_legsUnder_iff_site (D : TangleDiagram S) (t : T) (l : D.L) :
    l ∈ legsUnder D f t ↔ f t = some (D.site l) := by
  refine ⟨fun h => eq_some_of_mem h (D.mem_legs_site l), fun h => ?_⟩
  exact mem_legsUnder.2 ⟨_, h, D.mem_legs_site l⟩

variable [Fintype T]

/-- The proofs' sum over the ways of putting the legs of a Jacobi diagram on copies of their
components, with rational coefficients, is the sum of the liftings of the diagram, for every partial
map from the new components to the old ones and all kinds of the new components. -/
theorem cableSum_eq_liftSum (ν : T → SiteKind) (D : TangleDiagram S) :
    cableSum f ν D = liftSum ℚ ν f D := by
  classical
  have h : ∀ g : D.L → T, (∀ l, l ∈ legsUnder D f (g l)) ↔ ∀ l, f (g l) = some (D.site l) :=
    fun g => forall_congr' fun l => mem_legsUnder_iff_site f D (g l) l
  unfold cableSum liftSum
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.filter fun g : D.L → T => ∀ l, l ∈ legsUnder D f (g l)))
    fun g _ hg => cableTerm_eq_zero f ν D fun hg' => hg (by simpa using (h g).2 hg')]
  rw [Finset.sum_subtype (p := fun g : D.L → T => ∀ l, l ∈ legsUnder D f (g l)) _ (by simp)]
  exact Finset.sum_congr rfl fun g _ => cableTerm_eq f ν D ((h g.1).1 g.2)

/-- The proofs' cabling of Jacobi diagrams with rational coefficients is the general one over the
rational numbers, for every partial map of skeletons that keeps the kinds of the components, when
the old components are intervals or carry free legs. -/
theorem cableSpace_eq_cabling {κ : S → SiteKind} {ν : T → SiteKind}
    (hf : ∀ t s, f t = some s → ν t = κ s)
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk) :
    cableSpace f hf hκ = cabling ℚ f hf :=
  TangleSpace.hom_ext fun D => by
    rw [cableSpace_of, cableSum_eq_liftSum, cabling, TangleSpace.lift_of]

/-- The proofs' cabling of open Jacobi diagrams is the general cabling over the rational numbers in
the case in which all components of both skeletons carry free legs. -/
theorem openCabling_eq_cabling :
    openCabling f = cabling ℚ (κ := fun _ => SiteKind.asterisk) (ν := fun _ => SiteKind.asterisk) f
      fun _ _ _ => rfl :=
  cableSpace_eq_cabling f _ _

end Published2.Links.JacobiCabling

end
