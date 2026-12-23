import Canon.HigherCat.SegalSpace
import Canon.HigherCat.ZeroTruncated
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HybridHom
import Canon.Lemmas.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.StrictSegalGlue
import Canon.Lemmas.HigherCat.ToComponents

/-!
# Segal spaces with one object and a set of arrows

In a Segal space whose space of objects is weakly contractible and whose space of arrows is
homotopically discrete, every level is homotopically discrete, and the path components of the
levels form a strict Segal set with one vertex.

## Main results

* `HigherCat.isWeakEquivalence_toComponentsSSet_app_of_isSegalSpace`: all levels are sets up
  to homotopy.
* `HigherCat.isStrictSegal_components_of_isSegalSpace`: their components form a strict Segal
  set.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- A simplicial set weakly equivalent to a discrete one is weakly equivalent to the discrete
simplicial set of its path components. -/
theorem isWeakEquivalence_toComponentsSSet_app_of_discrete {K : SSet.{u}} {S : Type u}
    {φ : K ⟶ discrete.obj S} (hφ : IsWeakEquivalence φ) :
    IsWeakEquivalence (toComponentsSSet.app K) :=
  (isWeakEquivalence_toComponents_iff_exists K).2 ⟨S, φ, hφ⟩

variable (Y : SimplicialObject SSet.{u})

/-- The set of path components of each level of a simplicial space, as a simplicial set. -/
abbrev componentsSet : SSet.{u} :=
  Y ⋙ SSet.π₀Functor

variable {Y}

/-- Over a contractible space of objects a level is the product of a shorter one and the
arrows, up to weak homotopy equivalence, so also on sets of components when these are
homotopically discrete. -/
theorem isWeakEquivalence_segal_components (hY : IsSegalSpace Y)
    (h0 : IsWeakEquivalence (toUnit (Y _⦋0⦌))) {m : ℕ}
    (hm : IsWeakEquivalence (toComponentsSSet.app (Y _⦋m⦌)))
    (h1 : IsWeakEquivalence (toComponentsSSet.app (Y _⦋1⦌))) :
    IsWeakEquivalence
      (lift (Y.map (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).op)
          (Y.map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).op) ≫
        (toComponentsSSet.app _ ⊗ₘ toComponentsSSet.app _) ≫
          (discreteTensorIso (SSet.π₀ (Y _⦋m⦌)) (SSet.π₀ (Y _⦋1⦌))).hom) := by
  have := hY.1 0
  have := hY.1 1
  have := hY.1 m
  have : SSet.KanComplex (componentsSSet.obj (Y _⦋1⦌)) := discrete_kanComplex _
  have : SSet.KanComplex (componentsSSet.obj (Y _⦋m⦌)) := discrete_kanComplex _
  exact ((isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit h0
    (hY.2 m 1))).comp ((isWeakEquivalence_tensorHom_of_kanComplex
      (X₁ := Y _⦋m⦌) (X₂ := Y _⦋1⦌) hm h1).comp
      (@isWeakEquivalence_of_isIso _ _ _ (discreteTensorIso _ _).isIso_hom))

/-- In a Segal space with a contractible space of objects and a homotopically discrete space of
arrows every level is homotopically discrete. -/
theorem isWeakEquivalence_toComponentsSSet_app_of_isSegalSpace (hY : IsSegalSpace Y)
    (h0 : IsWeakEquivalence (toUnit (Y _⦋0⦌)))
    (h1 : IsWeakEquivalence (toComponentsSSet.app (Y _⦋1⦌))) :
    ∀ m : ℕ, IsWeakEquivalence (toComponentsSSet.app (Y _⦋m⦌))
  | 0 => by
    refine isWeakEquivalence_toComponentsSSet_app_of_discrete
      (φ := discreteHomEquiv.symm fun _ => PUnit.unit.{u + 1}) ?_
    refine IsWeakEquivalence.of_comp_right
      ((isWeakEquivalence_toUnit_discrete_iff PUnit.{u + 1}).2 ⟨inferInstance⟩) ?_
    rw [toUnit_unique (_ ≫ toUnit _) (toUnit (Y _⦋0⦌))]
    exact h0
  | m + 1 => isWeakEquivalence_toComponentsSSet_app_of_discrete
      (isWeakEquivalence_segal_components hY h0
        (isWeakEquivalence_toComponentsSSet_app_of_isSegalSpace hY h0 h1 m) h1)

/-- The components of a weakly contractible space of objects form one point. -/
theorem existsUnique_components_zero (h0 : IsWeakEquivalence (toUnit (Y _⦋0⦌))) :
    ∃! _x : (componentsSet Y) _⦋0⦌, True := by
  have hb := bijective_discreteHomEquiv
    (f := discreteHomEquiv.symm fun _ : SSet.π₀ (Y _⦋0⦌) => PUnit.unit.{u + 1}) (by
      refine IsWeakEquivalence.of_comp_right
        ((isWeakEquivalence_toUnit_discrete_iff PUnit.{u + 1}).2 ⟨inferInstance⟩) ?_
      rw [toUnit_unique (_ ≫ toUnit _) (toUnit (Y _⦋0⦌))]
      exact h0)
  obtain ⟨x, -⟩ := hb.2 PUnit.unit
  exact ⟨x, trivial, fun y _ => hb.1 (Subsingleton.elim _ _)⟩

/-- The components of a Segal space with a contractible space of objects and a homotopically
discrete space of arrows form a strict Segal set. -/
theorem isStrictSegal_components_of_isSegalSpace (hY : IsSegalSpace Y)
    (h0 : IsWeakEquivalence (toUnit (Y _⦋0⦌)))
    (h1 : IsWeakEquivalence (toComponentsSSet.app (Y _⦋1⦌))) :
    (componentsSet Y).IsStrictSegal := by
  refine isStrictSegal_of_existsUnique_glue fun m y z _ => ?_
  have hb := bijective_discreteHomEquiv (isWeakEquivalence_segal_components hY h0
    (isWeakEquivalence_toComponentsSSet_app_of_isSegalSpace hY h0 h1 m) h1)
  obtain ⟨x, hx, hu⟩ := hb.existsUnique (y, z)
  have key : ∀ c : SSet.π₀ (Y _⦋m + 1⦌), discreteHomEquiv
      (lift (Y.map (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).op)
          (Y.map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).op) ≫
        (toComponentsSSet.app _ ⊗ₘ toComponentsSSet.app _) ≫
          (discreteTensorIso (SSet.π₀ (Y _⦋m⦌)) (SSet.π₀ (Y _⦋1⦌))).hom) c =
      (SSet.mapπ₀ (Y.map (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).op) c,
        SSet.mapπ₀ (Y.map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).op) c) := by
    intro c
    induction c with | _ w
    exact Prod.ext (toComponentsSSet_app_app _ _) (toComponentsSSet_app_app _ _)
  refine ⟨x, ?_, fun x' hx' => hu x' ((key x').trans (Prod.ext hx'.1 hx'.2))⟩
  have hx2 := (key x).symm.trans hx
  exact ⟨congrArg Prod.fst hx2, congrArg Prod.snd hx2⟩

end HigherCat
