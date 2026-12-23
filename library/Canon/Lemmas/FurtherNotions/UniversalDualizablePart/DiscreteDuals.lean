import Canon.HigherCat.Duals
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.DiscreteObject
import Canon.Lemmas.HigherCat.GammaMonoidComplete

/-!
# Commutative monoids with duals

A commutative monoid is a symmetric monoidal (∞,n)-category with only identity morphisms.  An object
of it has a dual when the element has an inverse, so it has duals when it is a group, and a
symmetric monoidal functor to it from a category with duals has values in the group of the elements
with an inverse.

## Main definitions

* `FurtherNotions.monoidBar n M`: the bar construction of a commutative monoid, as a bisimplicial space.

## Main results

* `FurtherNotions.hasDuals_gammaSet_iff`: a commutative monoid has duals when it is a group.
* `FurtherNotions.existsUnique_comp_map_addUnits`: functors from categories with duals factor through
  the elements with an inverse.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.InftyNCat

namespace FurtherNotions

variable {n : ℕ}

section Lift

/-- A transformation to a diagram of sets whose values lie in a diagram of subsets factors through
it. -/
theorem existsUnique_comp_whiskerRight_discreteObject {J : Type} [SmallCategory J]
    {A : J ⥤ InftyNCat.{u} n} {S T : J ⥤ Type u} (i : S ⟶ T)
    (hi : ∀ j, Function.Injective (i.app j)) (f : A ⟶ T ⋙ discreteObject n)
    (hf : ∀ j k (x : ((A.obj j).obj.obj k) _⦋0⦌),
      ∃ s, i.app j s = ((f.app j).hom.app k).app _ x) :
    ∃! g : A ⟶ S ⋙ discreteObject n, g ≫ Functor.whiskerRight i (discreteObject n) = f := by
  have h j k Δ (x : ((A.obj j).obj.obj k).obj Δ) :
      ∃ s : S.obj j, i.app j s = ((f.app j).hom.app k).app Δ x := by
    obtain ⟨s, hs⟩ := hf j k (((A.obj j).obj.obj k).map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x)
    exact ⟨s, hs.trans (congrArg (fun t => t x) (((f.app j).hom.app k).naturality
      (SimplexCategory.const ⦋0⦌ Δ.unop 0).op))⟩
  choose g hg using h
  have ext {j : J} {s t : S.obj j} (e : i.app j s = i.app j t) : s = t := hi j e
  refine ⟨{
    app := fun j => ObjectProperty.homMk {
      app := fun k => { app := fun Δ => ↾g j k Δ, naturality := fun Δ Δ' θ => ?_ }
      naturality := fun k l θ => ?_ }
    naturality := fun j j' φ => ?_ }, ?_, ?_⟩
  · ext x
    refine ext ((hg j k Δ' _).trans ?_)
    exact (congrArg (fun t => t x) (((f.app j).hom.app k).naturality θ)).trans (hg j k Δ x).symm
  · ext Δ x
    refine ext ((hg j l Δ _).trans ?_)
    exact (congrArg (fun t => t.app Δ x) ((f.app j).hom.naturality θ)).trans (hg j k Δ x).symm
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun k => ?_))
    ext Δ x
    refine ext ((hg j' k Δ _).trans ?_)
    exact (congrArg (fun t => (t.hom.app k).app Δ x) (f.naturality φ)).trans
      ((congrArg (T.map φ) (hg j k Δ x).symm).trans
        (congrArg (fun t => t (g j k Δ x)) (i.naturality φ)).symm)
  · refine NatTrans.ext (funext fun j => ObjectProperty.hom_ext _ (NatTrans.ext ?_))
    ext k Δ x
    exact hg j k Δ x
  · rintro g' rfl
    refine NatTrans.ext (funext fun j => ObjectProperty.hom_ext _ (NatTrans.ext ?_))
    ext k Δ x
    exact ext (hg j k Δ x).symm

end Lift

section Bar

/-- The map of bar constructions of a symmetric monoidal functor. -/
abbrev barMap {A B : SegalGamma ⥤ InftyNCat.{u} n} (f : A ⟶ B) :
    (deloopingSpace (A ⋙ ObjectProperty.ι _)).cells 1 ⟶
      (deloopingSpace (B ⋙ ObjectProperty.ι _)).cells 1 :=
  Functor.curry.map (Functor.whiskerLeft (prodOpEquiv SimplexCategory).inverse
    (Functor.whiskerLeft (cellIndexFunctor 1 n.succ).op
      ((deloopingSpaceFunctor n).map (Functor.whiskerRight f (ObjectProperty.ι _)))))

variable (n) in
/-- The bar construction of a commutative monoid, as a bisimplicial space: its simplices are the
tuples of elements, and a face adds two neighbours. -/
abbrev monoidBar (M : Type u) [AddCommMonoid M] : SimplicialObject (SimplicialObject SSet.{u}) :=
  (deloopingSpace ((gammaSet.obj (AddCommMonCat.of M) ⋙ discreteObject n) ⋙
    ObjectProperty.ι _)).cells 1

variable {M : Type u} [AddCommMonoid M]

/-- An element of the monoid as a 1-morphism of the bar construction. -/
abbrev monoidBar.element (x : M) : (((monoidBar n M) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  fun _ : Fin 1 => x

/-- The tuple of elements that a simplex of the bar construction is. -/
abbrev monoidBar.entries {a : ℕ} (x : (((monoidBar n M) _⦋a⦌) _⦋0⦌) _⦋0⦌) : Fin a → M :=
  x

/-- An edge of a simplex is the sum of the entries between its end points. -/
theorem monoidBar.entries_edgeOf (ω : (((monoidBar n M) _⦋4⦌) _⦋0⦌) _⦋0⦌) (a b : Fin 5) :
    entries (edgeOf (monoidBar n M) ω a b) 0 = ∑ i : Fin 4,
      if cutIndex (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).toOrderHom i.succ = 1 then
        entries ω i else 0 :=
  rfl

/-- An element with a right adjoint in the bar construction has an inverse. -/
theorem monoidBar.isAddUnit_of_isAdjointPair {f r : (((monoidBar n M) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair (monoidBar n M) f r) : IsAddUnit (entries f 0) := by
  have key (u : HoArrow ((monoidBar n M) _⦋1⦌)) : u.src = u.tgt := by
    obtain ⟨e, rfl⟩ := HoArrow.exists_eq_ofEdge (hasConstantPaths_discrete _) u
    rfl
  obtain ⟨ω, ⟨T, T', η, -, -, -, -, -, -, -, -, -, -, -, hs, ht, -⟩, ⟨e, -, rfl, het⟩, -⟩ := h
  have h₁ := congrArg (entries · 0) (hs.symm.trans ((key η).trans ht))
  have h₂ := congrArg (entries · 0) ((key e).trans het)
  simp only [entries_edgeOf, Fin.sum_univ_four] at h₁ h₂
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos (by decide), if_pos (by decide), if_neg (by decide)] at h₁
  rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide)] at h₂
  simp only [add_zero, zero_add] at h₁ h₂
  rw [h₂]
  exact .of_add_eq_zero _ h₁.symm

instance (a : ℕ) : DecidableEq ((((monoidBar 0 (ULift.{u} ℤ)) _⦋a⦌) _⦋0⦌) _⦋0⦌) :=
  inferInstanceAs (DecidableEq (Fin a → ULift.{u} ℤ))

/-- The 4-simplex `-1`, `1`, `-1`, `1` of the bar construction of the integers. -/
def monoidBar.alternating : (((monoidBar 0 (ULift.{u} ℤ)) _⦋4⦌) _⦋0⦌) _⦋0⦌ :=
  (![⟨-1⟩, ⟨1⟩, ⟨-1⟩, ⟨1⟩] : Fin 4 → ULift.{u} ℤ)

/-- The alternating 4-simplex presents an adjunction. -/
theorem monoidBar.unitCounitCell_alternating :
    UnitCounitCell (monoidBar 0 (ULift.{u} ℤ)) alternating := by
  refine (unitCounitCell_iff_adjunctionArrows _).2 ?_
  rw [show triangleOf _ alternating.{u} 1 3 4 = triangleOf _ alternating 3 3 4 by decide +kernel,
    show triangleOf _ alternating.{u} 1 2 2 = triangleOf _ alternating 1 2 4 by decide +kernel,
    show triangleOf _ alternating.{u} 0 1 3 = triangleOf _ alternating 0 1 1 by decide +kernel,
    show triangleOf _ alternating.{u} 2 2 3 = triangleOf _ alternating 0 2 3 by decide +kernel,
    show triangleOf _ alternating.{u} 2 3 4 = triangleOf _ alternating 0 1 2 by decide +kernel]
  refine adjunctionArrows_of_faces _ _ _ _ _ _ _ _ _ _ _ _ (edgeOf _ alternating 1 1)
    (edgeOf _ alternating 2 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

variable (n) in
/-- In the bar construction of the integers `1` is left adjoint to `-1`. -/
theorem monoidBar.isAdjointPair_one_neg_one :
    AdmitsAdjoints.IsAdjointPair (monoidBar n (ULift.{u} ℤ)) (element ⟨1⟩) (element ⟨-1⟩) := by
  have h : AdmitsAdjoints.IsAdjointPair (monoidBar 0 (ULift.{u} ℤ)) (element ⟨1⟩) (element ⟨-1⟩) :=
    ⟨alternating, unitCounitCell_alternating,
      ⟨HoArrow.id (element ⟨1⟩), HoArrow.isIso_id _, rfl, by decide +kernel⟩,
      ⟨HoArrow.id (element ⟨-1⟩), HoArrow.isIso_id _, rfl, by decide +kernel⟩⟩
  exact h

/-- An element with an inverse is left adjoint to its inverse. -/
theorem monoidBar.isAdjointPair_element (x : AddUnits M) :
    AdmitsAdjoints.IsAdjointPair (monoidBar n M) (element (x : M)) (element (↑(-x) : M)) := by
  let φ : ULift.{u} ℤ →+ M := (AddUnits.coeHom M).comp
    ((zmultiplesHom (AddUnits M) x).comp AddEquiv.ulift.toAddMonoidHom)
  have h := exists_simplex_edges_map (barMap (n := n)
      (Functor.whiskerRight (gammaSet.map (AddCommMonCat.ofHom φ)) (discreteObject n)))
    (fun _ hω => UnitCounitCell.map _ hω) 1 2 2 3 _ _ (isAdjointPair_one_neg_one n)
  have h₁ : φ ⟨1⟩ = x := congrArg AddUnits.val (one_zsmul x)
  have h₂ : φ ⟨-1⟩ = ↑(-x) := congrArg AddUnits.val (neg_one_zsmul x)
  rw [← h₁, ← h₂]
  exact h

end Bar

/-- A set has adjoints, as an (∞,n)-category: its morphisms are identities. -/
theorem hasAdjoints_discreteObject (S : Type u) :
    HasAdjoints ((discreteObject n).obj S).obj := fun j _ _ f =>
  have h : AdmitsAdjoints.IsAdjointPair (((discreteObject n).obj S).obj.cells j) f f :=
    exists_simplex_edges_degenerateSimplex (((discreteObject n).obj S).obj.cells j) f
      (unitCounitCell_degenerateSimplex _) 1 2 2 3
  ⟨⟨f, h⟩, ⟨f, h⟩⟩

section Monoid

variable (n) (M : Type u) [AddCommMonoid M]

/-- A commutative monoid is a symmetric monoidal (∞,n)-category. -/
theorem isSymmetricMonoidalComplete_gammaSet : IsSymmetricMonoidalComplete
    ((gammaSet.obj (AddCommMonCat.of M) ⋙ discreteObject n) ⋙ ObjectProperty.ι _) :=
  isSymmetricMonoidalComplete_gammaConst n M

/-- A commutative monoid has duals, as a symmetric monoidal (∞,n)-category, exactly when all its
elements have an inverse. -/
theorem hasDuals_gammaSet_iff :
    HasDuals ((gammaSet.obj (AddCommMonCat.of M) ⋙ discreteObject n) ⋙ ObjectProperty.ι _) ↔
      ∀ x : M, IsAddUnit x := by
  constructor
  · intro h x
    obtain ⟨r, hr⟩ := (h.1 (monoidBar.element x)).2
    exact monoidBar.isAddUnit_of_isAdjointPair hr
  · refine fun h => ⟨fun f => ?_, hasAdjoints_discreteObject _⟩
    obtain ⟨x, hx⟩ := h (monoidBar.entries f 0)
    have hf : monoidBar.entries f = fun _ => (x : M) := funext fun i => by
      rw [Subsingleton.elim i 0, hx]
    rw [show f = monoidBar.element (x : M) from hf]
    have h' := monoidBar.isAdjointPair_element (n := n) (-x)
    rw [neg_neg] at h'
    exact ⟨⟨_, h'⟩, _, monoidBar.isAdjointPair_element x⟩

variable {n M}

/-- A symmetric monoidal functor from a category with duals to a commutative monoid factors through
the group of the elements with an inverse, in one way. -/
theorem existsUnique_comp_map_addUnits {A : SegalGamma ⥤ InftyNCat.{u} n}
    (hA : HasDuals (A ⋙ ObjectProperty.ι _))
    (f : A ⟶ gammaSet.obj (AddCommMonCat.of M) ⋙ discreteObject n) :
    ∃! g : A ⟶ gammaSet.obj (AddCommMonCat.of (AddUnits M)) ⋙ discreteObject n,
      g ≫ Functor.whiskerRight (gammaSet.map (AddCommMonCat.ofHom (AddUnits.coeHom M)))
        (discreteObject n) = f := by
  refine existsUnique_comp_whiskerRight_discreteObject _
    (fun _ _ _ h => AddUnits.val_injective.comp_left h) f fun m k x => ?_
  have h (β : Fin m) : IsAddUnit ((show Fin m → M from ((f.app m).hom.app k).app _ x) β) := by
    let θ : ((unconsFunctor n).obj ((cellIndexFunctor 1 n.succ).obj (⦋1⦌, ⦋0⦌))).2 ⟶ k.unop :=
      fun _ => SimplexCategory.const _ _ 0
    let y := ((A.map (SegalGamma.segalMorphism m β)).hom.app k).app (op ⦋0⦌) x
    obtain ⟨r, hr⟩ := (hA.1 (((A.obj (1 : ℕ)).obj.map θ.op).app (op ⦋0⦌) y)).2
    have h := monoidBar.isAddUnit_of_isAdjointPair (exists_simplex_edges_map (barMap f)
      (fun _ hω => UnitCounitCell.map _ hω) 1 2 2 3 _ _ hr)
    have e₁ := congrArg (fun t => t.app (op ⦋0⦌) y) ((f.app (1 : ℕ)).hom.naturality θ.op)
    have e₂ := congrArg (fun t => (t.hom.app k).app (op ⦋0⦌) x)
      (f.naturality (SegalGamma.segalMorphism m β))
    have e₃ := congrFun (e₁.trans (e₂.trans
      (gammaConst_map_segalMorphism (n := n) m β _ k (op ⦋0⦌)))) (0 : Fin 1)
    exact Eq.mp (congrArg IsAddUnit e₃) h
  choose s hs using h
  exact ⟨s, funext hs⟩

end Monoid

end FurtherNotions
