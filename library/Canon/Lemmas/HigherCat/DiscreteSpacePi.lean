import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.NerveDwyerKan
import Canon.Lemmas.HigherCat.TerminalLevels
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Products of simplicial sets with discrete levels and the diagonal of a codiscrete nerve

The functor `discreteSpace`, which regards a simplicial set as a 1-uple simplicial space with
discrete levels, preserves products. For the nerve of a codiscrete category on a nonempty type,
a contractible groupoid, the diagonal map into a finite power is therefore a Dwyer–Kan
equivalence of 1-uple simplicial spaces, although on the spaces of objects it is the diagonal
map of a set, which is not a weak homotopy equivalence when the type has two elements and the
power is not the first one.

## Main results

* `HigherCat.isIso_piComparison_discreteSpace`: `discreteSpace` preserves finite products.
* `HigherCat.isDwyerKanEquivalence_discreteSpace_map_pi_lift_id`: the diagonal of the nerve of
  a codiscrete category on a nonempty type into a finite power is a Dwyer–Kan equivalence.
* `HigherCat.not_isWeakEquivalence_app_discreteSpace_nerve_codiscrete_bool`: a map from the
  nerve of the codiscrete category on two points to a space with one object is no weak homotopy
  equivalence on the spaces of objects.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

open NUpleSimplicialSpace

/-- The functor that regards a simplicial set as a 1-uple simplicial space with discrete levels
preserves products. -/
theorem preservesLimitsOfShape_discrete_discreteSpace (ι : Type) :
    PreservesLimitsOfShape (Discrete ι) discreteSpace.{u} := by
  have h₁ : PreservesLimitsOfShape (Discrete ι) discrete.{u} :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete ι)
      (Functor.const SimplexCategoryᵒᵖ : Type u ⥤ _))
  have h₂ : PreservesLimitsOfShape (Discrete ι)
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Type u) SSet.{u}).obj discrete.{u}) :=
    inferInstance
  have h₃ : PreservesLimitsOfShape (Discrete ι) ofSimplicial.{u} :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete ι)
      ((Functor.whiskeringLeft _ _ SSet.{u}).obj
        (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op))
  exact inferInstanceAs (PreservesLimitsOfShape (Discrete ι)
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Type u) SSet.{u}).obj discrete.{u} ⋙
      ofSimplicial.{u}))

/-- Between two vertices of the nerve of a codiscrete category there is exactly one edge. -/
theorem nonempty_unique_edge_nerve_codiscrete (T : Type u) (a b : (nerve (Codiscrete T)) _⦋0⦌) :
    Nonempty (Unique ((nerve (Codiscrete T)).Edge a b)) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective b
  exact ⟨nerve.homEquiv.unique⟩

/-- Between two vertices of a finite power of the nerve of a codiscrete category there is at
most one edge: an edge is determined by its components. -/
theorem subsingleton_edge_pi_nerve_codiscrete (T : Type u) (m : ℕ)
    (a b : (∏ᶜ fun _ : Fin m => nerve (Codiscrete T)) _⦋0⦌) :
    Subsingleton ((∏ᶜ fun _ : Fin m => nerve (Codiscrete T)).Edge a b) := by
  refine ⟨fun e e' => SSet.Edge.ext (InfinityCat.pi_obj_ext _ _ _ fun β => ?_)⟩
  obtain ⟨u⟩ := nonempty_unique_edge_nerve_codiscrete T
    ((Pi.π (fun _ : Fin m => nerve (Codiscrete T)) β).app _ a)
    ((Pi.π (fun _ : Fin m => nerve (Codiscrete T)) β).app _ b)
  exact congrArg SSet.Edge.edge
    ((u.uniq (e.map (Pi.π _ β))).trans (u.uniq (e'.map (Pi.π _ β))).symm)

/-- The map to a finite power of the nerve of a codiscrete category given by the nerve of the
codiscrete category of tuples: its component at `β` is induced by the function taking the
entry at `β`. -/
noncomputable def tupleNerveToPi (T : Type u) (m : ℕ) :
    nerve (Codiscrete (Fin m → T)) ⟶ ∏ᶜ fun _ : Fin m => nerve (Codiscrete T) :=
  Pi.lift fun β => nerveMap (Codiscrete.functorOfFun fun s : Fin m → T => s β)

/-- The component at `β` of the image of the vertex of a tuple is the vertex of its entry at
`β`. -/
theorem pi_π_app_tupleNerveToPi_app (T : Type u) (m : ℕ) (s : Fin m → T) (β : Fin m) :
    (Pi.π (fun _ : Fin m => nerve (Codiscrete T)) β).app (op ⦋0⦌)
        ((tupleNerveToPi T m).app (op ⦋0⦌) (nerveEquiv.symm (Codiscrete.mk s))) =
      nerveEquiv.symm (Codiscrete.mk (s β)) := by
  have h := congrArg (fun φ : nerve (Codiscrete (Fin m → T)) ⟶ nerve (Codiscrete T) =>
    φ.app (op ⦋0⦌) (nerveEquiv.symm (Codiscrete.mk s)))
    (Pi.lift_π (fun β => nerveMap (Codiscrete.functorOfFun fun s : Fin m → T => s β)) β)
  exact h.trans (nerveMap_app_nerveEquiv_symm _ _)

/-- Every vertex of a finite power of the nerve of a codiscrete category is the image of the
vertex of a tuple. -/
theorem exists_tupleNerveToPi_app_eq (T : Type u) (m : ℕ)
    (y : (∏ᶜ fun _ : Fin m => nerve (Codiscrete T)) _⦋0⦌) :
    ∃ s : Fin m → T, (tupleNerveToPi T m).app (op ⦋0⦌) (nerveEquiv.symm (Codiscrete.mk s)) = y := by
  refine ⟨fun β => (nerveEquiv ((Pi.π (fun _ : Fin m => nerve (Codiscrete T)) β).app _ y)).as,
    InfinityCat.pi_obj_ext _ _ _ fun β => ?_⟩
  rw [pi_π_app_tupleNerveToPi_app]
  exact nerveEquiv.symm_apply_apply _

/-- The diagonal map from the nerve of a codiscrete category on a nonempty type to a finite
power of it, with discrete levels, is a Dwyer–Kan equivalence of 1-uple simplicial spaces: any
two objects of the power are equivalent, and between any two objects of either there is exactly
one arrow. -/
theorem isDwyerKanEquivalence_discreteSpace_map_pi_lift_id (T : Type u) [Nonempty T] (m : ℕ) :
    IsDwyerKanEquivalence (discreteSpace.map
      (Pi.lift fun _ : Fin m => 𝟙 (nerve (Codiscrete T)))) := by
  have ess : ∀ y : (∏ᶜ fun _ : Fin m => nerve (Codiscrete T)) _⦋0⦌,
      ∃ x : (nerve (Codiscrete T)) _⦋0⦌,
        IsEquivalentObj (discreteSpace.obj (∏ᶜ fun _ : Fin m => nerve (Codiscrete T)))
          ((Pi.lift fun _ : Fin m => 𝟙 (nerve (Codiscrete T))).app (op ⦋0⦌) x) y := fun y => by
    obtain ⟨s, rfl⟩ := exists_tupleNerveToPi_app_eq T m y
    obtain ⟨t⟩ := ‹Nonempty T›
    refine ⟨nerveEquiv.symm (Codiscrete.mk t), ?_⟩
    have e : (Pi.lift fun _ : Fin m => 𝟙 (nerve (Codiscrete T))).app (op ⦋0⦌)
        (nerveEquiv.symm (Codiscrete.mk t)) =
        (tupleNerveToPi T m).app (op ⦋0⦌) (nerveEquiv.symm (Codiscrete.mk fun _ => t)) := by
      refine InfinityCat.pi_obj_ext _ _ _ fun β => ?_
      rw [pi_π_app_tupleNerveToPi_app]
      exact congrArg (fun φ : nerve (Codiscrete T) ⟶ nerve (Codiscrete T) =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm (Codiscrete.mk t)))
        (Pi.lift_π (fun _ : Fin m => 𝟙 (nerve (Codiscrete T))) β)
    rw [e]
    exact isEquivalentObj_objMap (discreteSpace.map (tupleNerveToPi T m))
      (discreteSpace.isEquivalentObj_nerve_of_iso
        (default : Codiscrete.mk (fun _ : Fin m => t) ≅ Codiscrete.mk s))
  have key : ∀ x x' : (nerve (Codiscrete T)) _⦋0⦌,
      IsDwyerKanEquivalence (homSpaceMap (discreteSpace.map
        (Pi.lift fun _ : Fin m => 𝟙 (nerve (Codiscrete T)))) x x') := fun x x' => by
    obtain ⟨u⟩ := nonempty_unique_edge_nerve_codiscrete T x x'
    have hs := subsingleton_edge_pi_nerve_codiscrete T m
      ((Pi.lift fun _ : Fin m => 𝟙 (nerve (Codiscrete T))).app _ x)
      ((Pi.lift fun _ : Fin m => 𝟙 (nerve (Codiscrete T))).app _ x')
    exact (discreteSpace.isWeakEquivalence_homSpaceMap_iff x x'
      (Pi.lift fun _ : Fin m => 𝟙 (nerve (Codiscrete T)))).2
      ⟨fun a b _ => (u.uniq a).trans (u.uniq b).symm, fun d => ⟨u.default, hs.elim _ _⟩⟩
  exact ⟨ess, key⟩

/-- The comparison map from the 1-uple simplicial space with discrete levels of a finite product
of simplicial sets to the product of those of the factors is an isomorphism. -/
theorem isIso_piComparison_discreteSpace {m : ℕ} (K : Fin m → SSet.{u}) :
    IsIso (piComparison discreteSpace.{u} K) := by
  have := preservesLimitsOfShape_discrete_discreteSpace.{u} (Fin m)
  infer_instance

/-- The diagonal map of a simplicial set with discrete levels into a finite power is the
diagonal map of the simplicial set, followed by the comparison map to the power. -/
theorem pi_lift_id_discreteSpace_obj (K : SSet.{u}) (m : ℕ) :
    (Pi.lift fun _ : Fin m => 𝟙 (discreteSpace.obj K)) =
      discreteSpace.map (Pi.lift fun _ : Fin m => 𝟙 K) ≫
        piComparison discreteSpace.{u} fun _ : Fin m => K := by
  refine Pi.hom_ext _ _ fun β => ?_
  rw [Pi.lift_π, Category.assoc, piComparison_comp_π, ← Functor.map_comp, Pi.lift_π,
    CategoryTheory.Functor.map_id]

/-- The levels of the empty product of uple simplicial spaces are terminal simplicial sets. -/
noncomputable def isTerminalPiFinZeroObj {n : ℕ} (X : Fin 0 → NUpleSimplicialSpace.{u} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : IsTerminal ((∏ᶜ X).obj k) :=
  IsTerminal.ofIso (IsTerminal.ofUniqueHom (fun _ => Pi.lift fun i : Fin 0 => i.elim0)
    fun _ _ => Pi.hom_ext _ _ fun i : Fin 0 => i.elim0) (piObjIso X k).symm

/-- No map from the nerve, with discrete levels, of the category with two objects and exactly
one arrow between any two of them to a 1-uple simplicial space whose space of objects is a
terminal simplicial set is a weak homotopy equivalence on the spaces of objects: it sends two
points to one. -/
theorem not_isWeakEquivalence_app_discreteSpace_nerve_codiscrete_bool
    {Y : NUpleSimplicialSpace.{0} 1} (hY : IsTerminal (Y.obj (op (zeroIndex 1))))
    (g : discreteSpace.obj (nerve (Codiscrete Bool)) ⟶ Y) :
    ¬ IsWeakEquivalence (g.app (op (zeroIndex 1))) := by
  intro h
  have hb := (IsWeakEquivalence.bijective_mapπ₀ h).1
  have hsub := subsingleton_vertices_of_isTerminal hY
  have h₁ : SSet.π₀.mk (X := discrete.obj ((nerve (Codiscrete Bool)) _⦋0⦌))
      (nerveEquiv.symm ⟨true⟩) = SSet.π₀.mk (nerveEquiv.symm ⟨false⟩) :=
    hb ((SSet.mapπ₀_mk _ _).trans ((congrArg SSet.π₀.mk (hsub.elim _ _)).trans
      (SSet.mapπ₀_mk _ _).symm))
  have h₂ : (nerveEquiv.symm ⟨true⟩ : (nerve (Codiscrete Bool)) _⦋0⦌) = nerveEquiv.symm ⟨false⟩ :=
    (π₀DiscreteEquiv_mk _).symm.trans ((congrArg (π₀DiscreteEquiv _) h₁).trans
      (π₀DiscreteEquiv_mk _))
  exact Bool.noConfusion (congrArg Codiscrete.as (nerveEquiv.symm.injective h₂))

end HigherCat
