/-
Homotopy fixed points of the trivial action of a discrete group on the nerve of a group.
-/
import Canon.Lemmas.HigherCat.Equivariant
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Homotopy fixed points of a trivial action on the nerve of a group

A homomorphism from a discrete group `Γ` to a group `Λ` gives a map from the universal space of
`Γ` to the nerve of `Λ`, seen as a category with one object, which takes the same value on a
family of elements and on its translates. For the trivial action of `Γ` on the nerve, obtained
by restriction of scalars along the map from `Γ` to the trivial group, these maps are distinct
vertices of the homotopy fixed points, all over the only vertex of the nerve: the underlying
point map is not injective.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

open homotopyFixedPoints (universalSpace)

variable {Γ Λ : Type u} [Group Γ] [Group Λ]

/-- The map from the universal space of a discrete group to the nerve of a group, seen as a
category with one object, attached to a homomorphism `φ`: a family `x` of elements goes to the
chain whose arrow from `i` to `j` is `(φ (x j))⁻¹ * φ (x i)`. -/
def universalSpaceToNerve (φ : Γ →* Λ) :
    universalSpace (discreteSSet Γ) ⟶ nerve (SingleObj Λ) where
  app n := ↾fun x =>
    { obj := fun _ => SingleObj.star Λ
      map := fun {i j} _ =>
        ((φ (discreteSSet.toPoint (x j)))⁻¹ * φ (discreteSSet.toPoint (x i)) : Λ)
      map_id := fun i => inv_mul_cancel (φ (discreteSSet.toPoint (x i)))
      map_comp := fun {i j k} _ _ => by
        change (φ (discreteSSet.toPoint (x k)))⁻¹ * φ (discreteSSet.toPoint (x i)) =
            ((φ (discreteSSet.toPoint (x k)))⁻¹ * φ (discreteSSet.toPoint (x j))) *
              ((φ (discreteSSet.toPoint (x j)))⁻¹ * φ (discreteSSet.toPoint (x i)))
        rw [mul_assoc, mul_inv_cancel_left] }
  naturality n m θ := by
    ext x
    rfl

/-- The map attached to a homomorphism takes the same value on a family and on its translates:
it is equivariant for the trivial action of the group on the nerve. -/
theorem isModHom_universalSpaceToNerve (φ : Γ →* Λ) :
    let _ : ModObj (discreteSSet Γ) (nerve (SingleObj Λ)) :=
      Mod.scalarRestriction (toUnit (discreteSSet Γ)) (nerve (SingleObj Λ))
    IsModHom (discreteSSet Γ) (universalSpaceToNerve φ) := by
  intro _
  rw [isModHom_iff_smulApp]
  intro c g p
  change (universalSpaceToNerve φ).app c _ = (universalSpaceToNerve φ).app c p
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change ((φ (discreteSSet.toPoint g * discreteSSet.toPoint (p j)))⁻¹ *
    φ (discreteSSet.toPoint g * discreteSSet.toPoint (p i)) : Λ) =
      (φ (discreteSSet.toPoint (p j)))⁻¹ * φ (discreteSSet.toPoint (p i))
  rw [map_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Different homomorphisms give different maps from the universal space to the nerve: they
differ on an edge that starts at the unit. -/
theorem universalSpaceToNerve_injective :
    Function.Injective (universalSpaceToNerve : (Γ →* Λ) → _) := by
  intro φ ψ h
  ext g
  have e := congrArg (fun F : universalSpace (discreteSSet Γ) ⟶ nerve (SingleObj Λ) =>
    ((F.app (op ⦋1⦌) fun i => if i = 0 then discreteSSet.ofPoint _ (1 : Γ)
      else discreteSSet.ofPoint _ g).map (homOfLE (Fin.zero_le 1)) : Λ)) h
  have e' : (φ g)⁻¹ * φ 1 = (ψ g)⁻¹ * ψ 1 := e
  simpa using e'

/-- The nerve of a group has only one vertex. -/
theorem subsingleton_nerve_singleObj_zero (Λ : Type u) [Group Λ] :
    Subsingleton ((nerve (SingleObj Λ)) _⦋0⦌) :=
  ⟨fun _ _ => ComposableArrows.ext₀ rfl⟩

/-- For the trivial action of a discrete group on the nerve of a group, the homomorphisms
between the two groups give distinct vertices of the homotopy fixed points, all with the same
underlying point. -/
theorem homotopyFixedPoints.exists_injective_monoidHom_nerve (Γ Λ : Type u) [Group Γ]
    [Group Λ] :
    let _ : ModObj (discreteSSet Γ) (nerve (SingleObj Λ)) :=
      Mod.scalarRestriction (toUnit (discreteSSet Γ)) (nerve (SingleObj Λ))
    ∃ a : (Γ →* Λ) → (homotopyFixedPoints (discreteSSet Γ) (nerve (SingleObj Λ))) _⦋0⦌,
      Function.Injective a ∧ ∀ φ ψ,
        (homotopyFixedPoints.forget (discreteSSet Γ) (nerve (SingleObj Λ))).app _ (a φ) =
          (homotopyFixedPoints.forget (discreteSSet Γ) (nerve (SingleObj Λ))).app _ (a ψ) := by
  intro _
  refine ⟨fun φ => ⟨Functor.HomObj.ofNatTrans (universalSpaceToNerve φ),
    (ofNatTrans_mem_equivariantHom_iff _ _ _ _ _).2 (isModHom_universalSpaceToNerve φ)⟩,
    fun φ ψ h => universalSpaceToNerve_injective ?_,
    fun φ ψ => (subsingleton_nerve_singleObj_zero Λ).elim _ _⟩
  ext c x
  exact congrArg (fun a : (homotopyFixedPoints (discreteSSet Γ) (nerve (SingleObj Λ))) _⦋0⦌ =>
    a.1.app c (c.unop.const ⦋0⦌ 0).op x) h

/-- For the trivial action of a discrete group with more than one element on its own nerve,
the underlying point map of the homotopy fixed points is not injective on vertices. -/
theorem homotopyFixedPoints.forget_nerve_not_injective (Γ : Type u) [Group Γ] [Nontrivial Γ] :
    let _ : ModObj (discreteSSet Γ) (nerve (SingleObj Γ)) :=
      Mod.scalarRestriction (toUnit (discreteSSet Γ)) (nerve (SingleObj Γ))
    ¬ Function.Injective
      ((homotopyFixedPoints.forget (discreteSSet Γ) (nerve (SingleObj Γ))).app (op ⦋0⦌)) := by
  intro _ h
  obtain ⟨a, ha, hf⟩ := homotopyFixedPoints.exists_injective_monoidHom_nerve Γ Γ
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  exact hg (congrArg (fun φ : Γ →* Γ => φ g) (ha (h (hf (MonoidHom.id Γ) 1))))

end HigherCat
