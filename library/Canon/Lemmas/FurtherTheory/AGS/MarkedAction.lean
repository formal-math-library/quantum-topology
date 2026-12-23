import Canon.Lemmas.FurtherTheory.AGS.HandleAction
import Canon.Lemmas.FurtherTheory.AGS.MarkedExtension
import Canon.Lemmas.FurtherTheory.AGS.MarkedTransfer
import Canon.Lemmas.TensorCat.LocallyFinite

/-!
# The action on the loop algebra of a surface with marked points

Over a modular category the automorphisms of the free group on the loops that fix the element around
the cilium and permute the loops around the marked points up to conjugation act on the loop algebra,
in exactly one way, by the monodromies of the images of the loops.

## Main results

* `FurtherTheory.AGS.existsUnique_monodromyAction`: the action.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory
open _root_.AGS (graphAlgebra graphPattern)

namespace FurtherTheory.AGS

/-- The element around the cilium runs around the handles and then around all marked points. -/
theorem eq_partialBoundary {g : ℕ} {R : ∀ m, FreeGroup (Fin (2 * g + m))}
    (h₀ : R 0 = DefectTQFT.AGS.boundaryWord g)
    (h₁ : ∀ m, R (m + 1) = FreeGroup.map Fin.castSucc (R m) * .of (Fin.last (2 * g + m))) (m : ℕ) :
    R m = partialBoundary g m (Fin.last m) := by
  rw [partialBoundary_last]
  induction m with
  | zero => rw [h₀, List.ofFn_zero, List.prod_nil, mul_one]; exact (FreeGroup.map.id _).symm
  | succ m ih =>
    rw [h₁, ih, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      map_mul, FreeGroup.map.comp, map_list_prod, List.map_ofFn, ← mul_assoc]
    simp only [Function.comp_def, FreeGroup.map.of]
    rfl

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- **The action on the loop algebra.**  Let `R m` be the element around the cilium of the standard
graph of genus `g` with `m` marked points.  Over a modular category a group of automorphisms of the
free group on the loops that fix `R m` and permute the loops around the marked points up to
conjugation acts on the loop algebra in exactly one way such that `ρ` carries the monodromy of every
element `w` to that of `ρ w`. -/
theorem existsUnique_monodromyAction {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsModular k θ)
    (F : CoendAlgebra C) {g m : ℕ} {R : ∀ m, FreeGroup (Fin (2 * g + m))}
    (h₀ : R 0 = DefectTQFT.AGS.boundaryWord g)
    (h₁ : ∀ m, R (m + 1) = FreeGroup.map Fin.castSucc (R m) * .of (Fin.last (2 * g + m)))
    {G : Subgroup (MulAut (FreeGroup (Fin (2 * g + m))))}
    (hG : ∀ ρ ∈ G, ρ (R m) = R m ∧ ∃ σ : Equiv.Perm (Fin m), ∀ j,
      IsConj (ρ (.of (Fin.natAdd (2 * g) j))) (.of (Fin.natAdd (2 * g) (σ j)))) :
    ∃! Φ : G →* Aut (graphAlgebra F g m), ∀ ρ : G,
      IsMonodromyEndomorphism θ (graphPattern g m) F ρ.1.toMonoidHom (Φ ρ).hom := by
  have := hθ.1.1
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨Φ, hΦ⟩ := exists_monodromyAction (θ := θ) (P := graphPattern g m) (F := F) (G := G)
    fun ρ hρ => by
      obtain ⟨σ, hσ, hD⟩ := mem_extendable (eq_partialBoundary h₀ h₁ m ▸ (hG ρ hρ).1)
        (hG ρ hρ).2.choose_spec
      obtain ⟨φ, hφ⟩ := exists_monodromyEndomorphism_unmarked hθ F hD
      exact exists_monodromyEndomorphism_of_extension (σ := σ.toMonoidHom) hσ hφ
  exact ⟨Φ, hΦ, fun Ψ hΨ => MonoidHom.ext fun ρ => Iso.ext ((hΨ ρ).unique (hΦ ρ))⟩

end FurtherTheory.AGS
