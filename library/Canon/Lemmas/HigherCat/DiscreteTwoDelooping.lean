import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.EckmannHilton
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.HybridDiscrete

/-!
# 2-fold deloopings with discrete levels

A 2-fold delooping with discrete levels is a bisimplicial set whose rows and columns are strict
Segal with a single vertex, so by the Eckmann–Hilton argument a monoid whose nerve is its first
direction over the edge in the second is commutative.

## Main result

* `HigherCat.mul_comm_of_isNUpleSegal_discrete`.
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory

namespace HigherCat

/-- If the first direction of a bisimplicial set whose discrete simplicial space is Segal in both
directions and has one point at a first `0`, is the nerve of a monoid over the edge in the second
direction, then the monoid is commutative. -/
theorem mul_comm_of_isNUpleSegal_discrete {M : Type u} [Monoid M]
    {D : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u}
    (hseg : IsNUpleSegal (D ⋙ discrete : NUpleSimplicialSpace.{u} 2))
    (hfr : ∀ (i : Fin 2) (x : Fin 2 → SimplexCategory), (∀ j, j < i → x j = ⦋1⦌) →
      x i = ⦋0⦌ → IsWeakEquivalence (toUnit ((D ⋙ discrete).obj (op x))))
    (φ : (sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).op ⋙ D ≅ nerve (SingleObj M)) (g g' : M) :
    g * g' = g' * g := by
  have hR : ∀ b, SSet.IsStrictSegal ((rowFunctor b).op ⋙ D : SSet.{u}) := fun b => by
    have hS := hseg 0 (pairIndex ⦋0⦌ b)
    have e : NUpleSimplicialSpace.slice (n := 2) (D ⋙ discrete) 0 (pairIndex ⦋0⦌ b) =
        ((rowFunctor b).op ⋙ D) ⋙ discrete := by
      show ((sliceFunctor (0 : Fin 2) (pairIndex ⦋0⦌ b)).op ⋙ D) ⋙ discrete = _
      rw [sliceFunctor_zero_eq_rowFunctor]
      rfl
    rw [e] at hS
    exact (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal _).1 hS.2
  have hC : ∀ a, SSet.IsStrictSegal ((colFunctor a).op ⋙ D : SSet.{u}) := fun a => by
    have hS := hseg 1 (pairIndex a ⦋0⦌)
    have e : NUpleSimplicialSpace.slice (n := 2) (D ⋙ discrete) 1 (pairIndex a ⦋0⦌) =
        ((colFunctor a).op ⋙ D) ⋙ discrete := by
      show ((sliceFunctor (1 : Fin 2) (pairIndex a ⦋0⦌)).op ⋙ D) ⋙ discrete = _
      rw [sliceFunctor_one_eq_colFunctor]
      rfl
    rw [e] at hS
    exact (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal _).1 hS.2
  have hpt : ∀ (i : Fin 2) (x : Fin 2 → SimplexCategory), (∀ j, j < i → x j = ⦋1⦌) →
      x i = ⦋0⦌ → Subsingleton (D.obj (op x)) := fun i x hlt hi => by
    obtain ⟨t⟩ := (isWeakEquivalence_toUnit_discrete_iff _).1 (hfr i x hlt hi)
    exact ⟨fun a b => (t.uniq a).trans (t.uniq b).symm⟩
  have hR0 : ∀ b, Subsingleton (D.obj (op (pairIndex ⦋0⦌ b))) := fun b =>
    hpt 0 _ (fun j hj => absurd hj (Fin.not_lt_zero j)) rfl
  have hC0 : ∀ a, Subsingleton (D.obj (op (pairIndex a ⦋0⦌))) := fun a => by
    -- a row over `0` is strict Segal with one vertex and one edge
    have h1 : Subsingleton (D.obj (op (pairIndex ⦋1⦌ ⦋0⦌))) :=
      hpt 1 _ (fun j hj => by fin_cases j <;> simp_all [pairIndex]) rfl
    let S := @SSet.StrictSegal.ofIsStrictSegal ((rowFunctor ⦋0⦌).op ⋙ D) (hR ⦋0⦌)
    exact ⟨fun x y => (S.spineEquiv a.len).injective
      (SSet.Path.ext (funext fun _ => (hR0 ⦋0⦌).elim _ _) (funext fun _ => h1.elim _ _))⟩
  let τ₁ : (nerve (SingleObj M)) _⦋1 + 1⦌ :=
    ComposableArrows.mk₂ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M)
      (X₂ := SingleObj.star M) g' g
  let τ₂ : (nerve (SingleObj M)) _⦋1 + 1⦌ :=
    ComposableArrows.mk₂ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M)
      (X₂ := SingleObj.star M) g g'
  rw [sliceFunctor_zero_eq_rowFunctor] at φ
  have nat : ∀ (i : Fin 3) (τ : (nerve (SingleObj M)) _⦋1 + 1⦌),
      D.map (pairHom (SimplexCategory.δ i) (𝟙 ⦋1⦌)).op (φ.inv.app (op ⦋1 + 1⦌) τ) =
        φ.inv.app (op ⦋1⦌) ((nerve (SingleObj M)).δ i τ) := fun i τ =>
    (NatTrans.naturality_apply φ.inv (SimplexCategory.δ i).op τ).symm
  have key := map_inner_eq_of_swap hR hC hR0 hC0 (φ.inv.app (op ⦋1 + 1⦌) τ₁)
    (φ.inv.app (op ⦋1 + 1⦌) τ₂)
    (by erw [nat, nat, nerve.δ₂_mk₂_eq, nerve.δ₀_mk₂_eq])
    (by erw [nat, nat, nerve.δ₂_mk₂_eq, nerve.δ₀_mk₂_eq])
  have key' : (nerve (SingleObj M)).δ 1 τ₁ = (nerve (SingleObj M)).δ 1 τ₂ :=
    ((φ.app (op ⦋1⦌)).toEquiv.symm).injective ((nat 1 τ₁).symm.trans (key.trans (nat 1 τ₂)))
  have h3 := congrArg GroupNerve.elt key'
  rw [GroupNerve.elt_δ_one, GroupNerve.elt_δ_one, nerve.δ₀_mk₂_eq, nerve.δ₂_mk₂_eq,
    nerve.δ₀_mk₂_eq, nerve.δ₂_mk₂_eq, GroupNerve.elt_mk₁, GroupNerve.elt_mk₁] at h3
  exact h3

end HigherCat
