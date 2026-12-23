import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Maps from discrete simplicial sets, and chains of composable edges

Two facts that reduce weak homotopy equivalences between simplicial sets without higher
simplices to bijections of sets.

## Main results

* `HigherCat.isWeakEquivalence_iff_bijective_app_zero`: a map from a discrete simplicial set to
  a simplicial set all of whose simplices are degenerate on vertices is a weak homotopy
  equivalence exactly when it is bijective on vertices.
* `HigherCat.bijective_chain_iff_bijective_spine`: a simplex of a simplicial set is determined
  by, and every chain of composable edges is, its chain of successive edges exactly when the
  spine map of Mathlib is bijective.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- A map `f` from a discrete simplicial set to a simplicial set `T` in which every simplex is
the degeneracy of exactly one vertex is a weak homotopy equivalence exactly when it is bijective
on vertices. -/
theorem isWeakEquivalence_iff_bijective_app_zero {S : Type u} {T : SSet.{u}}
    (hT : ∀ m : SimplexCategoryᵒᵖ,
      Function.Bijective (T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op))
    (f : discrete.obj S ⟶ T) :
    IsWeakEquivalence f ↔ Function.Bijective (f.app (op ⦋0⦌)) := by
  let e : discrete.obj (T _⦋0⦌) ⟶ T :=
    { app := fun m => ↾fun v => T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v
      naturality := fun m m' φ => by
        ext v
        have h : (SimplexCategory.const m.unop ⦋0⦌ 0).op ≫ φ =
            (SimplexCategory.const m'.unop ⦋0⦌ 0).op :=
          Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
        exact (congrArg (fun ψ => T.map ψ v) h).symm.trans (Functor.map_comp_apply T _ _ v) }
  have he : IsIso e := by
    have : ∀ m, IsIso (e.app m) := fun m => (isIso_iff_bijective _).2 (hT m)
    exact NatIso.isIso_of_isIso_app e
  have hf : f = discrete.map (↾fun s => f.app (op ⦋0⦌) s) ≫ e := by
    apply discrete_source_hom_ext
    intro a
    change f.app (op ⦋0⦌) a = T.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (f.app (op ⦋0⦌) a)
    rw [SimplexCategory.const_eq_id]
    simp
  rw [← isWeakEquivalence_discrete_map_iff]
  constructor
  · intro h
    rw [hf] at h
    exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso e) h
  · intro h
    rw [hf]
    exact h.comp (isWeakEquivalence_of_isIso e)

variable (Y : SSet.{u})

/-- The chain of the arrows of a path of positive length in a simplicial set: the target of
each arrow is the source of the next one. -/
def pathChain {k : ℕ} (p : Y.Path k) :
    {a : Fin k → Y _⦋1⦌ // ∀ i j : Fin k, i.val + 1 = j.val → Y.δ 0 (a i) = Y.δ 1 (a j)} :=
  ⟨p.arrow, fun i j h => by
    rw [p.arrow_tgt i, p.arrow_src j]
    exact congrArg p.vertex (Fin.ext (by simpa using h))⟩

/-- A path of positive length in a simplicial set is determined by the chain of its arrows, and
every chain of composable edges is the chain of arrows of a path. -/
theorem bijective_pathChain {k : ℕ} (hk : 0 < k) :
    Function.Bijective (pathChain Y (k := k)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  constructor
  · intro p q h
    exact SSet.Path.ext' fun i => congrFun (congrArg Subtype.val h) i
  · intro a
    refine ⟨{ vertex := fun v => if h : v.val < k + 1 then Y.δ 1 (a.1 ⟨v.val, h⟩)
                else Y.δ 0 (a.1 (Fin.last k))
              arrow := a.1
              arrow_src := fun i => ?_
              arrow_tgt := fun i => ?_ }, rfl⟩
    · have h : (i.castSucc : Fin (k + 2)).val < k + 1 := i.isLt
      show Y.δ 1 (a.1 i) = dite _ _ _
      rw [dif_pos h]
      rfl
    · show Y.δ 0 (a.1 i) = dite _ _ _
      by_cases h : (i.succ : Fin (k + 2)).val < k + 1
      · rw [dif_pos h]
        exact a.2 i ⟨i.succ.val, h⟩ (by simp)
      · rw [dif_neg h]
        have hi : i = Fin.last k := Fin.ext (by simp at h ⊢; omega)
        rw [hi]

/-- For `k > 0`, a map from the `k`-simplices of a simplicial set to its chains of `k`
composable edges whose components are the restrictions to the successive edges of the
`k`-simplex is bijective exactly when the spine map of Mathlib is bijective in degree `k`. -/
theorem bijective_chain_iff_bijective_spine {k : ℕ} (hk : 0 < k)
    (φ : Y _⦋k⦌ → {a : Fin k → Y _⦋1⦌ //
      ∀ i j : Fin k, i.val + 1 = j.val → Y.δ 0 (a i) = Y.δ 1 (a j)})
    (hφ : ∀ x i, (φ x).1 i = Y.map (SimplexCategory.mkOfSucc i).op x) :
    Function.Bijective φ ↔ Function.Bijective (Y.spine k) := by
  have e : φ = pathChain Y ∘ Y.spine k := by
    funext x
    exact Subtype.ext (funext fun i => hφ x i)
  rw [e]
  exact Function.Bijective.of_comp_iff' (bijective_pathChain Y hk) _

end HigherCat
