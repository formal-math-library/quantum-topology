import Canon.Lemmas.InfinityCat.SieveDescent
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# The cosimplicial powers of an object and their translates

The cosimplicial object `[n] ↦ ∐ s` with `n + 1` copies of `s` is the Čech conerve of `s`.  Its
translate at `y` has the universal property of the Čech conerve of `y ⟶ y ⨿ s`: maps out of its
`n`-th term are `n + 1` maps out of its zeroth term that agree on `y`.

## Main definitions and results

* `InfinityCat.coproductPowers s`: the powers of `s`.
* `InfinityCat.existsUnique_desc_translate`: the universal property of the translates.
-/

universe w

open CategoryTheory Limits Simplicial

noncomputable section

namespace InfinityCat

variable {U : Type w} [SmallCategory U] [HasFiniteCoproducts U]

/-- The powers of an object under coproduct, as a cosimplicial object. -/
def coproductPowers (s : U) : SimplexCategory ⥤ U where
  obj n := ∐ fun _ : Fin (n.len + 1) => s
  map g := Sigma.desc fun i => Sigma.ι (fun _ => s) (g.toOrderHom i)
  map_id _ := Sigma.hom_ext _ _ fun i => (Sigma.ι_desc _ _).trans (Category.comp_id _).symm
  map_comp f g := Sigma.hom_ext _ _ fun i => (Sigma.ι_desc _ _).trans <| by
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
    rfl

/-- The vertex of a translate of powers. -/
abbrev translateVertex (s y : U) (n : ℕ) (i : Fin (n + 1)) :
    y ⨿ (coproductPowers s).obj ⦋0⦌ ⟶ y ⨿ (coproductPowers s).obj ⦋n⦌ :=
  coprod.map (𝟙 y) ((coproductPowers s).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))

/-- Maps out of a term of the translates of powers are families of maps out of the zeroth term
that agree on the translated object. -/
theorem existsUnique_desc_translate (s y : U) (n : ℕ) {T : U}
    (G : Fin (n + 1) → (y ⨿ (coproductPowers s).obj ⦋0⦌ ⟶ T))
    (hG : ∀ i j, coprod.inl ≫ G i = coprod.inl ≫ G j) :
    ∃! H : y ⨿ (coproductPowers s).obj ⦋n⦌ ⟶ T, ∀ i, translateVertex s y n i ≫ H = G i := by
  let z : s ⟶ (coproductPowers s).obj ⦋0⦌ := Sigma.ι (fun _ : Fin 1 => s) 0
  have hv : ∀ i, z ≫ (coproductPowers s).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) =
      Sigma.ι (fun _ : Fin (n + 1) => s) i := fun i => Sigma.ι_desc _ _
  let d : (coproductPowers s).obj ⦋n⦌ ⟶ T := Sigma.desc fun i => z ≫ coprod.inr ≫ G i
  have hd : ∀ i, z ≫ (coproductPowers s).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ d =
      z ≫ coprod.inr ≫ G i := fun i => by
    rw [reassoc_of% hv]
    exact Sigma.ι_desc _ _
  refine ⟨coprod.desc (coprod.inl ≫ G 0) d, fun i => ?_, fun H hH => ?_⟩
  · refine coprod.hom_ext ?_ (Sigma.hom_ext _ _ fun a => ?_)
    · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc, hG]
    · obtain rfl : a = 0 := Fin.eq_zero a
      rw [coprod.inr_map_assoc, coprod.inr_desc]
      exact hd i
  · refine coprod.hom_ext ?_ (Sigma.hom_ext _ _ fun i => ?_)
    · rw [coprod.inl_desc, ← hH 0, coprod.inl_map_assoc, Category.id_comp]
    · rw [coprod.inr_desc]
      have h := hd i
      rw [← hH i, coprod.inr_map_assoc] at h
      refine ((congrArg (· ≫ _) (hv i)).symm.trans (Category.assoc _ _ _)).trans ?_
      exact h.symm.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hv i)))

end InfinityCat
