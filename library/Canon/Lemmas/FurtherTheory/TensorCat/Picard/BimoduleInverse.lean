/-
Module categories whose bimodule categories are invertible.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InvertibleSubgroup
import Canon.Lemmas.FusionFieldTheory.Dualizable.InvertibleSemisimple
import Canon.Lemmas.TensorCat.Picard.ModuleDirectSum

/-!
# Invertible module categories and invertible bimodule categories

Let `C` be a braided semisimple category. The product `M ⊠_C N` of two module categories and its
left action see only the left action on `N`. So if the bimodule category of `M` has an inverse, then
the left module category of this inverse is an inverse of `M`.

* `FurtherTheory.PicardClosure.isInvertible_iff_isInvertible_toBimod`: a module category is
  invertible exactly when its bimodule category is.
* `FurtherTheory.PicardClosure.not_isInvertible_square`: over a fusion category a direct sum
  `M ⊕ M` is not invertible.
-/

noncomputable section

namespace FurtherTheory.PicardClosure

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {M : SemisimpleModuleCat k C}

section Semisimple

variable [IsSemisimple C.carrier]

/-- **A module category is invertible once its bimodule category is.** -/
theorem isInvertible_of_isInvertible_toBimod (h : M.toBimod.IsInvertible) : M.IsInvertible := by
  obtain ⟨N', ⟨c⟩, ⟨c'⟩⟩ := h
  let N : SemisimpleModuleCat k C :=
    { carrier := N'.carrier
      isFiniteAbelian := N'.isFiniteAbelian
      isSemisimple := FusionFieldTheory.Dualizable.isSemisimple_of_composite_regular c' c
      leftAction_bilinear := N'.leftAction_bilinear }
  let q : PreComposite M N (self C) :=
    { functor := c.functor
      leftLinear := c.leftLinear
      lineator_natural := c.isBimoduleBalanced.1
      lineator_balancing := c.isBimoduleBalanced.2.2.2.1 }
  exact ⟨N, ⟨productOfPreComposite q c.isRelativeDeligneProduct⟩⟩

/-- **A module category is invertible exactly when its bimodule category is.** -/
theorem isInvertible_iff_isInvertible_toBimod : M.IsInvertible ↔ M.toBimod.IsInvertible :=
  ⟨isInvertible_toBimod_of_fusion, isInvertible_of_isInvertible_toBimod⟩

end Semisimple

variable [IsFusion k C.carrier]

/-- A natural endomorphism of the identity of an invertible module category that commutes with the
action is a scalar. -/
theorem exists_smul_id_of_isInvertible (hM : M.IsInvertible)
    (f : 𝟙_ (ModuleEnd k C.carrier M.carrier) ⟶ 𝟙_ (ModuleEnd k C.carrier M.carrier)) :
    ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨N, ⟨c⟩⟩ := hM
  have := isEquivalence_alphaPlus_of_product_self c
  let ε := Functor.Monoidal.εIso M.alphaPlus
  obtain ⟨g, hg⟩ := M.alphaPlus.map_surjective (ε.inv ≫ f ≫ ε.hom)
  obtain ⟨c, rfl⟩ := (IsFusion.unit_end (k := k) (C := C.carrier)).2 g
  refine ⟨c, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, End.one_def, Functor.map_smul,
    CategoryTheory.Functor.map_id] at hg
  rw [← cancel_epi ε.inv, ← cancel_mono ε.hom, Category.assoc, ← hg]
  simp

/-- **The direct sum of a module category with itself is not invertible.** -/
theorem not_isInvertible_square (M : SemisimpleModuleCat k C) : ¬ M.square.IsInvertible := by
  intro h
  let e : 𝟙_ (ModuleEnd k C.carrier M.square.carrier) ⟶ 𝟙_ _ :=
    ⟨{ app := fun m => ((𝟙 m.1, 0) : (m.1, m.2) ⟶ (m.1, m.2))
       naturality := fun m m' f => by
        ext
        · change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1
          simp
        · change f.2 ≫ 0 = 0 ≫ f.2
          simp },
      fun c m => by
        have : (MonoidalLeftAction.actionLeft M.carrier c).Additive := (M.leftAction_bilinear.1 c).1
        have h0 : c ⊴ₗ (0 : m.2 ⟶ m.2) = 0 :=
          (MonoidalLeftAction.actionLeft M.carrier c).map_zero m.2 m.2
        ext
        · change 𝟙 (c ⊙ₗ m.1) ≫ c ⊴ₗ 𝟙 m.1 = 𝟙 (c ⊙ₗ m.1) ≫ 𝟙 (c ⊙ₗ m.1)
          simp
        · change 𝟙 (c ⊙ₗ m.2) ≫ c ⊴ₗ (0 : m.2 ⟶ m.2) = 0 ≫ 𝟙 (c ⊙ₗ m.2)
          rw [h0, comp_zero, zero_comp]⟩
  obtain ⟨c, hc⟩ := exists_smul_id_of_isInvertible h e
  have hz (m : M.carrier) : 𝟙 m = 0 := by
    have h₁ := congrArg (fun f => ((ModuleEnd.natTrans f).app ((m, m) : M.square.carrier)).1) hc
    have h₂ := congrArg (fun f => ((ModuleEnd.natTrans f).app ((m, m) : M.square.carrier)).2) hc
    exact h₁.trans h₂.symm
  obtain ⟨N, ⟨d⟩⟩ := h
  obtain ⟨⟨m, hm⟩, -⟩ := exists_not_isZero_of_product_self d
  exact hm ((IsZero.iff_id_eq_zero _).2 (Prod.ext (hz m.1) (hz m.2)))

end FurtherTheory.PicardClosure

end
