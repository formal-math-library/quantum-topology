import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Base changes of homotopy equivalences over a base

If a map over `N` has an inverse over `N` up to homotopies over constant paths, then every base
change of it is a homotopy equivalence, so a weak equivalence.

## Main results

* `SSet.isWeakEquivalence_pullback_map_of_inverse`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

namespace SSet

variable {K N X Y : SSet.{u}} {p : X ⟶ N} {q : Y ⟶ N}

/-- A base change of a homotopy equivalence over `N` is a weak equivalence. -/
theorem isWeakEquivalence_pullback_map_of_inverse (h : K ⟶ N) (f : X ⟶ Y) (hf : f ≫ q = p)
    (g : Y ⟶ X) (hg : g ≫ p = q)
    (Φ : X ⊗ Δ[1] ⟶ X) (hΦ₀ : ι₀ ≫ Φ = f ≫ g) (hΦ₁ : ι₁ ≫ Φ = 𝟙 X)
    (hΦ : Φ ≫ p = fst _ _ ≫ p)
    (Ψ : Y ⊗ Δ[1] ⟶ Y) (hΨ₀ : ι₀ ≫ Ψ = g ≫ f) (hΨ₁ : ι₁ ≫ Ψ = 𝟙 Y)
    (hΨ : Ψ ≫ q = fst _ _ ≫ q) :
    HigherCat.IsWeakEquivalence (pullback.map h p h q (𝟙 _) f (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans hf.symm)) := by
  let G : pullback h q ⟶ pullback h p :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
      (by rw [Category.assoc, hg, pullback.condition])
  let Φ' : pullback h p ⊗ Δ[1] ⟶ pullback h p :=
    pullback.lift (fst _ _ ≫ pullback.fst h p) (pullback.snd h p ▷ Δ[1] ≫ Φ)
      (by rw [Category.assoc, Category.assoc, hΦ, whiskerRight_fst_assoc, pullback.condition])
  let Ψ' : pullback h q ⊗ Δ[1] ⟶ pullback h q :=
    pullback.lift (fst _ _ ≫ pullback.fst h q) (pullback.snd h q ▷ Δ[1] ≫ Ψ)
      (by rw [Category.assoc, Category.assoc, hΨ, whiskerRight_fst_assoc, pullback.condition])
  let F : pullback h p ⟶ pullback h q := pullback.map h p h q (𝟙 _) f (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans hf.symm)
  have hFfst : F ≫ pullback.fst h q = pullback.fst h p :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hFsnd : F ≫ pullback.snd h q = pullback.snd h p ≫ f := pullback.lift_snd _ _ _
  have eΦ₀ : ι₀ ≫ Φ' = F ≫ G := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, ι₀_fst_assoc,
        hFfst]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, ι₀_comp_assoc,
        hΦ₀, reassoc_of% hFsnd]
  have eΦ₁ : ι₁ ≫ Φ' = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ι₁_fst_assoc, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₁_comp_assoc, hΦ₁, Category.comp_id,
        Category.id_comp]
  have eΨ₀ : ι₀ ≫ Ψ' = G ≫ F := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, hFfst, ι₀_fst_assoc,
        pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, hFsnd, ι₀_comp_assoc,
        hΨ₀, pullback.lift_snd_assoc, Category.assoc]
  have eΨ₁ : ι₁ ≫ Ψ' = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ι₁_fst_assoc, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₁_comp_assoc, hΨ₁, Category.comp_id,
        Category.id_comp]
  have bot : ∀ {W : SSet.{u}} (a b : ((⊥ : W.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ W), a = b :=
    fun a b => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.1.2.elim)
  exact HigherCat.isWeakEquivalence_of_homotopyInverse F G
    (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (RelativeMorphism.Homotopy.mk Φ' eΦ₀ eΦ₁ (bot _ _)))
    (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (RelativeMorphism.Homotopy.mk Ψ' eΨ₀ eΨ₁ (bot _ _)))

end SSet
