import Canon.Lemmas.LanglandsTheory.Hecke.SignTransfer

/-!
# Two signs cancel on a product

Let a transformation of the identity of a category of operators act by minus one on both members
of a pair.  As the tensor product is additive in each variable it acts trivially on the product
of the pair.

## Main results

* `LanglandsTheory.Hecke.transHom_eq_id_of_pair`: **two signs cancel**.
-/

universe w u v

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  (hP : IsOperatorCategory P) [Preadditive (Colours hP)] [MonoidalPreadditive (Colours hP)]
  (t : 𝟭 E ⟶ 𝟭 E) (ht : ∀ a, P.map (t.app a) = 𝟙 _)

/-- **Two signs cancel**: a transformation that is minus one on both members of a pair fixes the
target of a universal arrow that merges the pair. -/
theorem transHom_eq_id_of_pair {n : ℕ} {x : E} {z : Fin n → Colour P} {π : ∀ i, x ⟶ (z i).1}
    (hπ : IsOperatorTuple P π) (hx : P.obj x = FinPtd.of n) (hn : n = 2)
    {T : Colour P} {m : x ⟶ T.1} (hm : IsUniversalArrow P m)
    (hsel : ∀ i : Fin n, (eqToHom hx.symm ≫ selection m) i = some (0 : Fin 1))
    (hneg : ∀ i, transHom t ht (z i) = negId hP (z i)) : t.app T.1 = 𝟙 T.1 := by
  subst hn
  have H : Disjoint (selection (π 0)) (selection (π 1)) := by
    rw [selection_proj (x := z) hπ hx 0, selection_proj (x := z) hπ hx 1]
    exact (disjoint_rho (by decide)).comp _
  let c : x ⟶ (tensorColour hP (z 0) (z 1)).1 := combine hP (π 0) (π 1) H
  have hc : IsUniversalArrow P c :=
    isUniversalArrow_combine hP H (hπ.isUniversalArrow 0) (hπ.isUniversalArrow 1)
  have hcm : selection c = selection m := by
    rw [selection_combine, selection_proj (x := z) hπ hx 0, selection_proj (x := z) hπ hx 1,
      ← comp_union, ← cancel_epi (eqToHom hx.symm)]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    funext i
    rw [hsel i]
    fin_cases i <;> simp [union, FinPtd.rho]
  let ι : tensorColour hP (z 0) (z 1) ≅ T := descIso hc hm hcm
  have htp : transHom t ht (tensorColour hP (z 0) (z 1)) =
      tensorMap hP (transHom t ht (z 0)) (transHom t ht (z 1)) := by
    refine colourHom_ext hc ?_
    refine (show c ≫ t.app _ = t.app x ≫ c from t.naturality c).trans ?_
    refine Eq.trans ?_ (combine_tensorMap hP _ _ H _ _).symm
    refine (comp_combine hP _ _ _ _).trans (combine_congr hP ?_ ?_ _)
    · exact (t.naturality (π 0)).symm
    · exact (t.naturality (π 1)).symm
  have hone : ∀ A B : Colours hP,
      MonoidalCategoryStruct.tensorHom (C := Colours hP) (-𝟙 A) (-𝟙 B) = 𝟙 (A ⊗ B) := fun A B => by
    rw [MonoidalCategory.tensorHom_def]
    change (tensorRight B).map (-𝟙 A) ≫ (tensorLeft A).map (-𝟙 B) = _
    rw [Functor.map_neg, Functor.map_neg, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    exact Category.id_comp _
  have htp' : transHom t ht (tensorColour hP (z 0) (z 1)) = 𝟙 _ :=
    (htp.trans (by rw [hneg 0, hneg 1]; rfl)).trans (hone (z 0) (z 1))
  have hnat : ι.hom.1 ≫ t.app T.1 = ι.hom.1 := by
    refine (t.naturality ι.hom.1).trans ?_
    exact (congrArg (· ≫ ι.hom.1) (congrArg Subtype.val htp')).trans (Category.id_comp _)
  exact (((congrArg (fun f : T ⟶ T => f.1 ≫ t.app T.1) ι.inv_hom_id).trans
    (Category.id_comp _)).symm.trans ((Category.assoc ι.inv.1 ι.hom.1 _).trans
      (congrArg (ι.inv.1 ≫ ·) hnat))).trans (congrArg Subtype.val ι.inv_hom_id)

end LanglandsTheory.Hecke
