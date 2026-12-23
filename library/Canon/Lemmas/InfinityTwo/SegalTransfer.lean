import Canon.Lemmas.InfinityTwo.CommaEquivalence
import Canon.Lemmas.InfinityTwo.ConstantPaths
import Canon.Lemmas.InfinityTwo.StrictModel

/-!
# The Segal condition and equivalent simplicial objects

When a level of `T` is the comma object of two maps between levels, the same level of an equivalent
Reedy fibrant object is the pullback of its maps.

## Main results

* `AdditionalLemmas.InfinityTwo.isEquivalence_gap`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SimplicialCategory Opposite MonoidalClosed

namespace AdditionalLemmas.InfinityTwo

variable {T P : SimplicialObject SSet.{u}} {a₀ a₁ a₂ b : SimplexCategoryᵒᵖ} {f₁ : b ⟶ a₁}
  {f₂ : b ⟶ a₂} {g₁ : a₁ ⟶ a₀} {g₂ : a₂ ⟶ a₀}

/-- A level that is the comma object for one simplicial object is the pullback for an equivalent
one. -/
theorem isEquivalence_gap (c : T ⟶ P) (hc : ∀ a, IsEquivalence (c.app a)) [(P.obj a₀).KanComplex]
    (hg : InfinityCat.IsIsofibration (P.map g₁)) {s : T.obj b ⟶ comma (T.map g₁) (T.map g₂)}
    (hs : s ≫ comma.toProd _ _ = lift (T.map f₁) (T.map f₂))
    (hs' : s ≫ comma.toArrow _ _ = T.map (f₁ ≫ g₁) ≫ (T.obj a₀).toEHomStdSimplexZero ≫
      eHomWhiskerRight SSet (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) _)
    (hse : IsEquivalence s) (w : P.map f₁ ≫ P.map g₁ = P.map f₂ ≫ P.map g₂) :
    IsEquivalence (pullback.lift (P.map f₁) (P.map f₂) w) := by
  obtain ⟨m, hm, hm'⟩ := exists_comma_map (c.naturality g₁) (c.naturality g₂)
  have hme :=
    isEquivalence_comma_map (hc a₁) (hc a₂) (hc a₀) (c.naturality g₁) (c.naturality g₂) hm hm'
  have := (hc a₂).2.1
  have sq := IsPullback.of_hasPullback (P.map g₁) (P.map g₂)
  obtain ⟨d, hd, hd'⟩ := exists_comma_lift (P.map g₁) (P.map g₂)
    (snd Δ[1] (pullback (P.map g₁) (P.map g₂)) ≫ pullback.fst _ _ ≫ P.map g₁)
    (pullback.fst _ _) (pullback.snd _ _) ((lift_snd_assoc _ _ _).trans (Category.id_comp _))
    ((lift_snd_assoc _ _ _).trans ((Category.id_comp _).trans sq.w))
  have hde := isEquivalence_of_constantPaths hg sq hd' hd
  have e : c.app b ≫ pullback.lift (P.map f₁) (P.map f₂) w ≫ d = s ≫ m := by
    refine (FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds (P.map g₁) (P.map g₂)).hom_ext ?_ ?_
    · have h₁ : (c.app b ≫ pullback.lift (P.map f₁) (P.map f₂) w ≫ d) ≫ comma.toArrow _ _ =
          curry (snd Δ[1] (T.obj b) ≫ c.app b ≫ P.map (f₁ ≫ g₁)) := by
        rw [Category.assoc, Category.assoc, hd, P.map_comp]
        refine (congrArg (c.app b ≫ ·) (curry_natural_left _ _).symm).trans
          ((curry_natural_left _ _).symm.trans (congrArg curry ?_))
        rw [whiskerLeft_snd_assoc, whiskerLeft_snd_assoc, pullback.lift_fst_assoc]
      have h₂ : (s ≫ m) ≫ comma.toArrow _ _ =
          curry (snd Δ[1] (T.obj b) ≫ T.map (f₁ ≫ g₁) ≫ c.app a₀) := by
        rw [Category.assoc, hm]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ihom Δ[1]).map (c.app a₀))
          (hs'.trans (comp_constantPaths _))).trans ((curry_natural_right _ _).symm.trans
            (congrArg curry (Category.assoc _ _ _))))
      rw [h₁, h₂, c.naturality]
    · rw [Category.assoc, Category.assoc, hd', Category.assoc, hm', reassoc_of% hs, comp_lift,
        comp_lift, pullback.lift_fst, pullback.lift_snd, lift_map, c.naturality, c.naturality]
  exact hde.of_comp_right ((hc b).of_comp_left (e ▸ hse.comp hme))

end AdditionalLemmas.InfinityTwo
