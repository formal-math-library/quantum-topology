/-
The images of shifted identities under a foamation are shifted identity webs.
-/
import Canon.FoamCategories.QIdentity
import Canon.Lemmas.FoamCategories.Invariance.WebTerms

/-!
# Images of shifted identities

* `FoamCat.IsFoamation.nonempty_completedFunctor_shiftedUnit`: at a bounded weight a foamation
  sends the identity shifted by `t` to `q^{-t} 1`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- A shifted identity goes to the shifted identity web. -/
theorem IsFoamation.nonempty_completedFunctor_shiftedUnit (hΦ : IsFoamation n Φ)
    {lam : Fin m → ℤ} (hb : IsBounded n lam) (t : ℤ) :
    Nonempty ((completedFunctor Φ lam lam).obj
        (Shifted.shiftObj (B := CategorifiedGl.Diagrams k m)
          (homMk [] rfl : U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
            (glBubble k m) lam ⟶ U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
              (glQ k m) (glBubble k m) lam) t) ≅
      qIdentity (Φ.obj (glWeight k lam)) (-t)) := by
  obtain ⟨ι, -⟩ := hΦ.images
  set a := Φ.obj (glWeight k lam)
  set P : GlCompletedHom (k := k) lam lam := Shifted.shiftObj (B := CategorifiedGl.Diagrams k m)
    (homMk [] rfl : U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) lam ⟶ U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
        (glQ k m) (glBubble k m) lam) t
  have hp : P.p = 𝟙 P.X := by
    funext x y
    obtain ⟨⟩ := x
    obtain ⟨⟩ := y
    exact (Mat_.id_apply_self P.X PUnit.unit).symm
  have ho : eraseObject (underObj a) ≠ none := by
    rw [show a = foamObj k n lam from hΦ.obj_weight lam, eraseObject_foamObj, if_pos hb]
    exact Option.some_ne_none _
  have hw : webSum a a (rungWord n [] lam) t =
      Shifted.oneSum (Shifted.Hom.mk (𝟙 (underObj a)) t) := by
    have hl : LeadsTo a a (rungWord n [] lam) := ⟨rfl, ho⟩
    rw [webSum_of_leadsTo t hl]
    exact congrArg (fun f => Shifted.oneSum (Shifted.Hom.mk f t))
      (FoamTwoCategory.word_injective rfl)
  refine ⟨?_ ≪≫ (Idempotents.toKaroubi _).mapIso
    ((ι [] lam lam rfl t) ≪≫ eqToIso hw) ≪≫
      eqToIso (congrArg (fun r => (Idempotents.toKaroubi (a ⟶ a)).obj
        (Shifted.oneSum (Shifted.Hom.mk (𝟙 (underObj a)) r))) (neg_neg t).symm)⟩
  have hm : Φ.map₂ P.p = 𝟙 (Φ.map P.X) := (congrArg Φ.map₂ hp).trans (Φ.map₂_id _)
  exact
    { hom := ⟨𝟙 (Φ.map P.X), by
        change Φ.map₂ P.p ≫ 𝟙 _ ≫ 𝟙 _ = _
        rw [hm]
        simp only [Category.id_comp]⟩
      inv := ⟨𝟙 (Φ.map P.X), by
        change 𝟙 _ ≫ 𝟙 _ ≫ Φ.map₂ P.p = _
        rw [hm]
        simp only [Category.id_comp]⟩
      hom_inv_id := Idempotents.Karoubi.hom_ext _ _ ((Category.id_comp _).trans hm.symm)
      inv_hom_id := Idempotents.Karoubi.hom_ext _ _ (Category.id_comp _) }

end FoamCat

end
