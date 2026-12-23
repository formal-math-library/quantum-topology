/-
Deligne–Kelly products are invariant under linear equivalences of the two factors.
-/
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.DeligneKelly
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Deligne–Kelly products and equivalences of the factors

* `HigherFusion.isDeligneKellyProduct_precomp`: if `T : C × D → P` exhibits `P` as `C ⊠ D` and
  `a : C' ≌ C`, `b : D' ≌ D` are linear equivalences, then `(c, d) ↦ T (a c, b d)` exhibits
  `P` as `C' ⊠ D'`.
-/

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v u

namespace HigherFusion

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  {C' : Type u} [Category.{v} C'] [Preadditive C'] [Linear k C']
  {D' : Type u} [Category.{v} D'] [Preadditive D'] [Linear k D']
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A bilinear functor composed with right exact functors in its two variables is bilinear. -/
theorem rexBifunctors_precomp {F : C ⥤ D ⥤ P} (hF : rexBifunctors k C D P F) {a : C' ⥤ C}
    {b : D' ⥤ D} (ha : rexFunctors k C' C a) (hb : rexFunctors k D' D b) :
    rexBifunctors k C' D' P (a ⋙ F ⋙ (Functor.whiskeringLeft D' D P).obj b) :=
  ⟨fun c => rexFunctors_comp k P hb (hF.1 (a.obj c)),
    fun d => rexFunctors_comp k P ha (hF.2 (b.obj d))⟩

/-- The functor of a linear equivalence is right exact. -/
theorem rexFunctors_of_isEquivalence (a : C' ⥤ C) [a.IsEquivalence] [a.Additive] [a.Linear k] :
    rexFunctors k C' C a :=
  ⟨inferInstance, inferInstance, inferInstance⟩

instance : (rexBifunctors k C D P).IsClosedUnderIsomorphisms where
  of_iso e h :=
    ⟨fun c => IsRightExactLinear.of_iso (e.app c) (h.1 c),
      fun d => IsRightExactLinear.of_iso
        (((flipFunctor C D P).mapIso e).app d) (h.2 d)⟩

/-- Deligne–Kelly products are invariant under linear equivalences of the two factors. -/
theorem isDeligneKellyProduct_precomp {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T)
    (a : C' ≌ C) (b : D' ≌ D) [a.functor.Additive] [a.functor.Linear k] [b.functor.Additive]
    [b.functor.Linear k] :
    IsDeligneKellyProduct k (a.functor ⋙ T ⋙ (Functor.whiskeringLeft D' D P).obj b.functor) where
  hasFiniteColimits := h.hasFiniteColimits
  rexBifunctor := rexBifunctors_precomp h.rexBifunctor (rexFunctors_of_isEquivalence _)
    (rexFunctors_of_isEquivalence _)
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    let e : (C ⥤ D ⥤ L) ≌ (C' ⥤ D' ⥤ L) := a.symm.congrLeft.trans b.symm.congrLeft.congrRight
    have he : (rexBifunctors k C' D' L).inverseImage e.functor = rexBifunctors k C D L := by
      ext F
      refine ⟨fun hF => ?_, fun hF => rexBifunctors_precomp (F := F) hF
        (rexFunctors_of_isEquivalence a.functor) (rexFunctors_of_isEquivalence b.functor)⟩
      exact ObjectProperty.prop_of_iso _ (e.unitIso.app F).symm
        (rexBifunctors_precomp (F := e.functor.obj F) hF
          (rexFunctors_of_isEquivalence a.inverse) (rexFunctors_of_isEquivalence b.inverse))
    let R := e.congrFullSubcategory he
    let i : restrictRex k L T h.rexBifunctor ⋙ R.functor ≅
        restrictRex k L (a.functor ⋙ T ⋙ (Functor.whiskeringLeft D' D P).obj b.functor)
          (rexBifunctors_precomp h.rexBifunctor (rexFunctors_of_isEquivalence _)
            (rexFunctors_of_isEquivalence _)) :=
      NatIso.ofComponents (fun G => ObjectProperty.isoMk _ (Iso.refl _)) fun {G G'} θ => by
        apply ObjectProperty.hom_ext
        ext c d
        exact (Category.comp_id _).trans (Category.id_comp _).symm
    have : R.functor.core.IsEquivalence :=
      { faithful := ⟨fun {X Y} f g hfg => Core.hom_ext (R.functor.map_injective
          (congrArg (fun t : CoreHom _ _ => t.iso.hom) hfg))⟩
        full := ⟨fun {X Y} g => ⟨⟨R.functor.preimageIso g.iso⟩,
          Core.hom_ext (R.functor.map_preimage g.iso.hom)⟩⟩
        essSurj := ⟨fun Y => ⟨⟨R.functor.objPreimage Y.of⟩,
          ⟨Core.isoMk (R.functor.objObjPreimageIso Y.of)⟩⟩⟩ }
    have : (restrictRex k L T h.rexBifunctor ⋙ R.functor).core.IsEquivalence :=
      inferInstanceAs ((restrictRex k L T h.rexBifunctor).core ⋙ R.functor.core).IsEquivalence
    exact Functor.isEquivalence_of_iso i.core

end HigherFusion
