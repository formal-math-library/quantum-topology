import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion

/-!
# Equivalences of families of symmetric monoidal infinity-categories

A map over `S × N(Fin_*)` of coCartesian families of symmetric monoidal infinity-categories that
preserves coCartesian edges restricts, over each vertex of `S`, to a symmetric monoidal functor.
It is therefore an equivalence over the base as soon as it is one on the fibres over the vertices
`(s, {*, 1})`.

## Main results

* `InfinityCat.isEquivalenceOver_of_fibre_one`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X Y S : SSet.{u}}

/-- A map of base changes restricts on fibres to a conjugate of the map before base change. -/
theorem fibreMap_eq_of_isPullback {X' Y' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S}
    {t' : Y' ⟶ Y} {r' : Y' ⟶ S'} {r : Y ⟶ S} {g : S' ⟶ S} (sq : IsPullback t p' p g)
    (sq' : IsPullback t' r' r g) {F : X ⟶ Y} (hF : F ≫ r = p) {G : X' ⟶ Y'} (hG : G ≫ r' = p')
    (h : G ≫ t' = t ≫ F) (v : S' _⦋0⦌) :
    fibreMap G hG v = (fibreIsoOfIsPullback sq v).hom ≫ fibreMap F hF (g.app _ v) ≫
      (fibreIsoOfIsPullback sq' v).inv := by
  rw [← cancel_mono (fibreIsoOfIsPullback sq' v).hom, ← cancel_mono (fibre r _).ι]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, fibreIsoOfIsPullback_hom_ι,
    Straightening.fibreMap_ι]
  rw [← Category.assoc, Straightening.fibreMap_ι, Category.assoc, h, ← Category.assoc,
    ← fibreIsoOfIsPullback_hom_ι sq v, Category.assoc]

/-- A map of coCartesian families of symmetric monoidal infinity-categories that preserves
coCartesian edges and is an equivalence on the fibres over `(s, {*, 1})` is an equivalence over
the base. -/
theorem isEquivalenceOver_of_fibre_one [Quasicategory S] {q : X ⟶ S ⊗ NFin.{u}}
    {q' : Y ⟶ S ⊗ NFin.{u}} (hq : IsCoCartesianFamily q) (hq' : IsCoCartesianFamily q')
    {F : X ⟶ Y} (hF : F ≫ q' = q)
    (hco : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app _ e))
    (h₁ : ∀ s : S _⦋0⦌, IsEquivalence (fibreMap (p := q) (q := q') F hF (s, NFin.pt 1))) :
    IsEquivalenceOver q q' F := by
  have := quasicategory_tensor_NFin S
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  suffices H : ∀ v, IsEquivalence (fibreMap F hF v) by
    subst hF
    exact (isEquivalence_of_fibrewise hq'.1 hq.1 hco H).isEquivalenceOver hq.1 hq'.1 rfl
  rintro ⟨s, v⟩
  have sq := isPullback_familyFibre q s
  have sq' := isPullback_familyFibre q' s
  have hFs : F ≫ q' ≫ fst S NFin.{u} = q ≫ fst S NFin.{u} := by rw [reassoc_of% hF]
  let G := fibreMap F hFs s
  have hGι : G ≫ (fibre (q' ≫ fst S NFin.{u}) s).ι = (fibre (q ≫ fst S NFin.{u}) s).ι ≫ F :=
    Straightening.fibreMap_ι F hFs s
  have hG : IsSymMonFunctor (familyFibreProj q s) (familyFibreProj q' s) G := by
    refine ⟨?_, fun e he => IsCoCartesianEdge.of_isPullback sq' ?_⟩
    · rw [familyFibreProj, familyFibreProj, reassoc_of% hGι, reassoc_of% hF]
    · have h := congrArg (fun φ => φ.app (op ⦋1⦌) e) hGι
      exact h.symm ▸ hco _ (hq.1.isCoCartesianEdge_app_of_isPullback sq he)
  let g : NFin.{u} ⟶ S ⊗ NFin.{u} := lift (SSet.const s) (𝟙 _)
  have hg : ∀ w, g.app _ w = (s, w) := fun w => Prod.ext (const_app_zero s w) rfl
  have heq := fun w => fibreMap_eq_of_isPullback sq sq' hF hG.1 hGι w
  have h₁' : IsEquivalence (fibreMap G hG.1 (NFin.pt 1)) := by
    have h : IsEquivalence (fibreMap F hF (g.app _ (NFin.pt 1))) := by
      rw [hg]
      exact h₁ s
    rw [heq]
    exact h.iso_comp_iso (fibreIsoOfIsPullback sq (NFin.pt 1))
      (fibreIsoOfIsPullback sq' (NFin.pt 1)).symm
  have hGv : IsEquivalence (fibreMap G hG.1 v) :=
    have := (hq.2 s).isCoCartesianFibration.1
    have := (hq'.2 s).isCoCartesianFibration.1
    ((hG.isEquivalence_of_underlying (hq.2 s) (hq'.2 s) h₁').isEquivalenceOver
      (hq.2 s).isCoCartesianFibration (hq'.2 s).isCoCartesianFibration
        hG.1).isEquivalence_fibreMap v
  rw [← hg v]
  have key := hGv.iso_comp_iso (fibreIsoOfIsPullback sq v).symm (fibreIsoOfIsPullback sq' v)
  rw [heq] at key
  simpa using key

end InfinityCat
