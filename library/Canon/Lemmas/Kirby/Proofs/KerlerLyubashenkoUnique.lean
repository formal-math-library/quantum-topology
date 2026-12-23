import Canon.Kirby.HandlebodyPresentation.Proofs.Equivalence
import Canon.Kirby.KerlerLyubashenko
import Canon.Lemmas.CategoryTheory.BPHopf.Transfer
import Canon.Lemmas.FurtherTheory.BPHopf.Carried

/-!
# Kerler–Lyubashenko functors are unique

A Kerler–Lyubashenko functor carries the BP Hopf algebra of handles to one on the end with given
structure morphisms.  As 2-handlebodies are the free braided monoidal category on this BP Hopf
algebra, the functor is unique up to a monoidal isomorphism.

## Main results

* `Kirby.IsKerlerLyubashenko.exists_monoidal_iso`
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory

set_option backward.isDefEq.respectTransparency false in
/-- Monoidal isomorphisms descend along monoidal equivalences. -/
theorem Equivalence.exists_monoidal_iso {A : Type*} {B : Type*} {D : Type*} [Category* A]
    [MonoidalCategory A] [Category* B] [MonoidalCategory B] [Category* D] [MonoidalCategory D]
    (e : A ≌ B) [e.functor.Monoidal] {J J' : B ⥤ D} [J.Monoidal] [J'.Monoidal]
    (i : e.functor ⋙ J ≅ e.functor ⋙ J') (_ : NatTrans.IsMonoidal i.hom) :
    ∃ j : J ≅ J', NatTrans.IsMonoidal j.hom := by
  let := e.inverseMonoidal
  have he : e.IsMonoidal := inferInstance
  have : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.counit)
  refine ⟨J.leftUnitor.symm ≪≫ Functor.isoWhiskerRight e.counitIso.symm J ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.inverse i ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso J' ≪≫ J'.leftUnitor,
    ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

end CategoryTheory

namespace Kirby

open HandlebodyCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] {J J' : HandlebodyCat ⥤ C} [J.Braided] [J'.Braided]
  {E : RibbonCategory.LyubashenkoEnd C} {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}

/-- **Kerler–Lyubashenko functors are unique.**  Two such functors for the same end, integral and
cointegral are isomorphic as monoidal functors. -/
theorem IsKerlerLyubashenko.exists_monoidal_iso (hJ : IsKerlerLyubashenko J E l L)
    (hJ' : IsKerlerLyubashenko J' E l L) : ∃ i : J ≅ J', NatTrans.IsMonoidal i.hom := by
  obtain ⟨H, hH, ⟨Φ, _, hΦ⟩, h⟩ := exists_equivalence_freeBPHopfCat_proved
  have := (h Φ hΦ).1.1
  obtain ⟨-, -, -, e, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hJ
  obtain ⟨-, -, -, e', h₁', h₂', h₃', h₄', h₅', h₆', h₇', h₈'⟩ := hJ'
  obtain ⟨K, hK, hJ⟩ := BPHopfObj.exists_hasStructureMaps_of_iso J hH e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  obtain ⟨K', hK', hJ'⟩ :=
    BPHopfObj.exists_hasStructureMaps_of_iso J' hH e' h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈'
  have hK'' : BPHopfObj.IsMappedTo J' H K := by
    obtain ⟨m, u, d, c, s, r, i, j⟩ := hK
    obtain ⟨m', u', d', c', s', r', i', j'⟩ := hK'
    obtain ⟨e, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉⟩ := hJ'
    rw [K'.copairing_eq, show K'.ribbon = K.ribbon from Iso.ext (r'.trans r.symm), u', d', ← u, ← d,
      ← K.copairing_eq] at k₉
    exact ⟨e, m ▸ m' ▸ k₁, u ▸ u' ▸ k₂, d ▸ d' ▸ k₃, c ▸ c' ▸ k₄, s ▸ s' ▸ k₅, r ▸ r' ▸ k₆,
      i ▸ i' ▸ k₇, j ▸ j' ▸ k₈, k₉⟩
  obtain ⟨i, hi⟩ := HandleCalculus.FreeBP.exists_monoidal_iso_of_isMappedTo
    (FurtherTheory.isMappedTo_comp hΦ hJ) (FurtherTheory.isMappedTo_comp hΦ hK'')
  let : Φ.asEquivalence.functor.Monoidal := (inferInstance : Φ.Monoidal)
  exact Φ.asEquivalence.exists_monoidal_iso i hi

end Kirby
