import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PresentableAlgebras.SmallRetract
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Small full parts

A small set of objects of a quasicategory with small fillers spans a full subcategory equivalent
to a small quasicategory, which may be taken in the universe just above the small one.

See more: Lurie, *Higher topos theory*, Proposition 5.4.1.2.

## Main results

* `InfinityCat.HasSmallFillers.exists_small_fullyFaithful`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- **A small set of objects spans a small quasicategory.**  There is a fully faithful functor
from a small quasicategory with values in `S`, every member of which is isomorphic to a value. -/
theorem HasSmallFillers.exists_small_fullyFaithful {C : SSet.{max u (w + 1)}} [Quasicategory C]
    (hC : HasSmallFillers.{w} C) (S : Set (C _⦋0⦌)) [Small.{w} S] :
    ∃ (D : SSet.{w + 1}) (_ : D.Quasicategory) (_ : ∀ n, Small.{w} (D.obj n))
      (i : SSet.uliftFunctor.{u, w + 1}.obj D ⟶ C), IsFullyFaithful i ∧
        (∀ d, i.app _ d ∈ S) ∧ ∀ s ∈ S, ∃ d, C.VertexIso s (i.app _ d) := by
  let F : SSet.{max u (w + 1)} := (InfinityCat.fullSubcomplex C S : SSet.{max u (w + 1)})
  have : Quasicategory F := quasicategory_fullSubcomplex S
  have : Small.{w} (F _⦋0⦌) := small_of_injective
    (f := fun x : F _⦋0⦌ => (⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩ : S))
    fun x y h => Subtype.ext (congrArg (fun z : S => z.1) h)
  obtain ⟨J, hJ, j, r, H, hjr, H₀, H₁, -, hH⟩ := (hC.fullSubcomplex S).exists_smallRetract
  have : ∀ n, Small.{w + 1} (J.obj n) := fun n =>
    have := hJ n
    small_lift.{_, w + 1, w} _
  obtain ⟨D, ⟨e⟩⟩ := SSet.Ulift.exists_iso.{u, w + 1} J
  have hJq : Quasicategory J := quasicategory_of_retract j r hjr
  have hDq : Quasicategory (SSet.uliftFunctor.{u, w + 1}.obj D) :=
    quasicategory_of_retract e.hom e.inv e.hom_inv_id
  have : D.Quasicategory := (SSet.Ulift.quasicategory_iff.{u, w + 1} D).1 hDq
  have hjeq : IsEquivalence (e.hom ≫ j) := by
    refine ⟨inferInstance, inferInstance, r ≫ e.inv, ?_, ?_⟩
    · rw [Category.assoc, reassoc_of% hjr, e.hom_inv_id]
      exact areNaturallyEquivalent_refl _
    · rw [Category.assoc, e.inv_hom_id_assoc]
      exact AreNaturallyEquivalent.symm ⟨H, H₀, H₁, hH⟩
  refine ⟨D, inferInstance, fun n => ?_, (e.hom ≫ j) ≫ (InfinityCat.fullSubcomplex C S).ι,
    isFullyFaithful_comp_of_quasicategory hjeq.isFullyFaithful_mapSpace
      (isFullyFaithful_fullSubcomplex_ι S),
    fun d => (vertex_mem_fullSubcomplex_iff _).1 ((e.hom ≫ j).app _ d).2, fun s hs => ?_⟩
  · have := hJ n
    exact (SSet.Ulift.small_obj_iff.{w, u, w + 1} D n).1 (small_map (e.app n).toEquiv)
  · let b : F _⦋0⦌ := ⟨s, (vertex_mem_fullSubcomplex_iff _).2 hs⟩
    refine ⟨e.inv.app _ (r.app _ b), ?_⟩
    have h := vertexIso_app_of_areNaturallyEquivalent
      ((show AreNaturallyEquivalent (𝟙 F) (r ≫ j) from ⟨H, H₀, H₁, hH⟩).comp_right
        (InfinityCat.fullSubcomplex C S).ι) b
    have he : e.hom.app _ (e.inv.app _ (r.app _ b)) = r.app _ b :=
      congrArg (fun φ : J ⟶ J => φ.app _ (r.app _ b)) e.inv_hom_id
    simp only [NatTrans.comp_app, CategoryTheory.types_comp_apply] at h ⊢
    rwa [he]

end InfinityCat
