/-
Bimodule categories whose 1-morphism is a split monomorphism.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.ArrowClasses
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.IsoEquivalent

/-!
# Retractions of labelled 1-morphisms

* `FurtherNotions.FusionAlgebraExample.exists_composite_of_isSplitMono`: if the 1-morphism of a
  bimodule category `M` is a split monomorphism of the homotopy category, then `M` composes with
  some bimodule category to the identity bimodule category, up to equivalence.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  FurtherTheory.FusionLoops FurtherTheory.FusionLoops.HigherCat

noncomputable section

namespace FurtherNotions.FusionAlgebraExample

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {B C D : FinTensorCat.{w, w, w + 1} k}

/-- The class of a composite of bimodule categories is the composite of the classes. -/
theorem homMk_one_comp {M : FinBimodCat k B C} {N : FinBimodCat k C D} {Q : FinBimodCat k B D}
    (c : FinBimodCat.Composite M N Q) :
    hoCat.homMk (P.one M) ≫ hoCat.homMk (P.one N) = hoCat.homMk (P.one Q) := by
  obtain ⟨t, ht, -⟩ := P.composition B C D
  obtain ⟨a, b, e, -⟩ := FusionFieldTheory.exists_natIso_of_isNaturalCompositeAt ht
  let τ : Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D) (Q : FinBimodCat k B D),
    FinBimodCat.Composite M N Q := ⟨M, N, Q, c⟩
  have key : ∀ {x y : (A.obj (1 : ℕ)).Obj} {f g : ((A.obj (1 : ℕ)).homSpace x y).Obj},
      (hoCat.mk f ≅ hoCat.mk g) → hoCat.homMk f = hoCat.homMk g := fun i =>
    hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace P.complete _ _) i)
  rw [← key (a τ), ← key (b τ), ← key (e τ)]
  exact hoCat.homMk_comp (t τ)

/-- If the 1-morphism of the bimodule category `M` is a split monomorphism of the homotopy category,
then `M` composes with some bimodule category to the identity, up to equivalence. -/
theorem exists_composite_of_isSplitMono (M : FinBimodCat k C D)
    (h : IsSplitMono (hoCat.homMk (P.one M))) :
    ∃ (N : FinBimodCat k D C) (Q : FinBimodCat k C C), Nonempty (FinBimodCat.Composite M N Q) ∧
      Nonempty (Bicategory.Equivalence Q (FinBimodCat.regular C)) := by
  obtain ⟨b, hb⟩ := FusionFieldTheory.exists_homMk_eq P.complete
    (retraction (hoCat.homMk (P.one M)))
  obtain ⟨N, hN⟩ := P.one_essSurj b
  obtain ⟨Q, ⟨c⟩⟩ := FinBimodCat.exists_composite M N
  refine ⟨N, Q, ⟨c⟩, P.one_equiv_iff.1 ((FusionFieldTheory.homMk_eq_iff P.complete).1 ?_)⟩
  rw [← homMk_one_comp P c, hoCat.homMk_eq_of_isEquivalentObj hN, hb, IsSplitMono.id,
    hoCat.homMk_eq_of_isEquivalentObj (P.one_regular C), hoCat.homMk_idHom]

end FurtherNotions.FusionAlgebraExample
