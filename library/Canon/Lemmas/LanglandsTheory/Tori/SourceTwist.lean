import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange
import Canon.Lemmas.LanglandsTheory.Tori.SourceTransfer

/-!
# Sources along an equivalence

The base change of an isofibration along an equivalence is an equivalence.  So the source of a map
of colours preceded by a twist is equivalent to the source of the map, by the map that twists the
colours and is the identity on the family.

## Main results

* `LanglandsTheory.exists_isEquivalenceOver_twistedSource`: the equivalence of the sources.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsSpectral

namespace LanglandsTheory

variable {A K R Q T : SSet.{u}} {qK : K ⟶ T} {qQ : Q ⟶ T} {qR : R ⟶ T} {a : A ⟶ K}
  {colours : A ⟶ Q} {S S' : R ⟶ Q}

/-- **The source of a map that is naturally equivalent to a twist followed by another is
equivalent to the source of the other**, over the structure, by a map that twists the sources
and is, up to equivalence over the structure, the identity of the family. -/
theorem exists_isEquivalenceOver_twistedSource [InnerFibration qQ]
    (hR : InfinityCat.IsIsofibration qR) [Quasicategory K] (w : a ≫ qK = colours ≫ qQ)
    (hr : InfinityCat.IsIsofibration (pullback.lift a colours w : A ⟶ pullback qK qQ))
    (hS : S ≫ qQ = qR) {t : R ⟶ R} (ht : IsEquivalenceOver qR qR t)
    (h : AreNaturallyEquivalentOver qQ S' (t ≫ S)) :
    ∃ E : pullback colours S' ⟶ pullback colours S,
      IsEquivalenceOver (pullback.fst colours S' ≫ a) (pullback.fst colours S ≫ a) E ∧
        AreNaturallyEquivalentOver a (E ≫ pullback.fst colours S) (pullback.fst colours S') ∧
          E ≫ pullback.snd colours S = pullback.snd colours S' ≫ t := by
  have := hR.1
  have := hR.2.1
  have := hR.2.2.1
  have := hr.1
  have htS : (t ≫ S) ≫ qQ = qR := by rw [Category.assoc, hS, ht.1]
  have hS' : S' ≫ qQ = qR := by
    obtain ⟨H, -, h₁, hH, -⟩ := h.exists_invertibleTransformation
    rw [← htS, ← h₁, Category.assoc, hH, ι₁_fst_assoc]
  have hfst : InfinityCat.IsIsofibration (pullback.fst qK qR) :=
    hR.of_isPullback (IsPullback.of_hasPullback qK qR).flip
  have := hfst.1
  let τ : pullback qK qR ⟶ pullback qK qR :=
    pullback.lift (pullback.fst qK qR) (pullback.snd qK qR ≫ t)
      (by rw [Category.assoc, ht.1, pullback.condition])
  have hτ : IsEquivalence τ := ht.isEquivalence_baseChange
    (IsPullback.of_hasPullback qK qR).flip (IsPullback.of_hasPullback qK qR).flip
    (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
  let u := pullbackPrecomp colours t S
  have hu₂ : u ≫ pullback.snd colours S = pullback.snd colours (t ≫ S) ≫ t :=
    pullback.lift_snd _ _ _
  have hu₁ : u ≫ pullback.fst colours S = pullback.fst colours (t ≫ S) := pullback.lift_fst _ _ _
  have hu : IsEquivalence u := isEquivalence_of_isPullback_precomp
    (isEquivalence_pullbackPrecomp hr hτ _) (isPullback_source w htS) (isPullback_source w hS)
    (pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (τ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))).symm)
      ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (τ ≫ ·) (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ S) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _))))).symm))
    u hu₁ (pullback.hom_ext
      (((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) hu₁)))).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
          (pullback.lift_fst _ _ _))).symm)
      (((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (pullback.lift_snd _ _ _)).trans hu₂)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) (pullback.lift_snd _ _ _))))).symm))
  have hiso : ∀ {S₀ : R ⟶ Q}, S₀ ≫ qQ = qR →
      InfinityCat.IsIsofibration (pullback.fst colours S₀ ≫ a) := fun h₀ => by
    have := isIsofibration_comp (hr.of_isPullback (isPullback_source w h₀)) hfst
    rwa [pullback.lift_fst] at this
  have := (hiso hS).2.2.1
  have := (hiso hS').2.2.1
  have := (hiso hS').1
  have := (hiso hS).1
  obtain ⟨G, H, L, hG, ⟨H₀, H₁, hH, hHi⟩, L₀, L₁, hL, hLi⟩ :=
    hu.exists_inverse_over_isofibration (hiso htS) (s := pullback.fst colours S ≫ a)
      (by rw [reassoc_of% hu₁])
  have hua : u ≫ pullback.fst colours S ≫ a = pullback.fst colours (t ≫ S) ≫ a := by
    rw [reassoc_of% hu₁]
  have := (hiso htS).1
  have := (hiso htS).2.2.1
  have hu' : IsEquivalenceOver (pullback.fst colours (t ≫ S) ≫ a)
      (pullback.fst colours S ≫ a) u :=
    ⟨hua, G, hG, areNaturallyEquivalentOver_symm (areNaturallyEquivalentOver_of_transformation
      H H₀ H₁ (hH.trans (by rw [Category.assoc, hG, hua])) hHi),
      areNaturallyEquivalentOver_of_transformation L L₀ L₁
        (hL.trans (by rw [Category.assoc, hua, hG])) hLi⟩
  obtain ⟨e, he, hea, hes⟩ := exists_isEquivalenceOver_source w hr hS' htS h
  refine ⟨e ≫ u, isEquivalenceOver_comp he hu', ?_, ?_⟩
  · rwa [Category.assoc, hu₁]
  · rw [Category.assoc, hu₂, reassoc_of% hes]

end LanglandsTheory
