import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.LanglandsTheory.Tori.EquivalentPullbacks

/-!
# The sources of naturally equivalent maps of colours

Let a family `A` have colours in `Q` and a further structure `a : A ⟶ K` with the same image in
the base of the colours.  If colours and structure together form an isofibration, the pullbacks of
`A` along two maps into `Q` that are naturally equivalent over that base are equivalent over `K`,
by a map that is the identity on the sources.  This moves the family over the sources of one
Satake functor to that of a naturally equivalent one.

## Main results

* `LanglandsTheory.exists_isEquivalenceOver_source`: the equivalence of the sources.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsSpectral

namespace LanglandsTheory

variable {A K Q R T : SSet.{u}} {qK : K ⟶ T} {qQ : Q ⟶ T} {qR : R ⟶ T} {a : A ⟶ K}
  {colours : A ⟶ Q} {S S' : R ⟶ Q}

/-- The square of the source of `S` over the pairs of a structure and a source. -/
theorem isPullback_source (w : a ≫ qK = colours ≫ qQ) (hS : S ≫ qQ = qR) :
    IsPullback (pullback.fst colours S)
      (pullback.lift (pullback.fst colours S ≫ a) (pullback.snd colours S)
        (by rw [Category.assoc, w, pullback.condition_assoc, hS]) :
          pullback colours S ⟶ pullback qK qR)
      (pullback.lift a colours w : A ⟶ pullback qK qQ)
      (pullback.lift (pullback.fst qK qR) (pullback.snd qK qR ≫ S)
        (by rw [Category.assoc, hS, pullback.condition])) := by
  let g : pullback qK qR ⟶ pullback qK qQ :=
    pullback.lift (pullback.fst qK qR) (pullback.snd qK qR ≫ S)
      (by rw [Category.assoc, hS, pullback.condition])
  have right : IsPullback g (pullback.snd qK qR) (pullback.snd qK qQ) S := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback qK qQ).flip.flip
    rw [pullback.lift_fst, hS]
    exact IsPullback.of_hasPullback qK qR
  refine IsPullback.of_bot ?_ (pullback.hom_ext ?_ ?_) right
  · rw [pullback.lift_snd, pullback.lift_snd]
    exact IsPullback.of_hasPullback colours S
  · simp only [Category.assoc, pullback.lift_fst]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.condition]

/-- **The sources of two maps of colours that are naturally equivalent over the base are
equivalent** over the structure, strictly on the sources and, up to equivalence over the
structure, by the identity of the family. -/
theorem exists_isEquivalenceOver_source [InnerFibration qQ] [InnerFibration qR]
    (w : a ≫ qK = colours ≫ qQ)
    (hr : InfinityCat.IsIsofibration (pullback.lift a colours w : A ⟶ pullback qK qQ))
    [Quasicategory K] (hS : S ≫ qQ = qR) (hS' : S' ≫ qQ = qR)
    (h : AreNaturallyEquivalentOver qQ S S') :
    ∃ e : pullback colours S ⟶ pullback colours S',
      IsEquivalenceOver (pullback.fst colours S ≫ a) (pullback.fst colours S' ≫ a) e ∧
        AreNaturallyEquivalentOver a (e ≫ pullback.fst colours S') (pullback.fst colours S) ∧
          e ≫ pullback.snd colours S' = pullback.snd colours S := by
  let RK := pullback qK qR
  let g : RK ⟶ pullback qK qQ := pullback.lift (pullback.fst qK qR) (pullback.snd qK qR ≫ S)
    (by rw [Category.assoc, hS, pullback.condition])
  let g' : RK ⟶ pullback qK qQ := pullback.lift (pullback.fst qK qR) (pullback.snd qK qR ≫ S')
    (by rw [Category.assoc, hS', pullback.condition])
  have hfst : InnerFibration (pullback.fst qK qR) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback qK qR).flip
      InnerFibration.mem⟩
  have := quasicategory_of_innerFibration (pullback.fst qK qR)
  obtain ⟨t, t₀, t₁, tq, ht⟩ := h.exists_invertibleTransformation
  let v : RK ⊗ Δ[1] ⟶ pullback qK qQ :=
    pullback.lift (fst _ _ ≫ pullback.fst qK qR) (pullback.snd qK qR ▷ Δ[1] ≫ t)
      (by rw [Category.assoc, Category.assoc, tq, whiskerRight_fst_assoc, hS, pullback.condition])
  have v₀ : ι₀ ≫ v = g := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ι₀_fst_assoc])
    (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ι₀_comp_assoc, t₀])
  have v₁ : ι₁ ≫ v = g' := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ι₁_fst_assoc])
    (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ι₁_comp_assoc, t₁])
  have hv : IsInvertibleTransformation v := fun k => by
    refine isInvertibleEdge_of_isPullback (IsPullback.of_hasPullback qK qQ).flip _
      (isInvertibleEdge_of_edge_eq ?_ ((ht.restrict (pullback.snd qK qR)) k))
      (s := (pullback.fst qK qR).app _ k) ?_
    · refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
      rw [Category.assoc, pullback.lift_snd]
      rfl
    · change (pullback.fst qK qQ).app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst]
      exact component_fst_comp _ k
  obtain ⟨e, he, H, H₀, H₁, Hr, hH⟩ := exists_isEquivalenceOver_pullback hr v v₀ v₁ hv
  let I := (isPullback_source w hS).isoPullback
  let I' := (isPullback_source w hS').isoPullback
  let p : pullback colours S ⟶ RK := pullback.lift (pullback.fst colours S ≫ a)
    (pullback.snd colours S) (by rw [Category.assoc, w, pullback.condition_assoc, hS])
  let p' : pullback colours S' ⟶ RK := pullback.lift (pullback.fst colours S' ≫ a)
    (pullback.snd colours S') (by rw [Category.assoc, w, pullback.condition_assoc, hS'])
  have hI : I.hom ≫ pullback.snd _ g = p := IsPullback.isoPullback_hom_snd _
  have hI' : I'.hom ≫ pullback.snd _ g' = p' := IsPullback.isoPullback_hom_snd _
  obtain ⟨hes, d, hds, h₁, h₂⟩ := id he
  have hp : InnerFibration p :=
    ⟨MorphismProperty.of_isPullback (isPullback_source w hS) hr.2.2.1.mem⟩
  have hp' : InnerFibration p' :=
    ⟨MorphismProperty.of_isPullback (isPullback_source w hS') hr.2.2.1.mem⟩
  have hJ : I.inv ≫ p = pullback.snd _ g := by rw [← hI, I.inv_hom_id_assoc]
  have hJ' : I'.inv ≫ p' = pullback.snd _ g' := by rw [← hI', I'.inv_hom_id_assoc]
  let E := I.hom ≫ e ≫ I'.inv
  have hEp : E ≫ p' = p := by simp only [E, Category.assoc, hJ', hes, hI]
  have hDp : (I'.hom ≫ d ≫ I.inv) ≫ p = p' := by simp only [Category.assoc, hJ, hds, hI']
  have hq : InnerFibration (pullback.fst colours S ≫ a) := by
    rw [show pullback.fst colours S ≫ a = p ≫ pullback.fst qK qR from
      (pullback.lift_fst _ _ _).symm]
    exact ⟨innerFibrations.comp_mem _ _ hp.mem hfst.mem⟩
  have hq' : InnerFibration (pullback.fst colours S' ≫ a) := by
    rw [show pullback.fst colours S' ≫ a = p' ≫ pullback.fst qK qR from
      (pullback.lift_fst _ _ _).symm]
    exact ⟨innerFibrations.comp_mem _ _ hp'.mem hfst.mem⟩
  refine ⟨E, ⟨?_, I'.hom ≫ d ≫ I.inv, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [p, p', Category.assoc, pullback.lift_fst] using
      congrArg (· ≫ pullback.fst qK qR) hEp
  · simpa only [p, p', Category.assoc, pullback.lift_fst] using
      congrArg (· ≫ pullback.fst qK qR) hDp
  · have := areNaturallyEquivalentOver_comp_base
      (r := pullback.fst colours S ≫ a) (m := pullback.fst qK qR) I.inv
      (by rw [show pullback.fst colours S ≫ a = p ≫ pullback.fst qK qR from
        (pullback.lift_fst _ _ _).symm, reassoc_of% hJ])
      (CatTransfer.areNaturallyEquivalentOver_comp_left I.hom h₁)
    convert this using 1
    · exact ((congrArg (· ≫ I.inv) (Category.comp_id I.hom)).trans I.hom_inv_id).symm
    · simp [E]
  · have := areNaturallyEquivalentOver_comp_base
      (r := pullback.fst colours S' ≫ a) (m := pullback.fst qK qR) I'.inv
      (by rw [show pullback.fst colours S' ≫ a = p' ≫ pullback.fst qK qR from
        (pullback.lift_fst _ _ _).symm, reassoc_of% hJ'])
      (CatTransfer.areNaturallyEquivalentOver_comp_left I'.hom h₂)
    convert this using 1
    · simp [E]
    · exact ((congrArg (· ≫ I'.inv) (Category.comp_id I'.hom)).trans I'.hom_inv_id).symm
  · have ha : InnerFibration a := by
      rw [show a = pullback.lift a colours w ≫ pullback.fst qK qQ from
        (pullback.lift_fst _ _ _).symm]
      exact ⟨innerFibrations.comp_mem _ _ hr.2.2.1.mem (MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback qK qQ).flip InnerFibration.mem)⟩
    have := hr.1
    refine areNaturallyEquivalentOver_symm (areNaturallyEquivalentOver_of_transformation
      (I.hom ▷ Δ[1] ≫ H) ?_ ?_ ?_ (hH.restrict I.hom))
    · rw [ι₀_comp_assoc, H₀, IsPullback.isoPullback_hom_fst]
    · rw [ι₁_comp_assoc, H₁]
      simp only [E, Category.assoc]
      rw [IsPullback.isoPullback_inv_fst]
    · have := congrArg (· ≫ pullback.fst qK qQ) Hr
      simp only [v, Category.assoc, pullback.lift_fst] at this
      rw [Category.assoc, this, whiskerRight_fst_assoc, whiskerRight_fst_assoc, reassoc_of% hI]
      simp only [p, pullback.lift_fst]
  · simpa only [p, p', Category.assoc, pullback.lift_snd] using
      congrArg (· ≫ pullback.snd qK qR) hEp

end LanglandsTheory
