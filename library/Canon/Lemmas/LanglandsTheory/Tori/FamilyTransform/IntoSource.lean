import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus

/-!
# Maps into the source of a map of colours

A map of families that keeps a structure and, after a map of colours, the colours only up to
natural equivalence becomes, by lifting invertible transformations along isofibrations, a naturally
equivalent map that keeps both strictly, so a map into the family over the source of the map of
colours that is the identity on the sources.

See more: Lurie, *Higher topos theory*, Corollary 2.4.6.5.

## Main results

* `LanglandsTheory.FamilyTransform.exists_strict_map`: keeping a structure strictly.
* `LanglandsTheory.FamilyTransform.exists_map_into_source`: the map into the source.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory.FamilyTransform

variable {A B K Q R S T : SSet.{u}} {q : A ⟶ S} [InnerFibration q]

/-- **A map that keeps a structure up to natural equivalence over the base is naturally
equivalent to one that keeps it strictly.** -/
theorem exists_strict_map {r : A ⟶ K} {qK : K ⟶ S} (hr : InfinityCat.IsIsofibration r)
    (hrq : r ≫ qK = q) (f : B ⟶ A) {g : B ⟶ K}
    (h : AreNaturallyEquivalentOver qK (f ≫ r) g) :
    ∃ f' : B ⟶ A, f' ≫ r = g ∧ f' ≫ q = f ≫ q ∧ AreNaturallyEquivalentOver q f f' := by
  obtain ⟨v, v₀, v₁, vq, hv⟩ := h.exists_invertibleTransformation
  obtain ⟨H, H₀, Hv, hH⟩ := hr.exists_lift_transformation f v v₀.symm hv
  have hHq : H ≫ q = fst B Δ[1] ≫ f ≫ q := by
    rw [← hrq, ← Category.assoc H, Hv, vq, Category.assoc]
  refine ⟨ι₁ ≫ H, by rw [Category.assoc, Hv, v₁], by rw [Category.assoc, hHq, ι₁_fst_assoc],
    areNaturallyEquivalentOver_of_transformation H H₀ rfl hHq hH⟩

/-- **A map into the source of a map of colours.** -/
theorem exists_map_into_source {qQ : Q ⟶ T} [InnerFibration qQ] [Quasicategory Q] [Quasicategory A] {qK : K ⟶ S} {m : S ⟶ T}
    {a : A ⟶ K} {colours : A ⟶ Q} (haq : a ≫ qK = q) (hcq : a ≫ qK ≫ m = colours ≫ qQ)
    (ha : InfinityCat.IsIsofibration a)
    (hr : InfinityCat.IsIsofibration
      (pullback.lift a colours hcq :
        A ⟶ Limits.pullback (qK ≫ m) qQ))
    {f : B ⟶ A} {g : B ⟶ K} (hg : AreNaturallyEquivalentOver qK (f ≫ a) g) {S₀ : R ⟶ Q}
    {coloursB : B ⟶ R} (hcol : AreNaturallyEquivalentOver qQ (f ≫ colours) (coloursB ≫ S₀)) :
    ∃ Ψ : B ⟶ Limits.pullback colours S₀,
      Ψ ≫ pullback.snd colours S₀ = coloursB ∧ Ψ ≫ pullback.fst colours S₀ ≫ a = g ∧
        Ψ ≫ pullback.fst colours S₀ ≫ q = f ≫ q ∧
        AreNaturallyEquivalentOver q f (Ψ ≫ pullback.fst colours S₀) := by
  have hcq' : colours ≫ qQ = q ≫ m := by rw [← hcq, reassoc_of% haq]
  obtain ⟨f₁, hf₁a, hf₁q, hf₁⟩ := exists_strict_map ha haq f hg
  obtain ⟨t, t₀, t₁, tq, ht⟩ := hf₁.exists_invertibleTransformation
  have hc : AreNaturallyEquivalentOver qQ (f ≫ colours) (f₁ ≫ colours) := by
    refine areNaturallyEquivalentOver_of_transformation (t ≫ colours) (by rw [reassoc_of% t₀])
      (by rw [reassoc_of% t₁]) ?_ fun x => ?_
    · rw [Category.assoc, hcq', reassoc_of% tq, Category.assoc, hcq']
    · exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map colours)
        (yonedaEquiv_comp _ _).symm ((ht x).map colours)
  obtain ⟨v, v₀, v₁, vq, hv⟩ := (areNaturallyEquivalentOver_trans
    (areNaturallyEquivalentOver_symm hc) hcol).exists_invertibleTransformation
  let w : B ⊗ Δ[1] ⟶ Limits.pullback (qK ≫ m) qQ :=
    pullback.lift (fst B Δ[1] ≫ g) v (by
      simp only [Category.assoc, vq, hcq', ← hf₁a, reassoc_of% haq])
  have hw : IsInvertibleTransformation w := fun k => by
    refine isInvertibleEdge_of_isPullback (IsPullback.of_hasPullback (qK ≫ m) qQ).flip _
      (isInvertibleEdge_of_edge_eq ?_ (hv k)) (s := g.app _ k) ?_
    · refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
      rw [Category.assoc, pullback.lift_snd]
      rfl
    · change (pullback.fst (qK ≫ m) qQ).app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst]
      exact component_fst_comp _ k
  obtain ⟨H, H₀, Hw, hH⟩ := hr.exists_lift_transformation f₁ w (by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, ι₀_fst_assoc, hf₁a]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, v₀]) hw
  have Ha : H ≫ a = fst B Δ[1] ≫ g := by
    have := Hw =≫ pullback.fst _ _
    rwa [Category.assoc, pullback.lift_fst, pullback.lift_fst] at this
  have Hc : H ≫ colours = v := by
    have := Hw =≫ pullback.snd _ _
    rwa [Category.assoc, pullback.lift_snd, pullback.lift_snd] at this
  refine ⟨pullback.lift (ι₁ ≫ H) coloursB (by rw [Category.assoc, Hc, v₁]),
    pullback.lift_snd _ _ _, by rw [pullback.lift_fst_assoc, Category.assoc, Ha, ι₁_fst_assoc],
    ?_, ?_⟩
  · rw [pullback.lift_fst_assoc, ← haq, Category.assoc, reassoc_of% Ha, ι₁_fst_assoc,
      ← hf₁a, Category.assoc, haq, hf₁q]
  · rw [pullback.lift_fst]
    refine areNaturallyEquivalentOver_trans hf₁
      (areNaturallyEquivalentOver_of_transformation H H₀ rfl ?_ hH)
    rw [← haq, reassoc_of% Ha, ← hf₁a, Category.assoc]

end LanglandsTheory.FamilyTransform
