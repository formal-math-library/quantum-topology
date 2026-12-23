import Canon.InfinityCat.Conservative
import Canon.Lemmas.InfinityCat.InitialOverInvertible
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowGood
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique
import Canon.Lemmas.InfinityCat.Proofs.ConservativeGeneration

/-!
# Comparing two conservative functors with the same universal arrows

Let `R : D ⟶ D'` be a map of quasicategories and `G' : D' ⟶ E` one such that `G'` and `R ≫ G'` are
conservative, each object of `E` has a universal arrow to `R ≫ G'` that `R` carries to one to
`G'`, sources have pushouts and sequential colimits, `R` preserves these and `G'` sequential
colimits.  Then `R` is an equivalence: the free objects generate both sides, on `D` they are
initial over `R`, and so is everything they generate.  This is the comparison of monadic functors
(Lurie, *Higher algebra*, Corollary 4.7.3.16) without monads or bar resolutions.

## Main results

* `InfinityCat.isEquivalence_of_innerFibration_of_conservative`: for an inner fibration `R`.
* `InfinityCat.isEquivalence_of_conservative_comparison`: in general.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open SSet.Truncated (HomotopyCategory)

variable {D D' E : SSet.{u}} [Quasicategory D] [Quasicategory D'] [Quasicategory E]

omit [Quasicategory D] in
/-- A colimit of a diagram whose values are equivalent to images of vertices initial over an inner
fibration that preserves such colimits is equivalent to the image of one. -/
theorem exists_isInitialOver_of_isColimitCocone (R : D ⟶ D') [InnerFibration R] {K : SSet.{u}}
    (hD : HasColimitsOfShape K D) (hR : PreservesColimitsOfShape K R)
    {h : K ⊗ Δ[1] ⟶ D'} {x : D' _⦋0⦌} (hh : IsColimitCocone h x)
    (hval : ∀ k, ∃ d, IsInitialOver R d ∧
      ∃ e : Edge (R.app _ d) ((ι₀ ≫ h).app _ k), IsInvertibleEdge e) :
    ∃ d, IsInitialOver R d ∧ ∃ e : Edge (R.app _ d) x, IsInvertibleEdge e := by
  choose d hd e he using hval
  obtain ⟨B, hB, hBe⟩ := exists_areNaturallyEquivalent_of_vertices _ _ e he
  obtain ⟨V, hVR, hV⟩ := exists_lift_of_isInitialOver B d (fun k => (hB k).symm) hd
  obtain ⟨g, y, hg₀, hg⟩ := hD V
  have hgR : IsColimitCocone (g ≫ R) (R.app _ y) := hR g y hg
  refine ⟨y, hg.isInitialOver hgR fun k => ?_, ?_⟩
  · rw [hg₀, hV]
    exact hd k
  obtain ⟨i⟩ := areNaturallyEquivalent_iff_nonempty_iso.1 hBe
  obtain ⟨j⟩ := hgR.nonempty_iso_of_isIso hh (by rw [reassoc_of% hg₀, hVR]) rfl i
  exact exists_isInvertibleEdge_of_iso j

/-- **The comparison along an inner fibration.** -/
theorem isEquivalence_of_innerFibration_of_conservative (R : D ⟶ D') [InnerFibration R]
    (G' : D' ⟶ E) (hcons : IsConservative (R ≫ G')) (hcons' : IsConservative G')
    (hL : ∀ x : E _⦋0⦌, ∃ (d : D _⦋0⦌) (e : Edge x ((R ≫ G').app _ d)),
      IsUniversalArrow (R ≫ G') e ∧ IsUniversalArrow G' (d := R.app _ d) e)
    (hD : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) D)
    (hDseq : HasColimitsOfShape natNerve.{u} D)
    (hD' : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) D')
    (hD'seq : HasColimitsOfShape natNerve.{u} D') (hEseq : HasColimitsOfShape natNerve.{u} E)
    (hR : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) R)
    (hRseq : PreservesColimitsOfShape natNerve.{u} R)
    (hG' : PreservesColimitsOfShape natNerve.{u} G') :
    IsEquivalence R := by
  have hgood : ∀ d, IsInitialOver R d := by
    refine mem_of_isUniversalArrow_of_conservative (G := R ≫ G') (P := {d | IsInitialOver R d})
      (fun x => ?_) hD hDseq hEseq ?_ ?_ ?_ ?_ ?_ ?_
    · obtain ⟨d, e, he, -⟩ := hL x
      exact ⟨d, e, he⟩
    · intro h x hh
      rw [← Category.assoc, NatTrans.comp_app_apply]
      exact hG' _ _ (hRseq h x hh)
    · exact fun f hf => (isInvertibleEdge_iff_isIso_class f).1
        (hcons f ((isInvertibleEdge_iff_isIso_class _).2 hf))
    · intro x d e he
      obtain ⟨d₀, e₀, he₀, he₀'⟩ := hL x
      obtain ⟨g, hg⟩ := he₀.exists_isInvertibleEdge he
      exact (isInitialOver_of_isUniversalArrow R G' e₀ he₀ he₀').of_invertible_edge g hg
    · exact fun h x hh hv => hh.isInitialOver (hR h x hh) hv
    · exact fun h x hh hv => hh.isInitialOver (hRseq h x hh) hv
    · exact fun f hf ha => IsInitialOver.of_invertible_edge f
        ((isInvertibleEdge_iff_isIso_class f).2 hf) ha
  have himage : ∀ m : D' _⦋0⦌, ∃ d, IsInitialOver R d ∧
      ∃ e : Edge (R.app _ d) m, IsInvertibleEdge e := by
    refine mem_of_isUniversalArrow_of_conservative (G := G')
      (P := {m | ∃ d, IsInitialOver R d ∧ ∃ e : Edge (R.app _ d) m, IsInvertibleEdge e})
      (fun x => ?_) hD' hD'seq hEseq hG' ?_ ?_ ?_ ?_ ?_
    · obtain ⟨d, e, -, he'⟩ := hL x
      exact ⟨R.app _ d, e, he'⟩
    · exact fun f hf => (isInvertibleEdge_iff_isIso_class f).1
        (hcons' f ((isInvertibleEdge_iff_isIso_class _).2 hf))
    · intro x m e he
      obtain ⟨d₀, e₀, -, he₀⟩ := hL x
      exact ⟨d₀, hgood d₀, he₀.exists_isInvertibleEdge he⟩
    · exact fun h x hh hv => exists_isInitialOver_of_isColimitCocone R hD hR hh hv
    · exact fun h x hh hv => exists_isInitialOver_of_isColimitCocone R hDseq hRseq hh hv
    · rintro a b f hf ⟨d, hd, e, he⟩
      refine ⟨d, hd, ?_⟩
      have := (isInvertibleEdge_iff_isIso_class e).1 he
      exact exists_isInvertibleEdge_of_iso
        (asIso (HomotopyCategory.homMk e.toTruncated) ≪≫ asIso (HomotopyCategory.homMk f.toTruncated))
  refine isEquivalence_of_isInitialOver_of_essSurj R (P := Set.univ) (fun d _ => hgood d)
    (fun d => ⟨d, trivial, Edge.id d, isInvertibleEdge_id _⟩) fun m => ?_
  obtain ⟨d, -, he⟩ := himage m
  exact ⟨d, trivial, he⟩

/-- **The comparison.**  A map between quasicategories with pushouts and sequential colimits that
preserves them is an equivalence when, over a target with sequential colimits, both are conservative, the second preserves sequential colimits and every
object has a universal arrow to the first that the map carries to one to the second. -/
theorem isEquivalence_of_conservative_comparison (R : D ⟶ D') (G' : D' ⟶ E)
    (hcons : IsConservative (R ≫ G')) (hcons' : IsConservative G')
    (hL : ∀ x : E _⦋0⦌, ∃ (d : D _⦋0⦌) (e : Edge x ((R ≫ G').app _ d)),
      IsUniversalArrow (R ≫ G') e ∧ IsUniversalArrow G' (d := R.app _ d) e)
    (hD : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) D)
    (hDseq : HasColimitsOfShape natNerve.{u} D)
    (hD' : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) D')
    (hD'seq : HasColimitsOfShape natNerve.{u} D') (hEseq : HasColimitsOfShape natNerve.{u} E)
    (hR : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) R)
    (hRseq : PreservesColimitsOfShape natNerve.{u} R)
    (hG' : PreservesColimitsOfShape natNerve.{u} G') :
    IsEquivalence R := by
  obtain ⟨D₁, j, q, _, hq, hj, hsurj, rfl⟩ := exists_innerFibration_factorisation R
  obtain ⟨-, -, k, hjk, hkj⟩ := id hj
  have hk : IsEquivalence k := ⟨inferInstance, inferInstance, j, hkj.symm, hjk.symm⟩
  have hkR : AreNaturallyEquivalent (k ≫ j ≫ q) q := by
    have := hkj.comp_right q
    rwa [Category.assoc, Category.id_comp] at this
  have hpres : ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {F : X ⟶ Y},
      IsEquivalence F → ∀ K : SSet.{u}, PreservesColimitsOfShape K F := by
    intro X Y _ _ F hF K h x hh
    obtain ⟨G, ⟨a⟩, -, -⟩ := exists_adjoints_of_isEquivalence
      (Φ := (ObjectProperty.homMk F : (⟨X, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Y, inferInstance⟩))
      hF
    obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory _ G).2 ⟨a⟩
    exact adj.isColimitCocone_comp hh
  have hcol : ∀ {K : SSet.{u}}, HasColimitsOfShape K D → HasColimitsOfShape K D₁ := by
    intro K hK p
    obtain ⟨h, x, hh₀, hh⟩ := hK (p ≫ k)
    have hp : AreNaturallyEquivalent (ι₀ ≫ h ≫ j) p := by
      rw [← Category.assoc, hh₀, Category.assoc]
      have := hkj.comp_left p
      rwa [Category.comp_id] at this
    obtain ⟨h', x', h₀, hh', -⟩ := (hpres hj K h x hh).exists_of_areNaturallyEquivalent hp
    exact ⟨h', x', h₀, hh'⟩
  have hqpres : ∀ {K : SSet.{u}}, PreservesColimitsOfShape K (j ≫ q) →
      PreservesColimitsOfShape K q := by
    intro K hK h x hh
    refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hkR hh.1).1 ?_
    have := hK _ _ (hpres hk K h x hh)
    rw [Category.assoc, ← NatTrans.comp_app_apply] at this
    exact this
  have hconsk : IsConservative k := fun a b e he => by
    refine (IsConservative.of_areNaturallyEquivalent (f := 𝟙 D₁) (fun a b e he => ?_) hkj.symm)
      e ?_
    · exact isInvertibleEdge_of_edge_eq (f := e.map (𝟙 D₁)) rfl he
    · exact isInvertibleEdge_of_edge_eq (f := (e.map k).map j) rfl (he.map j)
  have hcons₁ : IsConservative (q ≫ G') := by
    refine IsConservative.of_areNaturallyEquivalent (f := k ≫ (j ≫ q) ≫ G') (fun a b e he => ?_) ?_
    · exact hconsk e (hcons (e.map k) (isInvertibleEdge_of_edge_eq rfl he))
    · have := hkR.comp_right G'
      rwa [Category.assoc] at this
  refine hj.comp (isEquivalence_of_innerFibration_of_conservative q G' hcons₁ hcons'
    (fun x => ?_) (hcol hD) (hcol hDseq) hD' hD'seq hEseq (hqpres hR) (hqpres hRseq) hG')
  obtain ⟨d, e, he, he'⟩ := hL x
  exact ⟨j.app _ d, e, IsUniversalArrow.of_equivalence_comp hj hsurj (H := q ≫ G')
    he, he'⟩

end InfinityCat
