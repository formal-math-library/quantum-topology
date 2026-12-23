import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Monadicity.EquivalenceCriterion
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowGood
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.InfinityCat.PresentableTensor.FullEmbedding
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Functors that are fully faithful on generators

Let `F : X ⟶ Y` be a functor of quasicategories that carries universal arrows of some objects of `X`
to universal arrows, and let these objects generate `X` under colimits that `F` preserves.  Then `F`
is an equivalence onto its essential image.

See more: J. Lurie, *Higher topos theory*, proof of Proposition 5.3.5.11.

## Main results

* `InfinityCat.isFullEmbedding_of_generates`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y M E : SSet.{u}}

/-- An object is initial over a map to a full part when it is over the map to the whole. -/
theorem IsInitialOver.of_comp_mono {q : X ⟶ M} {i : M ⟶ Y} [Mono i] {x : X _⦋0⦌}
    (h : IsInitialOver (q ≫ i) x) : IsInitialOver q x := fun n σ τ hστ hσ => by
  obtain ⟨l, hl, hlq⟩ := h n σ (τ ≫ i) (by rw [← Category.assoc, hστ, Category.assoc]) hσ
  exact ⟨l, hl, by rw [← cancel_mono i, Category.assoc, hlq]⟩

/-- **Functors that are fully faithful on generators.**  Let the objects of `S` have common
universal arrows with their images, and generate `X` under the colimits that `F` preserves.  Then
`F` is a full embedding. -/
theorem isFullEmbedding_of_generates [Quasicategory X] [Quasicategory Y] [Quasicategory E]
    (F : X ⟶ Y) {S : Set (X _⦋0⦌)}
    (hS : ∀ x ∈ S, ∃ (U : Y ⟶ E) (z : E _⦋0⦌) (e : Edge z ((F ≫ U).app _ x)),
      IsUniversalArrow (F ≫ U) e ∧ IsUniversalArrow U (d := F.app _ x) e)
    (hgen : ∀ P : Set (X _⦋0⦌), S ⊆ P → (∀ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌),
      IsColimitCocone h x → IsColimitCocone (h ≫ F) (F.app _ x) →
        (∀ k, (ι₀ ≫ h).app _ k ∈ P) → x ∈ P) → ∀ x, x ∈ P) : IsFullEmbedding F := by
  obtain ⟨Z, j, q, _, _, hj, hsurj, rfl⟩ := exists_innerFibration_factorisation F
  -- all objects are initial over the inner fibration
  have hq : ∀ z, IsInitialOver q z := fun z => by
    obtain ⟨x, rfl⟩ := hsurj z
    refine hgen {x | IsInitialOver q (j.app _ x)} (fun x hx => ?_) (fun K h x hh hF hk => ?_) x
    · obtain ⟨U, z, e, he, he'⟩ := hS x hx
      exact isInitialOver_of_isUniversalArrow q U e
        (IsUniversalArrow.of_equivalence_comp hj hsurj (H := q ≫ U) he) he'
    · refine ((hj.isColimitCocone_comp_iff hh.1).2 hh).isInitialOver (F := q) ?_ fun k => ?_
      · rw [Category.assoc]
        exact hF
      · exact hk k
  -- the inner fibration to the essential image
  let I := fullSubcomplex Y (imageClosure (j ≫ q))
  let q' : Z ⟶ (I : SSet.{u}) := Subcomplex.lift q (range_le_fullSubcomplex _ fun z => by
    obtain ⟨x, rfl⟩ := hsurj z
    exact app_mem_imageClosure (j ≫ q) x)
  have hq' : q' ≫ I.ι = q := Subcomplex.lift_ι _ _
  have e : toImageClosure (j ≫ q) = j ≫ q' := by
    rw [← cancel_mono I.ι, toImageClosure_ι, Category.assoc, hq']
  have : InnerFibration (q' ≫ I.ι) := hq' ▸ inferInstance
  have := innerFibration_of_comp_mono q' I.ι
  have : Quasicategory (I : SSet.{u}) := quasicategory_fullSubcomplex _
  rw [IsFullEmbedding, e]
  refine hj.comp (isEquivalence_of_isInitialOver_of_essSurj q' (P := Set.univ)
    (fun z _ => IsInitialOver.of_comp_mono (i := I.ι) (hq'.symm ▸ hq z))
    (fun z => ⟨z, trivial, Edge.id z, isInvertibleEdge_id z⟩) fun y => ?_)
  obtain ⟨x, hx⟩ := (vertex_mem_fullSubcomplex_iff _).1 y.2
  obtain ⟨m⟩ := vertexIso_fullSubcomplex (a := q'.app _ (j.app _ x)) (b := y) hx
  exact ⟨j.app _ x, trivial, exists_isInvertibleEdge_of_iso m⟩

end InfinityCat
