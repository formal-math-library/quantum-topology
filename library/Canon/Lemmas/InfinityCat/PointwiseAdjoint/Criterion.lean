import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward

/-!
# Sections of left fibrations compared pointwise along a map

Let `m : M ⟶ K` and `p : W ⟶ Z` be left fibrations, `z : Z ⟶ K` a map to a quasicategory and
`c` a map to `W` from the triples of a point of `M`, an arrow out of its image and a point of `Z`
over the end of the arrow, over the ends.  Then `c` sends maps `T ⟶ M` over `K` to maps out of the
triples of `T`.  If it does so by weak equivalences for the vertices of `K`, it does so for every
`T`; for `T = K` this compares the sections of `m` with those of `p`.

With `M`, `W` the spaces of arrows between values of sections of a coCartesian fibration, this is
the criterion for a section to be the value of a right adjoint of restriction along `z` that only
looks at each point, the pointwise formula for right Kan extensions.

## Main results

* `InfinityCat.isWeakEquivalence_triplesPush`: the criterion.
* `InfinityCat.exists_triples_extension`: a map out of pairs extends to the triples.
* `InfinityCat.isWeakEquivalence_sectionsMap`: the criterion read on sections.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {K Z W M : SSet.{u}} {z : Z ⟶ K} {p : W ⟶ Z} {m : M ⟶ K}

/-- Composition of maps to `M` with a map out of the triples of `M`, on spaces of maps. -/
def triplesPush (c : arrowTriples m z ⟶ W) (hc : c ≫ p = tripleEnd m z) (T : Over K) :
    mapOver T.hom m ⟶ mapOver (tripleEnd T.hom z) p :=
  mapOver.postcomp T.hom (endsPushforward.lift (Over.mk m) c hc).left
      (Over.w (endsPushforward.lift (Over.mk m) c hc)) ≫ endsPushforward.curriedMap z p T

/-- The composite is formed on cylinders of triples. -/
theorem triplesPush_app_val (c : arrowTriples m z ⟶ W) (hc : c ≫ p = tripleEnd m z) (T : Over K)
    {n : SimplexCategoryᵒᵖ} (h : (mapOver T.hom m).obj n) :
    ((triplesPush c hc T).app n h).1 =
      mappingFibration.cylinderTriple T.hom z _ ≫ arrowTriplesMap h.1 h.2 z ≫ c := by
  let φ := endsPushforward.lift (Over.mk m) c hc
  let C := mappingFibration.cylinderOver T (SSet.stdSimplex.obj n.unop)
  let h' : C ⟶ Over.mk m := Over.homMk h.1 h.2
  have e : endsPushforward.adjunctMap (h' ≫ φ) = arrowTriplesMap h.1 h.2 z ≫ c :=
    (endsPushforward.adjunctMap_naturality h' φ).trans
      (congrArg (_ ≫ ·) (endsPushforward.adjunctMap_lift (Over.mk m) c hc))
  change mappingFibration.cylinderTriple T.hom z _ ≫ endsPushforward.adjunctMap
    (endsPushforward.cylinderHom ((mapOver.postcomp T.hom φ.left (Over.w φ)).app n h)) = _
  have e' : endsPushforward.cylinderHom ((mapOver.postcomp T.hom φ.left (Over.w φ)).app n h) =
      h' ≫ φ := Over.OverMorphism.ext rfl
  rw [e', e]

/-- **The pointwise criterion.**  If composition with a map out of the triples is a weak
equivalence at every vertex, it is one on maps out of every simplicial set over the base. -/
theorem isWeakEquivalence_triplesPush [SSet.Quasicategory K] (hm : SSet.leftFibrations m)
    (hp : SSet.leftFibrations p) (c : arrowTriples m z ⟶ W) (hc : c ≫ p = tripleEnd m z)
    (h : ∀ y : K _⦋0⦌, HigherCat.IsWeakEquivalence
      (triplesPush c hc (Over.mk (SSet.const y : Δ[0] ⟶ K))))
    (T : Over K) : HigherCat.IsWeakEquivalence (triplesPush c hc T) := by
  let φ := endsPushforward.lift (Over.mk m) c hc
  have hφ : φ.left ≫ (endsPushforward z p).hom = m := Over.w φ
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩⟩ :=
    hm.exists_inverse_over (endsPushforward.leftFibrations_hom hp) φ.left hφ fun y ↦ by
      have h' : HigherCat.IsWeakEquivalence
          (mapOver.postcomp (SSet.const y : Δ[0] ⟶ K) φ.left hφ) :=
        (HigherCat.isWeakEquivalence_of_isIso (endsPushforward.curriedMap z p
          (Over.mk (SSet.const y : Δ[0] ⟶ K)))).of_comp_right (h y)
      refine (HigherCat.isWeakEquivalence_of_isIso (mapOver.pointIso m y).hom).of_comp_left ?_
      rw [← mapOver.pointIso_hom_naturality]
      exact h'.comp (HigherCat.isWeakEquivalence_of_isIso _)
  exact (mapOver.isWeakEquivalence_postcomp T.hom φ.left hφ g hg Φ hΦ₀ hΦ₁ hΦ Ψ hΨ₀ hΨ₁ hΨ).comp
    (HigherCat.isWeakEquivalence_of_isIso _)

/-- A map out of the pairs over the points of `Z` extends to the triples over their ends. -/
theorem exists_triples_extension (hm : SSet.leftFibrations m) (c₀ : pullback m z ⟶ W)
    (hc₀ : c₀ ≫ p = pullback.snd m z) :
    ∃ c : arrowTriples m z ⟶ W, c ≫ p = tripleEnd m z ∧ constTriple m z ≫ c = c₀ := by
  obtain ⟨r, H, hr, hr', -⟩ := exists_deformation_over_ends m z hm
  exact ⟨r ≫ c₀, by rw [Category.assoc, hc₀, hr], by rw [reassoc_of% hr']⟩

/-- **The criterion on sections.**  Composition of sections of `m` with the restriction of `c` to
constant arrows is then a weak equivalence to the sections of `p`. -/
theorem isWeakEquivalence_sectionsMap [SSet.Quasicategory K] (hm : SSet.leftFibrations m)
    (hp : SSet.leftFibrations p) (c : arrowTriples m z ⟶ W) (hc : c ≫ p = tripleEnd m z)
    (h : ∀ y : K _⦋0⦌, HigherCat.IsWeakEquivalence
      (triplesPush c hc (Over.mk (SSet.const y : Δ[0] ⟶ K)))) :
    HigherCat.IsWeakEquivalence (triplesPush c hc (Over.mk (𝟙 K)) ≫
      mapOver.precomp (constTriple (𝟙 K) z) (mappingFibration.constTriple_end (𝟙 K) z) p) := by
  obtain ⟨r, H, hr, hr', h₀, h₁, hH⟩ := exists_deformation_over_ends (𝟙 K) z
    (fun _ _ _ _ ↦ inferInstance)
  exact (isWeakEquivalence_triplesPush hm hp c hc h _).comp
    (isWeakEquivalence_precomp_of_deformation p _ (mappingFibration.constTriple_end _ _) r hr hr'
      H h₀ h₁ hH)

end InfinityCat
