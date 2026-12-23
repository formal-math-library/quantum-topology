import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Lines.OpenBases
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Lines.Surjections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.BaseChange

/-!
# The lines on which a map does not vanish, over a chart

On the lines in a vector bundle let an open substack be given. Over a chart, outside a further open
substack, let it consist of the lines on which a surjection to a trivial bundle does not vanish.
Then the powers of the Chern class of the tautological character, below the rank of the trivial
bundle, are a basis of the classes with support outside the further open substack.

## Main results

* `FurtherNotions.WebsterWilliamson.isExtBasis_of_forms`
-/

universe w

open CategoryTheory Limits Abelian Matrix Opposite

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson QuotientStack Chart Charts StatementNotions.EtaleCohomology

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  [IsAlgClosed F] {S₀ S : QuotientStack k} {φ : Map S₀ S} (hφ : φ.IsSmooth) {ι : Type}
  [Fintype ι] [DecidableEq ι] (V : VectorBundle S ι) {m : ℕ} (σ : (V.pullback φ).Forms m)
  (hσ : ∀ {A : Type} [CommRing A] [Algebra k A] (x : S₀.Points A),
    ∃ t : Matrix ι (Fin m) A, σ.value x * t = 1) {U : OpenPart S} {D : OpenPart V.projectors}
  {D' : OpenPart V.lines} (hD' : D' = openPreimage V.toProjectors D)
  (hD : ∀ (L : Type) [Field L] [Algebra k L] (x : (V.pullback φ).lines.Points L),
    φ.onPoints ((V.pullback φ).projection.onPoints x) ∉ U.1 L →
      (x ∈ σ.nonzeroPart.1 L ↔ V.toProjectors.onPoints ((V.linesMap φ).onPoints x) ∈ D.1 L))
  (c : ChernClasses.{w} k F ℓ) (p : Chart S₀ F)
  {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {s : freeSheaf ℤ_[ℓ] ((chartMap hφ).obj p) ⟶ X}
  (hs : IsOpenQuotient (openSubstack_of_hom F U) s)
  (hl : (V.projection.comp D'.inclusion).IsSmooth) (b : ℤ)

include hσ hD' hD hs

/-- The powers of the Chern class are a basis for the restriction of the free sheaf of a chart to a
closed substack, on the lines on which a surjection does not vanish. -/
theorem isExtBasis_of_forms (n : ℕ) :
    IsExtBasis (inverseImage hl ℤ_[ℓ]) (fun i : Fin m ↦ c.inverseImagePow
      (V.lineCharacter.pullback D'.inclusion) hl b i) X n := by
  subst hD'
  have he := V.isLocalEquivalence_toProjectors
  have he₀ := (V.pullback φ).isLocalEquivalence_toProjectors
  have ha : (V.projectorsMap φ).IsSmooth := V.isSmooth_projectorsMap hφ
  have hπ : V.ofProjectors.IsSmooth := V.isSmooth_ofProjectors
  have hπ₀ : (V.pullback φ).ofProjectors.IsSmooth := (V.pullback φ).isSmooth_ofProjectors
  have hρ : V.projection.IsSmooth := V.isSmooth_projection
  have hρ₀ : (V.pullback φ).projection.IsSmooth := (V.pullback φ).isSmooth_projection
  choose z hz using fun i : Fin m ↦ (he.bijective_twistMap (b := b - i) (b' := b)
    (n := 2 * i)).2 (c.pow V.lineCharacter i (sub_add_cancel b _))
  have hz₀ (i : Fin m) : twistMap he₀.isSmooth (b - i) b (2 * i)
      (twistMap ha (b - i) b (2 * i) (z i)) =
        c.pow (V.pullback φ).lineCharacter i (sub_add_cancel b _) :=
    (twistMap_twistMap ha he₀.isSmooth _).trans
      ((twistMap_twistMap he.isSmooth (V.isSmooth_linesMap hφ) (z i)).symm.trans
        ((congrArg _ (hz i)).trans (c.twistMap_pow (V.isSmooth_linesMap hφ) rfl _)))
  obtain ⟨X₀, s₀, hs₀⟩ := exists_isOpenQuotient (hP := openSubstack_of_hom F (openPreimage φ U))
    (freeSheaf ℤ_[ℓ] p)
  have h₁ := forall_isExtBasis_of_square hφ hπ₀ hπ ha (.refl _)
    ((V.pullback φ).projectorChartProjection p) (V.pullback φ).projectorAdjunction
      V.projectorAdjunction ((V.pullback φ).bijective_projectorChartProjection p)
        (V.bijective_projectorSquare hφ p) (D := D) hs hs₀ z ?_ n
  · have h₂ := (isExtBasis_openPreimage_iff hπ he hρ rfl D hz X n).2 h₁
    simp only [c.twistMap_pow (openPreimage V.toProjectors D).isSmooth_inclusion rfl] at h₂
    exact h₂
  · refine fun n ↦ (isExtBasis_openPreimage_iff hπ₀ he₀ hρ₀ rfl _ hz₀ X₀ n).1 ?_
    refine (forall_isExtBasis_iff_of_isZero hρ₀ (D := σ.nonzeroPart)
      (D' := openPreimage (V.pullback φ).toProjectors (openPreimage (V.projectorsMap φ) D))
      (isZero_restriction_inverseImage hρ₀ (isZero_restriction_of_isOpenQuotient hs₀)) hD _).1
        (fun n ↦ ?_) n
    have h₃ := σ.isExtBasis c hσ b n X₀
    simp only [c.twistMap_pow σ.nonzeroPart.isSmooth_inclusion rfl]
    exact h₃

end FurtherNotions.WebsterWilliamson
