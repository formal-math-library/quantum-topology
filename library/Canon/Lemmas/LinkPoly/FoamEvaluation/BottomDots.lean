/-
Dots at the bottom of foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.EdgeDots
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralLattice

/-!
# Dots at the bottom

A dot on the facet that starts on a segment of the bottom web. In a closed composite a dot on a
segment of the middle web may be put on either foam.

* `GlFoam.FoamBetween.withBottomDot`: a foam with one more dot.
* `GlFoam.FoamBetween.value_withTopDot_stack`: dots pass through the middle web.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween Triangulation MvPolynomial

variable {N : ℕ} {Γ Γ₁ : PlaneWeb}

open Classical in
/-- A foam with the sum of the variables times the decoration at the facet at the bottom of a
segment. -/
noncomputable abbrev FoamBetween.withBottomDot (F : FoamBetween Γ Γ₁) (e : Fin Γ.numEdges) :
    FoamBetween Γ Γ₁ where
  toFoam := F.toFoam
  decoration f := if f = F.toFoam.facet (F.bottomSide e).1 then
      F.decoration f * variableSum (F.thickness f)
    else F.decoration f
  embedded := F.embedded
  mem_slab := F.mem_slab
  lower_collar := F.lower_collar
  upper_collar := F.upper_collar
  boundary_mem_planes := F.boundary_mem_planes

/-- The dot multiplies numerators by the sum of the variables of the pigments at the segment. -/
theorem FoamBetween.numerator_withBottomDot (F : FoamBetween Γ Γ₁) (e : Fin Γ.numEdges)
    (c : Colouring N F.toFoam) :
    (F.withBottomDot e).numerator c = F.numerator c * ∑ i ∈ F.bottomPigments c e, X i := by
  classical
  let _ : Fintype (Facet F.vertex) := Fintype.ofFinite _
  set f₀ := F.toFoam.facet (F.bottomSide e).1
  have h₀ : rename ((c.1 f₀).orderEmbOfFin (c.2.1 f₀)) (variableSum (F.thickness f₀)).1 =
      (∑ i ∈ c.1 f₀, X i : MvPolynomial (Fin N) ℤ) := by
    simp only [variableSum, map_sum, rename_X]
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ (c.1 f₀) (c.2.1 f₀)]
    rw [Finset.sum_image fun a _ b _ h => (RelEmbedding.injective _) h]
  show (F.withBottomDot e).numerator c = F.numerator c * ∑ i ∈ c.1 f₀, X i
  rw [← h₀]
  unfold DecoratedFoam.numerator
  rw [← Finset.mul_prod_erase Finset.univ (fun f => rename ((c.1 f).orderEmbOfFin (c.2.1 f))
      (F.decoration f).1) (Finset.mem_univ f₀),
    ← Finset.mul_prod_erase Finset.univ (fun f => rename ((c.1 f).orderEmbOfFin (c.2.1 f))
      ((F.withBottomDot e).decoration f).1) (Finset.mem_univ f₀)]
  have he : ∏ f ∈ Finset.univ.erase f₀, rename ((c.1 f).orderEmbOfFin (c.2.1 f))
      ((F.withBottomDot e).decoration f).1 = ∏ f ∈ Finset.univ.erase f₀,
        rename ((c.1 f).orderEmbOfFin (c.2.1 f)) (F.decoration f).1 :=
    Finset.prod_congr rfl fun f hf => by
      simp [FoamBetween.withBottomDot, f₀, (Finset.mem_erase.1 hf).1]
  rw [he]
  simp [FoamBetween.withBottomDot, f₀]
  ring

/-- The dot multiplies colour covectors. -/
theorem FoamBetween.colourCovector_withBottomDot (F : FoamBetween Γ PlaneWeb.empty)
    (e : Fin Γ.numEdges) (γ : Fin Γ.numEdges → Finset (Fin N)) :
    colourCovector N (F.withBottomDot e) γ =
      colourCovector N F γ * algebraMap _ _ (∑ i ∈ γ e, (X i : MvPolynomial (Fin N) ℤ)) := by
  classical
  rw [colourCovector, colourCovector, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [numerator_withBottomDot, map_mul, show F.bottomPigments c e = γ e from
    congrFun (Finset.mem_filter.1 hc).2 e]
  show _ * upperWeight F c = _
  ring

/-- **Dots pass through the middle web** of a closed composite. -/
theorem FoamBetween.value_withTopDot_stack (A : FoamBetween PlaneWeb.empty Γ)
    (B : FoamBetween Γ PlaneWeb.empty) (e : Fin Γ.numEdges) :
    ((A.withTopDot e).stack B).toDecoratedFoam.polynomialValue N ℤ =
      (A.stack (B.withBottomDot e)).toDecoratedFoam.polynomialValue N ℤ := by
  refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) ?_)
  refine (algebraMap_polynomialValue_int (A.withTopDot e) B).trans
    (Eq.trans ?_ (algebraMap_polynomialValue_int A (B.withBottomDot e)).symm)
  simp only [dotProduct, colourVector_withTopDot, colourCovector_withBottomDot]
  exact Finset.sum_congr rfl fun γ _ => by ring

end GlFoam
