/-
The almost complex structure of a standard excision cobordism on its first piece.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ComplexTori
import Canon.Lemmas.TopologicalTheories.Excision.InvariantComplexStructure
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.PositiveStructure
import Canon.Lemmas.FurtherProofs.Excision.ProductField
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame

/-!
# The almost complex structure of an excision cobordism on its first piece

The definition of a product structure on a standard cobordism prescribes the value at the direction
of time only, and only up to a positive factor.  Over the metric of the standard frame this is no
loss: such a structure is that of the line times the slice on the whole first piece.

## Main results

* `FarTopology.Excision.TorusExcision.StandardCobordism.exists_isProductField_iff`
-/

open scoped Manifold ContDiff Matrix
open Set InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis
open InstantonWeb.FlatModel (coord_ext)
open GaugeAnalysis.WebProductCylinder (spaceProj_joinTime)
open GaugeAnalysis.ExcisionCylinderDatum (structureOf structureOf_sq structureOf_orthogonal
  structureOf_positive structureOf_time)

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink} {D : TorusExcision X X'}

namespace TorusExcision.StandardCobordism

/-- Off the tori and the link the first piece of the cobordism is a complex map for the structure
`J₀` of the line times the slice, given by matrices in the charts of the slice, and `J`. -/
def IsComplexBody (S : D.StandardCobordism)
    {A : BifoldAtlas 4 (𝓡 4) S.W S.surface} {g : BifoldMetric A} (J : ComplexField g)
    {A₃ : BifoldAtlas 3 (𝓡 3) X.Y X.link} (J₀ : A₃.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ) :
    Prop :=
  ∀ i, ∀ z ∈ A.domain i, ∀ j, ∀ x ∈ A₃.domain j, ∀ t : ℝ, A₃.chart j x ∉ D.tori →
    A₃.chart j x ∉ X.link → A.chart i z = S.body (t, A₃.chart j x) → ∀ v u : Coord 4,
      mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z v =
          mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body (t, A₃.chart j x)
            (u 0, mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A₃.chart j) x (spaceProj u)) →
        mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z (WithLp.toLp 2 (J.toFun i z *ᵥ ⇑v)) =
          mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body (t, A₃.chart j x)
            ((J₀ j x *ᵥ ⇑u) 0, mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A₃.chart j) x
              (spaceProj (WithLp.toLp 2 (J₀ j x *ᵥ ⇑u))))

/-- The structure of the data is that of their field. -/
private theorem eq_structureOf {a : TwistedFloerData X (dualClasses D.tori)}
    {J₀ : a.atlas.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ} (hJ₀ : a.IsComplexStructure J₀)
    {j : a.atlas.Index} {x : Coord 3} (hx : x ∈ a.atlas.domain j) :
    J₀ j x = structureOf (a.metric.gram j x) ⇑(a.field.toFun j x) := by
  have hG := a.metric.posDef_gram j x hx
  obtain ⟨h2, ho, hp, hf⟩ := hJ₀ j x hx
  have hu : a.field.toFun j x ⬝ᵥ a.metric.gram j x *ᵥ a.field.toFun j x = 1 := by
    rw [← a.field.unit j x hx]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  refine complexStructure_eq_of_field_eq hG ⟨h2, ho, hp⟩ ⟨structureOf_sq hG hu,
    structureOf_orthogonal hG hu, structureOf_positive hG _⟩ (hf.trans ?_)
  obtain ⟨h3, h4⟩ := structureOf_time (a.metric.gram j x) ⇑(a.field.toFun j x)
  rw [Matrix.mulVec_single_one]
  ext k
  cases k using Fin.cases
  exacts [h3.symm, (h4 _).symm]

/-- **The almost complex structure of the cobordism is that of the cylinder on the first piece.**
Let the metrics and the fields of the data `a` and `a'` fit, and let `J₀` be the almost complex
structure of `a`.  Then the cobordism has a metric and an almost complex structure, both as on the
cylinders at its two ends, which is a product structure for `a`.  Over this metric the product
structures are those for which the first piece is a complex map and which are products near the core
of the neck. -/
theorem exists_isProductField_iff (S : D.StandardCobordism)
    {a : TwistedFloerData X (dualClasses D.tori)}
    {a' : TwistedFloerData X' (dualClasses D.symm.tori)} (hm : D.IsMatched a.field a'.field)
    {J₀ : a.atlas.Index → Coord 3 → Matrix (Fin 4) (Fin 4) ℝ} (hJ₀ : a.IsComplexStructure J₀) :
    ∃ F : CobordismFrame a.field a'.field S.left S.right S.surface,
      S.IsProductField F.complexField a ∧ ∀ J : ComplexField F.metric,
        S.IsProductField J a ↔ S.IsComplexBody J J₀ ∧ IsProductField.IsNearCore S.neck J := by
  let F := standardFrame S a.field a'.field a.isConvex a'.isConvex hm
  have hF : S.IsComplexBody F.complexField J₀ := by
    intro i z hz j x hx t hT hK he v u hv
    obtain ⟨b, hb, hd⟩ := isModelPiece_framePiece a.field a'.field a.isConvex a'.isConvex i
    have hL := mfderiv_left S a.field hx hT hK (t := t)
    have hM := meetsComplex_left hm (hd hz) (j := j) (w := joinTime t x)
      (by rwa [spaceProj_joinTime]) (by rwa [spaceProj_joinTime]) (by
        rw [spaceProj_joinTime, ← hb]
        exact he.trans (left_of_off S t hT).symm)
    rw [← hb] at hM
    obtain ⟨u', hu, hu'⟩ := hM.exists_mfderiv_eq hL.mdifferentiableAt v
    have hinj : Function.Injective (mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body
        (t, a.atlas.chart j x)) :=
      ((S.isLocalDiffeomorphOn_body ⟨(t, a.atlas.chart j x),
        ⟨trivial, hT⟩⟩).mfderivToContinuousLinearEquiv (by simp)).injective
    have hreg := isRegularPoint_of_notMem hx hK
    have h1 := hinj (((DFunLike.congr_fun hL.mfderiv u').symm.trans hu.symm).trans hv)
    have h2 : spaceProj u' = spaceProj u :=
      (a.atlas.bijective_mfderiv j x hreg.1 hreg.2).1 (congrArg Prod.snd h1)
    obtain rfl : u' = u := coord_ext fun μ => by
      cases μ using Fin.cases
      exacts [congrArg Prod.fst h1, congrArg (fun y : Coord 3 => y _) h2]
    have h3 : (modelChart S a.field a'.field (.inl (.inl j))).field (joinTime t x) = J₀ j x := by
      rw [eq_structureOf hJ₀ hx]
      exact congrArg (fun y => structureOf (a.metric.gram j y) ⇑(a.field.toFun j y))
        (spaceProj_joinTime t x)
    rw [h3] at hu'
    exact hu'.trans (DFunLike.congr_fun hL.mfderiv _)
  have hF' : S.IsProductField F.complexField a :=
    ⟨isCarriedAlong_standardFrame S _ _ _ _ _, isNearCore_standardFrame S _ _ _ _ _⟩
  refine ⟨F, hF', fun J => and_congr_left fun hn => ⟨fun h i z hz => ?_,
    fun h i z hz j x hx t hT hK he v hv => ?_⟩⟩
  · have hJ : J.toFun i z = F.complexField.toFun i z := IsProductField.toFun_eq ⟨h, hn⟩ hF' hz
    rw [hJ]
    exact hF i z hz
  · have h1 : spaceProj (joinTime 1 0) = 0 := spaceProj_joinTime 1 0
    have h2 : ⇑(joinTime 1 0 : Coord 4) = Pi.single 0 1 := funext fun μ => by
      cases μ using Fin.cases
      exacts [by simp, (congrArg (fun y : Coord 3 => y _) h1).trans (by simp)]
    have h3 := h i z hz j x hx t hT hK he v (joinTime 1 0) (hv.trans (congrArg
      (mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body (t, a.atlas.chart j x))
      (Prod.ext rfl ((congrArg _ h1).trans (map_zero _)).symm)))
    rw [h2, (hJ₀ j x hx).2.2.2] at h3
    exact ⟨1, one_pos, h3.trans (one_smul ℝ _).symm⟩

end TorusExcision.StandardCobordism

end FarTopology.Excision
