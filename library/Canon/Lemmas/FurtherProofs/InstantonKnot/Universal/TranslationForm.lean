/-
The two-form of a surface in the direction of time vanishes on translations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FieldFormComap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointTransfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.TranslationVector

/-!
# Surfaces in the direction of time and translations

On a part `J × N` of a cylinder let a field of connections be that of the slices.  The two-form of a
surface which is a product of an interval and a curve is zero on the derivative of the translates of
an anti-self-dual connection and any solution of the linearised equation.

## Main result

* `ConnectionField.surfaceForm_translation_eq_zero`: the form is zero on translations.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N] [CompactSpace N]
  {T : MetricFrame I M 4} {S : MetricFrame I' N 3} [S.HasGreen] {F : QuaternionBundle T}
  {G : QuaternionBundle S} {j : OpenPartialHomeomorph (ℝ × N) M} {J : Set ℝ}
  {𝒟 : Set (M → FormSpace)} {O : Set M} {A : M → FormSpace}

/-- **The form of a surface in the direction of time** vanishes on the translation vector. -/
theorem surfaceForm_translation_eq_zero (h : G.cylinder.IsIdentification F.toMetricBundle j)
    (hJ : IsOpen J) (hj : J ×ˢ univ ⊆ j.source) (θ : F.ConnectionField 𝒟 O)
    (hθ : ∀ t (ht : t ∈ J) (y : N), (θ.toFun (j (t, y))).Agrees
      ((G.horizontalConnection y).comapSlice h (fun y => hj ⟨ht, mem_univ y⟩) rfl))
    (hJO : j '' (J ×ˢ univ) ⊆ O)
    {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} (hβ : IsBivector T β)
    (hβJ : tsupport β ⊆ j '' (J ×ˢ univ)) (hβ' : ∀ x (i k : Fin 3), β x i.succ k.succ = 0)
    (hA : A ∈ 𝒟) (hirr : ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles)
    (hA' : ∀ x ∈ j '' (J ×ˢ univ), ∀ i, F.selfDualCurvature A i x = 0) {v b : M → FormSpace}
    (hv : F.IsConnection v) (hvA : ∀ x ∈ j '' (J ×ˢ univ), v x = F.curvatureForm A x 0)
    (hb : F.IsConnection b)
    (hbA : ∀ x ∈ j '' (J ×ˢ univ), ∀ i : Fin 3, F.deformation A b x i.succ = 0) :
    θ.surfaceForm β A ![v, b] = 0 := by
  rw [surfaceForm_eq_linearIntegral hβ]
  refine (congrArg (linearIntegral T.volume) (funext fun x => ?_)).trans (map_zero _)
  by_cases hx : β x = 0
  · simp [surfaceIntegrand, hx]
  obtain ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ := hβJ (subset_tsupport β hx)
  have hm {s : ℝ} (hs : s ∈ J) (y : N) : j (s, y) ∈ j '' (J ×ˢ univ) := ⟨_, ⟨hs, mem_univ y⟩, rfl⟩
  have hA0 := θ.isConnection hA
  have hO : ∀ᶠ x in 𝓝 (j (t, y)), x ∈ j '' (J ×ˢ univ) :=
    (j.isOpen_image_of_subset_source (hJ.prod isOpen_univ) hj).mem_nhds (hm ht y)
  have hs {s : ℝ} (hs : s ∈ J) {a : M → FormSpace} (ha : F.IsConnection a) :
      G.IsConnection (sliceForm j s a) := isConnection_slice h (fun y => hj ⟨hs, mem_univ y⟩) ha
  -- the form of the field is the vertical part on the slices
  have hform {s : ℝ} (hsJ : s ∈ J) {a : M → FormSpace} (ha : F.IsConnection a) (y : N) :
      (θ.toFun (j (s, y))).form A a = G.gaugePart (sliceForm j s A) (sliceForm j s a) y := by
    rw [(hθ s hsJ y).form_eq]
    refine (congrFun (gaugeMap_apply (hirr s hsJ) _) y).trans ?_
    rw [smoothPart_apply (hs hsJ ha)]
  -- the translation vector is horizontal
  have hv' {s : ℝ} (hs : s ∈ J) :
      sliceForm j s v = sliceForm j s fun x => F.curvatureForm A x 0 :=
    funext fun y => congrArg (tailForm 3 ℍ[ℝ]) (hvA _ (hm hs y))
  have hv0 {s : ℝ} (hsJ : s ∈ J) : G.gaugePart (sliceForm j s A) (sliceForm j s v) = 0 := by
    refine gaugePart_eq_zero (hs hsJ hA0).1 (hirr s hsJ).2 (hs hsJ hv) fun y => ?_
    obtain ⟨p, q, h1⟩ := exists_covDivergence_eq h (fun y => hj ⟨hsJ, mem_univ y⟩) hA0 hb
      (fun y i => hA' _ (hm hsJ y) i) (fun y i => hbA _ (hm hsJ y) i) y
    rw [hv' hsJ]
    simpa using h1 0
  have h1 : θ.horizontal A (j (t, y)) v = F.curvatureForm A (j (t, y)) 0 := by
    have h2 : (fun x => (θ.toFun x).form A v) =ᶠ[𝓝 (j (t, y))] 0 := by
      filter_upwards [hO]
      rintro _ ⟨⟨s, z⟩, ⟨hs, -⟩, rfl⟩
      exact (hform hs hv z).trans (congrFun (hv0 hs) z)
    have h3 := covForm_smul A F.isSmooth_zero 0
    rw [zero_smul, zero_smul] at h3
    rw [θ.horizontal_apply hA (hJO (hm ht y)) hv, hvA _ (hm ht y)]
    refine sub_eq_self.2 ((PiLp.ext fun i => ?_).trans (congrFun h3 (j (t, y))))
    rw [covForm_apply, covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq h2, h2.eq_of_nhds]
  -- the time component of the other vector
  have h2 := sub_covForm_apply_zero_of_selfDual (ξ := fun x => (θ.toFun x).form A b) h hj hJ hA0 hb
    hirr ht (fun y i => hA' _ (hm ht y) i) (fun y i => hbA _ (hm ht y) i)
    (fun s hs y => hform hs hb y) y
  have h3 : (θ.toFun (j (t, y))).curvature A ![v, b] = -θ.horizontal A (j (t, y)) b 0 := by
    have h4 {a : M → FormSpace} (ha : F.IsConnection a) :
        G.horizontalMap (sliceForm j t A) (sliceForm j t a) =
          G.horizontalPart (sliceForm j t A) (sliceForm j t a) := by
      rw [horizontalMap_apply (hirr t ht), smoothPart_apply (hs ht ha)]
    rw [(hθ t ht y).curvature_eq, θ.horizontal_apply hA (hJO (hm ht y)) hb]
    refine ((congrFun (horizontalCurvatureForm_apply (hirr t ht) _) y).trans ?_).trans
      (congrArg Neg.neg h2).symm
    rw [← hv' ht]
    refine (congrFun (congrArg₂ (G.verticalCurvature _) (h4 hv) (h4 hb)) y).trans ?_
    exact congrFun (verticalCurvature_swap (hs ht hA0) (hirr t ht).2
      (isConnection_horizontalPart (hs ht hA0).1 (hs ht hb))
      (isConnection_horizontalPart (hs ht hA0).1 (hs ht hv))) y
  refine Eq.trans ?_ (F.sum_inner_translation_eq_zero A (j (t, y))
    (fun i k => hβ.swap (j (t, y)) k i) (hβ' _) (θ.horizontal A (j (t, y)) b))
  simp only [surfaceIntegrand, h3, Matrix.cons_val_zero, Matrix.cons_val_one, h1]
  rfl

end FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField
