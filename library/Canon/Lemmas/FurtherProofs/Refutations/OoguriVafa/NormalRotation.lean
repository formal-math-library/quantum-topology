/-
The rotation of the normal planes of a curve in the zero section of the resolved conifold.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.FieldsAlong
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ZeroSectionCurve

/-!
# The normal planes of the zero section

The normal planes of the zero section of the resolved conifold are the fibres, and the rotation by a
right angle is the multiplication by `i` on them.

## Main results

* `FurtherProofs.OoguriVafa.mem_range_curveDeriv_iff`: the tangent planes of the zero section.
* `FurtherProofs.OoguriVafa.exists_isNormalRotation`: the rotation of the normal planes.
-/

open Set Function Manifold SkeinCount ConifoldTransition
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The rotation of the fibres of the resolved conifold, extended by zero to the other vectors. -/
def fibreTurn : Coord →L[ℝ] Coord :=
  (ContinuousLinearMap.inr ℝ _ _).comp (Complex.I • ContinuousLinearMap.snd ℝ _ _)

/-- The values of the rotation of the fibres. -/
theorem fibreTurn_apply (y : Coord) : fibreTurn y = (0, Complex.I • y.2) := rfl

/-- The tangent vectors at the zero section. -/
theorem mem_tangent_zeroSection_iff {y v : Coord} (hy : y ∈ zeroSection) :
    v ∈ resolvedConifoldTangent y ↔
      y.1 ⬝ᵥ v.1 = 0 ∧ lineProjection y.1 * Matrix.of v.2 = Matrix.of v.2 := by
  have h : lineProjectionDeriv v.1 * Matrix.of y.2 = 0 := by
    rw [hy.2]
    exact Matrix.mul_zero _
  rw [resolvedConifoldTangent, mem_ofPred_eq, h, zero_add]
  exact and_iff_right hy.1

/-- The projection on a line depends smoothly on the line. -/
theorem contDiff_lineProjection :
    ContDiff ℝ ∞ fun n : Fin 3 → ℝ => Matrix.of.symm (lineProjection n) := by
  have h : ∀ k, ContDiff ℝ ∞ fun n : Fin 3 → ℝ => (n k : ℂ) := fun k =>
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [lineProjection] <;> exact contDiff_const.mul (by fun_prop)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)

include he hr in
/-- The tangent vectors at the points of the zero section. -/
theorem exists_mvfderiv_eq_iff {x : X} (hx : e x ∈ zeroSection) {y : Coord} :
    (∃ v : E, mvfderiv 𝓘(ℝ, E) e x v = y) ↔
      (e x).1 ⬝ᵥ y.1 = 0 ∧ lineProjection (e x).1 * Matrix.of y.2 = Matrix.of y.2 := by
  rw [← mem_tangent_zeroSection_iff hx, ← range_mfderiv_eq he hr]
  rfl

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}
  (hJ : ∀ x v, mvfderiv 𝓘(ℝ, E) e x (J x v) = complexStructure (e x) (mvfderiv 𝓘(ℝ, E) e x v))
  (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hz : ∀ p, e (u p) ∈ zeroSection)

include he hr hs hz in
/-- The tangent planes of a curve in the zero section. -/
theorem mem_range_curveDeriv_iff {p : S} (hd : Injective (curveDeriv (E := E) u p)) {v : E} :
    v ∈ range (curveDeriv (E := E) u p) ↔ (mvfderiv 𝓘(ℝ, E) e (u p) v).2 = 0 := by
  let D : E →L[ℝ] Coord := mvfderiv 𝓘(ℝ, E) e (u p)
  have hDi : Injective D := he.isImmersion.injective_mfderiv (by simp) (u p)
  have hm : ∀ a, (e (u p)).1 ⬝ᵥ (D a).1 = 0 := fun a =>
    ((exists_mvfderiv_eq_iff he hr (hz p)).1 ⟨a, rfl⟩).1
  -- the tangent plane and the plane of the curve have the dimension 2
  let G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Fin 3 → ℝ :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (D.comp (curveDeriv u p))).toLinearMap
  have hG : ∀ a, D (curveDeriv u p a) = (G a, 0) := fun a =>
    Prod.ext rfl (Prod.ext_iff.1 (mvfderiv_curveDeriv he.contMDiff hs hz p a)).2
  have hGi : Injective G := fun a b hab => hd (hDi ((hG a).trans ((congrArg (·, 0) hab).trans
    (hG b).symm)))
  let l : Module.Dual ℝ (Fin 3 → ℝ) := dotProductEquiv ℝ (Fin 3) (e (u p)).1
  have hl : l ≠ 0 := fun h => one_ne_zero ((hz p).1.1.symm.trans
    (congrArg (fun k : Module.Dual ℝ (Fin 3 → ℝ) => k (e (u p)).1) h))
  have h2 : LinearMap.range G = LinearMap.ker l := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact hm (curveDeriv u p a)
    · have h3 := l.finrank_ker_add_one_of_ne_zero hl
      rw [LinearMap.finrank_range_of_inj hGi, finrank_euclideanSpace_fin]
      simp at h3
      omega
  refine ⟨?_, fun hv => ?_⟩
  · rintro ⟨a, rfl⟩
    exact congrArg Prod.snd (hG a)
  · obtain ⟨a, ha⟩ := h2.ge (hm v : (D v).1 ∈ LinearMap.ker l)
    exact ⟨a, hDi ((hG a).trans (Prod.ext ha hv.symm))⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M}

include he hr hJ hs hz in
/-- **The rotation of the normal planes** of the zero section is the rotation of the fibres. -/
theorem exists_isNormalRotation (hd : ∀ p, Injective (curveDeriv (E := E) u p)) :
    ∃ I : S → E →L[ℝ] E, (∀ p v, mvfderiv 𝓘(ℝ, E) e (u p) (I p v) =
        (0, Complex.I • (mvfderiv 𝓘(ℝ, E) e (u p) v).2)) ∧
      IsNormalRotation J u I ∧
      ∀ f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o), (𝓡∂ 2).boundary S = ∅ →
        IsAdapted J u i I f := by
  -- the differential of the embedding along the curve
  have hei := he.isImmersion.injective_mfderiv (by simp)
  obtain ⟨D, hD⟩ : ∃ D : S → E →L[ℝ] Coord, ∀ p v, D p v = mvfderiv 𝓘(ℝ, E) e (u p) v :=
    ⟨fun p => mvfderiv 𝓘(ℝ, E) e (u p), fun _ _ => rfl⟩
  have hDi : ∀ p, Injective (D p) := fun p v w h =>
    hei (u p) ((hD p v).symm.trans (h.trans (hD p w)))
  have hm : ∀ p, ∀ y : Coord, (∃ v, D p v = y) ↔
      (e (u p)).1 ⬝ᵥ y.1 = 0 ∧ lineProjection (e (u p)).1 * Matrix.of y.2 = Matrix.of y.2 :=
    fun p y => by
      simp only [hD]
      exact exists_mvfderiv_eq_iff he hr (hz p)
  have hDJ : ∀ p v, D p (structureAt J (u p) v) = complexStructure (e (u p)) (D p v) :=
    fun p v => by
      rw [hD, hD]
      exact hJ (u p) v
  have hI : ∀ p, ∃ I : E →L[ℝ] E, ∀ v, D p (I v) = fibreTurn (D p v) := fun p => by
    obtain ⟨B, hB⟩ := (D p : E →ₗ[ℝ] Coord).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (hDi p))
    refine ⟨(LinearMap.toContinuousLinearMap B).comp (fibreTurn.comp (D p)), fun v => ?_⟩
    obtain ⟨w, hw⟩ := (hm p (fibreTurn (D p v))).2 ⟨dotProduct_zero _,
      (Matrix.mul_smul _ Complex.I _).trans
        (congrArg (Complex.I • ·) ((hm p (D p v)).1 ⟨v, rfl⟩).2)⟩
    show D p (B (fibreTurn (D p v))) = fibreTurn (D p v)
    rw [← hw]
    exact congrArg (D p) (LinearMap.congr_fun hB w)
  choose I hI using hI
  refine ⟨I, fun p v => (hD p _).symm.trans ((hI p v).trans (congrArg fibreTurn (hD p v))),
    ⟨fun w hw => ?_, fun p v => ⟨?_, ?_, ?_⟩⟩, fun f hS => ⟨fun p _ v => ?_, fun p => ?_, ?_⟩⟩
  · exact contMDiff_field_of_mvfderiv he.contMDiff hei hs ((fibreTurn.contMDiff.comp
      (contMDiff_mvfderiv_field he.contMDiff hw)).congr fun q =>
        (hD q _).symm.trans ((hI q (w q)).trans (congrArg fibreTurn (hD q _))))
  · rw [mem_range_curveDeriv_iff he hr hs hz (hd p), ← (hDi p).eq_iff, map_zero, hI,
      fibreTurn_apply, Prod.mk_eq_zero, ← hD]
    exact (and_iff_right rfl).trans (smul_eq_zero_iff_right Complex.I_ne_zero)
  · apply hDi p
    rw [hI, hI, hI, map_neg, hI]
    simp [fibreTurn_apply, smul_smul]
  · apply hDi p
    rw [hI, hDJ, hDJ, hI]
    simp [fibreTurn_apply, complexStructure]
  · apply hDi p
    rw [map_neg, hI, hI, hI, hDJ]
    simp [fibreTurn_apply, complexStructure, smul_smul]
  · exact (isEmpty_coe_sort.2 hS).elim p
  · have hP : ∀ p, ∃ v, D p v = (0, Matrix.of.symm (lineProjection (e (u p)).1)) := fun p =>
      (hm p _).2 ⟨dotProduct_zero _, lineProjection_mul_self (hz p).1.1⟩
    choose w hw using hP
    refine ⟨w, ?_, fun p => ⟨fun h0 => ?_, ?_⟩, fun p => (isEmpty_coe_sort.2 hS).elim p⟩
    · exact contMDiff_field_of_mvfderiv he.contMDiff hei hs
        ((ContMDiff.comp (g := fun y : Coord => ((0, Matrix.of.symm (lineProjection y.1)) : Coord))
          (contDiff_const.prodMk (contDiff_lineProjection.comp contDiff_fst)).contMDiff
          (he.contMDiff.comp hs)).congr fun q => (hD q _).symm.trans (hw q))
    · have h := congrArg (fun y : Coord => y.2 0 0 + y.2 1 1) (hw p)
      simp [h0, lineProjection] at h
      exact one_ne_zero (α := ℂ) (by linear_combination -h)
    · apply hDi p
      rw [hI, hDJ, hw]
      simp [fibreTurn_apply, complexStructure]

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
