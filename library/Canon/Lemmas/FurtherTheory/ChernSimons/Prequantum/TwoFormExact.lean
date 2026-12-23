/-
The two-form vanishes on an exact and a closed variation.
-/
import Canon.Lemmas.ChernSimons.Prequantum.TwoFormFamily
import Canon.Lemmas.Gauge.AdjointDeriv
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz

/-!
# Exact against closed variations

For a function `ξ` on the total space that is equivariant and a closed variation `b` the form
`⟨ξ, b⟩` is the pullback of a one-form of the surface whose differential is `⟨d_A ξ ∧ b⟩`; so
the two-form vanishes on the pair.

## Main results

* `ChernSimons.invariantPairing_lie`: infinitesimal invariance of an invariant form.
* `ChernSimons.exists_descendedForm`: horizontal invariant forms come from the surface.
* `ChernSimons.IsAtiyahBottForm.eq_zero_of_isExactVariation`.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}
  {pol : LieGroup.invariantForms I G 2} {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}

omit [IsTopologicalGroup G] in
/-- An invariant form is infinitesimally invariant. -/
theorem invariantPairing_lie (pol : LieGroup.invariantForms I G 2)
    (η X Y : GroupLieAlgebra I G) :
    invariantBilinear pol ⁅η, X⁆ Y + invariantBilinear pol X ⁅η, Y⁆ = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set B := invariantPairing pol with hB
  set AX : G → E := fun g => @id E (LieGroup.adjoint I G g⁻¹ X) with hAX
  set AY : G → E := fun g => @id E (LieGroup.adjoint I G g⁻¹ Y) with hAY
  have hd : ∀ Z : GroupLieAlgebra I G, MDifferentiableAt I 𝓘(ℝ, E)
      (fun g : G => @id E (LieGroup.adjoint I G g⁻¹ Z)) 1 := fun Z =>
    ((LieGroup.contMDiff_adjoint_apply I).comp
      ((contMDiff_id.inv).prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hX : HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ, E) 1 AX)
      (show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E) AX 1) (range I) (extChartAt I (1 : G) 1) :=
    (hd X).hasMFDerivAt.2
  have hY : HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ, E) 1 AY)
      (show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E) AY 1) (range I) (extChartAt I (1 : G) 1) :=
    (hd Y).hasMFDerivAt.2
  have h := ContinuousLinearMap.hasFDerivWithinAt_of_bilinear (𝕜 := ℝ) (E := E) (F := E) (G := ℝ)
    (G' := E) B hX hY
  have h0 := (hasFDerivWithinAt_const (𝕜 := ℝ) (B (AX 1) (AY 1)) (extChartAt I 1 (1 : G))
    (range I)).congr (f₁ := fun z => B (writtenInExtChartAt I 𝓘(ℝ, E) 1 AX z)
      (writtenInExtChartAt I 𝓘(ℝ, E) 1 AY z))
    (fun z _ => (invariantPairing_adjoint pol ((extChartAt I 1).symm z)⁻¹ X Y).trans
      (invariantPairing_adjoint pol (1 : G)⁻¹ X Y).symm)
    ((invariantPairing_adjoint pol ((extChartAt I 1).symm (extChartAt I 1 1))⁻¹ X Y).trans
      (invariantPairing_adjoint pol (1 : G)⁻¹ X Y).symm)
  have h3 := congrArg (fun T : E →L[ℝ] ℝ => T η)
    ((I.uniqueDiffOn _ (mem_range_self _)).eq h h0)
  have hone : ∀ Z : GroupLieAlgebra I G, @id E (LieGroup.adjoint I G
      ((extChartAt I 1).symm (extChartAt I 1 (1 : G)))⁻¹ Z) = Z := fun Z => by
    rw [extChartAt_to_inv, inv_one,
      show LieGroup.adjoint I G 1 = ContinuousLinearMap.id ℝ E from ?_]
    · rfl
    · unfold LieGroup.adjoint
      rw [show (fun h : G => 1 * h * (1 : G)⁻¹) = id from funext fun h => by simp, mfderiv_id]
      rfl
  have dX := LieGroup.mfderiv_adjoint_inv_apply I η X
  have dY := LieGroup.mfderiv_adjoint_inv_apply I η Y
  have h4 : B (AX ((extChartAt I 1).symm (extChartAt I 1 (1 : G))))
        (mfderiv I 𝓘(ℝ, E) AY 1 η : E) +
      B (mfderiv I 𝓘(ℝ, E) AX 1 η : E)
        (AY ((extChartAt I 1).symm (extChartAt I 1 (1 : G)))) = 0 := h3
  rw [dX, dY] at h4
  simp only [hAX, hAY] at h4
  rw [hone X, hone Y] at h4
  have h5 : invariantBilinear pol X (-⁅η, Y⁆) + invariantBilinear pol (-⁅η, X⁆) Y = 0 := h4
  rw [map_neg, map_neg, LinearMap.neg_apply] at h5
  linarith

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [IsTopologicalGroup G] in
/-- A form on the total space whose value depends only on the projections of the tangent vectors
is the pullback of a form on the surface, smooth if it is. -/
theorem exists_descendedForm {k : ℕ}
    {α : (q : P.bundle.E) → TangentSpace P.IQ q [⋀^Fin k]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm P.IQ α)
    (hc : ∀ (q : P.bundle.E) (g : G) (u : Fin k → TangentSpace P.IQ q)
      (u' : Fin k → TangentSpace P.IQ (op g • q)),
      (∀ i, (mfderiv P.IQ (𝓡 2) P.bundle.proj q (u i) : EuclideanSpace ℝ (Fin 2)) =
        (mfderiv P.IQ (𝓡 2) P.bundle.proj (op g • q) (u' i) : EuclideanSpace ℝ (Fin 2))) →
        α (op g • q) u' = α q u) :
    ∃ θ : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin k]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 2) θ ∧ Manifold.pullback P.IQ (𝓡 2) P.bundle.proj θ = α := by
  choose U s hU hx hs hsU using exists_sectionNear P
  set θ : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin k]→L[ℝ] ℝ :=
    fun x => Manifold.pullback (𝓡 2) P.IQ (s x) α x with hθ
  have hd : ∀ {x₀ x : P.surface.carrier} (_ : x ∈ U x₀) (z : TangentSpace (𝓡 2) x),
      (mfderiv P.IQ (𝓡 2) P.bundle.proj (s x₀ x) (mfderiv (𝓡 2) P.IQ (s x₀) x z) :
        EuclideanSpace ℝ (Fin 2)) = (z : EuclideanSpace ℝ (Fin 2)) := fun {x₀ x} hxU z => by
    have h := mfderiv_comp_apply_of_eq (g := P.bundle.proj) (f := s x₀) x
      (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
      (((hs x₀).contMDiffAt ((hU x₀).mem_nhds hxU)).mdifferentiableAt (by simp)) rfl z
    have hev : (P.bundle.proj ∘ s x₀) =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem ((hU x₀).mem_nhds hxU) (hsU x₀)
    rw [hev.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  have heval : ∀ (x₀ : P.surface.carrier) (x : P.surface.carrier) (_ : x ∈ U x₀),
      θ x = Manifold.pullback (𝓡 2) P.IQ (s x₀) α x := fun x₀ x hxU => by
    refine ContinuousAlternatingMap.ext fun z => ?_
    obtain ⟨g, hg⟩ := P.bundle.exists_smul_eq
      ((hsU x₀ x hxU).trans (hsU x x (hx x)).symm)
    have key : ∀ (q' : P.bundle.E), q' = op g • s x₀ x →
        ∀ u' : Fin k → P.EQ, (∀ i, (mfderiv P.IQ (𝓡 2) P.bundle.proj q' (u' i) :
          EuclideanSpace ℝ (Fin 2)) = (z i : EuclideanSpace ℝ (Fin 2))) →
        α q' u' = α (s x₀ x) fun i => mfderiv (𝓡 2) P.IQ (s x₀) x (z i) := by
      rintro _ rfl u' hu'
      exact hc _ g _ u' fun i => (hd hxU (z i)).trans (hu' i).symm
    rw [hθ]
    simp only [Manifold.pullback_apply]
    exact key (s x x) hg.symm _ fun i => hd (hx x) (z i)
  refine ⟨θ, Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_, ?_⟩
  · have heq := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := 𝓡 2)
      (η := θ) (η' := Manifold.pullback (𝓡 2) P.IQ (s x) α) x (mem_extChartAt_target x)
      (by
        rw [extChartAt_to_inv]
        filter_upwards [(hU x).mem_nhds (hx x)] with y hy using heval x y hy)
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq
      (heq.self_of_nhdsWithin (mem_range_self _))
    exact Manifold.contDiffWithinAt_formInChart_pullback
      (((hU x).eventually_mem (hx x)).mono fun y hy => (hs x).contMDiffAt ((hU x).mem_nhds hy))
      (hα.contDiffWithinAt (s x x))
  · funext q
    refine ContinuousAlternatingMap.ext fun u => ?_
    set x := P.bundle.proj q
    obtain ⟨g, hg⟩ := P.bundle.exists_smul_eq (hsU x x (hx x)).symm
    have key : ∀ (q' : P.bundle.E), q' = op g • q → ∀ u' : Fin k → P.EQ,
        (∀ i, (mfderiv P.IQ (𝓡 2) P.bundle.proj q (u i) : EuclideanSpace ℝ (Fin 2)) =
          (mfderiv P.IQ (𝓡 2) P.bundle.proj q' (u' i) : EuclideanSpace ℝ (Fin 2))) →
        α q' u' = α q u := by
      rintro _ rfl u' hu'
      exact hc q g u u' hu'
    rw [Manifold.pullback_apply, hθ]
    simp only [Manifold.pullback_apply]
    exact key (s x x) hg.symm _ fun i => (hd (hx x) _).symm

open LieGroup in
omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- At each point the exterior derivative of the one-form of a variation is the exterior
derivative of its chart expression. -/
theorem extDeriv_variationForm_apply (b : P.Variation) (q : P.bundle.E)
    (u v : TangentSpace P.IQ q) :
    Manifold.extDeriv P.IQ (variationForm b) q ![u, v] =
      extDerivWithin (formInChart I P.IQ b.1 q) (range P.IQ) (extChartAt P.IQ q q) ![u, v] := by
  have heq : Manifold.formInChartB P.IQ q (variationForm b)
      =ᶠ[𝓝[range P.IQ] (extChartAt P.IQ q q)] formInChart I P.IQ b.1 q := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := P.IQ) q] with z hz
    have hs : (extChartAt P.IQ q).symm z ∈ (chartAt P.HQ q).source := by
      rw [← extChartAt_source (I := P.IQ)]
      exact (extChartAt P.IQ q).map_target hz
    have h := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := P.IQ) hs
    rw [(extChartAt P.IQ q).right_inv hz] at h
    show _ = ContinuousAlternatingMap.ofSubsingleton ℝ P.EQ E (0 : Fin 1) _
    rw [h]
    rfl
  show extDerivWithin _ (range P.IQ) (extChartAt P.IQ q q) ![u, v] = _
  rw [heq.extDerivWithin_eq_of_mem (mem_range_self _)]

omit [IsTopologicalGroup G] in
/-- **The two-form vanishes on an exact and a closed variation.** -/
theorem IsAtiyahBottForm.eq_zero_of_isExactVariation (hw : IsAtiyahBottForm P pol (-w))
    {A : P.Connection} {a b : P.Variation} (ha : P.IsExactVariation A a)
    (hb : b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1) :
    w a b = 0 ∧ w b a = 0 := by
  suffices h : w a b = 0 by exact ⟨h, by rw [hw.apply_swap a b, h, neg_zero]⟩
  obtain ⟨ξ, hξ, hξg, hξa⟩ := ha
  set B := invariantPairing pol with hB
  set Λ : (q : P.bundle.E) → TangentSpace P.IQ q [⋀^Fin 1]→L[ℝ] ℝ := fun q =>
    (B (@id E (ξ q))).compContinuousAlternatingMap (variationForm b q) with hΛdef
  have hΛ : Manifold.IsSmoothForm P.IQ Λ :=
    Manifold.IsSmoothForm.bilinear_comp B hξ (isSmoothForm_variationForm b)
  obtain ⟨θ, hθ, hπ⟩ := exists_descendedForm hΛ fun q g u u' hu => by
    show B (@id E (ξ (op g • q))) (b.1 (op g • q) (u' 0)) = B (@id E (ξ q)) (b.1 q (u 0))
    rw [SurfaceBundle.variation_apply_congr b q g (u 0) (u' 0) (hu 0), hξg g q]
    exact invariantPairing_adjoint pol g⁻¹ (ξ q) (b.1 q (u 0))
  have hform : surfaceForm pol a b = Manifold.extDeriv (𝓡 2) θ := by
    refine surfaceForm_ext fun q u v => ?_
    rw [surfaceForm_proj, bracketForm_apply]
    have h1 := congrFun (Manifold.extDeriv_pullback hθ P.isSmooth.contMDiff_proj) q
    rw [hπ] at h1
    have h2 := congrArg (fun T : P.EQ [⋀^Fin 2]→L[ℝ] ℝ => T ![u, v]) h1
    refine Eq.trans ?_ (h2.trans ?_)
    · have hd := Manifold.extDeriv_bilinear_comp_apply B (f := fun q => @id E (ξ q))
        (hξ.mdifferentiableAt (x := q) (by simp))
        (isSmoothForm_variationForm b |>.differentiableWithinAt q) ![u, v]
      refine Eq.trans ?_ hd.symm
      have hdb : Manifold.extDeriv P.IQ (variationForm b) q ![u, v] =
          @id E (-(⁅A.1 q u, b.1 q v⁆ - ⁅A.1 q v, b.1 q u⁆) : GroupLieAlgebra I G) := by
        rw [extDeriv_variationForm_apply]
        exact eq_neg_of_add_eq_zero_left (hb.2 q u v :)
      rw [Fin.sum_univ_two]
      set β := invariantBilinear pol
      let du : GroupLieAlgebra I G :=
        @id E (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ξ q)) q u)
      let dv : GroupLieAlgebra I G :=
        @id E (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ξ q)) q v)
      have hau : a.1 q u = du + ⁅A.1 q u, ξ q⁆ := hξa q u
      have hav : a.1 q v = dv + ⁅A.1 q v, ξ q⁆ := hξa q v
      rw [hdb]
      show β (a.1 q u) (b.1 q v) - β (a.1 q v) (b.1 q u) =
        ((-1 : ℤ) ^ 0 • β du (b.1 q v) + (-1 : ℤ) ^ 1 • β dv (b.1 q u)) +
          β (ξ q) (-(⁅A.1 q u, b.1 q v⁆ - ⁅A.1 q v, b.1 q u⁆))
      have k1 := invariantPairing_lie pol (A.1 q u) (ξ q) (b.1 q v)
      have k2 := invariantPairing_lie pol (A.1 q v) (ξ q) (b.1 q u)
      simp only [hau, hav, map_add, LinearMap.add_apply, map_neg, map_sub, pow_zero, pow_one,
        one_smul, neg_one_zsmul]
      linarith
    · exact congrArg (Manifold.extDeriv (𝓡 2) θ (P.bundle.proj q))
        (funext fun i => by fin_cases i <;> rfl)
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  rw [hw.apply_eq a b y, hform, y.chainIntegral_extDeriv_eq_zero hθ, mul_zero]

end ChernSimons
