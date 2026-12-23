/-
Closed two-forms on manifolds with cylindrical ends which are exact far out.
-/
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.BoundedForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SlicePairing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TrivialEnd

/-!
# Closed two-forms which are exact far out

A closed two-form on a manifold with cylindrical ends is exact far out if its restrictions to slices
of the ends are exact: there it is the exterior derivative of a one-form on the manifold.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_sliceForm_eq`: one-forms with given slices.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_eq_extDeriv`: closed two-forms.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace FurtherProofs.InstantonKnot.IsEndSystem

open MetricBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M 4} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}

omit [I.Boundaryless] in
/-- **One-forms with given slices** far out. -/
theorem exists_sliceForm_eq (h : IsEndSystem τ Φ)
    {c : ∀ k, (Φ k).Slice → PiLp 2 fun _ : Fin 3 => ℝ}
    (hc : ∀ k, (trivial (Φ k).frame ℝ).forms.IsSmooth (c k)) :
    ∃ a, (trivial T ℝ).forms.IsSmooth a ∧
      ∀ k t, 1 < (Φ k).sign * t → (Φ k).sliceForm a t = c k := by
  obtain ⟨v, hv⟩ := h.exists_map_eq_apply fun k p => consForm 3 ℝ (WithLp.toLp 2 (0, c k p.2))
  have hs (x : M) (hx : 0 < τ x) : (trivial T ℝ).forms.IsSmoothAt v x := by
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx
    have h1 : (trivial (Φ k).frame ℝ).cylinder.forms.IsSmooth
        fun p => consForm 3 ℝ (WithLp.toLp 2 (0, c k p.2)) :=
      isSmooth_forms_cylinder_iff.2 ⟨isSmooth_zero, (hc k).comp_snd⟩
    refine (((Φ k).isIdentification_trivial ℝ).forms.isSmoothAt_comp_iff hp).1
      ((h1.isSmoothAt p).congr_of_eventuallyEq ?_)
    filter_upwards [(Φ k).map.open_source.mem_nhds hp] with q hq using hv k q hq
  refine ⟨fun x => Real.smoothTransition (2 * τ x - 1) • v x, isSmooth_iff.2 fun x => ?_,
    fun k t ht => funext fun y => ?_⟩
  · rcases lt_or_ge (τ x) (1 / 2) with hx | hx
    · refine (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [show τ y < 1 / 2 from hy]), zero_smul,
        Pi.zero_apply]
    · refine (hs x (by linarith)).smul (Real.smoothTransition.contDiff.contMDiff.comp
        ((contMDiff_const.mul h.contMDiff).sub contMDiff_const)).contMDiffAt
  · have hp : (t, y) ∈ (Φ k).map.source := ((Φ k).mem_source_map _).2 (zero_lt_one.trans ht)
    have h1 := h.apply_map k (t, y) hp
    show WithLp.toLp 2 (fun i : Fin 3 => (Real.smoothTransition (2 * τ ((Φ k).map (t, y)) - 1) •
      v ((Φ k).map (t, y))) i.succ) = _
    rw [h1, hv k _ hp, Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ E'] [J.Boundaryless] in
/-- A form which vanishes on a slice, pulled back along a map which forgets the time. -/
private theorem pullback_map_eq_zero {e : T.End J} {g : M → M} (hg : ContMDiff I I ∞ g) {t : ℝ}
    (ht : 0 < e.sign * t) {p : ℝ × e.Slice} (hp : p ∈ e.map.source)
    (h : g ∘ e.map =ᶠ[𝓝 p] fun q => e.map (t, q.2))
    {θ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : pullback J I (fun y => e.map (t, y)) θ = 0) : pullback I I g θ (e.map p) = 0 := by
  have h1 : pullback (𝓘(ℝ, ℝ).prod J) I e.map (pullback I I g θ) p = 0 := by
    rw [pullback_pullback_apply ((e.isIdentification.contMDiffAt hp).mdifferentiableAt (by simp))
      (hg.mdifferentiable (by simp) _), pullback_congr h]
    refine (pullback_pullback_apply (f := Prod.snd) (g := fun y => e.map (t, y))
      mdifferentiableAt_snd ((e.contMDiff_slice ht).mdifferentiable (by simp) _) θ).symm.trans ?_
    rw [hθ]
    rfl
  refine T.ext_twoForm fun i j => ?_
  have h2 (i : Fin 4) := e.isIdentification.mfderiv_frame i p hp
  rw [← h2 i, ← h2 j]
  refine Eq.trans (congrArg (pullback I I g θ (e.map p)) (funext fun l => ?_))
    (congrArg (fun L : (ℝ × E') [⋀^Fin 2]→L[ℝ] ℝ =>
      L ![e.frame.cylinder.frame i p, e.frame.cylinder.frame j p]) h1)
  fin_cases l <;> rfl

/-- **A closed two-form is exact far out** if it is exact on slices of the ends. -/
theorem exists_eq_extDeriv (h : IsEndSystem τ Φ)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSmoothForm I η)
    (hd : Manifold.extDeriv I η = 0) (hs : ∀ k, pullback J I
      (fun y => (Φ k).map ((Φ k).sign * 2, y)) η ∈ exactForms J (Φ k).Slice 2) :
    ∃ γ, IsSmoothForm I γ ∧ ∀ x, 3 < τ x → η x = Manifold.extDeriv I γ x := by
  have ht (k : κ) : 1 < (Φ k).sign * ((Φ k).sign * 2) := by
    rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
    exact one_lt_two
  choose ζ hζ using hs
  -- a one-form on the manifold with the slices `-ζ k`
  obtain ⟨a, ha, hac⟩ := h.exists_sliceForm_eq fun k =>
    (Φ k).frame.isSmooth_components (-ζ k).2
  obtain ⟨A, hA, rfl⟩ := T.exists_components_eq ha
  have hs (k : κ) : ContMDiff J I ∞ fun y => (Φ k).map ((Φ k).sign * 2, y) :=
    (Φ k).contMDiff_slice (zero_lt_one.trans (ht k))
  have hAζ (k : κ) : pullback J I (fun y => (Φ k).map ((Φ k).sign * 2, y)) A =
      (-ζ k).1 := funext fun y => (Φ k).frame.ext_form fun v => by
    have h1 := congrArg (fun c : PiLp 2 fun _ : Fin 3 => ℝ => c (v 0)) (congrFun (hac k _ (ht k)) y)
    refine ((Φ k).pullback_slice_frame (zero_lt_one.trans (ht k)) A y v).trans
      ((congrArg (A _) (funext fun i => ?_)).trans (h1.trans
        (congrArg ((-ζ k).1 y) (funext fun i => ?_))))
    all_goals
      fin_cases i
      rfl
  set θ := η + Manifold.extDeriv I A
  have hθs : IsSmoothForm I θ := hη.add hA.extDeriv
  have hθd : Manifold.extDeriv I θ = 0 := by
    rw [extDeriv_add hη hA.extDeriv, hd, extDeriv_extDeriv hA, add_zero]
  have hθ0 (k : κ) : pullback J I (fun y => (Φ k).map ((Φ k).sign * 2, y)) θ = 0 := by
    rw [pullback_add, ← extDeriv_pullback hA (hs k), hAζ, ← hζ k]
    exact (map_add (extDerivLinear J (Φ k).Slice 1) (ζ k) (-ζ k)).symm.trans
      ((congrArg _ (add_neg_cancel (ζ k))).trans (map_zero _))
  obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_push
  have hψ1 : ContMDiff I I ∞ fun x => ψ (x, 1) := hψ.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨B, hB⟩ := pullback_sub_mem_exactForms_of_homotopy
    (f := id) (g := fun x => ψ (x, 1)) hψ h0 (fun _ => rfl) hθs hθd
  let A' : smoothForms I M 1 := ⟨A, hA⟩
  refine ⟨(B - A').1, (B - A').2, fun x hx => ?_⟩
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (three_pos.trans hx)
  rw [h.apply_map k p hp] at hx
  have h2 := pullback_map_eq_zero hψ1 (zero_lt_one.trans (ht k)) hp (by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hx]
      with q hq using h1 k q (le_of_lt hq)) (hθ0 k)
  have h3 := congrFun (hB.trans (congrArg (· - _) (pullback_id θ))) ((Φ k).map p)
  have h4 := congrFun (map_sub (extDerivLinear I M 1) B A') ((Φ k).map p)
  refine Eq.trans ?_ h4.symm
  show _ = extDerivLinear I M 1 B ((Φ k).map p) - Manifold.extDeriv I A ((Φ k).map p)
  rw [h3, Pi.sub_apply, h2, sub_zero]
  exact (add_sub_cancel_right _ _).symm

end FurtherProofs.InstantonKnot.IsEndSystem
