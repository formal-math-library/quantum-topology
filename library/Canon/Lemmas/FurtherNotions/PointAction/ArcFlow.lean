/-
A flow of a closed manifold which shrinks finitely many embedded arcs to their centres.
-/
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SlideAlongArc

/-!
# A flow which shrinks embedded arcs

Finitely many disjoint arcs `γ i : [-1, 1] → M` are embedded in a closed manifold.  A vector field
of `M` has at the points `γ i t` the velocity `-t • γ i' t`, and its flow `Θ` carries `γ i t` to
`γ i (exp (-s) * t)` at every time `s ≥ 0`: it fixes the centres and shrinks the arcs to them.

## Main results

* `FurtherNotions.PointAction.exists_shrinkField`: the vector field.
* `FurtherNotions.PointAction.exists_shrinkFlow`: the flow.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Bijective linear maps near each other carry orientations alike. -/
private theorem eventually_carriesOrientation_iff {D : E →L[ℝ] E} (hD : Function.Bijective D)
    {l : ℝ → E →L[ℝ] E} {t₀ : ℝ} (hl : ContinuousAt l t₀) (h0 : l t₀ = D) :
    ∀ᶠ t in 𝓝 t₀, ∀ (D' : E →L[ℝ] E) (B : E ≃ₗ[ℝ] E), Function.Bijective D' →
      (∀ v, l t v = B (D' v)) →
      ∀ w w₀ w₁ : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E)),
        _root_.Orientation.map _ B w₁ = w₀ →
        (CarriesOrientation (E := E) (E' := E) w w₁ D' ↔
          CarriesOrientation (E := E) (E' := E) w w₀ D) := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (D : E →ₗ[ℝ] E) hD
  let S : E →L[ℝ] E := LinearMap.toContinuousLinearMap (e.symm : E →ₗ[ℝ] E)
  have hS : D.comp S = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v => e.apply_symm_apply v
  have hc : Continuous fun L : E →L[ℝ] E => (L.comp S).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_id.clm_comp continuous_const)
  have h1 : (D.comp S).det = 1 := by
    rw [hS]
    exact LinearMap.det_id
  have hpos : IsOpen {L : E →L[ℝ] E | 0 < (L.comp S).det} := isOpen_lt continuous_const hc
  have hpos₀ : 0 < ((l t₀).comp S).det := by
    rw [h0, h1]
    exact one_pos
  have hsymm : ∀ (C : E ≃ₗ[ℝ] E) (u v : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))),
      _root_.Orientation.map _ C u = v → _root_.Orientation.map _ C.symm v = u := by
    intro C u v h
    rw [← _root_.Orientation.map_symm, Equiv.symm_apply_eq]
    exact h.symm
  filter_upwards [hl.preimage_mem_nhds (hpos.mem_nhds hpos₀)] with t ht
  intro D' B hD' hLB w w₀ w₁ hB
  let d : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (D' : E →ₗ[ℝ] E) hD'
  let K : E ≃ₗ[ℝ] E := e.symm.trans (d.trans B)
  have hK : (K : E →ₗ[ℝ] E) = (((l t).comp S : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    LinearMap.ext fun v => (hLB (e.symm v)).symm
  have hKw : _root_.Orientation.map _ K w₀ = w₀ :=
    (_root_.Orientation.map_eq_iff_det_pos w₀ K (Fintype.card_fin _)).2 (by rw [hK]; exact ht)
  have hLK : ∀ v, l t v = K (D v) := fun v =>
    (hLB v).trans (congrArg (fun u => B (D' u)) (e.symm_apply_apply v).symm)
  constructor
  · intro h
    have hL : CarriesOrientation (E := E) (E' := E) w w₀ (l t) :=
      CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B.symm
        (by rw [_root_.Orientation.map_refl]; rfl) (hsymm B w₁ w₀ hB) h
        (fun v => (B.symm_apply_eq.2 (hLB v)).symm)
    exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) K
      (by rw [_root_.Orientation.map_refl]; rfl) hKw hL (fun v => hLK v)
  · intro h
    have hL : CarriesOrientation (E := E) (E' := E) w w₀ (l t) :=
      CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) K.symm
        (by rw [_root_.Orientation.map_refl]; rfl) (hsymm K w₀ w₀ hKw) h
        (fun v => (K.symm_apply_eq.2 (hLK v)).symm)
    exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B
      (by rw [_root_.Orientation.map_refl]; rfl) hB hL (fun v => hLB v)

/-- In a jointly `C¹` family of maps with bijective differentials at `x₀`, preserving orientation
at `x₀` is locally constant in the parameter. -/
private theorem eventually_preservesAt_iff {o : Orientation I M} {f : ℝ → M → M} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t₀, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I (f t) x₀)) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o (f t) x₀ ↔ o.PreservesAt o (f t₀) x₀) := by
  have hD : ContinuousAt (inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H (f t₀ x₀)).source := mem_chart_source H (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) t₀ t₀ = mfderiv I I (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I (f t₀) x₀) h1)
  have h3 := eventually_carriesOrientation_iff (E := E) (D := mfderiv I I (f t₀) x₀)
    (hbij t₀) hD hD₀
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H (f t₀ x₀)).source :=
    hc.eventually ((chartAt H (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v : E, inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) t₀ t v = B' (mfderiv I I (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) t₀ t v =
        tangentCoordChange I (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E => L v) key
    rw [h9, hB' (mfderiv I I (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I (f t) x₀ u)) h8
  exact ht3 (mfderiv I I (f t) x₀) B' (hbij t) hDx (o.toFun x₀) (o.toFun (f t₀ x₀))
    (o.toFun (f t x₀)) hB'o

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem preservesAt_of_param {o : Orientation I M} {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o (f t₀) x₀) (t : ℝ) : o.PreservesAt o (f t) x₀ := by
  have key : ∀ s, ∀ᶠ t in 𝓝 s, (o.PreservesAt o (f t) x₀ ↔ o.PreservesAt o (f s) x₀) :=
    fun s => eventually_preservesAt_iff (hf s) hbij
  have hopen : IsOpen {t | o.PreservesAt o (f t) x₀} := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [key s] with t h
    exact h.2 hs
  have hclosed : IsClosed {t | o.PreservesAt o (f t) x₀} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs => ?_)
    filter_upwards [key s] with t h
    exact fun ht => hs (h.1 ht)
  have hS : IsClopen {t | o.PreservesAt o (f t) x₀} := ⟨hclosed, hopen⟩
  have ht : t ∈ {t | o.PreservesAt o (f t) x₀} := by
    rw [hS.eq_univ ⟨t₀, h₀⟩]
    exact mem_univ t
  exact ht

end Manifold

namespace FurtherNotions.PointAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
/-- Near a point of an embedded arc a vector field has the velocities of the shrinking arc. -/
theorem exists_local_shrinkField {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (-1) 1))
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t ≠ 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1) :
    ∃ U ∈ 𝓝 (γ t₀), ∃ W : Set ℝ, IsOpen W ∧ t₀ ∈ W ∧ ∃ X : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) U ∧
        ∀ t ∈ W, t ∈ Icc (-1 : ℝ) 1 → γ t ∈ U →
          X (γ t) = mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t (-t : ℝ) := by
  set x₀ := γ t₀ with hx₀def
  set e := extChartAt I x₀ with hedef
  -- a piece `[a, b]` of the interval around `t₀`, carried into the chart
  obtain ⟨δ, hδ, hsrc⟩ : ∃ δ > 0, ∀ r ∈ Icc (-1 : ℝ) 1, |r - t₀| ≤ δ →
      γ r ∈ (chartAt H x₀).source := by
    have h := (hγ.continuousOn t₀ ht₀).preimage_mem_nhdsWithin
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 h
    exact ⟨δ / 2, by positivity, fun r hr hrr =>
      hball ⟨by rw [Metric.mem_ball, Real.dist_eq]; linarith, hr⟩⟩
  set a := max (-1) (t₀ - δ) with hadef
  set b := min 1 (t₀ + δ) with hbdef
  have hab : a < b := max_lt (lt_min (by norm_num) (by linarith [ht₀.1]))
    (lt_min (by linarith [ht₀.2]) (by linarith))
  have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hnear : ∀ r ∈ Icc (-1 : ℝ) 1, |r - t₀| ≤ δ → r ∈ Icc a b := fun r hr hrr =>
    ⟨max_le hr.1 (by linarith [(abs_le.1 hrr).1]), le_min hr.2 (by linarith [(abs_le.1 hrr).2])⟩
  have hchart : ∀ r ∈ Icc a b, γ r ∈ (chartAt H x₀).source := fun r hr =>
    hsrc r (hsub hr) (abs_le.2 ⟨by linarith [(le_max_right (-1 : ℝ) (t₀ - δ)).trans hr.1],
      by linarith [hr.2.trans (min_le_right (1 : ℝ) (t₀ + δ))]⟩)
  have ht₀ab : t₀ ∈ Icc a b := hnear t₀ ht₀ (by simpa using hδ.le)
  have heγ : ContDiffOn ℝ ∞ (e ∘ γ) (Icc a b) :=
    ((contMDiffOn_extChartAt (n := ∞)).comp (hγ.mono hsub)
      fun r hr => hchart r hr).contDiffOn
  -- a smooth extension of the arc in the chart
  obtain ⟨g₂, hg₂, hg₂e⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := E) (V := E) convex_univ (by rw [interior_univ]; exact univ_nonempty) isClosed_univ hab
    (f := fun q => e (γ q.2))
    (heγ.comp contDiff_snd.contDiffOn fun q hq => hq.2)
  set g : ℝ → E := fun r => g₂ ((0 : E), r) with hgdef
  rw [univ_prod_univ, contDiffOn_univ] at hg₂
  have hg : ContDiff ℝ ∞ g := hg₂.comp (contDiff_const.prodMk contDiff_id)
  have hge : EqOn g (e ∘ γ) (Icc a b) := fun r hr => hg₂e 0 trivial r hr
  -- the velocity of the arc in the chart
  have hvel : ∀ t ∈ Icc a b, mfderiv I 𝓘(ℝ, E) e (γ t)
      (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t (1 : ℝ)) = deriv g t := by
    intro t ht
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) t :=
      (uniqueDiffOn_Icc hab t ht).uniqueMDiffWithinAt
    have he : MDifferentiableAt I 𝓘(ℝ, E) e (γ t) := mdifferentiableAt_extChartAt (hchart t ht)
    have hγ' : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t :=
      (hγ t (hsub ht)).mdifferentiableWithinAt (by simp)
    have hcomp := mfderiv_comp_mfderivWithin t he (hγ'.mono hsub) hu
    rw [mfderivWithin_congr (fun r hr => (hge hr).symm) (hge ht).symm,
      mfderivWithin_eq_fderivWithin,
      (hg.differentiable (by simp) t).fderivWithin (uniqueDiffOn_Icc hab t ht),
      mfderivWithin_subset hsub hu hγ'] at hcomp
    exact (DFunLike.congr_fun hcomp (1 : ℝ)).symm
  have hg' : deriv g t₀ ≠ 0 := by
    intro h0
    refine hd t₀ ht₀ (ContinuousLinearMap.ext_ring ?_)
    have hinj := (isInvertible_mfderiv_extChartAt (I := I) (x := x₀) (y := γ t₀)
      (by rw [extChartAt_source]; exact hchart t₀ ht₀ab)).injective
    exact hinj (((hvel t₀ ht₀ab).trans h0).trans (map_zero _).symm)
  -- the parameter, read off a linear function of the chart
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hg'
  set f : ℝ → ℝ := fun t => ℓ (g t) with hfdef
  have hf : ContDiff ℝ ∞ f := ℓ.contDiff.comp hg
  have hf' : ∀ t, HasDerivAt f (ℓ (deriv g t)) t := fun t =>
    ℓ.hasFDerivAt.comp_hasDerivAt t (hg.differentiable (by simp) t).hasDerivAt
  let Φ := ContDiffAt.toOpenPartialHomeomorph f hf.contDiffAt
    ((hf' t₀).hasFDerivAt_equiv hℓ) (by simp)
  have hΦ : (Φ : ℝ → ℝ) = f := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  have hp₀ : t₀ ∈ Φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  set V : Set ℝ := Φ.target ∩ Φ.symm ⁻¹' {t | ℓ (deriv g t) ≠ 0} with hVdef
  have hV : IsOpen V := Φ.isOpen_inter_preimage_symm
    ((isOpen_ne_fun (ℓ.continuous.comp (hg.continuous_deriv (by simp))) continuous_const))
  have hΦs : ContDiffOn ℝ ∞ Φ.symm V := fun z hz =>
    (Φ.contDiffAt_symm_deriv hz.2 hz.1 (by rw [hΦ]; exact hf' _)
      (by rw [hΦ]; exact hf.contDiffAt)).contDiffWithinAt
  -- the field
  set w : M → E := fun x => -Φ.symm (ℓ (e x)) • deriv g (Φ.symm (ℓ (e x))) with hwdef
  set U : Set M := (chartAt H x₀).source ∩ (fun x => ℓ (e x)) ⁻¹' V with hUdef
  have hcoord : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x : M => ℓ (e x)) (chartAt H x₀).source :=
    ℓ.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (n := ∞))
  have hUopen : IsOpen U := hcoord.continuousOn.isOpen_inter_preimage (chartAt H x₀).open_source hV
  have hw : ContMDiffOn I 𝓘(ℝ, E) ∞ w U := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => -t • deriv g t :=
      contDiff_neg.smul ((contDiff_infty_iff_deriv.1 hg).2)
    exact h1.contMDiff.comp_contMDiffOn
      (hΦs.contMDiffOn.comp (hcoord.mono inter_subset_left) fun q hq => hq.2)
  have hFrame : ∀ x : M, x ∈ (chartAt H x₀).source → ∀ v : E,
      tangentCoordChange I x x₀ x (tangentCoordChange I x₀ x x v) = v := by
    intro x hx v
    have h : x ∈ (extChartAt I x₀).source ∩ (extChartAt I x).source ∩ (extChartAt I x₀).source := by
      simp only [extChartAt_source]
      exact ⟨⟨hx, mem_chart_source H _⟩, hx⟩
    exact (tangentCoordChange_comp (I := I) (v := v) h).trans
      (tangentCoordChange_self (by rwa [extChartAt_source]))
  have hmem : γ t₀ ∈ U := by
    refine ⟨mem_chart_source H _, ?_⟩
    show ℓ (e (γ t₀)) ∈ V
    rw [← show g t₀ = e (γ t₀) from hge ht₀ab, ← show f t₀ = ℓ (g t₀) from rfl, ← hΦ]
    exact ⟨Φ.map_source hp₀, by rw [mem_preimage, Φ.left_inv hp₀]; exact hℓ⟩
  refine ⟨U, hUopen.mem_nhds hmem, Φ.source ∩ {t | |t - t₀| < δ},
    Φ.open_source.inter (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const),
    ⟨hp₀, by simpa using hδ⟩, fun x => (tangentCoordChange I x₀ x x (w x) : E), ?_, ?_⟩
  · refine ((trivializationAt E (TangentSpace I) x₀).contMDiffOn_iff ?_).2
      ⟨contMDiffOn_id, hw.congr fun x hx => hFrame x hx.1 (w x)⟩
    intro x hx
    rw [Bundle.Trivialization.mem_source]
    exact hx.1
  · rintro t ⟨htΦ, htδ⟩ ht htU
    have htab : t ∈ Icc a b := hnear t ht (le_of_lt htδ)
    have hinv : Φ.symm (ℓ (e (γ t))) = t := by
      rw [← show g t = e (γ t) from hge htab, ← show f t = ℓ (g t) from rfl, ← hΦ, Φ.left_inv htΦ]
    have hwt : w (γ t) = mfderiv I 𝓘(ℝ, E) e (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t (-t : ℝ)) := by
      have h1 : (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t (-t : ℝ)) =
          (-t) • mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t (1 : ℝ) :=
        (congrArg (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t) (mul_one (-t)).symm).trans
          ((mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (-1) 1) t).map_smul (-t) (1 : ℝ))
      rw [h1, map_smul, hvel t htab]
      simp only [hwdef, hinv]
      rfl
    show tangentCoordChange I x₀ (γ t) (γ t) (w (γ t)) = _
    rw [hwt, hedef, SlideAlongArc.mfderiv_extChartAt_apply (hchart t htab)]
    have h : γ t ∈ (extChartAt I (γ t)).source ∩
        (extChartAt I x₀).source ∩ (extChartAt I (γ t)).source := by
      simp only [extChartAt_source]
      exact ⟨⟨mem_chart_source H _, hchart t htab⟩, mem_chart_source H _⟩
    exact (tangentCoordChange_comp (I := I) h).trans
      (tangentCoordChange_self (by rw [extChartAt_source]; exact mem_chart_source H _))

omit [I.Boundaryless] in
/-- **The field of the shrinking arcs.**  A closed manifold with finitely many disjoint embedded
arcs `γ i` has a smooth vector field with the value `-t • γ i' t` at the point `γ i t`. -/
theorem exists_shrinkField [T2Space M] [CompactSpace M] {ι : Type*} [Finite ι] {γ : ι → ℝ → M}
    (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ i) (Icc (-1) 1))
    (hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) t ≠ 0)
    (hinj : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s) :
    ∃ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) ∧
        ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
          X (γ i t) = mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) t (-t : ℝ) := by
  let τ : (x : M) → Set (TangentSpace I x) := fun x =>
    {w | ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, γ i t = x →
      w = (mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) t (-t : ℝ) : E)}
  have hτ : ∀ x, Convex ℝ (τ x) := by
    intro x v hv v' hv' α β _ _ hαβ i t ht htx
    rw [hv i t ht htx, hv' i t ht htx]
    exact (add_smul α β _).symm.trans ((congrArg (· • _) hαβ).trans (one_smul ℝ _))
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ X : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) U ∧
        ∀ x ∈ U, X x ∈ τ x := by
    intro x₀
    by_cases hx₀ : ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, γ i t = x₀
    · obtain ⟨i₀, t₀, ht₀, rfl⟩ := hx₀
      obtain ⟨U, hU, W, hWo, hW, X, hX, hXv⟩ := exists_local_shrinkField (hγ i₀) (hd i₀) ht₀
      classical
      let W' : ι → Set ℝ := fun i => if i = i₀ then W else ∅
      have hK : IsClosed (⋃ i, γ i '' (Icc (-1) 1 \ W' i)) :=
        isClosed_iUnion_of_finite fun i => (isCompact_Icc.diff
          (by simp only [W']; split_ifs; exacts [hWo, isOpen_empty])).image_of_continuousOn
          ((hγ i).continuousOn.mono sdiff_subset) |>.isClosed
      refine ⟨U ∩ (⋃ i, γ i '' (Icc (-1) 1 \ W' i))ᶜ,
        Filter.inter_mem hU (hK.isOpen_compl.mem_nhds ?_), X, hX.mono inter_subset_left,
        fun x hx i t ht htx => ?_⟩
      · intro hmem
        obtain ⟨i, t, ⟨ht, htW⟩, h⟩ := mem_iUnion.1 hmem
        obtain ⟨rfl, rfl⟩ := hinj i i₀ t ht _ ht₀ h
        exact htW (by simp only [W', if_pos]; exact hW)
      · have htW : t ∈ W' i := by
          by_contra h
          exact hx.2 (mem_iUnion.2 ⟨i, t, ⟨ht, h⟩, htx⟩)
        simp only [W'] at htW
        split_ifs at htW with hi
        · subst hi
          subst htx
          exact hXv t htW ht hx.1
        · exact htW.elim
    · have hK : IsClosed (⋃ i, γ i '' Icc (-1) 1) := isClosed_iUnion_of_finite fun i =>
        (isCompact_Icc.image_of_continuousOn (hγ i).continuousOn).isClosed
      refine ⟨(⋃ i, γ i '' Icc (-1) 1)ᶜ, hK.isOpen_compl.mem_nhds fun h => hx₀ ?_,
        fun _ => (0 : E), (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn,
        fun x hx i t ht htx => (hx (mem_iUnion.2 ⟨i, t, ht, htx⟩)).elim⟩
      obtain ⟨i, t, ht, h⟩ := mem_iUnion.1 h
      exact ⟨i, t, ht, h⟩
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
    (n := ⊤) τ hτ hloc
  exact ⟨fun x => X x, X.contMDiff, fun i t ht => hX _ i t ht rfl⟩

/-- **The shrinking flow.**  A closed manifold with finitely many disjoint embedded arcs has a
smooth flow which preserves every orientation and carries the point of an arc with the parameter
`t` to the one with the parameter `exp (-s) * t` at every time `s ≥ 0`. -/
theorem exists_shrinkFlow [T2Space M] [CompactSpace M] {ι : Type*} [Finite ι] {γ : ι → ℝ → M}
    (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ i) (Icc (-1) 1))
    (hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) t ≠ 0)
    (hinj : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s) :
    ∃ Θ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ (o : Orientation I M) s, o.Preserves o (Θ s)) ∧
      ∀ i, ∀ s, 0 ≤ s → ∀ t ∈ Icc (-1 : ℝ) 1, Θ s (γ i t) = γ i (Real.exp (-s) * t) := by
  obtain ⟨X, hX, hXv⟩ := exists_shrinkField hγ hd hinj
  obtain ⟨Θ, hΘ, h0, -, hadd, -, -, horbit⟩ := exists_contMDiff_flow hX
    (K := (univ : Set M)) isCompact_univ (fun q _ => BoundarylessManifold.isInteriorPoint)
    fun q hq => (hq trivial).elim
  have hΘs : ∀ s, ContMDiff I I ∞ (Θ s) := fun s =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let D : ℝ → M ≃ₘ⟮I, I⟯ M := fun s =>
    { toFun := Θ s
      invFun := Θ (-s)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := hΘs s
      contMDiff_invFun := hΘs (-s) }
  refine ⟨Θ, hΘ, h0, hadd, fun o τ x => ?_, fun i => ?_⟩
  · refine preservesAt_of_param (f := fun s => Θ s) (t₀ := 0)
      (fun s => (hΘ.of_le (by simp)).contMDiffAt)
      (fun s => (((D s).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).bijective) ?_ τ
    have hid : Θ 0 = Diffeomorph.refl I M ∞ := funext h0
    rw [hid]
    exact Orientation.preserves_diffeomorph_refl o x
  -- the points inside the arc move along an integral curve; the ends follow by continuity
  intro s hs
  have hexp : ∀ t ∈ Icc (-1 : ℝ) 1, Real.exp (-s) * t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    abs_le.1 ((abs_mul _ _).trans_le (mul_le_one₀ (by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by linarith)) (abs_nonneg t) (abs_le.2 ht)))
  refine EqOn.of_subset_closure (s := Ioo (-1 : ℝ) 1) (fun t ht => ?_)
    ((hΘs s).continuous.comp_continuousOn (hγ i).continuousOn)
    ((hγ i).continuousOn.comp (continuous_const.mul continuous_id).continuousOn hexp)
    Ioo_subset_Icc_self (closure_Ioo (by norm_num)).ge
  obtain ⟨a, ha, hat⟩ : ∃ a < 0, ∀ σ, a < σ → Real.exp (-σ) * t ∈ Ioo (-1 : ℝ) 1 := by
    have hc : ContinuousAt (fun σ : ℝ => Real.exp (-σ) * |t|) 0 := by fun_prop
    have h1 : Real.exp (-0) * |t| < 1 := by simpa using abs_lt.2 ht
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (Iio_mem_nhds h1))
    refine ⟨-(ε / 2), by linarith, fun σ hσ => abs_lt.1 ?_⟩
    have h2 : Real.exp (ε / 2) * |t| < 1 := by
      have := hball (show -(ε / 2) ∈ Metric.ball (0 : ℝ) ε by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
      simpa using this
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (abs_nonneg t)).trans_lt h2
  have hcurve : IsMIntegralCurveOn (fun σ => γ i (Real.exp (-σ) * t)) X (Ioo a (s + 1)) := by
    intro σ hσ
    have hmem := hat σ hσ.1
    have hγσ : HasMFDerivAt 𝓘(ℝ, ℝ) I (γ i) (Real.exp (-σ) * t)
        (mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) (Real.exp (-σ) * t)) :=
      ((hγ i _ (Ioo_subset_Icc_self hmem)).mdifferentiableWithinAt
        (by simp)).hasMFDerivWithinAt.hasMFDerivAt (Icc_mem_nhds hmem.1 hmem.2)
    have hline : HasDerivAt (fun σ : ℝ => Real.exp (-σ) * t) (-(Real.exp (-σ) * t)) σ := by
      simpa using (((hasDerivAt_neg σ).exp).mul_const t)
    refine ((hγσ.comp σ hline.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring ?_
    rw [hXv i _ (Ioo_subset_Icc_self hmem)]
    exact (congrArg (mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) (Real.exp (-σ) * t))
      (one_mul (-(Real.exp (-σ) * t)))).trans (one_smul ℝ _).symm
  have h := horbit _ a (s + 1) ⟨ha, by linarith⟩ hcurve s ⟨by linarith, by linarith⟩
  simp only [neg_zero, Real.exp_zero, one_mul] at h
  exact h.symm

end FurtherNotions.PointAction
