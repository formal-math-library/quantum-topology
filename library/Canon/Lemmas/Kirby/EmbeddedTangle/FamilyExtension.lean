/-
Isotopy extension for Kirby tangles.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.HalfPlanes
import Canon.Lemmas.Manifold.TrackExtension
import Canon.Lemmas.StatementNotions.KirbyIsotopy
import Canon.Lemmas.Tangle.HybridIsotopy

/-!
# Isotopy extension for Kirby tangles

A smooth family of Kirby tangles with fixed end points, which are vertical near the ends, is carried
along by a family of diffeomorphisms of the box.

## Main results

* `Kirby.image_halfPlanes_of_isBlackboard`: a diffeomorphism that carries thin ribbons parallel to
  the plane of the diagram to such ribbons carries the half planes of the blackboard framing.
* `StatementNotions.KirbyTangle.exists_supportedFamily_of_isCollared`: isotopy extension.
-/

open Filter Function Manifold Metric Set TangleB Topology
open scoped ContDiff

noncomputable section

namespace Kirby

variable {a c : ℕ}

/-- A limit of secants of a regular curve is tangent to the curve. -/
theorem exists_eq_smul_deriv_of_tendsto {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (h0 : deriv γ t ≠ 0) {l : Filter ι} [l.NeBot]
    {τ k : ι → ℝ} (hτ : Tendsto τ l (𝓝 t)) {w : E}
    (h : Tendsto (fun i => k i • (γ (τ i) - γ t)) l (𝓝 w)) : ∃ r : ℝ, w = r • deriv γ t := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) h0
  have h1 : Tendsto (fun i => dslope γ t (τ i)) l (𝓝 (deriv γ t)) := by
    have h2 := (continuousAt_dslope_same.2 hγ).tendsto.comp hτ
    rwa [dslope_same] at h2
  have h2 : ∀ i, k i • (γ (τ i) - γ t) = (k i * (τ i - t)) • dslope γ t (τ i) := fun i => by
    rw [← sub_smul_dslope, smul_smul]
  simp only [h2] at h
  have h3 : Tendsto (fun i => ℓ (dslope γ t (τ i))) l (𝓝 1) :=
    hℓ ▸ (ℓ.continuous.tendsto _).comp h1
  have h4 : Tendsto (fun i => k i * (τ i - t)) l (𝓝 (ℓ w)) := by
    have h5 := ((ℓ.continuous.tendsto _).comp h).div h3 one_ne_zero
    rw [div_one] at h5
    refine h5.congr' ?_
    filter_upwards [h3.eventually_ne one_ne_zero] with i hi
    simp [mul_div_cancel_right₀ _ hi]
  exact ⟨ℓ w, tendsto_nhds_unique h (h4.smul h1)⟩

/-- A diffeomorphism that carries the thin ribbons of `T` parallel to the plane of the diagram to
those of `T'` carries the half planes of the blackboard framing. -/
theorem image_halfPlanes_of_isBlackboard {T T' : FramedTangleB a c} (hT : T.IsBlackboard)
    (hT' : T'.IsBlackboard) {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily (openBox T.width T.height) Θ) (hw : T.width = T'.width)
    (hh : T.height = T'.height) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i u, |u| ≤ ε → ∀ x,
      (∃ t ∈ Icc (0 : ℝ) 1, T'.comp i t + u • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = Θ 1 x) ↔
        ∃ t ∈ Icc (0 : ℝ) 1, T.comp i t + u • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = x) :
    pushPair (Θ 1) '' halfPlanes T = halfPlanes T' := by
  set n : ℝ × ℝ × ℝ := (0, -1, 0)
  obtain ⟨T₁, hT₁, hf⟩ := exists_framedCarries (T := T) hΘ
  have hp := image_halfPlanes (hΘ.bijective 1).1 hT₁.orientedCarrier_eq.symm hf.symm
  have hc : T₁.carrier = Θ 1 '' T.carrier := by
    rw [← image_fst_orientedCarrier, hT₁.orientedCarrier_eq, image_image,
      ← image_fst_orientedCarrier, image_image]
    rfl
  have hc' : T₁.carrier = T'.carrier := by
    ext p
    obtain ⟨x, rfl⟩ := (hΘ.bijective 1).2 p
    rw [hc, (hΘ.bijective 1).1.mem_set_image, mem_carrier_iff_comp, mem_carrier_iff_comp]
    exact exists_congr fun i => by simpa using (h i 0 (by simpa using hε.le) x).symm
  rw [hp]
  refine halfPlanes_eq_of_carrier_eq (hT₁.width_eq.trans hw) (hT₁.height_eq.trans hh) hc'
    fun p hp' => ?_
  obtain ⟨x, hx, rfl⟩ := hc.subset hp'
  refine ⟨fderiv ℝ (Θ 1) x n, hp ▸ mem_image_of_mem (pushPair (Θ 1))
    (mem_halfPlanes_of_isBlackboard hT hx), ?_⟩
  obtain ⟨i, t, ht, rfl⟩ := T.mem_carrier_iff_comp.1 hx
  have h1 : ∀ u, |u| ≤ ε → ∃ t' ∈ Icc (0 : ℝ) 1, T'.comp i t' + u • n = Θ 1 (T.comp i t + u • n) :=
    fun u hu => (h i u hu _).2 ⟨t, ht, rfl⟩
  choose! τ hτ hτ' using h1
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (𝓝[≠] (0 : ℝ))
  have hu : Tendsto id (𝒰 : Filter ℝ) (𝓝 0) := h𝒰.trans nhdsWithin_le_nhds
  have hε' : ∀ᶠ u in (𝒰 : Filter ℝ), |u| ≤ ε := by
    filter_upwards [hu.eventually (closedBall_mem_nhds (0 : ℝ) hε)] with u hu
    simpa using hu
  obtain ⟨t', ht', hlim⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map τ)
    (le_principal_iff.2 (mem_map.2 (hε'.mono hτ)))
  replace hlim : Tendsto τ (𝒰 : Filter ℝ) (𝓝 t') := hlim
  have hΘd := ((hΘ.contDiff 1).differentiable (by simp) (T.comp i t)).hasFDerivAt
  have hcont : Tendsto (fun u : ℝ => T.comp i t + u • n) (𝒰 : Filter ℝ) (𝓝 (T.comp i t)) := by
    simpa using (hu.smul_const n).const_add (T.comp i t)
  have e0 : T'.comp i t' = Θ 1 (T.comp i t) := by
    refine tendsto_nhds_unique (((T'.comp_contDiff i).continuous.tendsto t').comp hlim)
      (((hΘd.continuousAt.tendsto.comp hcont).sub (hu.smul_const n)).congr' ?_ |>.trans ?_)
    · filter_upwards [hε'] with u hu
      simp [← hτ' u hu]
    · simp
  have h2 : Tendsto (fun u : ℝ => u⁻¹ • (T'.comp i (τ u) - T'.comp i t')) (𝒰 : Filter ℝ)
      (𝓝 (fderiv ℝ (Θ 1) (T.comp i t) n - n)) := by
    have h3 := hΘd.hasLineDerivAt n
    have h4 := (hasDerivAt_iff_tendsto_slope_zero.1 h3).mono_left h𝒰
    refine (h4.sub_const n).congr' ?_
    filter_upwards [hε', h𝒰 self_mem_nhdsWithin] with u hu hu0
    have h5 : T'.comp i (τ u) = Θ 1 (T.comp i t + u • n) - u • n := eq_sub_of_add_eq (hτ' u hu)
    rw [h5, e0]
    simp only [zero_add, zero_smul, add_zero]
    rw [sub_right_comm, smul_sub u⁻¹ (_ - _), inv_smul_smul₀ hu0]
  obtain ⟨r, hr⟩ := exists_eq_smul_deriv_of_tendsto
    ((T'.comp_contDiff i).differentiable (by simp) t') (T'.comp_deriv_ne_zero i ht') hlim h2
  have hT'c : Θ 1 (T.comp i t) ∈ T'.carrier := e0 ▸ T'.mem_carrier_iff_comp.2 ⟨i, t', ht', rfl⟩
  exact (mem_halfPlanes_iff (mem_halfPlanes_of_isBlackboard hT' hT'c)
    (T'.jets_subset_orientedCarrier (T'.mem_jets_iff_comp.2 ⟨i, t', ht', by rw [e0]⟩))).2
      ⟨1, r, one_pos, by rw [one_smul, ← hr, add_sub_cancel]⟩

/-- A map that does not depend on its first variable near a point has the derivative `0` in this
direction. -/
theorem fderiv_apply_one_zero {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × X → E} {s : ℝ} {x : X}
    (hf : DifferentiableAt ℝ f (s, x)) (h : ∀ᶠ s' in 𝓝 s, f (s', x) = f (s, x)) :
    fderiv ℝ f (s, x) (1, 0) = 0 :=
  (hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))).unique
    ((hasDerivAt_const s (f (s, x))).congr_of_eventuallyEq h)

end Kirby

namespace StatementNotions.KirbyTangle

open Kirby

variable {a c m : ℕ}

/-- **Isotopy extension for Kirby tangles.**  A smooth family of Kirby tangles whose ends are fixed
and vertical is carried along by a family of diffeomorphisms of the box. -/
theorem exists_supportedFamily_of_isCollared {P : ℝ → KirbyTangle a c m} (hP : IsSmoothFamily P)
    (hE : HasFixedEnds fun s => (P s).toTangleB) {η ζ : ℝ}
    (hc : TangleB.IsCollared (fun s => (P s).toTangleB) η ζ) :
    ∃ Θ, IsSupportedFamily (openBox (P 0).width (P 0).height) Θ ∧
      pushPair (Θ 1) '' halfPlanes (P 0).toFramedTangleB = halfPlanes (P 1).toFramedTangleB ∧
      ∀ i, Θ 1 '' ((P 0).disk i '' closedBall 0 1) = (P 1).disk i '' closedBall 0 1 := by
  have hF : TangleB.IsSmoothFamily fun s => (P s).toTangleB := hP.1.1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.smoothTransition := ⟨_, rfl⟩
  have hσc : ContDiff ℝ ∞ σ := hσ ▸ Real.smoothTransition.contDiff
  have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    hσ ▸ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set n : ℝ × ℝ × ℝ := (0, -1, 0) with hn
  -- the middle lines of the ribbons
  let γ : Fin a ⊕ Fin c → ℝ × ℝ → ℝ × ℝ × ℝ := fun k r => (P r.1).comp k r.2
  have hγ : ∀ k, ContDiff ℝ ∞ (γ k) := by
    rintro (i | j)
    exacts [hF.2.2.1 i, hF.2.2.2 j]
  let g : Fin a ⊕ Fin c → ℝ × ℝ → ℝ × ℝ × ℝ := fun k r => γ k (σ r.1, r.2)
  have hg : ∀ k, ContDiff ℝ ∞ (g k) := fun k =>
    (hγ k).comp ((hσc.comp contDiff_fst).prodMk contDiff_snd)
  have hg2 : ∀ k r, fderiv ℝ (g k) r (0, 1) = deriv ((P (σ r.1)).comp k) r.2 := fun k r =>
    (((hg k).differentiable (by simp) r).hasFDerivAt.comp_hasDerivAt r.2
      ((hasDerivAt_const r.2 r.1).prodMk (hasDerivAt_id r.2))).deriv.symm
  let e : Fin a ⊕ Fin c → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun k r => g k (r.1, r.2.1) + r.2.2 • n
  have he : ∀ k, ContDiff ℝ ∞ (e k) := fun k =>
    ((hg k).comp (contDiff_fst.prodMk contDiff_snd.fst)).add (contDiff_snd.snd.smul contDiff_const)
  have hed : ∀ k r v, fderiv ℝ (e k) r v = v.1 • fderiv ℝ (g k) (r.1, r.2.1) (1, 0) +
      v.2.1 • deriv ((P (σ r.1)).comp k) r.2.1 + v.2.2 • n := by
    intro k r v
    let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    let M : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have h1 : HasFDerivAt (e k) _ r := (((hg k).differentiable (by simp) (L r)).hasFDerivAt.comp r
      L.hasFDerivAt).add (M.hasFDerivAt.smul_const n)
    have h2 : (v.1, v.2.1) = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [h1.fderiv]
    show fderiv ℝ (g k) (r.1, r.2.1) (v.1, v.2.1) + v.2.2 • n = _
    rw [h2, map_add, map_smul, map_smul, hg2]
  -- the disks
  let d : Fin m → ℝ × ℂ → ℝ × ℝ × ℝ := fun i r => (P (σ r.1)).disk i r.2
  have hd : ∀ i, ContDiff ℝ ∞ (d i) := fun i =>
    (hP.2 i).comp ((hσc.comp contDiff_fst).prodMk contDiff_snd)
  have hdd : ∀ i s x v, fderiv ℝ (d i) (s, x) (0, v) = fderiv ℝ ((P (σ s)).disk i) x v := by
    intro i s x v
    have h1 := ((hd i).differentiable (by simp) (s, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right s x)
    exact (DFunLike.congr_fun h1.fderiv v).symm
  have hσ0 : ∀ s ∉ Icc (0 : ℝ) 1, ∀ᶠ s' in 𝓝 s, σ s' = σ s := by
    intro s hs
    rw [hσ]
    rcases lt_or_ge s 0 with h | h
    · filter_upwards [Iio_mem_nhds h] with s' hs'
      rw [Real.smoothTransition.zero_of_nonpos h.le, Real.smoothTransition.zero_of_nonpos hs'.le]
    · have h1 : 1 < s := not_le.1 fun h1 => hs ⟨h, h1⟩
      filter_upwards [Ioi_mem_nhds h1] with s' hs'
      rw [Real.smoothTransition.one_of_one_le h1.le, Real.smoothTransition.one_of_one_le hs'.le]
  -- the moving part stays in a compact subset of the open box
  let I : Fin a ⊕ Fin c → Set ℝ := Sum.elim (fun _ => Icc (η / 2) (1 - η / 2)) fun _ => Icc 0 1
  obtain ⟨hη, hη', -, hbot, htop, -⟩ := hc
  have hbox : ∀ s, openBox (P s).width (P s).height = openBox (P 0).width (P 0).height :=
    fun s => by rw [hF.1 s, hF.2.1 s]
  obtain ⟨C, hC, hCi, hCo⟩ := exists_compact_between (U := openBox (P 0).width (P 0).height)
    (K := (⋃ k, γ k '' Icc 0 1 ×ˢ I k) ∪
      ⋃ i, (fun q : ℝ × ℂ => (P q.1).disk i q.2) '' Icc 0 1 ×ˢ closedBall 0 1)
    ((isCompact_iUnion fun k => (isCompact_Icc.prod (by
      rcases k with i | j
      exacts [isCompact_Icc, isCompact_Icc])).image (hγ k).continuous).union
        (isCompact_iUnion fun i => (isCompact_Icc.prod (isCompact_closedBall _ _)).image
          (hP.2 i).continuous)) (isOpen_openBox _ _) (by
      refine union_subset (iUnion_subset fun k => ?_) (iUnion_subset fun i => ?_)
      · rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
        rw [← hbox s]
        rcases k with i | j
        · exact (P s).arc_mem_openBox i t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · exact (P s).circle_mem_openBox j t
      · rintro _ ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩
        rw [← hbox s]
        exact ((P s).areSpanningDisks.2.2.1 i w hw).2)
  have he0 : ∀ k s t, e k (s, t, 0) = (P (σ s)).comp k t := fun k s t => by simp [e, g, γ]
  have hCγ : ∀ s k, ∀ t ∈ I k, e k (s, t, 0) ∈ interior C := fun s k t ht =>
    hCi (Or.inl (mem_iUnion.2 ⟨k, (σ s, t), ⟨hσI s, ht⟩, (he0 k s t).symm⟩))
  have hvel : ∀ s k, ∀ t ∈ Icc (0 : ℝ) 1,
      ((P s).comp k t, deriv ((P s).comp k) t) ∈ (P s).orientedCarrier := fun s k t ht =>
    (P s).jets_subset_orientedCarrier ((P s).mem_jets_iff_comp.2 ⟨k, t, ht, rfl⟩)
  -- near their ends the arcs slide along themselves
  have hvert : ∀ (r : ℝ × ℝ × ℝ) (i : Fin a), r.2.1 ∈ Icc (0 : ℝ) 1 → r.2.1 < η ∨ 1 - η < r.2.1 →
      ∃ x : ℝ, fderiv ℝ (e (.inl i)) r (1, x, 0) = 0 ∧ (r.2.1 ∉ Ioo (0 : ℝ) 1 → x = 0) := by
    rintro ⟨s, t, u⟩ i ht h
    dsimp only at ht h ⊢
    let π : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ, ∀ᶠ t' in 𝓝 t, t' ∈ Icc (0 : ℝ) 1 →
        ∀ s, π ((P s).arc i t') = p := by
      rcases h with h | h
      · refine ⟨(((P 0).arc i 0).1, 0), ?_⟩
        filter_upwards [Iio_mem_nhds h] with t' h' ht' s
        obtain ⟨h1, h2⟩ := hbot s i t' ⟨ht'.1, h'.le⟩
        exact Prod.ext (h1.trans (congrArg Prod.fst (hE s i).1)) h2
      · refine ⟨(((P 0).arc i 1).1, 0), ?_⟩
        filter_upwards [Ioi_mem_nhds h] with t' h' ht' s
        obtain ⟨h1, h2⟩ := htop s i t' ⟨h'.le, ht'.2⟩
        exact Prod.ext (h1.trans (congrArg Prod.fst (hE s i).2)) h2
    have hgd := (hg (.inl i)).differentiable (by simp) (s, t)
    obtain ⟨v, hv⟩ : ∃ v, v = fderiv ℝ (g (.inl i)) (s, t) (1, 0) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = deriv ((P (σ s)).arc i) t := ⟨_, rfl⟩
    have hπv : π v = 0 := by
      have h1 := fderiv_apply_one_zero (π.differentiableAt.comp (s, t) hgd) (.of_forall fun s' =>
        (hp.self_of_nhds ht (σ s')).trans (hp.self_of_nhds ht (σ s)).symm)
      rwa [fderiv_comp _ π.differentiableAt hgd, π.fderiv, ContinuousLinearMap.comp_apply,
        ← hv] at h1
    have hπw : π w = 0 := by
      have h1 := π.hasFDerivAt.comp_hasDerivAt t
        (((P (σ s)).arc_contDiff i).differentiable (by simp) t).hasDerivAt
      rw [← hw] at h1
      refine (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1.hasDerivWithinAt
        ((hasDerivWithinAt_const t _ p).congr_of_eventuallyEq ?_ (hp.self_of_nhds ht _))
      filter_upwards [nhdsWithin_le_nhds hp, self_mem_nhdsWithin] with t' h1 h2 using h1 h2 _
    obtain ⟨hv1, hv2⟩ : v.1 = 0 ∧ v.2.1 = 0 := Prod.mk.inj hπv
    obtain ⟨hw1, hw2⟩ : w.1 = 0 ∧ w.2.1 = 0 := Prod.mk.inj hπw
    have hw3 : w.2.2 ≠ 0 := fun hw3 => (P (σ s)).arc_deriv_ne_zero i t ht
      (hw.symm.trans (Prod.ext hw1 (Prod.ext hw2 hw3)))
    refine ⟨-(v.2.2 / w.2.2), ?_, fun ht' => ?_⟩
    · rw [hed]
      show (1 : ℝ) • fderiv ℝ (g (.inl i)) (s, t) (1, 0) +
        -(v.2.2 / w.2.2) • deriv ((P (σ s)).arc i) t + (0 : ℝ) • n = 0
      rw [← hv, ← hw]
      simp [Prod.ext_iff, hv1, hv2, hw1, hw2, hw3]
    · have h1 : t = 0 ∨ t = 1 := by
        by_contra h1
        rw [not_or] at h1
        exact ht' ⟨ht.1.lt_of_ne' h1.1, ht.2.lt_of_ne h1.2⟩
      have h2 : v = 0 := hv.trans (fderiv_apply_one_zero hgd (.of_forall fun s' => by
        rcases h1 with rfl | rfl
        exacts [(hE _ i).1.trans (hE _ i).1.symm, (hE _ i).2.trans (hE _ i).2.symm]))
      simp [h2]
  obtain ⟨Θ, hΘ, ⟨ε, hε, hΘe⟩, hΘd⟩ := exists_supportedFamily_of_tracks he (P := familyPeriod)
    (by
      rintro (i | j)
      exacts [Or.inl rfl, Or.inr rfl])
    (by
      rintro (i | j) s t u
      · simp [familyPeriod]
      · exact congrArg (· + u • n) ((P (σ s)).circle_periodic j t))
    hd (isCompact_closedBall (0 : ℂ) 1) (R := sphere 0 1) isClosed_sphere
    (fun x hx hx' => closedBall_mem_nhds_of_mem ((mem_closedBall.1 hx).lt_of_ne hx'))
    (by
      intro s k k' t ht t' ht' h
      rw [he0, he0] at h
      rcases k with i | j <;> rcases k' with i' | j'
      · obtain ⟨rfl, rfl⟩ := (P (σ s)).arc_injective i i' t ht t' ht' h
        exact ⟨rfl, 0, by simp⟩
      · exact absurd h ((P (σ s)).arc_ne_circle i j' t ht t')
      · exact absurd h.symm ((P (σ s)).arc_ne_circle i' j t' ht' t)
      · obtain ⟨rfl, l, hl⟩ := (P (σ s)).toTangleB.circle_eq_imp h
        refine ⟨rfl, -l, ?_⟩
        simp only [familyPeriod]
        push_cast
        linarith)
    (fun s k l x hx y hy h => (P (σ s)).areSpanningDisks.2.1 k l x hx y hy h)
    (by
      rintro s k t ht ⟨x, u⟩ ⟨x', u'⟩ h
      have h1 := (P (σ s)).isBlackboard.fst_ne_zero_or_of_mem_orientedCarrier (hvel (σ s) k t ht)
      generalize hw : deriv ((P (σ s)).comp k) t = w at h1
      obtain ⟨h2, h3, h4⟩ : x * w.1 = x' * w.1 ∧ x * w.2.1 - u = x' * w.2.1 - u' ∧
          x * w.2.2 = x' * w.2.2 := by
        simpa [hed, hn, hw, Prod.ext_iff, -mul_eq_mul_right_iff, ← sub_eq_add_neg] using h
      obtain rfl : x = x' := h1.elim (mul_right_cancel₀ · h2) (mul_right_cancel₀ · h4)
      exact Prod.ext rfl (sub_right_injective h3))
    (fun s k x hx => by simpa only [hdd] using ((P (σ s)).areSpanningDisks.2.2.1 k x hx).1)
    (by
      intro s k l t ht x hx h
      rw [he0] at h
      obtain ⟨h1, h2⟩ := (P (σ s)).areSpanningDisks.2.2.2 l x hx _ (h ▸ hvel (σ s) k t ht)
      refine ⟨fun h3 => h1.ne (mem_sphere_zero_iff_norm.1 h3), ?_⟩
      let L : ℝ × ℂ →ₗ[ℝ] ℝ × ℝ × ℝ :=
        (LinearMap.toSpanSingleton ℝ _ (deriv ((P (σ s)).comp k) t)).coprod
          (fderiv ℝ ((P (σ s)).disk l) x).toLinearMap
      have hL : Injective L := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨y, v⟩ hv
        replace hv : y • deriv ((P (σ s)).comp k) t + fderiv ℝ ((P (σ s)).disk l) x v = 0 := hv
        obtain rfl : y = 0 := by
          by_contra hy
          refine h2 ⟨-(y⁻¹ • v), ?_⟩
          rw [map_neg, map_smul, eq_neg_of_add_eq_zero_right hv, smul_neg, neg_neg,
            inv_smul_smul₀ hy]
        rw [zero_smul, zero_add] at hv
        exact Prod.ext rfl
          (((P (σ s)).areSpanningDisks.2.2.1 l x hx).1 (hv.trans (map_zero _).symm))
      have hL' : Bijective L := ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp)).1 hL⟩
      convert hL' using 2 with v
      simp [L, hed, hdd])
    (by
      intro s hs
      refine ⟨fun k t u => fderiv_apply_one_zero ((he k).differentiable (by simp) _) ?_,
        fun k x => fderiv_apply_one_zero ((hd k).differentiable (by simp) _) ?_⟩
      · filter_upwards [hσ0 s hs] with s' hs'
        simp [e, g, hs']
      · filter_upwards [hσ0 s hs] with s' hs'
        simp [d, hs'])
    hC hCo
    (by
      rintro s (i | j) h
      · have h1 : ∀ t : ℝ, t = 0 ∨ t = 1 → e (.inl i) (s, t, 0) ∉ interior C := fun t ht h1 => by
          have h2 := hCo (interior_subset h1)
          rw [he0, ← hbox (σ s)] at h2
          rcases (P (σ s)).toTangleB.arc_end_snd_snd i ht with h4 | h4
          · exact h2.2.2.2.2.1.ne' h4
          · exact h2.2.2.2.2.2.ne h4
        exact ⟨h1 0 (Or.inl rfl), h1 1 (Or.inr rfl)⟩
      · exact absurd h one_ne_zero)
    (by
      rintro s (i | j) t ht hC'
      · have h1 : t < η ∨ 1 - η < t := by
          by_contra h
          push Not at h
          exact hC' (hCγ s _ t ⟨by linarith [h.1], by linarith [h.2]⟩)
        have h2 : ∀ᶠ r : ℝ × ℝ × ℝ in 𝓝 (s, t, 0), r.2.1 < η ∨ 1 - η < r.2.1 :=
          continuous_snd.fst.continuousAt.eventually (p := fun t => t < η ∨ 1 - η < t)
            (((isOpen_gt' η).union (isOpen_lt' (1 - η))).mem_nhds h1)
        filter_upwards [h2] with r hr hr'
        obtain ⟨x, hx, hx0⟩ := hvert r i hr' hr
        exact ⟨x, hx, fun _ => hx0⟩
      · exact absurd (hCγ s (.inr j) t ht) hC')
    (fun s k x hx => hCi (Or.inr (mem_iUnion.2 ⟨k, (σ s, x), ⟨hσI s, hx⟩, rfl⟩)))
  have hσ0 : σ 0 = 0 := hσ ▸ Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := hσ ▸ Real.smoothTransition.one
  simp only [e, g, γ, d, hσ0, hσ1] at hΘe hΘd
  refine ⟨Θ, hΘ, image_halfPlanes_of_isBlackboard (P 0).isBlackboard (P 1).isBlackboard hΘ
    (hF.1 1).symm (hF.2.1 1).symm hε hΘe, fun i => ?_⟩
  ext p
  obtain ⟨x, rfl⟩ := (hΘ.bijective 1).2 p
  rw [(hΘ.bijective 1).1.mem_set_image]
  exact (hΘd i x).symm

end StatementNotions.KirbyTangle

end
