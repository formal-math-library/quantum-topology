/-
Problems with punctures closed by operators at their punctures and at infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedPairs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FarCoefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Planted

/-!
# Closed coefficients

The operators at the ends of a problem are put in at its punctures, and an operator with the
opposite end at infinity.  So the boundary condition and the term of order zero of a problem on the
closed disc arise.  About a puncture they are near the operator there up to a distance that does not
depend on the scale, and far out they are near the operator turned about.

## Main results

* `KnotContact.DiscProblem.HasEnds.exists_closed`

Role: lemma.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (scale scale_singleton)

/-- The transition function in the other direction. -/
private theorem smoothTransition_one_sub (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have h := (Real.smoothTransition.pos_denom x).ne'
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, add_comm, eq_sub_iff_add_eq,
    ← add_div, add_comm (expNegInvGlue (1 - x)), div_self h]

section Patched

variable {ι X V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : ι → ℝ} {c r : ℝ}

/-- Near a point there are the piece up to a distance and the map beyond twice this distance. -/
private theorem IsApart.patched_eq_near [NormedAddCommGroup X] {f g : X → V} {x : ι → X}
    {F : ι → X → V} {s : X} (h : IsApart x (fun _ => c) r) (hκ : ∀ i, 0 < κ i ∧ κ i ≤ c) {i : ι}
    (hs : ‖s - x i‖ ≤ 2 * c) : patched f x F g κ r s =
      F i s + Real.smoothTransition (‖s - x i‖ / κ i - 1) • (f s - F i s) := by
  rw [patched, Finset.sum_eq_single i (fun j _ hj => ?_) fun hi => (hi (Finset.mem_univ i)).elim,
    Real.smoothTransition.zero_of_nonpos (x := 2 * ‖s‖ * r - 1) (by linarith [h.outer_le hs]),
    zero_smul, add_zero, show 2 - ‖s - x i‖ / κ i = 1 - (‖s - x i‖ / κ i - 1) by ring,
    smoothTransition_one_sub]
  · module
  · rw [innerCutOff_eq_zero (hκ j).1 (le_trans (by linarith [(hκ j).2]) (h.le_norm_sub hj.symm hs)),
      zero_smul]

/-- The outer map may be singular at the origin. -/
private theorem IsApart.contDiffOn_of_diff [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f g : X → V} {x : ι → X} {F : ι → X → V} {S : Set X} (h : IsApart x κ r)
    (hf : ContDiffOn ℝ ∞ f (S \ range x)) (hg : ContDiffOn ℝ ∞ g (S \ {0}))
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) S) : ContDiffOn ℝ ∞ (patched f x F g κ r) S := by
  have key {S' : Set X} {g' : X → V} (hS : S' ⊆ S) (hg' : ContDiffOn ℝ ∞ g' S') :
      ContDiffOn ℝ ∞ (patched f x F g' κ r) S' :=
    (contDiffOn_patched (Y := ℝ) (F := fun i _ => F i) (κ := fun i _ => κ i) (r := fun _ => r)
      (hf.mono (sdiff_subset_sdiff_left hS)) hg'
      (fun i => ((hF i).mono hS).comp contDiffOn_snd fun _ hp => hp.2) (fun _ => contDiff_const)
      contDiff_const fun _ => h).comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun _ hs =>
        ⟨mem_univ _, hs⟩
  intro s hs
  by_cases h0 : s = 0
  · have h1 : ∀ᶠ u in 𝓝 s, patched f x F g κ r u = patched f x F 0 κ r u := by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun u : X => 2 * ‖u‖ * r)
        continuous_const).mem_nhds (show 2 * ‖s‖ * r < 1 by simp [h0])] with u hu
      have h2 : 2 * ‖u‖ * r - 1 ≤ 0 := by linarith [show 2 * ‖u‖ * r < 1 from hu]
      simp only [patched, Real.smoothTransition.zero_of_nonpos h2, zero_smul]
    exact (key subset_rfl contDiffOn_const s hs).congr_of_eventuallyEq
      (mem_nhdsWithin_of_mem_nhds h1) h1.self_of_nhds
  · exact (key sdiff_subset hg s ⟨hs, h0⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin S (isOpen_ne.mem_nhds h0))

end Patched

section Coefficients

variable {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The coefficients `T` with `S i` in their place near the points `x i`, in the coordinate
`(z - x i) / lam i`, and with `G` in their place far out. -/
private def Coefficients.patched (T : Coefficients V W) (x : ι → ℝ) (S : ι → Coefficients V W)
    (G : Coefficients V W) (lam : ι → ℝ) (ρ r : ℝ) : Coefficients V W :=
  (KnotContact.patched T.1 x (fun i s => (S i).1 ((s - x i) / lam i)) G.1 (fun i => ρ * lam i) r,
    KnotContact.patched T.2 (fun i => (x i : ℂ))
      (fun i z => (lam i)⁻¹ • (S i).2 ((z - x i) / lam i)) G.2 (fun i => ρ * lam i) r)

variable {T G : Coefficients V W} {x lam : ι → ℝ} {S : ι → Coefficients V W} {ρ c r : ℝ}

/-- The coefficients about a point. -/
private theorem IsApart.zoom_patched (h : IsApart x (fun _ => c) r)
    (hlam : ∀ i, 0 < ρ * lam i ∧ ρ * lam i ≤ c) (i : ι) (hl : 0 < lam i) :
    (∀ s : ℝ, lam i * |s| ≤ 2 * c → ((T.patched x S G lam ρ r).zoom (x i) (lam i)).1 s =
      (Coefficients.cut ρ (S i) (T.zoom (x i) (lam i))).1 s) ∧
    ∀ z : ℂ, lam i * ‖z‖ ≤ 2 * c → ((T.patched x S G lam ρ r).zoom (x i) (lam i)).2 z =
      (Coefficients.cut ρ (S i) (T.zoom (x i) (lam i))).2 z := by
  have hl' : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have e1 (u : ℝ) : lam i * u / (ρ * lam i) = u / ρ := by
    rw [mul_comm, mul_div_mul_right _ _ hl.ne']
  refine ⟨fun s hs => ?_, fun z hz => ?_⟩
  · have h1 : ‖x i + lam i * s - x i‖ = lam i * |s| := by
      rw [add_sub_cancel_left, norm_mul, Real.norm_of_nonneg hl.le, Real.norm_eq_abs]
    simp only [Coefficients.zoom, Coefficients.patched, Coefficients.cut]
    rw [h.patched_eq_near hlam (h1.trans_le hs), h1, e1, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hl.ne']
  · have h1 : ‖(x i + lam i * z - x i : ℂ)‖ = lam i * ‖z‖ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    simp only [Coefficients.zoom, Coefficients.patched, Coefficients.cut]
    rw [h.ofReal.patched_eq_near hlam (h1.trans_le hz), h1, e1, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hl', smul_add, smul_inv_smul₀ hl.ne', smul_comm (lam i), smul_sub,
      smul_inv_smul₀ hl.ne']

/-- The coefficients off the points. -/
private theorem IsApart.patched_eq_cut (h : IsApart x (fun i => ρ * lam i) r) :
    (∀ s : ℝ, (∀ i, 2 * (ρ * lam i) ≤ |s - x i|) →
      (T.patched x S G lam ρ r).1 s = (Coefficients.cut (2 * r)⁻¹ T G).1 s) ∧
    ∀ z : ℂ, (∀ i, 2 * (ρ * lam i) ≤ ‖z - x i‖) →
      (T.patched x S G lam ρ r).2 z = (Coefficients.cut (2 * r)⁻¹ T G).2 z := by
  have e1 (u : ℝ) : u / (2 * r)⁻¹ = 2 * u * r := by
    rw [div_inv_eq_mul]
    ring
  refine ⟨fun s hs => ?_, fun z hz => ?_⟩
  · simp only [Coefficients.patched, Coefficients.cut, h.patched_eq_outer hs, e1, Real.norm_eq_abs]
  · simp only [Coefficients.patched, Coefficients.cut, h.ofReal.patched_eq_outer hz, e1]

omit [Fintype ι] [NormedSpace ℝ W] in
/-- Coefficients that agree on an open set. -/
private theorem IsNearBy.congr_isOpen {d : ℂ → ℝ} {O U : Set ℂ} {η : ℝ} {T' T'' : Coefficients V W}
    (h : IsNearBy d O η T T') (hU : IsOpen U) (hO : O ⊆ U)
    (h1 : ∀ s : ℝ, (s : ℂ) ∈ U → T''.1 s = T'.1 s) (h2 : ∀ z ∈ U ∩ upperHalf, T''.2 z = T'.2 z) :
    IsNearBy d O η T T'' := by
  refine ⟨fun s hs => by rw [h1 s (hO hs)]; exact h.frame s hs, fun s hs => ?_,
    fun z hz => by rw [h2 z ⟨hO hz.1, hz.2⟩]; exact h.potential z hz⟩
  have h3 : T''.1 =ᶠ[𝓝 s] T'.1 := by
    filter_upwards [(hU.preimage Complex.continuous_ofReal).mem_nhds (hO hs)] with x using h1 x
  rw [h3.deriv_eq]
  exact h.deriv s hs

end Coefficients

/-- Where two opposite operators are invariant under scaling, one is the other one turned about. -/
private theorem EndOperator.IsOpposite.far_eq {C C' : EndOperator} {R ν : ℝ}
    (h : C.IsOpposite C' R) (hν : 0 < ν) :
    (∀ s : ℝ, R ≤ |s| → ν * |s| * R ≤ 1 →
      (Coefficients.far (C'.frame, C'.potential) ν).1 s = C.frame s) ∧
    ∀ z ∈ upperHalf, R ≤ ‖z‖ → ν * ‖z‖ * R ≤ 1 →
      (Coefficients.far (C'.frame, C'.potential) ν).2 z = C.potential z := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν.ne'
  refine ⟨fun s h1 h2 => ?_, fun z hz h1 h2 => ?_⟩
  · have h3 : |ν * s| = ν * |s| := by rw [abs_mul, abs_of_pos hν]
    have h4 := h.frame_div hν (s := ν * s) (by rw [h3]; gcongr) (by rwa [h3])
    rw [mul_div_cancel_left₀ _ hν.ne'] at h4
    exact h4.symm
  · have h3 : ‖(ν * z : ℂ)‖ = ν * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.le]
    have h4 := h.potential_div hν (z := ν * z) (by
      show 0 ≤ (ν * z : ℂ).im
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg hν.le hz) (by rw [h3]; gcongr) (by rwa [h3])
    rw [mul_div_cancel_left₀ _ hν'] at h4
    change ν • invertForm C'.potential (ν * z) = _
    rw [← h4, smul_inv_smul₀ hν.ne']

namespace DiscProblem

variable {P : DiscProblem}

/-- About a puncture a problem is near its end, in a coordinate of any small scale. -/
private theorem HasEnd.exists_isNearBy_zoom {C : EndOperator} {x R η : ℝ} (h : P.HasEnd x (-1) C)
    (hR : C.IsStatic R) (hη : 0 < η) :
    ∃ r > 0, ∀ lam > 0, IsNearBy (‖·‖) {z | R < ‖z‖ ∧ lam * ‖z‖ ≤ r} η (C.frame, C.potential)
      (Coefficients.zoom (P.frame, P.potential) x lam) := by
  obtain ⟨r, hr, h1, h2⟩ := h.exists_near_puncture hη
  refine ⟨r, hr, fun lam hl => ?_⟩
  have h3 {s : ℝ} (hs : R < ‖(s : ℂ)‖ ∧ lam * ‖(s : ℂ)‖ ≤ r) := by
    rw [Complex.norm_real, Real.norm_eq_abs] at hs
    have h4 : 0 < |s| := hR.1.trans hs.1
    have h5 := h1 (x + lam * s) (by simpa [hl.ne'] using abs_pos.1 h4)
      (by rw [add_sub_cancel_left, abs_mul, abs_of_pos hl]; exact hs.2)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hl] at h5
    exact And.intro (hs.1) (h5.imp_right fun h6 => h6 lam⁻¹ (by
      rw [inv_mul_cancel_left₀ hl.ne']
      exact hR.mono hs.1.le))
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩
  · have h4 := (h3 hs).2.2
    rwa [inv_mul_cancel_left₀ hl.ne'] at h4
  · obtain ⟨h4, h5, -⟩ := h3 hs
    have h6 : deriv (fun s => P.frame (x + lam * s)) s = lam • deriv P.frame (x + lam * s) := by
      rw [deriv_comp_mul_left lam (fun y => P.frame (x + y)) s, deriv_comp_const_add]
    change ‖(s : ℂ)‖ * ‖deriv (fun s => P.frame (x + lam * s)) s - deriv C.frame s‖ ≤ η
    rw [hR.deriv_frame_eq_zero h4, sub_zero, h6, norm_smul, Real.norm_of_nonneg hl.le,
      Complex.norm_real, Real.norm_eq_abs]
    linarith
  · have h4 : 0 < ‖z‖ := hR.1.trans hz.1.1
    have h5 : ‖(lam * z : ℂ)‖ = lam * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    have hl' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    have h6 := h2 (x + lam * z) (by
      show 0 ≤ (x + lam * z : ℂ).im
      simpa using mul_nonneg hl.le hz.2) (by simpa [hl'] using norm_pos_iff.1 h4)
      (by rw [add_sub_cancel_left, h5]; exact hz.1.2) lam⁻¹ (by
        rw [add_sub_cancel_left, h5, inv_mul_cancel_left₀ hl.ne']
        exact hR.mono hz.1.1.le)
    rw [add_sub_cancel_left, h5, Complex.ofReal_inv, inv_mul_cancel_left₀ hl'] at h6
    refine (Eq.le ?_).trans h6
    have h7 : lam • P.potential (x + lam * z) - C.potential z =
        lam • (P.potential (x + lam * z) - lam⁻¹ • C.potential z) := by
      rw [smul_sub, smul_inv_smul₀ hl.ne']
    change ‖z‖ * ‖lam • P.potential (x + lam * z) - C.potential z‖ = _
    rw [h7, norm_smul, Real.norm_of_nonneg hl.le]
    ring

/-- **Closed coefficients.**  The operators `C i` are put in at the punctures at the scales `lam i`,
and `C'` at infinity at the scale `ν`.  Elsewhere the coefficients are those of the problem, and up
to distances that do not depend on the scales they are near those of the operators. -/
theorem HasEnds.exists_closed {top C' : EndOperator} {C : Fin P.arity → EndOperator}
    {r : Fin P.arity → Vec} {R : ℝ} (h : P.HasEnds top C) (hx : Function.Injective P.puncture)
    (hP : ContDiffOn ℝ ∞ P.potential (puncturedHalf P.puncture)) (hC : ∀ i, (C i).IsCap (r i))
    (hC' : C'.IsCap P.radial) (htop : top.IsOpposite C' R) :
    ∃ R₁ ≥ 1, ∀ η > 0, ∃ κ > 0, ∃ t > 0, ∀ (lam : Fin P.arity → ℝ) (ν : ℝ),
      (∀ i, lam i ∈ Ioo 0 t) → ν ∈ Ioo 0 t →
      ∃ T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec),
        ContDiff ℝ ∞ T.1 ∧ ContDiffOn ℝ ∞ T.2 upperHalf ∧
        (∀ s : ℝ, (∀ i, R₁ * lam i ≤ |s - P.puncture i|) → R₁ * (ν * |s|) ≤ 1 → T.1 s = P.frame s) ∧
        (∀ z ∈ upperHalf, (∀ i, R₁ * lam i ≤ ‖z - P.puncture i‖) → R₁ * (ν * ‖z‖) ≤ 1 →
          T.2 z = P.potential z) ∧
        (∀ i, (∀ s : ℝ, |s| ≤ 1 → (T.zoom (P.puncture i) (lam i)).1 s = (C i).frame s) ∧
          (∀ z ∈ upperHalf, ‖z‖ ≤ 1 → (T.zoom (P.puncture i) (lam i)).2 z = (C i).potential z) ∧
          IsNearBy (scale {-Complex.I}) {z | lam i * ‖z‖ ≤ κ} η ((C i).frame, (C i).potential)
            (T.zoom (P.puncture i) (lam i))) ∧
        (∀ s : ℝ, 1 ≤ ν * |s| → T.1 s = C'.frame (-1 / (ν * s))) ∧
        (∀ z ∈ upperHalf, 1 ≤ ν * ‖z‖ → T.2 z = ν • invertForm C'.potential (ν * z)) ∧
        IsNearBy (‖·‖) {z | 1 ≤ κ * ‖z‖} η (Coefficients.far (C'.frame, C'.potential) ν) T := by
  choose ρ₀ hρ₀ using fun i => (hC i).exists_isStatic
  obtain ⟨ρ₁, hρ₁⟩ := Finite.exists_le ρ₀
  obtain ⟨ρ, hρ1, hρR, hρC⟩ : ∃ ρ : ℝ, 1 ≤ ρ ∧ R ≤ ρ ∧ ∀ i, (C i).IsStatic ρ :=
    ⟨max 1 (max R ρ₁), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), fun i =>
      (hρ₀ i).mono ((hρ₁ i).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  have hρ0 : 0 < ρ := by linarith
  refine ⟨4 * ρ, by linarith, fun η hη => ?_⟩
  obtain ⟨K, hK, hcut⟩ := exists_isNearBy_cut
  obtain ⟨e, he, hKe⟩ : ∃ e > 0, K * (2 * e) = η := ⟨η / (2 * K), by positivity, by field_simp⟩
  choose b hb hnear using fun i => (h.hasEnd i).exists_isNearBy_zoom (hρC i) he
  obtain ⟨L, hL, htopnear⟩ := h.top.exists_isNearBy_top he
  obtain ⟨c₀, hc₀, hap⟩ := P.exists_isApart hx
  obtain ⟨⟨b₀, hb₀⟩, hb'⟩ := Finite.exists_ge fun i => (⟨b i, hb i⟩ : Ioi (0 : ℝ))
  obtain ⟨c, hc, hcc, hcb, hcL⟩ : ∃ c > 0, c < c₀ ∧ c ≤ b₀ ∧ c * (L + ρ) < 1 := by
    have h1 : ∀ᶠ c : ℝ in 𝓝 0, c * (L + ρ) < 1 :=
      (by fun_prop : Continuous fun c : ℝ => c * (L + ρ)).continuousAt.eventually_lt_const (by simp)
    obtain ⟨c, hc, h2, h3, h4⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
      ((eventually_lt_nhds hc₀).and ((eventually_le_nhds hb₀).and h1))) :
        ∀ᶠ c in 𝓝[>] (0 : ℝ), _).exists
    exact ⟨c, hc, h2, h3, h4⟩
  have hap := hap c ⟨hc, hcc⟩
  refine ⟨c, hc, c / (2 * ρ), by positivity, fun lam ν hlam hν => ?_⟩
  have hκ (i) : 0 < 2 * ρ * lam i ∧ 2 * ρ * lam i ≤ c :=
    ⟨mul_pos (by positivity) (hlam i).1, ((lt_div_iff₀' (by positivity)).1 (hlam i).2).le⟩
  have hν1 : 2 * ρ * ν ≤ c := ((lt_div_iff₀' (by positivity)).1 hν.2).le
  have hν0 : 0 < 2 * ρ * ν := mul_pos (by positivity) hν.1
  have hap1 : IsApart P.puncture (fun _ => c) (2 * ρ * ν) :=
    hap.mono (fun _ => hc) (fun _ => le_rfl) hν0.le hν1
  have hap2 : IsApart P.puncture (fun i => 2 * ρ * lam i) (2 * ρ * ν) :=
    hap.mono (fun i => (hκ i).1) (fun i => (hκ i).2) hν0.le hν1
  set G := Coefficients.far (C'.frame, C'.potential) ν
  have hG1 {s : ℝ} (hs : s ≠ 0) : ContDiffAt ℝ ∞ G.1 s :=
    hC'.isFramed.1.contDiffAt.comp s (contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero hν.1.ne' hs))
  have hG2 : ContDiffOn ℝ ∞ G.2 (upperHalf \ {0}) := fun z hz => by
    have h1 {w : ℂ} (hw : w ∈ upperHalf) : ν * w ∈ upperHalf := by
      show 0 ≤ (ν * w : ℂ).im
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg hν.1.le hw
    exact (((contDiffWithinAt_invertForm hC'.isFramed.2.2.1 (h1 hz.1)
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hν.1.ne') hz.2)).comp z
        (f := fun z : ℂ => (ν * z : ℂ)) (by fun_prop) fun w hw => h1 hw).const_smul ν).mono
          sdiff_subset
  have ho : IsOpen {s : ℝ | ∀ i, s ≠ P.puncture i} := by
    simpa only [ne_eq, ofPred_forall] using isOpen_iInter_of_finite fun i => isOpen_ne
  have hPs {s : ℝ} (hs : ∀ i, s ≠ P.puncture i) : DifferentiableAt ℝ P.frame s :=
    (h.contDiffOn_frame.contDiffAt (ho.mem_nhds hs)).differentiableAt (by simp)
  have hin i := hap1.zoom_patched (T := (P.frame, P.potential)) (G := G)
    (S := fun i => ((C i).frame, (C i).potential)) hκ i (hlam i).1
  have hout := hap2.patched_eq_cut (T := (P.frame, P.potential)) (G := G)
    (S := fun i => ((C i).frame, (C i).potential))
  set T := Coefficients.patched (P.frame, P.potential) P.puncture
    (fun i => ((C i).frame, (C i).potential)) G lam (2 * ρ) (2 * ρ * ν)
  have hl1 (i) {u : ℝ} (hu : u ≤ 1) : lam i * u ≤ 2 * c := by
    nlinarith [(hlam i).1, (hκ i).2]
  have hfar {z : ℂ} (hz : 1 ≤ c * ‖z‖) :
      L ≤ ‖z‖ ∧ ρ < ‖z‖ ∧ ∀ i, 2 * (2 * ρ * lam i) < ‖z - P.puncture i‖ := by
    have h1 : L + ρ < ‖z‖ := lt_of_mul_lt_mul_left (hcL.trans_le hz) hc.le
    refine ⟨by linarith, by linarith, fun i => ?_⟩
    have h2 : 2 * (‖P.puncture i‖ + 2 * c) ≤ ‖z‖ :=
      le_of_mul_le_mul_left (by linarith [hap.outer i]) hc
    have h3 := norm_sub_norm_le z (P.puncture i)
    rw [Complex.norm_real] at h3
    linarith [(hκ i).2, norm_nonneg (P.puncture i)]
  have hreal (s u : ℝ) : ‖(s : ℂ) - u‖ = |s - u| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hscale (z : ℂ) : scale {-Complex.I} z ≤ ‖z‖ + 1 := by
    rw [scale_singleton]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_neg, Complex.norm_I])
  have hle {u : ℝ} (hu : 4 * ρ * (ν * u) ≤ 1) : u ≤ (2 * (2 * ρ * ν))⁻¹ := by
    rw [← mul_one (_⁻¹), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith
  have hge {u : ℝ} (hu : 1 ≤ ν * u) : 1 ≤ c * u ∧ 2 * (2 * (2 * ρ * ν))⁻¹ ≤ u := by
    have h0 : 0 < u := pos_of_mul_pos_right (one_pos.trans_le hu) hν.1.le
    have h1 : 1 ≤ 2 * ρ * ν * u := by nlinarith
    refine ⟨h1.trans (by gcongr), ?_⟩
    rw [mul_inv, mul_inv_cancel_left₀ two_ne_zero, inv_le_iff_one_le_mul₀ hν0, mul_comm]
    exact h1
  refine ⟨T, ?_, ?_, fun s hs hs' => ?_, fun z hz hs hs' => ?_, fun i => ⟨fun s hs => ?_,
    fun z hz hz' => ?_, ?_⟩, fun s hs => ?_, fun z hz hz' => ?_, ?_⟩
  · exact contDiffOn_univ.1 (hap2.contDiffOn_of_diff
      (h.contDiffOn_frame.mono fun s hs i hi => hs.2 ⟨i, hi.symm⟩)
      (fun s hs => (hG1 hs.2).contDiffWithinAt)
      fun i => ((hC i).isFramed.1.comp (by fun_prop)).contDiffOn)
  · refine hap2.ofReal.contDiffOn_of_diff (hP.mono fun z hz =>
      ⟨hz.1, fun i hi => hz.2 ⟨i, hi.symm⟩⟩) hG2 fun i => ContDiffOn.const_smul _
        ((hC i).isFramed.2.2.1.comp (by fun_prop) fun z hz => ?_)
    show 0 ≤ ((z - P.puncture i) / lam i).im
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_nonneg hz (hlam i).1.le
  · exact (hout.1 s fun i => le_trans (by linarith) (hs i)).trans (Coefficients.cut_fst_of_le
      (by positivity) (hle hs'))
  · exact (hout.2 z fun i => le_trans (by linarith) (hs i)).trans (Coefficients.cut_snd_of_le
      (by positivity) (hle hs'))
  · exact ((hin i).1 s (hl1 i hs)).trans (Coefficients.cut_fst_of_le (by positivity) (by linarith))
  · exact ((hin i).2 z (hl1 i hz')).trans (Coefficients.cut_snd_of_le (by positivity) (by linarith))
  · have hl := (hlam i).1
    have h1 {s : ℝ} (hs : lam i * |s| ≤ c) (hs' : 2 * ρ ≤ |s|) (j) :
        P.puncture i + lam i * s ≠ P.puncture j := fun hj => by
      have h2 : ‖P.puncture i + lam i * s - P.puncture i‖ = lam i * |s| := by
        rw [add_sub_cancel_left, norm_mul, Real.norm_of_nonneg hl.le, Real.norm_eq_abs]
      rcases eq_or_ne i j with rfl | hij
      · rw [hj, sub_self, norm_zero] at h2
        nlinarith
      · have h3 := hap1.le_norm_sub hij (h2.trans_le (by linarith))
        rw [hj, sub_self, norm_zero] at h3
        linarith
    have h2 := hcut (d := scale {-Complex.I}) (O := {z | lam i * ‖z‖ ≤ c}) (κ := 2 * ρ) (η := 2 * e)
      (G := ((C i).frame, (C i).potential)) (T := ((C i).frame, (C i).potential))
      (T' := Coefficients.zoom (P.frame, P.potential) (P.puncture i) (lam i)) (by positivity)
      (by positivity) (fun z hz => ⟨inv_nonneg.2 (Real.sqrt_nonneg _), fun h3 => ?_⟩)
      (fun s hs h3 _ => ⟨((hC i).isFramed.1.differentiable (by simp)).differentiableAt,
        (hPs (h1 (by simpa using hs) h3)).comp s (f := fun s => P.puncture i + lam i * s)
          (by fun_prop)⟩) (.refl (by positivity))
      ((hnear i (lam i) hl).mono (fun z hz => ⟨?_, ?_⟩) one_le_two he.le le_rfl fun z hz => ?_)
    · rw [hKe] at h2
      have h3 {u : ℝ} (hu : u < 2 * c / lam i) : lam i * u ≤ 2 * c :=
        ((lt_div_iff₀' hl).1 hu).le
      exact h2.congr_ball (fun z hz => (lt_div_iff₀' hl).2
        ((show lam i * ‖z‖ ≤ c from hz).trans_lt (by linarith))) (fun s hs => (hin i).1 s (h3 hs))
        fun z _ hz => (hin i).2 z (h3 hz)
    · linarith [hscale z]
    · have h3 : 2 * ρ ≤ ‖z‖ := hz.2
      linarith
    · exact (show lam i * ‖z‖ ≤ c from hz.1).trans (hcb.trans (hb' i))
    · have h3 : 2 * ρ ≤ ‖z‖ := hz.2
      linarith [hscale z]
  · have h1 := hfar (z := s) (by simpa using (hge hs).1)
    exact (hout.1 s fun i => (h1.2.2 i).le.trans_eq (hreal s _)).trans (Coefficients.cut_fst_of_ge
      (by positivity) (hge hs).2)
  · exact (hout.2 z fun i => ((hfar (hge hz').1).2.2 i).le).trans (Coefficients.cut_snd_of_ge
      (by positivity) (hge hz').2)
  · have e2 : 2 * (2 * (2 * ρ * ν))⁻¹ = (2 * ρ * ν)⁻¹ := by
      rw [mul_inv, mul_inv_cancel_left₀ two_ne_zero]
    have h0 : 0 < (2 * (2 * ρ * ν))⁻¹ := by positivity
    have hU : IsOpen {z : ℂ | ρ < ‖z‖ ∧ ν * ‖z‖ * ρ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt (f := fun z : ℂ => ν * ‖z‖ * ρ) (by fun_prop) continuous_const)
    have hU' {u : ℝ} (hu : ρ < u ∧ ν * u * ρ < 1) : R ≤ u ∧ ν * u * R ≤ 1 :=
      ⟨by linarith, (mul_le_mul_of_nonneg_left hρR
        (mul_nonneg hν.1.le (by linarith))).trans hu.2.le⟩
    have hs' {s : ℝ} (hs : (s : ℂ) ∈ {z : ℂ | ρ < ‖z‖ ∧ ν * ‖z‖ * ρ < 1}) :=
      hU' (u := |s|) (by simpa using hs)
    have h1 : IsNearBy (‖·‖) ({z | 1 ≤ c * ‖z‖} ∩ {z | ‖z‖ ≤ 2 * (2 * (2 * ρ * ν))⁻¹}) (2 * e) G
        (P.frame, P.potential) := by
      refine (((htopnear.mono (fun z hz => (hfar hz.1).1) one_le_two he.le le_rfl fun z _ =>
        by linarith [norm_nonneg z]).symm).congr_isOpen hU (fun z hz => ⟨(hfar hz.1).2.1, ?_⟩)
          (fun s hs => (htop.far_eq hν.1).1 s (hs' hs).1 (hs' hs).2) fun z hz =>
            (htop.far_eq hν.1).2 z hz.2 (hU' hz.1).1 (hU' hz.1).2).symm
      have h2 := mul_le_mul_of_nonneg_right (hz.2.trans_eq e2) hν0.le
      rw [inv_mul_cancel₀ hν0.ne'] at h2
      linarith
    have h2 := hcut (O := {z | 1 ≤ c * ‖z‖}) (κ := (2 * (2 * ρ * ν))⁻¹) (by positivity)
      (by positivity) (fun z _ => ⟨norm_nonneg z, fun h => by linarith⟩)
      (fun s hs _ _ => ⟨hPs fun i hi => ?_, (hG1 fun h3 => ?_).differentiableAt (by simp)⟩) h1
      (.refl (by positivity))
    · rw [hKe] at h2
      refine h2.congr_isOpen (U := {z | ∀ i, 2 * (2 * ρ * lam i) < ‖z - P.puncture i‖}) ?_
        (fun z hz => (hfar hz).2.2) (fun s hs => hout.1 s fun i => (hs i).le.trans_eq (hreal s _))
        fun z hz => hout.2 z fun i => (hz.1 i).le
      simpa only [ofPred_forall] using isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z - P.puncture i‖)
    · have h3 := (hfar hs).2.2 i
      rw [hi, sub_self, norm_zero] at h3
      linarith [(hκ i).1]
    · have h4 := (hfar hs).2.1
      rw [h3, Complex.ofReal_zero, norm_zero] at h4
      linarith

end DiscProblem

end KnotContact

end
