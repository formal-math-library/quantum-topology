/-
The coefficients of the equation near a map are uniformly smooth.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.DerivativeLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformChart

/-!
# The coefficients of the equation near a map

Where the covector has a size near one, the coefficients of the equation of the maps near a given
one have uniformly bounded derivatives, in the point, the derivatives of the given map, the complex
structure of the domain and the section, for all the almost complex structures of a family.  They
depend continuously on the almost complex structure.

## Main results

* `KnotContact.IsRetraction.exists_hasUniformDerivBounds`: the bounds.
* `KnotContact.IsRetraction.exists_terms_near`: the continuity.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase}

/-- The derivative of a map that expands distances near a point does so, too. -/
theorem norm_le_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {D : E →L[ℝ] F} {v : E}
    (h : HasFDerivAt f D v) {M : ℝ} (hM : ∀ᶠ w in 𝓝 v, ‖w - v‖ ≤ M * ‖f w - f v‖) (u : E) :
    ‖u‖ ≤ M * ‖D u‖ := by
  have h1 : HasDerivAt (fun t : ℝ => v + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
  have h0 : v + (0 : ℝ) • u = v := by simp
  have h2 : HasDerivAt (fun t : ℝ => f (v + t • u)) (D u) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by rwa [h0]) h1
  have h3 := hasDerivAt_iff_tendsto_slope_zero.1 h2
  refine ge_of_tendsto (h3.norm.const_mul M) ?_
  have h4 := h1.continuousAt.tendsto
  rw [h0] at h4
  filter_upwards [(h4.mono_left nhdsWithin_le_nhds).eventually hM, self_mem_nhdsWithin]
    with t ht ht0
  rw [zero_add, h0, norm_smul, norm_inv, mul_left_comm, le_inv_mul_iff₀ (norm_pos_iff.2 ht0),
    ← norm_smul]
  simpa using ht

/-- The points over a bounded set whose covectors have a size near one. -/
def shell (a b R : ℝ) : Set Phase :=
  {x | a < ‖x.2‖ ∧ ‖x.2‖ < b ∧ ‖x.1‖ < R}

/-- The points over a closed ball whose covectors have a size in a closed interval. -/
theorem isCompact_shell (a b R : ℝ) :
    IsCompact {x : Phase | a ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ b ∧ ‖x.1‖ ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const
    continuous_snd.norm).inter ((isClosed_le continuous_snd.norm continuous_const).inter
      (isClosed_le continuous_fst.norm continuous_const))) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Phase)) (r := max R b)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le_max hx.2.2 hx.2.1

theorem isOpen_shell (a b R : ℝ) : IsOpen (shell a b R) :=
  (isOpen_lt continuous_const continuous_snd.norm).inter ((isOpen_lt continuous_snd.norm
    continuous_const).inter (isOpen_lt continuous_fst.norm continuous_const))

theorem isBounded_shell (a b R : ℝ) : Bornology.IsBounded (shell a b R) :=
  (isCompact_shell a b R).isBounded.subset fun _ hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

theorem mem_shell_of_relDist_le {R : ℝ} {x y : Phase} (hx : x ∈ shell (1 / 3) 3 R)
    (h : relDist y x ≤ 1 / 12) : y ∈ shell (1 / 4) 4 (R + 1) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have h0 : 0 < ‖x.2‖ := by linarith
  have h4 : ‖y.1 - x.1‖ ≤ 1 / 12 := le_trans (le_add_of_nonneg_right (by positivity)) h
  have h5 : ‖y.2 - x.2‖ ≤ ‖x.2‖ * (1 / 12) := by
    rw [← inv_mul_le_iff₀ h0]
    exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) h
  have h6 := norm_sub_norm_le y.1 x.1
  have h7 := norm_sub_norm_le y.2 x.2
  have h8 := norm_sub_norm_le x.2 y.2
  rw [norm_sub_rev] at h8
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The small sections over the points whose covectors have a size near one. -/
theorem IsRetraction.exists_domain (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (R : ℝ) :
    ∃ ρ > 0, ∃ M : ℝ, ∀ T ∈ 𝒯, ∀ x ∈ shell (1 / 3) 3 R, ∀ v ∈ ball (0 : Vec) ρ,
      x + complexFrame T.acs x v ∈ shell (1 / 4) 4 (R + 1) ∧
        relDist (nearby N T.acs x v) x ≤ 1 / 12 ∧
        ∀ u, ‖u‖ ≤ M * ‖fderiv ℝ (nearby N T.acs x) v u‖ := by
  have hN' : IsRetraction ∅ N := ⟨hN.contDiffOn, hN.map_scale, by simp, by simp⟩
  have hL' : IsLagrangianCone ∅ :=
    ⟨by simp, by simp, by simp, by simp, fun γ _ h => (h 0).elim⟩
  obtain ⟨C₀, hC₀, h1⟩ := exists_complexFrame_bound h𝒯 R
  obtain ⟨ρ, hρ, C, hC, h2⟩ := hN'.exists_chart h𝒯 hL' R
  have hC' : 0 < C := one_pos.trans_le hC
  refine ⟨min ρ (min (12 * C₀)⁻¹ (12 * C)⁻¹), by positivity, 5 * C, fun T hT x hx v hv => ?_⟩
  have hx0 : x.2 ≠ 0 := norm_pos_iff.1 (by linarith [hx.1])
  obtain ⟨h3, h4, -, -⟩ := h2 T hT x hx0 hx.2.2.le
  rw [mem_ball_zero_iff, lt_min_iff, lt_min_iff] at hv
  have hP : relDist (x + complexFrame T.acs x v) x ≤ 1 / 12 := by
    have h5 := ((h1 T hT x hx0 hx.2.2.le).2 v).2
    rw [relDist, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, add_sub_cancel_left]
    refine h5.trans ?_
    have h6 := mul_le_mul_of_nonneg_left hv.2.1.le hC₀.le
    rwa [mul_inv, mul_left_comm, mul_inv_cancel₀ hC₀.ne', mul_one, inv_eq_one_div] at h6
  have hF : relDist (nearby N T.acs x v) x ≤ 1 / 12 := by
    have h5 := (h4 v 0 hv.1.le (by simpa using hρ.le)).2
    rw [nearby_zero, sub_zero] at h5
    refine h5.trans ?_
    have h6 := mul_le_mul_of_nonneg_left hv.2.2.le hC'.le
    rwa [mul_inv, mul_left_comm, mul_inv_cancel₀ hC'.ne', mul_one, inv_eq_one_div] at h6
  have hF' := mem_shell_of_relDist_le hx hF
  refine ⟨mem_shell_of_relDist_le hx hP, hF, norm_le_of_hasFDerivAt
    (hasFDerivAt_nearby hN.contDiffOn (h3 v hv.1.le).1).differentiableAt.hasFDerivAt ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hv.1)] with w hw
  refine (h4 w v (mem_ball_zero_iff.1 hw).le hv.1.le).1.trans ?_
  set a := nearby N T.acs x w
  set b := nearby N T.acs x v
  have h5 : ‖b.2‖⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith [hF'.1]) four_pos]
    linarith [hF'.1]
  have h6 := norm_fst_le (a - b)
  have h7 := norm_snd_le (a - b)
  rw [Prod.fst_sub] at h6
  rw [Prod.snd_sub] at h7
  have h8 : relDist a b ≤ 5 * ‖a - b‖ := by
    rw [relDist]
    nlinarith [norm_nonneg (a.2 - b.2)]
  nlinarith

theorem shell_subset (R : ℝ) : shell (1 / 3) 3 R ⊆ shell (1 / 4) 4 (R + 1) := fun _ hx =>
  ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2]⟩

open FloerAnalysis (HasUniformDerivBounds)

/-- The displacements have bounded derivatives where the covector has a size near one. -/
theorem IsRetraction.hasUniformDerivBounds (hN : IsRetraction L N) (ι : Type*) (R : ℝ) :
    HasUniformDerivBounds ⊤ (fun _ : ι => N) (shell (1 / 4) 4 R) :=
  .of_contDiffOn_isCompact hN.contDiffOn isOpen_punctured.uniqueDiffOn (isCompact_shell (1 / 4) 4 R)
    (fun _ hx => norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hx.1))
    (fun _ hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩) (isOpen_shell _ _ _).uniqueDiffOn

/-- The bent charts have uniformly bounded derivatives in the point and the vector. -/
theorem IsRetraction.hasUniformDerivBounds_nearby (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N)
    {R ρ : ℝ} (h : ∀ T ∈ 𝒯, ∀ x ∈ shell (1 / 3) 3 R, ∀ v ∈ ball (0 : Vec) ρ,
      x + complexFrame T.acs x v ∈ shell (1 / 4) 4 (R + 1)) :
    HasUniformDerivBounds ⊤ (fun (T : 𝒯) (a : Phase × Vec) => nearby N T.1.acs a.1 a.2)
      (shell (1 / 3) 3 R ×ˢ ball 0 ρ) := by
  set U := shell (1 / 3) 3 R ×ˢ ball (0 : Vec) ρ with hUdef
  have hU : UniqueDiffOn ℝ U := ((isOpen_shell _ _ _).prod isOpen_ball).uniqueDiffOn
  have hS : UniqueDiffOn ℝ (shell (1 / 4) 4 (R + 1)) := (isOpen_shell _ _ _).uniqueDiffOn
  have hb : Bornology.IsBounded U := (isBounded_shell _ _ _).prod isBounded_ball
  have h1 : HasUniformDerivBounds ⊤ (fun _ : 𝒯 => (Prod.fst : Phase × Vec → Phase)) U :=
    .of_clm (ContinuousLinearMap.fst ℝ Phase Vec) hb hU
  have h2 : HasUniformDerivBounds ⊤ (fun _ : 𝒯 => (Prod.snd : Phase × Vec → Vec)) U :=
    .of_clm (ContinuousLinearMap.snd ℝ Phase Vec) hb hU
  have hm : MapsTo (Prod.fst : Phase × Vec → Phase) U (shell (1 / 4) 4 (R + 1)) :=
    fun a ha => shell_subset R ha.1
  have hP : HasUniformDerivBounds ⊤ (fun (T : 𝒯) (a : Phase × Vec) =>
      complexFrame T.1.acs a.1 a.2) U :=
    (h2.clm_comp horizontalRe hU).add ((((hasUniformDerivBounds_acs h𝒯 (R + 1)).comp h1 hS hU
      fun _ => hm)).clm_apply (h2.clm_comp horizontalIm hU) hU) hU
  have hN1 := hN.hasUniformDerivBounds 𝒯 (R + 1)
  have hN2 : HasUniformDerivBounds ⊤ (fun _ : 𝒯 => fderiv ℝ N) (shell (1 / 4) 4 (R + 1)) :=
    (hN1.fderivWithin hS (m := ⊤) le_top).congr fun _ x hx =>
      (fderivWithin_of_isOpen (isOpen_shell _ _ _) hx).symm
  exact (h1.add hP hU).add (((hN1.comp (h1.add hP hU) hS hU fun T a ha => h T.1 T.2 a.1 ha.1 a.2
    ha.2).sub (hN1.comp h1 hS hU fun _ => hm) hU).sub
      ((hN2.comp h1 hS hU fun _ => hm).clm_apply hP hU) hU) hU

/-- The derivatives of a bent chart in the vector and in the point are parts of one derivative. -/
theorem fderiv_nearby_eq (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) {x : Phase} {v : Vec} (hx : x.2 ≠ 0)
    (hv : (x + complexFrame J x v).2 ≠ 0) :
    (fderiv ℝ (nearby N J x) v, fderiv ℝ (fun y => nearby N J y v) x) =
      ((fderiv ℝ (fun a : Phase × Vec => nearby N J a.1 a.2) (x, v)).comp (.inr ℝ Phase Vec),
        (fderiv ℝ (fun a : Phase × Vec => nearby N J a.1 a.2) (x, v)).comp (.inl ℝ Phase Vec)) := by
  have h := fderiv_nearby_apply hN hJ hx hv
  refine Prod.ext (ContinuousLinearMap.ext fun b => ?_) (ContinuousLinearMap.ext fun b => ?_)
  · simpa using (h 0 b).symm
  · simpa using (h b 0).symm

/-- The derivatives of the bent charts in the vector and in the point have uniform bounds. -/
theorem IsRetraction.hasUniformDerivBounds_fderiv_nearby (h𝒯 : IsFamily 𝒯)
    (hN : IsRetraction L N) {R ρ : ℝ} (h : ∀ T ∈ 𝒯, ∀ x ∈ shell (1 / 3) 3 R,
      ∀ v ∈ ball (0 : Vec) ρ, x + complexFrame T.acs x v ∈ shell (1 / 4) 4 (R + 1)) :
    HasUniformDerivBounds ⊤ (fun (T : 𝒯) (a : Phase × Vec) =>
      (fderiv ℝ (nearby N T.1.acs a.1) a.2, fderiv ℝ (fun y => nearby N T.1.acs y a.2) a.1))
      (shell (1 / 3) 3 R ×ˢ ball 0 ρ) := by
  have hUo : IsOpen (shell (1 / 3) 3 R ×ˢ ball (0 : Vec) ρ) := (isOpen_shell _ _ _).prod isOpen_ball
  have h1 := (hN.hasUniformDerivBounds_nearby h𝒯 h).fderivWithin hUo.uniqueDiffOn (m := ⊤) le_top
  refine ((h1.clm_comp ((ContinuousLinearMap.compL ℝ Vec (Phase × Vec) Phase).flip
    (ContinuousLinearMap.inr ℝ Phase Vec)) hUo.uniqueDiffOn).prodMk (h1.clm_comp
      ((ContinuousLinearMap.compL ℝ Phase (Phase × Vec) Phase).flip
        (ContinuousLinearMap.inl ℝ Phase Vec)) hUo.uniqueDiffOn) hUo.uniqueDiffOn).congr
          fun T a ha => ?_
  have hx : a.1.2 ≠ 0 := norm_pos_iff.1 (by linarith [ha.1.1])
  have hv : (a.1 + complexFrame T.1.acs a.1 a.2).2 ≠ 0 :=
    norm_pos_iff.1 (by linarith [(h T.1 T.2 a.1 ha.1 a.2 ha.2).1])
  simp only [fderivWithin_of_isOpen hUo ha]
  exact fderiv_nearby_eq hN.contDiffOn (h𝒯.contDiffOn_acs T.1 T.2) hx hv

/-- What the coefficients are computed from: the derivatives of a bent chart in the vector and in
the point, the structure at its value, the derivatives of the given map and the complex structure of
the domain. -/
abbrev TermArgument : Type :=
  ((Vec →L[ℝ] Phase) × (Phase →L[ℝ] Phase)) × (Phase →L[ℝ] Phase) × Phase × Phase × ℂ

/-- The coefficients as a function of their arguments. -/
def terms (q : TermArgument) :
    (Vec →L[ℝ] Vec) × Vec :=
  (q.1.1.inverse.comp ((q.2.2.2.2.re • ContinuousLinearMap.id ℝ Phase +
    q.2.2.2.2.im • q.2.1).comp q.1.1), q.1.1.inverse (q.1.2 q.2.2.1 +
      (q.2.2.2.2.re • ContinuousLinearMap.id ℝ Phase + q.2.2.2.2.im • q.2.1) (q.1.2 q.2.2.2.1)))

/-- The arguments of the coefficients at a point `x`, derivatives `X` and `Y` of the given map, a
complex structure `τ` of the domain and a vector `v`. -/
def termData (N : Phase → Phase) (J : Phase → Phase →L[ℝ] Phase)
    (a : (Phase × Phase × Phase) × ℂ × Vec) :
    TermArgument :=
  ((fderiv ℝ (nearby N J a.1.1) a.2.2, fderiv ℝ (fun y => nearby N J y a.2.2) a.1.1),
    J (nearby N J a.1.1 a.2.2), a.1.2.1, a.1.2.2, a.2.1)

theorem terms_termData (a : (Phase × Phase × Phase) × ℂ × Vec) : terms (termData N J a) =
    (leadTerm N J a.1.1 a.2.1 a.2.2, lowTerm N J a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2) := rfl

/-- Where the coefficients are considered. -/
def termDomain (R ρ : ℝ) : Set ((Phase × Phase × Phase) × ℂ × Vec) :=
  (shell (1 / 3) 3 R ×ˢ ball 0 R ×ˢ ball 0 R) ×ˢ ball 0 R ×ˢ ball 0 ρ

theorem isOpen_termDomain (R ρ : ℝ) : IsOpen (termDomain R ρ) :=
  ((isOpen_shell _ _ _).prod (isOpen_ball.prod isOpen_ball)).prod (isOpen_ball.prod isOpen_ball)

theorem isOpen_isInvertible {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsOpen {q : ((Vec →L[ℝ] Phase) × (Phase →L[ℝ] Phase)) × F | q.1.1.IsInvertible} :=
  (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := Vec) (F := Phase)).preimage
    (continuous_fst.comp continuous_fst)

theorem contDiffOn_terms : ContDiffOn ℝ ∞ terms {q | q.1.1.IsInvertible} := by
  intro q hq
  have hq' : q.1.1.IsInvertible := hq
  have h1 : ContDiffAt ℝ ∞ (fun q : TermArgument => q.1.1.inverse) q :=
    hq'.contDiffAt_map_inverse.comp q (contDiffAt_fst.comp q contDiffAt_fst)
  have h2 : ContDiff ℝ ∞ (fun q : TermArgument =>
        q.2.2.2.2.re • ContinuousLinearMap.id ℝ Phase + q.2.2.2.2.im • q.2.1) :=
    ((Complex.reCLM.contDiff.comp (by fun_prop)).smul contDiff_const).add
      ((Complex.imCLM.contDiff.comp (by fun_prop)).smul (by fun_prop))
  refine ContDiffAt.contDiffWithinAt ?_
  exact (h1.clm_comp (h2.contDiffAt.clm_comp (by fun_prop))).prodMk
    (h1.clm_apply (ContDiffAt.add (by fun_prop) (h2.contDiffAt.clm_apply (by fun_prop))))

/-- The arguments of the coefficients have uniformly bounded derivatives, and their values are in a
compact set. -/
theorem IsRetraction.exists_termData (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (R : ℝ) :
    ∃ ρ > 0, (∀ T ∈ 𝒯, ∀ x ∈ shell (1 / 3) 3 R, ∀ v ∈ ball (0 : Vec) ρ,
        x + complexFrame T.acs x v ∈ shell (1 / 4) 4 (R + 1) ∧
        relDist (nearby N T.acs x v) x ≤ 1 / 12) ∧
      HasUniformDerivBounds ⊤ (fun T : 𝒯 => termData N T.1.acs) (termDomain R ρ) ∧
      ∃ K ⊆ {q | q.1.1.IsInvertible}, IsCompact K ∧
        ∀ T ∈ 𝒯, MapsTo (termData N T.acs) (termDomain R ρ) K := by
  obtain ⟨ρ, hρ, M, h⟩ := hN.exists_domain h𝒯 R
  have hD : UniqueDiffOn ℝ (termDomain R ρ) := (isOpen_termDomain R ρ).uniqueDiffOn
  have hU : UniqueDiffOn ℝ (shell (1 / 3) 3 R ×ˢ ball (0 : Vec) ρ) :=
    ((isOpen_shell _ _ _).prod isOpen_ball).uniqueDiffOn
  have hb : Bornology.IsBounded (termDomain R ρ) := ((isBounded_shell _ _ _).prod
    (isBounded_ball.prod isBounded_ball)).prod (isBounded_ball.prod isBounded_ball)
  have hL {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (A : (Phase × Phase × Phase) × ℂ × Vec →L[ℝ] F) :
      HasUniformDerivBounds ⊤ (fun _ : 𝒯 => (A : _ → F)) (termDomain R ρ) := .of_clm A hb hD
  have h' : ∀ T ∈ 𝒯, ∀ x ∈ shell (1 / 3) 3 R, ∀ v ∈ ball (0 : Vec) ρ,
      x + complexFrame T.acs x v ∈ shell (1 / 4) 4 (R + 1) := fun T hT x hx v hv =>
    (h T hT x hx v hv).1
  have hp := hL (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hm : MapsTo (fun a : (Phase × Phase × Phase) × ℂ × Vec => (a.1.1, a.2.2))
      (termDomain R ρ) (shell (1 / 3) 3 R ×ˢ ball (0 : Vec) ρ) := fun a ha => ⟨ha.1.1, ha.2.2⟩
  have h1 := (hN.hasUniformDerivBounds_fderiv_nearby h𝒯 h').comp hp hU hD fun _ => hm
  have h2 := (hN.hasUniformDerivBounds_nearby h𝒯 h').comp hp hU hD fun _ => hm
  have h3 := (hasUniformDerivBounds_acs h𝒯 (R + 1)).comp h2 (isOpen_shell _ _ _).uniqueDiffOn hD
    fun T a ha => mem_shell_of_relDist_le ha.1.1 (h T.1 T.2 a.1.1 ha.1.1 a.2.2 ha.2.2).2.1
  have h4 : HasUniformDerivBounds ⊤ (fun T : 𝒯 => termData N T.1.acs) (termDomain R ρ) :=
    h1.prodMk (h3.prodMk (hL ((((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
          (ContinuousLinearMap.fst ℝ _ _)).prod ((ContinuousLinearMap.fst ℝ _ _).comp
            (ContinuousLinearMap.snd ℝ _ _))))) hD) hD
  obtain ⟨C, -, hC⟩ := h4.exists_norm_le
  refine ⟨ρ, hρ, fun T hT x hx v hv => ⟨h' T hT x hx v hv, (h T hT x hx v hv).2.1⟩, h4,
    closedBall 0 C ∩ {q | ∀ u, ‖u‖ ≤ M * ‖q.1.1 u‖}, ?_, ?_, fun T hT a ha =>
      ⟨mem_closedBall_zero_iff.2 (hC ⟨T, hT⟩ a ha), (h T hT a.1.1 ha.1.1 a.2.2 ha.2.2).2.2⟩⟩
  · rintro q ⟨-, hq⟩
    refine isInvertible_of_forall_eq_zero fun u hu => ?_
    simpa [hu] using hq u
  · have := FiniteDimensional.proper_real (Vec →L[ℝ] Phase)
    have := FiniteDimensional.proper_real (Phase →L[ℝ] Phase)
    refine (isCompact_closedBall _ _).inter_right ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le continuous_const (by fun_prop)

/-- The coefficients have uniformly bounded derivatives if their arguments do. -/
theorem hasUniformDerivBounds_terms {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ι → X → TermArgument}
    {D : Set X} (hD : IsOpen D) (hf : HasUniformDerivBounds ⊤ f D)
    {K : Set TermArgument}
    (hK : IsCompact K) (hK' : K ⊆ {q | q.1.1.IsInvertible}) (hm : ∀ i, MapsTo (f i) D K) :
    HasUniformDerivBounds ⊤ (fun i a => terms (f i a)) D := by
  have := FiniteDimensional.proper_real (Vec →L[ℝ] Phase)
  have := FiniteDimensional.proper_real (Phase →L[ℝ] Phase)
  obtain ⟨δ, hδ, h⟩ := hK.exists_cthickening_subset_open isOpen_isInvertible hK'
  have h1 : HasUniformDerivBounds ⊤ (fun _ : ι => terms) (thickening δ K) :=
    .of_contDiffOn_isCompact contDiffOn_terms isOpen_isInvertible.uniqueDiffOn
      (hK.cthickening (r := δ)) h (thickening_subset_cthickening δ K) isOpen_thickening.uniqueDiffOn
  exact h1.comp hf isOpen_thickening.uniqueDiffOn hD.uniqueDiffOn fun i =>
    (hm i).mono_right (self_subset_thickening hδ K)

/-- **The coefficients are uniformly smooth** where the covector has a size near one. -/
theorem IsRetraction.exists_hasUniformDerivBounds (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N)
    (R : ℝ) :
    ∃ ρ > 0, FloerAnalysis.HasUniformDerivBounds ⊤
      (fun (T : 𝒯) (a : (Phase × Phase × Phase) × ℂ × Vec) =>
        (leadTerm N T.1.acs a.1.1 a.2.1 a.2.2,
          lowTerm N T.1.acs a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2))
      {a | 1 / 2 < ‖a.1.1.2‖ ∧ ‖a.1.1.2‖ < 2 ∧ ‖a.1.1.1‖ < R ∧ ‖a.1.2.1‖ < R ∧ ‖a.1.2.2‖ < R ∧
        ‖a.2.1‖ < R ∧ ‖a.2.2‖ < ρ} := by
  obtain ⟨ρ, hρ, -, h1, K, hK', hK, hm⟩ := hN.exists_termData h𝒯 R
  have ho : IsOpen {a : (Phase × Phase × Phase) × ℂ × Vec | 1 / 2 < ‖a.1.1.2‖ ∧ ‖a.1.1.2‖ < 2 ∧
      ‖a.1.1.1‖ < R ∧ ‖a.1.2.1‖ < R ∧ ‖a.1.2.2‖ < R ∧ ‖a.2.1‖ < R ∧ ‖a.2.2‖ < ρ} := by
    simp only [ofPred_and]
    iterate 6 refine IsOpen.inter (isOpen_lt (by fun_prop) (by fun_prop)) ?_
    exact isOpen_lt (by fun_prop) (by fun_prop)
  refine ⟨ρ, hρ, (hasUniformDerivBounds_terms (isOpen_termDomain R ρ) h1 hK hK' fun T =>
    hm T.1 T.2).mono (fun a ha => ?_) ho.uniqueDiffOn (isOpen_termDomain R ρ).uniqueDiffOn⟩
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := ha
  exact ⟨⟨⟨by linarith, by linarith, h4⟩, mem_ball_zero_iff.2 h5, mem_ball_zero_iff.2 h6⟩,
    mem_ball_zero_iff.2 h7, mem_ball_zero_iff.2 h8⟩

/-- The arguments of the coefficients for structures that converge. -/
theorem IsRetraction.tendsto_termData (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) {R ρ : ℝ}
    (h : ∀ T ∈ 𝒯, ∀ x ∈ shell (1 / 3) 3 R, ∀ v ∈ ball (0 : Vec) ρ,
      x + complexFrame T.acs x v ∈ shell (1 / 4) 4 (R + 1) ∧
        relDist (nearby N T.acs x v) x ≤ 1 / 12) {T : ℕ → Target} {T' : Target}
    (hT : ∀ n, T n ∈ 𝒯) (hT' : T' ∈ 𝒯) (hlim : TendstoTarget T T')
    {a : (Phase × Phase × Phase) × ℂ × Vec} (ha : a ∈ termDomain R ρ) :
    Tendsto (fun n => termData N (T n).acs a) atTop (𝓝 (termData N T'.acs a)) := by
  have h0 {b R : ℝ} {x : Phase} (hx : x ∈ shell (1 / 4) b R) : x.2 ≠ 0 :=
    norm_pos_iff.1 (lt_trans (by norm_num) hx.1)
  have h0' {b R : ℝ} {x : Phase} (hx : x ∈ shell (1 / 3) b R) : x.2 ≠ 0 :=
    norm_pos_iff.1 (lt_trans (by norm_num) hx.1)
  have hacs {x : ℕ → Phase} {x' : Phase} (hx' : x'.2 ≠ 0) (hx : Tendsto x atTop (𝓝 x')) :
      Tendsto (fun n => (T n).acs (x n)) atTop (𝓝 (T'.acs x')) :=
    (hlim.tendsto_acs (h𝒯.contDiffOn_acs T' hT') hx').comp (tendsto_id.prodMk hx)
  have h1 : ∀ b ∈ shell (1 / 3) 3 R ×ˢ ball (0 : Vec) ρ, Tendsto (fun n =>
      nearby N (T n).acs b.1 b.2) atTop (𝓝 (nearby N T'.acs b.1 b.2)) := fun b hb => by
    have h2 : Tendsto (fun n => complexFrame (T n).acs b.1 b.2) atTop
        (𝓝 (complexFrame T'.acs b.1 b.2)) :=
      ((ContinuousLinearMap.apply ℝ Phase (horizontalIm b.2)).continuous.tendsto _ |>.comp
        (hacs (h0' hb.1) tendsto_const_nhds)).const_add _
    have h3 : ContinuousAt N (b.1 + complexFrame T'.acs b.1 b.2) :=
      (hN.contDiffOn.contDiffAt (isOpen_punctured.mem_nhds
        (h0 (h T' hT' b.1 hb.1 b.2 hb.2).1))).continuousAt
    exact (h2.const_add b.1).add (((h3.tendsto.comp (h2.const_add b.1)).sub_const _).sub
      (((fderiv ℝ N b.1).continuous.tendsto _).comp h2))
  have hb : (a.1.1, a.2.2) ∈ shell (1 / 3) 3 R ×ˢ ball (0 : Vec) ρ := ⟨ha.1.1, ha.2.2⟩
  have h2 := ((hN.hasUniformDerivBounds_nearby h𝒯 fun T hT x hx v hv =>
    (h T hT x hx v hv).1).tendsto_fderiv ((isOpen_shell _ _ _).prod isOpen_ball)
      (a := fun n => ⟨T n, hT n⟩) (j := ⟨T', hT'⟩) h1 hb tendsto_const_nhds).2
  have h3 {T : Target} (hT : T ∈ 𝒯) := fderiv_nearby_eq hN.contDiffOn (h𝒯.contDiffOn_acs T hT)
    (h0' hb.1) (h0 (h T hT a.1.1 hb.1 a.2.2 hb.2).1)
  refine Tendsto.prodMk_nhds ?_ ((hacs (h0 (mem_shell_of_relDist_le hb.1
    (h T' hT' a.1.1 hb.1 a.2.2 hb.2).2)) (h1 _ hb)).prodMk_nhds tendsto_const_nhds)
  rw [h3 hT']
  refine Tendsto.congr (fun n => (h3 (hT n)).symm) ?_
  exact (((continuous_id.clm_comp continuous_const).prodMk
    (continuous_id.clm_comp continuous_const)).tendsto _).comp h2

/-- **The coefficients for structures that converge**, with their derivatives. -/
theorem IsRetraction.tendsto_terms (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) {R ρ : ℝ}
    (h : ∀ T ∈ 𝒯, ∀ x ∈ shell (1 / 3) 3 R, ∀ v ∈ ball (0 : Vec) ρ,
      x + complexFrame T.acs x v ∈ shell (1 / 4) 4 (R + 1) ∧
        relDist (nearby N T.acs x v) x ≤ 1 / 12)
    (hb : HasUniformDerivBounds ⊤ (fun T : 𝒯 => termData N T.1.acs) (termDomain R ρ))
    {K : Set TermArgument}
    (hK : IsCompact K) (hK' : K ⊆ {q | q.1.1.IsInvertible})
    (hm : ∀ T ∈ 𝒯, MapsTo (termData N T.acs) (termDomain R ρ) K) {T : ℕ → Target} {T' : Target}
    (hT : ∀ n, T n ∈ 𝒯) (hT' : T' ∈ 𝒯) (hlim : TendstoTarget T T')
    {a : ℕ → (Phase × Phase × Phase) × ℂ × Vec} {a' : (Phase × Phase × Phase) × ℂ × Vec}
    (ha' : a' ∈ termDomain R ρ) (ha : Tendsto a atTop (𝓝 a')) :
    Tendsto (fun n => terms (termData N (T n).acs (a n))) atTop
        (𝓝 (terms (termData N T'.acs a'))) ∧
      Tendsto (fun n => fderiv ℝ (fun a => terms (termData N (T n).acs a)) (a n)) atTop
        (𝓝 (fderiv ℝ (fun a => terms (termData N T'.acs a)) a')) := by
  refine (hasUniformDerivBounds_terms (isOpen_termDomain R ρ) hb hK hK' fun T =>
    hm T.1 T.2).tendsto_fderiv (isOpen_termDomain R ρ) (a := fun n => ⟨T n, hT n⟩)
      (j := ⟨T', hT'⟩) (fun b hb => ?_) ha' ha
  exact ((contDiffOn_terms.continuousOn.continuousAt (isOpen_isInvertible.mem_nhds
    (hK' (hm T' hT' hb)))).tendsto).comp (hN.tendsto_termData h𝒯 h hT hT' hlim hb)

/-- The coefficients depend on the structure near a point only. -/
theorem termData_eventuallyEq (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    {J J' : Phase → Phase →L[ℝ] Phase} (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0})
    {a : (Phase × Phase × Phase) × ℂ × Vec} {U : Set Phase} (hU : IsOpen U) (ha : a.1.1 ∈ U)
    (h0 : a.1.1.2 ≠ 0) (hv : (a.1.1 + complexFrame J a.1.1 a.2.2).2 ≠ 0)
    (ha' : nearby N J a.1.1 a.2.2 ∈ U) (h : EqOn J J' U) :
    termData N J =ᶠ[𝓝 a] termData N J' := by
  have hG : ContinuousAt (fun b : (Phase × Phase × Phase) × ℂ × Vec => nearby N J b.1.1 b.2.2) a :=
    ContinuousAt.comp (g := fun b : Phase × Vec => nearby N J b.1 b.2)
      (f := fun b : (Phase × Phase × Phase) × ℂ × Vec => (b.1.1, b.2.2))
      (contDiffAt_nearby hN hJ h0 hv).continuousAt (by fun_prop)
  have hx : ContinuousAt (fun b : (Phase × Phase × Phase) × ℂ × Vec => b.1.1) a := by fun_prop
  have h1 {y : Phase} (hy : y ∈ U) : nearby N J y = nearby N J' y := by
    funext v
    rw [nearby, nearby, complexFrame, complexFrame, h hy]
  filter_upwards [hG.eventually (hU.mem_nhds ha'), hx.eventually (hU.mem_nhds ha)] with b hb hb'
  have h2 : (fun y => nearby N J y b.2.2) =ᶠ[𝓝 b.1.1] fun y => nearby N J' y b.2.2 :=
    eventually_of_mem (hU.mem_nhds hb') fun y hy => congrFun (h1 hy) _
  rw [termData, termData, h2.fderiv_eq, ← h1 hb', h hb]

/-- Structures that come close to each other near a point have the same limit there. -/
theorem eqOn_of_tendsto (h𝒯 : IsFamily 𝒯) {T T' : ℕ → Target} {S S' : Target} (hS : S ∈ 𝒯)
    (hS' : S' ∈ 𝒯) (h : TendstoTarget T S) (h' : TendstoTarget T' S') {x : ℕ → Phase} {x' : Phase}
    (hx' : x'.2 ≠ 0) (hx : Tendsto x atTop (𝓝 x')) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hd : ∀ n y, relDist y (x n) ≤ 1 / 2 → ‖(T n).acs y - (T' n).acs y‖ ≤ δ n) :
    EqOn S.acs S'.acs {y | y.2 ≠ 0 ∧ relDist y x' < 1 / 2} := by
  rintro y ⟨hy, hyx⟩
  have h1 : Tendsto (fun n => relDist y (x n)) atTop (𝓝 (relDist y x')) := by
    have hc : ContinuousAt (relDist y) x' :=
      (continuous_const.sub continuous_fst).norm.continuousAt.add
        ((continuous_snd.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx')).mul
          (continuous_const.sub continuous_snd).norm.continuousAt)
    exact hc.tendsto.comp hx
  have h2 : Tendsto (fun n => (T n).acs y - (T' n).acs y) atTop (𝓝 (S.acs y - S'.acs y)) :=
    ((h.tendsto_acs (h𝒯.contDiffOn_acs S hS) hy).comp (tendsto_id.prodMk tendsto_const_nhds)).sub
      ((h'.tendsto_acs (h𝒯.contDiffOn_acs S' hS') hy).comp (tendsto_id.prodMk tendsto_const_nhds))
  exact sub_eq_zero.1 (tendsto_nhds_unique h2 (squeeze_zero_norm'
    ((h1.eventually_le_const hyx).mono fun n hn => hd n y hn) hδ))

/-- The coefficients depend continuously on the structure, with their derivatives. -/
theorem IsRetraction.exists_terms_sub_le (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (R : ℝ) :
    ∃ ρ > 0, (∀ T ∈ 𝒯, DifferentiableOn ℝ (fun a => terms (termData N T.acs a))
      (termDomain (R + 1) ρ)) ∧ ∀ K ⊆ termDomain (R + 1) ρ, IsCompact K → ∀ ε > 0, ∃ δ > 0,
        ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∀ a ∈ K,
          (∀ y, relDist y a.1.1 ≤ 1 / 2 → ‖T.acs y - T'.acs y‖ ≤ δ) →
          ‖terms (termData N T.acs a) - terms (termData N T'.acs a)‖ ≤ ε ∧
            ‖fderiv ℝ (fun a => terms (termData N T.acs a)) a -
              fderiv ℝ (fun a => terms (termData N T'.acs a)) a‖ ≤ ε := by
  obtain ⟨ρ, hρ, h, hb, K', hK', hK, hm⟩ := hN.exists_termData h𝒯 (R + 1)
  have hb' := hasUniformDerivBounds_terms (isOpen_termDomain (R + 1) ρ) hb hK hK' fun T =>
    hm T.1 T.2
  refine ⟨ρ, hρ, fun T hT => (hb'.1 ⟨T, hT⟩).differentiableOn (by simp), fun K hKD hK₀ ε hε => ?_⟩
  by_contra! hcon
  choose T hT T' hT' a ha hd hn using fun n : ℕ => hcon (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨S, hS, φ₁, hφ₁, h1⟩ := h𝒯.exists_limit T hT
  obtain ⟨S', hS', φ₂, hφ₂, h2⟩ := h𝒯.exists_limit (fun n => T' (φ₁ n)) fun n => hT' _
  obtain ⟨a', ha', φ₃, hφ₃, h3⟩ := hK₀.tendsto_subseq fun n => ha (φ₁ (φ₂ n))
  have h4 : TendstoTarget (fun n => T (φ₁ (φ₂ (φ₃ n)))) S :=
    ⟨h1.1.comp (hφ₂.comp hφ₃).tendsto_atTop, h1.2.comp (hφ₂.comp hφ₃).tendsto_atTop⟩
  have h5 : TendstoTarget (fun n => T' (φ₁ (φ₂ (φ₃ n)))) S' :=
    ⟨h2.1.comp hφ₃.tendsto_atTop, h2.2.comp hφ₃.tendsto_atTop⟩
  have haD := hKD ha'
  have hx' : a'.1.1.2 ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) haD.1.1.1)
  obtain ⟨h6, h7⟩ := h S hS a'.1.1 haD.1.1 a'.2.2 haD.2.2
  have h8 := eqOn_of_tendsto h𝒯 hS hS' h4 h5 hx'
    (((continuous_fst.comp continuous_fst).tendsto a').comp h3)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ₁.comp (hφ₂.comp hφ₃)).tendsto_atTop)
    fun n => hd _
  have hc : Continuous fun y => relDist y a'.1.1 := by
    unfold relDist
    fun_prop
  have hU : IsOpen {y : Phase | y.2 ≠ 0 ∧ relDist y a'.1.1 < 1 / 2} :=
    isOpen_punctured.inter (isOpen_lt hc continuous_const)
  have h9 := termData_eventuallyEq hN.contDiffOn (h𝒯.contDiffOn_acs S hS) (a := a') hU
    ⟨hx', by simp [relDist]⟩ hx' (norm_pos_iff.1 (lt_trans (by norm_num) h6.1))
    ⟨norm_pos_iff.1 (lt_trans (by norm_num) (mem_shell_of_relDist_le haD.1.1 h7).1),
      h7.trans_lt (by norm_num)⟩ h8
  have h10 : (fun a => terms (termData N S.acs a)) =ᶠ[𝓝 a'] fun a => terms (termData N S'.acs a) :=
    h9.mono fun b hb => congrArg terms hb
  obtain ⟨h11, h12⟩ := hN.tendsto_terms h𝒯 h hb hK hK' hm (fun n => hT _) hS h4 haD h3
  obtain ⟨h13, h14⟩ := hN.tendsto_terms h𝒯 h hb hK hK' hm (fun n => hT' _) hS' h5 haD h3
  have hsub {E : Type} [SeminormedAddCommGroup E] {f g : ℕ → E} {l : E}
      (hf : Tendsto f atTop (𝓝 l)) (hg : Tendsto g atTop (𝓝 l)) :
      ∀ᶠ n in atTop, ‖f n - g n‖ ≤ ε :=
    (hf.sub hg).norm.eventually_le_const (by rwa [sub_self, norm_zero])
  rw [h10.eq_of_nhds] at h11
  rw [h10.fderiv_eq] at h12
  obtain ⟨n, h15, h16⟩ := ((hsub h11 h13).and (hsub
    (E := (Phase × Phase × Phase) × ℂ × Vec →L[ℝ] (Vec →L[ℝ] Vec) × Vec) h12 h14)).exists
  exact (hn _ h15).not_ge h16

/-- The derivatives of the coefficients in the vector. -/
theorem fderiv_terms_apply {x X Y : Phase} {τ : ℂ} {v : Vec}
    (h : DifferentiableAt ℝ (fun a => terms (termData N J a)) ((x, X, Y), τ, v)) (u : Vec) :
    fderiv ℝ (fun a => terms (termData N J a)) ((x, X, Y), τ, v) (0, 0, u) =
      (fderiv ℝ (leadTerm N J x τ) v u, fderiv ℝ (lowTerm N J x X Y τ) v u) := by
  have h1 : HasFDerivAt (fun v => (leadTerm N J x τ v, lowTerm N J x X Y τ v)) _ v :=
    HasFDerivAt.comp (g := fun a => terms (termData N J a)) (f := fun v => ((x, X, Y), τ, v)) v
      h.hasFDerivAt ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk
        (hasFDerivAt_id v)))
  rw [show leadTerm N J x τ = fun v => (leadTerm N J x τ v, lowTerm N J x X Y τ v).1 from rfl,
    show lowTerm N J x X Y τ = fun v => (leadTerm N J x τ v, lowTerm N J x X Y τ v).2 from rfl,
    h1.fst.fderiv, h1.snd.fderiv]
  rfl

/-- The coefficients depend continuously on the structure. -/
theorem IsRetraction.exists_terms_near (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (R : ℝ) :
    ∃ ρ > 0, ∀ ε > 0, ∃ δ > 0, ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∀ x X Y : Phase, ∀ τ : ℂ, ∀ v : Vec,
      1 / 2 ≤ ‖x.2‖ → ‖x.2‖ ≤ 2 → ‖x.1‖ ≤ R → ‖X‖ ≤ R → ‖Y‖ ≤ R → ‖τ‖ ≤ R → ‖v‖ ≤ ρ →
      (∀ y : Phase, relDist y x ≤ 1 / 2 → ∀ k ≤ 2,
        ‖iteratedFDeriv ℝ k T.acs y - iteratedFDeriv ℝ k T'.acs y‖ ≤ δ) →
      ‖leadTerm N T.acs x τ v - leadTerm N T'.acs x τ v‖ ≤ ε ∧
        ‖lowTerm N T.acs x X Y τ v - lowTerm N T'.acs x X Y τ v‖ ≤ ε ∧
        ‖fderiv ℝ (leadTerm N T.acs x τ) v - fderiv ℝ (leadTerm N T'.acs x τ) v‖ ≤ ε ∧
        ‖fderiv ℝ (lowTerm N T.acs x X Y τ) v - fderiv ℝ (lowTerm N T'.acs x X Y τ) v‖ ≤ ε := by
  obtain ⟨ρ, hρ, hd, h⟩ := hN.exists_terms_sub_le h𝒯 R
  set K := ({x : Phase | 1 / 2 ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 2 ∧ ‖x.1‖ ≤ R} ×ˢ closedBall (0 : Phase) R ×ˢ
    closedBall (0 : Phase) R) ×ˢ closedBall (0 : ℂ) R ×ˢ closedBall (0 : Vec) (ρ / 2) with hKdef
  have hK : IsCompact K :=
    ((isCompact_shell _ _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hb {E : Type} [SeminormedAddCommGroup E] : closedBall (0 : E) R ⊆ ball 0 (R + 1) :=
    closedBall_subset_ball (lt_add_one R)
  have hKD : K ⊆ termDomain (R + 1) ρ := by
    rintro a ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6, h7⟩
    exact ⟨⟨⟨by linarith, by linarith, by linarith⟩, hb h4, hb h5⟩, hb h6,
      closedBall_subset_ball (half_lt_self hρ) h7⟩
  refine ⟨ρ / 2, half_pos hρ, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h1⟩ := h K hKD hK ε hε
  refine ⟨δ, hδ, fun T hT T' hT' x X Y τ v hx1 hx2 hx hX hY hτ hv hJ => ?_⟩
  have ha : ((x, X, Y), τ, v) ∈ K := ⟨⟨⟨hx1, hx2, hx⟩, mem_closedBall_zero_iff.2 hX,
    mem_closedBall_zero_iff.2 hY⟩, mem_closedBall_zero_iff.2 hτ, mem_closedBall_zero_iff.2 hv⟩
  obtain ⟨h2, h3⟩ := h1 T hT T' hT' _ ha fun y hy => by
    have h4 := hJ y hy 0 (Nat.zero_le 2)
    rwa [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h4
  have hdT {T : Target} (hT : T ∈ 𝒯) := fderiv_terms_apply ((hd T hT).differentiableAt
    ((isOpen_termDomain _ _).mem_nhds (hKD ha)))
  have h4 (u : Vec) : ‖(fderiv ℝ (leadTerm N T.acs x τ) v u,
      fderiv ℝ (lowTerm N T.acs x X Y τ) v u) - (fderiv ℝ (leadTerm N T'.acs x τ) v u,
        fderiv ℝ (lowTerm N T'.acs x X Y τ) v u)‖ ≤ ε * ‖u‖ := by
    have h5 := ContinuousLinearMap.le_of_opNorm_le _ h3 (0, 0, u)
    rw [sub_apply, hdT hT, hdT hT'] at h5
    simpa using h5
  exact ⟨(norm_fst_le _).trans h2, (norm_snd_le _).trans h2,
    ContinuousLinearMap.opNorm_le_bound _ hε.le fun u => (norm_fst_le _).trans (h4 u),
    ContinuousLinearMap.opNorm_le_bound _ hε.le fun u => (norm_snd_le _).trans (h4 u)⟩

end KnotContact

end
