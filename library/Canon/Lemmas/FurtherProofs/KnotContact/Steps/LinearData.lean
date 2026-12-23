/-
The linearised equation along maps and structures that converge.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NeckRates
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.ScaledData
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothSections

/-!
# The linearised equation along maps and structures that converge

The linearised equation near a map of the half plane depends at each point on the value of the map
and on its first derivatives.  It does not change when the covectors are scaled.  So if structures
converge at all scales, and maps converge at all points with their derivatives, the equations
converge, uniformly on the half plane.

## Main results

* `KnotContact.IsRetraction.eventually_dataDist_le`: the data of the equations converge uniformly.
* `KnotContact.IsRetraction.exists_field_of_dataDist_le`: equations with near data are near.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily IsLagrangianCone TendstoTarget relDist fibreScaling)
open ScaledHalfPlane (scale)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase}

/-- The type of the data of the linearised equation at a point. -/
abbrev LinearData : Type :=
  (Vec →L[ℝ] Vec) × ((Vec →L[ℝ] Vec) × (Vec →L[ℝ] Vec)) × (Vec →L[ℝ] Vec) × Vec

/-- What the linearised equation depends on at a point where the given map has the jet `p`: the part
of the displacements with its derivatives, the term of order zero and the second partial derivative
in the complex frame. -/
def linearData (N : Phase → Phase) (J : Phase → Phase →L[ℝ] Phase) (p : Phase × Phase × Phase) :
    LinearData :=
  (displacementPart N J p.1,
    (fderiv ℝ (displacementPart N J) p.1 p.2.1, fderiv ℝ (displacementPart N J) p.1 p.2.2),
    fderiv ℝ (lowTerm N J p.1 p.2.1 p.2.2 Complex.I) 0, (complexFrame J p.1).inverse p.2.2)

/-- How far the data `b` are from `a`: the linear map that carries the boundary condition less the
identity, with its derivatives, and the differences of the other data. -/
def dataDist (a b : LinearData) : ℝ :=
  ‖(b.1 - a.1).comp (a.1 + a.1 + .id ℝ Vec)‖ +
    (‖(b.1 - a.1).comp (a.2.1.1 + a.2.1.1) + (b.2.1.1 - a.2.1.1).comp (a.1 + a.1 + .id ℝ Vec)‖ +
      ‖(b.1 - a.1).comp (a.2.1.2 + a.2.1.2) + (b.2.1.2 - a.2.1.2).comp (a.1 + a.1 + .id ℝ Vec)‖) +
    ‖b.2.2.1 - a.2.2.1‖ + ‖b.2.2.2 - a.2.2.2‖

theorem le_dataDist (a b : LinearData) :
    ‖(b.1 - a.1).comp (a.1 + a.1 + .id ℝ Vec)‖ ≤ dataDist a b ∧
      ‖(b.1 - a.1).comp (a.2.1.1 + a.2.1.1) +
          (b.2.1.1 - a.2.1.1).comp (a.1 + a.1 + .id ℝ Vec)‖ +
        ‖(b.1 - a.1).comp (a.2.1.2 + a.2.1.2) +
          (b.2.1.2 - a.2.1.2).comp (a.1 + a.1 + .id ℝ Vec)‖ ≤ dataDist a b ∧
      ‖b.2.2.1 - a.2.2.1‖ ≤ dataDist a b ∧ ‖b.2.2.2 - a.2.2.2‖ ≤ dataDist a b := by
  have h {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      a ≤ a + b + c + d ∧ b ≤ a + b + c + d ∧ c ≤ a + b + c + d ∧ d ≤ a + b + c + d :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact h (norm_nonneg _) (by positivity) (norm_nonneg _) (norm_nonneg _)

/-- These data do not change when the covectors are scaled. -/
theorem IsRetraction.linearData_scaleFibre (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) {T : Target}
    (hT : T ∈ 𝒯) {c : ℝ} (hc : 0 < c) {x X Y : Phase} (hx : x.2 ≠ 0) :
    linearData N T.acs (scaleFibre c x, scaleFibre c X, scaleFibre c Y) =
      linearData N (T.scale c).acs (x, X, Y) := by
  obtain ⟨e, he, -⟩ := exists_equiv_scaleFibre hc.ne'
  have h1 : displacementPart N T.acs ∘ e =ᶠ[𝓝 x] displacementPart N (T.scale c).acs := by
    filter_upwards [isOpen_fibre_ne_zero.mem_nhds hx] with y hy
    rw [Function.comp_apply, he, hN.displacementPart_scale T hc hy]
  have h2 (Z : Phase) : fderiv ℝ (displacementPart N T.acs) (scaleFibre c x) (scaleFibre c Z) =
      fderiv ℝ (displacementPart N (T.scale c).acs) x Z := by
    have h3 := congrArg (fun A : Phase →L[ℝ] Vec →L[ℝ] Vec => A Z) h1.fderiv_eq
    rw [e.comp_right_fderiv] at h3
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he] using h3
  have h4 : (complexFrame T.acs (scaleFibre c x)).inverse (scaleFibre c Y) =
      (complexFrame (T.scale c).acs x).inverse Y := by
    have h5 : complexFrame T.acs (scaleFibre c x) =
        (e : Phase →L[ℝ] Phase).comp (complexFrame (T.scale c).acs x) := by
      ext1 v
      exact (complexFrame_scaleFibre hc.ne' x v).trans (he _).symm
    have h6 : (e : Phase →L[ℝ] Phase).IsInvertible := ⟨e, rfl⟩
    rw [h5, h6.inverse_comp_of_left, ContinuousLinearMap.comp_apply, ← he,
      ← ContinuousLinearEquiv.coe_coe e, h6.inverse_apply_self]
  simp only [linearData, hN.displacementPart_scale T hc hx, h2, h4,
    hN.fderiv_lowTerm_scale (h𝒯.contDiffOn_acs T hT) hc hx]

/-- These data converge along structures and jets that converge. -/
theorem IsRetraction.tendsto_linearData (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) {T : ℕ → Target}
    {T' : Target} (hT : ∀ n, T n ∈ 𝒯) (hT' : T' ∈ 𝒯) (hlim : TendstoTarget T T')
    {p : ℕ → Phase × Phase × Phase} {p' : Phase × Phase × Phase} (hp' : ‖p'.1.2‖ = 1)
    (hp : Tendsto p atTop (𝓝 p')) :
    Tendsto (fun n => linearData N (T n).acs (p n)) atTop (𝓝 (linearData N T'.acs p')) := by
  have hx := (continuous_fst.tendsto p').comp hp
  have hX := (continuous_fst.comp continuous_snd).tendsto p' |>.comp hp
  have hY := (continuous_snd.comp continuous_snd).tendsto p' |>.comp hp
  have hp0 : p'.1.2 ≠ 0 := norm_ne_zero_iff.1 (hp'.trans_ne one_ne_zero)
  have hF {x : ℕ → Phase} {x' : Phase} (hx' : x'.2 ≠ 0) (hx : Tendsto x atTop (𝓝 x')) :
      Tendsto (fun n => complexFrame (T n).acs (x n)) atTop (𝓝 (complexFrame T'.acs x')) :=
    ((continuous_const.add (continuous_id.clm_comp continuous_const)).tendsto (T'.acs x')).comp
      ((hlim.tendsto_acs (h𝒯.contDiffOn_acs T' hT') hx').comp (tendsto_id.prodMk hx))
  have hF' {x : ℕ → Phase} {x' : Phase} (hx' : x'.2 ≠ 0) (hx : Tendsto x atTop (𝓝 x')) :
      Tendsto (fun n => (complexFrame (T n).acs (x n)).inverse) atTop
        (𝓝 (complexFrame T'.acs x').inverse) :=
    (((isInvertible_complexFrame h𝒯 hT' hx').contDiffAt_map_inverse
      (n := 1)).continuousAt.tendsto).comp (hF hx' hx)
  have hA {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] {A : ℕ → E →L[ℝ] F} {A' : E →L[ℝ] F} {v : ℕ → E} {v' : E}
      (h : Tendsto A atTop (𝓝 A')) (hv : Tendsto v atTop (𝓝 v')) :
      Tendsto (fun n => A n (v n)) atTop (𝓝 (A' v')) :=
    ((continuous_fst.clm_apply continuous_snd).tendsto (A', v')).comp (h.prodMk_nhds hv)
  -- the displacements
  set R := ‖p'.1.1‖ + 1
  have hs : IsOpen {x : Phase | 1 / 4 < ‖x.2‖ ∧ ‖x.2‖ < 4 ∧ ‖x.1‖ < R} :=
    (isOpen_lt continuous_const continuous_snd.norm).inter
      ((isOpen_lt continuous_snd.norm continuous_const).inter
        (isOpen_lt continuous_fst.norm continuous_const))
  obtain ⟨h1, h2⟩ := (hasUniformDerivBounds_displacementPart h𝒯 hN R).tendsto_fderiv hs
    (a := fun n => ⟨T n, hT n⟩) (j := ⟨T', hT'⟩) (fun x hx => by
      have hx0 : x.2 ≠ 0 := norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 4).trans hx.1)
      have h3 : Continuous fun q : (Phase →L[ℝ] Vec) × (Vec →L[ℝ] Phase) =>
          q.1.comp ((fderiv ℝ N x).comp q.2) := by fun_prop
      exact (h3.tendsto (_, _)).comp ((hF' hx0 tendsto_const_nhds).prodMk_nhds
        (hF hx0 tendsto_const_nhds))) (x' := p'.1)
    ⟨by rw [hp']; norm_num, by rw [hp']; norm_num, lt_add_one _⟩ hx
  refine h1.prodMk_nhds (((hA h2 hX).prodMk_nhds (hA h2 hY)).prodMk_nhds (Tendsto.prodMk_nhds ?_
    (hA (hF' hp0 hx) hY)))
  -- the term of order zero
  set R' := ‖p'‖ + 2
  obtain ⟨ρ, hρ, h3, h4, K, hK, hKc, hm⟩ := hN.exists_termData h𝒯 R'
  have hd := hasUniformDerivBounds_terms (isOpen_termDomain R' ρ) h4 hKc hK fun T => hm T.1 T.2
  have hp'' : (p', (Complex.I, (0 : Vec))) ∈ termDomain R' ρ := by
    have h5 := norm_fst_le p'
    have h6 := norm_snd_le p'
    refine ⟨⟨⟨by rw [hp']; norm_num, by rw [hp']; norm_num, ?_⟩, mem_ball_zero_iff.2 ?_,
      mem_ball_zero_iff.2 ?_⟩, mem_ball_zero_iff.2 ?_, mem_ball_self hρ⟩
    · linarith [norm_fst_le p'.1]
    · linarith [norm_fst_le p'.2]
    · linarith [norm_snd_le p'.2]
    · rw [Complex.norm_I]
      linarith [norm_nonneg p']
  have h5 : Tendsto (fun n => (p n, (Complex.I, (0 : Vec)))) atTop (𝓝 (p', (Complex.I, 0))) :=
    hp.prodMk_nhds tendsto_const_nhds
  have h6 := (hN.tendsto_terms h𝒯 h3 h4 hKc hK hm hT hT' hlim hp'' h5).2
  have h7 {T : Target} (hT : T ∈ 𝒯) {q : Phase × Phase × Phase}
      (hq : (q, (Complex.I, (0 : Vec))) ∈ termDomain R' ρ) (v : Vec) := fderiv_terms_apply
    (((hd.1 ⟨T, hT⟩).differentiableOn (by simp)).differentiableAt
      ((isOpen_termDomain R' ρ).mem_nhds hq)) v
  refine FloerAnalysis.tendsto_of_forall_tendsto_apply fun v => ?_
  have h8 := (continuous_snd.tendsto _).comp (hA h6 (tendsto_const_nhds (x := (0, 0, v))))
  rw [h7 hT' hp''] at h8
  refine h8.congr' ?_
  filter_upwards [h5.eventually ((isOpen_termDomain R' ρ).mem_nhds hp'')] with n hn
  exact congrArg Prod.snd (h7 (hT n) hn v)

/-- **The linearised equations converge uniformly**, if structures converge at all scales and maps,
up to the scalings of the covectors, at all points with their derivatives. -/
theorem IsRetraction.eventually_dataDist_le (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N)
    {T : ℕ → Target} {T' : Target} (hT : ∀ n, T n ∈ 𝒯) (hT' : T' ∈ 𝒯)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (T n).scale (s n)) T')
    {X : Finset ℂ} {C : ℝ} {u : ℕ → ℂ → Phase} {u' : ℂ → Phase} (hu' : IsBoundedMap L X C u')
    (hu : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, ∃ s : ℝ, 0 < s ∧
      Gluing.jetDist (scale X z) (fun y => scaleFibre s (u' y)) (u n) z ≤ η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, dataDist (linearData N T'.acs (phaseJet X u' z))
      (linearData N (T n).acs (phaseJet X (u n) z)) ≤ ε := by
  have hd : Continuous fun a : LinearData × LinearData => dataDist a.1 a.2 := by
    unfold dataDist
    fun_prop
  exact eventually_le_of_scaled (D := fun T => linearData N T.acs) hd (by simp [dataDist]) h𝒯
    (fun T hT c hc x X Y => hN.linearData_scaleFibre h𝒯 hT hc)
    (fun T T' hT hT' h q q' => hN.tendsto_linearData h𝒯 hT hT' h) hT hT' hlim hu' hu hε

/-- The derivative of the field that carries the kernel of `D z` to that of `D' z`. -/
theorem norm_fderivWithin_carry_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set ℂ}
    {z : ℂ} (hS : UniqueDiffWithinAt ℝ S z) {D D' : ℂ → E →L[ℝ] E} {A A' : ℂ →L[ℝ] E →L[ℝ] E}
    (hD : HasFDerivWithinAt D A S z) (hD' : HasFDerivWithinAt D' A' S z) {r : ℝ} (hr : 0 ≤ r) :
    r * ‖fderivWithin ℝ (fun y => .id ℝ E + (D' y - D y).comp (D y + D y + .id ℝ E)) S z‖ ≤
      ‖(D' z - D z).comp (A (r • 1) + A (r • 1)) +
          (A' (r • 1) - A (r • 1)).comp (D z + D z + .id ℝ E)‖ +
        ‖(D' z - D z).comp (A (r • Complex.I) + A (r • Complex.I)) +
          (A' (r • Complex.I) - A (r • Complex.I)).comp (D z + D z + .id ℝ E)‖ := by
  have h : HasFDerivWithinAt
      (fun y => .id ℝ E + (D' y - D y).comp (D y + D y + .id ℝ E)) _ S z :=
    ((hD'.sub hD).clm_comp ((hD.add hD).add_const (.id ℝ E))).const_add (.id ℝ E)
  rw [h.fderivWithin hS]
  refine (mul_le_mul_of_nonneg_left (Compactness.norm_le_add_of_complex _) hr).trans_eq ?_
  rw [mul_add, ← norm_smul_of_nonneg hr, ← norm_smul_of_nonneg hr, ← map_smul, ← map_smul]
  rfl

/-- **Equations whose data are near** are near each other: a field of linear maps near the identity
carries the boundary conditions to each other. -/
theorem IsRetraction.exists_field_of_dataDist_le (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) {T T' : Target} (hT : T ∈ 𝒯) (hT' : T' ∈ 𝒯) {X : Finset ℂ}
    {u u' : ℂ → Phase} (hu : ContDiffOn ℝ ∞ u (upperHalf \ X))
    (hu' : ContDiffOn ℝ ∞ u' (upperHalf \ X)) (h0 : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0)
    (h0' : ∀ z ∈ upperHalf \ X, (u' z).2 ≠ 0) (huL : ∀ s : ℝ, (s : ℂ) ∉ X → u s ∈ L)
    (huL' : ∀ s : ℝ, (s : ℂ) ∉ X → u' s ∈ L) {η : ℝ} (hη : η < 1)
    (h : ∀ z ∈ upperHalf \ X, dataDist (linearData N T.acs (phaseJet X u z))
      (linearData N T'.acs (phaseJet X u' z)) ≤ η) :
    ∃ G : ℂ → Vec →L[ℝ] Vec, ContDiffOn ℝ ∞ G (upperHalf \ X) ∧
      (∀ s : ℝ, (s : ℂ) ∉ X → (boundarySpace N T.acs (u s)).map (G s).toLinearMap =
        boundarySpace N T'.acs (u' s)) ∧
      ∀ z ∈ upperHalf \ X, ‖G z - .id ℝ _‖ ≤ η ∧
        scale X z * ‖fderivWithin ℝ G upperHalf z‖ ≤ η ∧
        scale X z * ‖linearTerm N T'.acs u' z - linearTerm N T.acs u z‖ ≤ η := by
  have hr (z) : 0 ≤ scale X z := inv_nonneg.2 (Real.sqrt_nonneg _)
  set D : ℂ → Vec →L[ℝ] Vec := fun z => displacementPart N T.acs (u z) with hDdef
  set D' : ℂ → Vec →L[ℝ] Vec := fun z => displacementPart N T'.acs (u' z) with hDdef'
  have hi {T : Target} (hT : T ∈ 𝒯) (x : Phase) (hx : x.2 ≠ 0) := isInvertible_complexFrame h𝒯 hT hx
  have hs {T : Target} (hT : T ∈ 𝒯) :=
    hN.contDiffOn_displacementPart (h𝒯.contDiffOn_acs T hT) (hi hT)
  have hD : ContDiffOn ℝ ∞ D (upperHalf \ X) := (hs hT).comp hu h0
  have hD' : ContDiffOn ℝ ∞ D' (upperHalf \ X) := (hs hT').comp hu' h0'
  have hle (z) := le_dataDist (linearData N T.acs (phaseJet X u z))
    (linearData N T'.acs (phaseJet X u' z))
  have hb (z) (hz : z ∈ upperHalf \ X) :
      ‖(D' z - D z).comp (D z + D z + .id ℝ Vec)‖ ≤ η := (hle z).1.trans (h z hz)
  refine ⟨fun z => .id ℝ Vec + (D' z - D z).comp (D z + D z + .id ℝ Vec),
    contDiffOn_const.add ((hD'.sub hD).clm_comp ((hD.add hD).add contDiffOn_const)),
    fun s hs => ?_, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · have hs' : (s : ℂ) ∈ upperHalf \ (X : Set ℂ) := ⟨(Complex.ofReal_im s).ge, hs⟩
    rw [boundarySpace_eq_ker (hi hT _ (h0 _ hs')), boundarySpace_eq_ker (hi hT' _ (h0' _ hs'))]
    exact map_ker_eq (hN.displacementPart_displacementPart hL (huL s hs) (hi hT _ (h0 _ hs')))
      (hN.displacementPart_displacementPart hL (huL' s hs) (hi hT' _ (h0' _ hs')))
      ((hb _ hs').trans_lt hη)
  · rw [add_sub_cancel_left]
    exact hb z hz
  · have hd {T : Target} (hT : T ∈ 𝒯) {u : ℂ → Phase} (hu : ContDiffOn ℝ ∞ u (upperHalf \ X))
        (h0 : (u z).2 ≠ 0) : HasFDerivWithinAt (fun y => displacementPart N T.acs (u y))
          ((fderiv ℝ (displacementPart N T.acs) (u z)).comp (fderivWithin ℝ u upperHalf z))
          upperHalf z :=
      (((hs hT).differentiableOn (by simp)).differentiableAt
        (isOpen_fibre_ne_zero.mem_nhds h0)).hasFDerivAt.comp_hasFDerivWithinAt z
          ((ScaledHalfPlane.contDiffWithinAt_of_sdiff hu hz).differentiableWithinAt
            (by simp)).hasFDerivWithinAt
    refine (norm_fderivWithin_carry_le (uniqueDiffOn_upperHalf z hz.1) (hd hT hu (h0 z hz))
      (hd hT' hu' (h0' z hz)) (hr z)).trans ?_
    simp only [ContinuousLinearMap.comp_apply, map_smul (fderivWithin ℝ _ _ _)]
    exact (hle z).2.1.trans (h z hz)
  · refine le_trans (le_of_eq ?_) ((hle z).2.2.1.trans (h z hz))
    rw [← norm_smul_of_nonneg (hr z), smul_sub, smul_linearTerm, smul_linearTerm]
    rfl

end KnotContact

end
