/-
Lemmas only: sheets on small roundings turned by small angles.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.CircleShift
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.CollarMotion
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Stretched

/-!
# Turned sheets

A sheet of a model is read by a map of space.  Where the values near one are regular, invariant
along the field on the edge and straight at the sutures, small turns of the circle near one give
a path of sheets: the field crosses every rounding, and at a suture the axis and the vector along
which the sign grows span the edge.

## Main definitions

* `FloerLinks.Lattice.turnedIm`: the imaginary part after a turn.
* `FloerLinks.Lattice.HasTurnableValue`: a value near one at which a turn keeps the conditions.

## Main results

* `FloerLinks.Lattice.isSheetPath_circleShift`
-/

noncomputable section

open Set Function Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- The imaginary part of a map turned back by the angle `t`. -/
def turnedIm (t : ℝ) (g : Space → ℂ) (y : Space) : ℝ :=
  (Complex.exp (-(t : ℂ) * Complex.I) * g y).im

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {ψ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ} {y : Space}

/-- The turned part is smooth where the map is. -/
theorem contDiffAt_turnedIm {f : Space → ℂ} (hf : ContDiffAt ℝ ∞ f y) (t : ℝ) :
    ContDiffAt ℝ ∞ (turnedIm t f) y :=
  Complex.imCLM.contDiff.contDiffAt.comp y (contDiffAt_const.mul hf)

/-- The derivative of the turned part. -/
theorem fderiv_turnedIm {f : Space → ℂ} (hf : DifferentiableAt ℝ f y) (t : ℝ) (w : Space) :
    fderiv ℝ (turnedIm t f) y w =
      (Complex.exp (-(t : ℂ) * Complex.I) * fderiv ℝ f y w).im := by
  have h := Complex.imCLM.hasFDerivAt.comp y
    (hf.hasFDerivAt.const_mul (Complex.exp (-(t : ℂ) * Complex.I)))
  rw [show turnedIm t f = Complex.imCLM ∘ fun z => Complex.exp (-(t : ℂ) * Complex.I) * f z
      from rfl,
    h.fderiv]
  simp

/-- At overlap `κ` the points at which the map takes the value turned by `t` are regular, those
on the edge next to both signs see it straight along an axis out of the overlap, and the map is
invariant along the field on the edge. -/
structure HasTurnableValue (N : ℕ) (κ : ℝ) (L : Layout) (c₀ : Vertex) (g : Space → ℂ) (t : ℝ) :
    Prop where
  /-- The points are regular. -/
  regular : ∀ y ∈ openRegion N L.sheets c₀, g y = Complex.exp ((t : ℂ) * Complex.I) →
    fderiv ℝ (turnedIm t g) y ≠ 0
  /-- On the edge the map is invariant along the field. -/
  invariant : ∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets y = 15 / 16 →
    g y = Complex.exp ((t : ℂ) * Complex.I) →
    fderiv ℝ g y (collarSpaceField N L.sheets y) = 0
  /-- Next to both signs the map is straight. -/
  straight : ∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets y = 15 / 16 →
    ¬IsPureAt N κ L y true → ¬IsPureAt N κ L y false →
    g y = Complex.exp ((t : ℂ) * Complex.I) → ∃ r, ¬IsInOverlap N κ y r ∧
      fderiv ℝ (turnedIm t g) y (EuclideanSpace.single (axisIndex r) 1) ≠ 0 ∧
      ∀ w : Space, w (axisIndex r) = 0 → fderiv ℝ g y w = 0

/-- A pair of linear forms with independent kernels is onto. -/
theorem surjective_prod_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] ℝ) {v w : E} (hv : A v ≠ 0) (hw : A w = 0) (hw' : B w ≠ 0) :
    Surjective (A.prod B) := by
  rintro ⟨a, b⟩
  refine ⟨(a / A v) • v + ((b - a / A v * B v) / B w) • w, Prod.ext ?_ ?_⟩
  · simp [hw, hv]
  · simp [hw']

/-- A triangular triple of linear forms is onto. -/
theorem surjective_prod_prod_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B C : E →L[ℝ] ℝ) {u v w : E} (hu : A u ≠ 0) (hv : A v = 0) (hvB : B v ≠ 0) (hvC : C v = 0)
    (hw : A w = 0) (hwC : C w ≠ 0) : Surjective (A.prod (B.prod C)) := by
  rintro ⟨a, b, c⟩
  set p := (a / A u) • u + ((c - a / A u * C u) / C w) • w with hp
  have hpA : A p = a := by simp [hp, hw, hu]
  have hpC : C p = c := by simp [hp, hwC]
  refine ⟨p + ((b - B p) / B v) • v, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · simp [hpA, hv]
  · simp [hvB]
  · simp [hpC, hvC]

/-- Far out the values of a sheet that reads a map keep away from one where the map does. -/
theorem le_norm_sub_one_of_northPole (hac : ∀ u, IsAcuteAt L.sheets u) (hm : IsModel N κ L c₀ P e)
    (hψ : P.IsSheet ψ) (hread : ∀ x ∈ P.side, ∀ y, Canon.toSphereThree y = e x → g y = ψ x)
    {r γ : ℝ} (hb : ∀ y ∈ openRegion N L.sheets c₀, r < ‖y‖ → γ ≤ ‖g y - 1‖)
    {x : SphereThree} (hx : x ∈ P.side) (hp : e x = SphereThree.northPole) : γ ≤ ‖ψ x - 1‖ := by
  have hcl : SphereThree.northPole ∈
      closure (Canon.toSphereThree '' roundedPart N κ L.sheets c₀) := by
    rw [← hp, ← roundedSide, ← hm.side]
    exact mem_image_of_mem e hx
  have hW : (Canon.toSphereThree '' Metric.closedBall (0 : Space) r)ᶜ ∈
      𝓝 SphereThree.northPole :=
    ((isCompact_closedBall (0 : Space) r).image Canon.continuous_toSphereThree).isClosed
      |>.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => Canon.toSphereThree_ne_northPole z hz
  have hc : Continuous fun q => ‖ψ (e.symm q) - 1‖ :=
    ((hψ.contMDiff.continuous.comp e.symm.continuous).sub continuous_const).norm
  refine le_of_not_gt fun hlt => ?_
  have hlt' : ‖ψ (e.symm SphereThree.northPole) - 1‖ < γ := by
    rwa [← hp, e.symm_apply_apply]
  obtain ⟨_, ⟨hfar, hclose⟩, y, hy, rfl⟩ := mem_closure_iff_nhds.1 hcl _
    (inter_mem hW (hc.continuousAt.eventually_lt continuousAt_const hlt'))
  have hr : r < ‖y‖ := by
    refine lt_of_not_ge fun hle => hfar ⟨y, ?_, rfl⟩
    simpa using hle
  have hg : g y = ψ (e.symm (Canon.toSphereThree y)) := hread _
    (show e.symm (Canon.toSphereThree y) ∈ P.side by
      obtain ⟨x', hx', he⟩ := (hm.side ▸ subset_closure (mem_image_of_mem _ hy) :
        Canon.toSphereThree y ∈ e '' P.side)
      rwa [← he, e.symm_apply_apply]) y (e.apply_symm_apply _).symm
  have := hb y (roundedPart_subset_openRegion hac hm.pos hm.le_one hy) hr
  rw [hg] at this
  exact (show ‖ψ (e.symm (Canon.toSphereThree y)) - 1‖ < γ from hclose).not_ge this

/-- **Turnable values give a path of sheets.** -/
theorem isSheetPath_circleShift (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hm : IsModel N κ L c₀ P e) (hfill : P.filled = ∅) (hψ : P.IsSheet ψ)
    (hg : ContDiffOn ℝ ∞ g (openRegion N L.sheets c₀))
    (hread : ∀ x ∈ P.side, ∀ y, Canon.toSphereThree y = e x → g y = ψ x)
    {r γ : ℝ} (hb : ∀ y ∈ openRegion N L.sheets c₀, r < ‖y‖ → γ ≤ ‖g y - 1‖)
    {s : ℝ} (hs : |s| ≤ 1) (hsγ : |s| < γ)
    (hT : ∀ t, |t| ≤ |s| → HasTurnableValue N κ L c₀ g t) :
    P.IsSheetPath fun u x => circleShift (u * s) (ψ x) := by
  have hjoint : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × SphereThree => circleShift (p.1 * s) (ψ p.2) :=
    contDiff_circleShift.contMDiff.comp
      (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk_space
        (hψ.contMDiff.comp contMDiff_snd))
  refine ⟨hjoint, fun u hu => ?_⟩
  set t := u * s
  have hts : |t| ≤ |s| := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg s) hu.2
  have ht1 : |t| ≤ 1 := hts.trans hs
  set c := Complex.exp ((t : ℂ) * Complex.I) with hc
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => circleShift t (ψ x) :=
    hjoint.comp (contMDiff_const.prodMk contMDiff_id)
  have hfim : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (circleShift t (ψ x)).im :=
    Complex.imCLM.contDiff.contMDiff.comp hfs
  -- the pole takes no such value and is not on the edge
  have hpole : ∀ x ∈ P.side, ψ x = c → e x ≠ SphereThree.northPole := fun x hx hxc hp => by
    have h := le_norm_sub_one_of_northPole hac hm hψ hread hb hx hp
    rw [hxc] at h
    linarith [norm_exp_mul_I_sub_one_le t]
  -- read in space
  set U := openRegion N L.sheets c₀
  have hUo : IsOpen U := isOpen_openRegion hac
  obtain ⟨hside, hedge⟩ := readHeight_spaceValue (P := P) hN hac hm
  have hval : ∀ z, 0 ≤ readHeight P e z → g z = ψ (e.symm (Canon.toSphereThree z)) :=
    fun z hz => hread _ hz z (e.apply_symm_apply _).symm
  have hzU : ∀ z, 0 ≤ readHeight P e z → z ∈ U := fun z hz =>
    roundedPart_subset_openRegion hac hm.pos hm.le_one ((hside z).1 hz)
  set f : Space → ℝ := fun z => (circleShift t (ψ (e.symm (Canon.toSphereThree z)))).im with hf
  set ψe : Space → ℂ := fun z => ψ (e.symm (Canon.toSphereThree z))
  have hψe : ContDiff ℝ ∞ ψe := (Detection.comp_toSphereThree
    (hψ.contMDiff.comp e.symm.contMDiff)).1
  have hdf : Differentiable ℝ f := ((Detection.comp_toSphereThree
    (hfim.comp e.symm.contMDiff)).1.differentiable (by simp))
  have hfd : ∀ z, 0 ≤ readHeight P e z → ψe z = c →
      fderiv ℝ f z = fderiv ℝ (turnedIm t g) z := by
    intro z hz hzc
    have hre : 0 < (ψe z).re := by
      rw [hzc]
      linarith [re_exp_mul_I_pos ht1]
    have e₁ : f =ᶠ[𝓝 z] turnedIm t ψe := by
      filter_upwards [((Complex.continuous_re.comp hψe.continuous).tendsto z).eventually
        (lt_mem_nhds hre)] with w hw
      show (circleShift t (ψe w)).im = (Complex.exp (-(t : ℂ) * Complex.I) * ψe w).im
      rw [circleShift_of_re_nonneg t (le_of_lt hw)]
    rw [e₁.fderiv_eq]
    have hgd := (contDiffAt_turnedIm (hg.contDiffAt (hUo.mem_nhds (hzU z hz))) t).differentiableAt
      (by simp)
    have hpd := (contDiffAt_turnedIm hψe.contDiffAt t).differentiableAt (by simp) (x := z)
    rcases hz.eq_or_lt with h0 | hpos
    · have hk := fderiv_eq_zero_of_eventually_nonneg (k := fun w => turnedIm t ψe w -
        turnedIm t g w)
        (contDiff_readHeight.differentiable (by simp) z) (hpd.sub hgd)
        (fderiv_readHeight_ne_zero h0.symm) h0.symm
        (Eventually.of_forall fun w hw => by simp [turnedIm, ψe, hval w hw])
      rwa [fderiv_fun_sub hpd hgd, sub_eq_zero] at hk
    · refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [(isOpen_lt continuous_const contDiff_readHeight.continuous).mem_nhds hpos]
        with w hw
      simp [turnedIm, ψe, hval w (le_of_lt hw)]
  have hpt : ∀ x ∈ P.side, circleShift t (ψ x) = 1 → ∃ z, x = e.symm (Canon.toSphereThree z) ∧
      0 ≤ readHeight P e z ∧ ψe z = c ∧ g z = c := fun x hx h1 => by
    have hxc := (circleShift_eq_one_iff ht1).1 h1
    have hz : x = e.symm (Canon.toSphereThree (Canon.ofSphereThree (e x))) := by
      rw [Canon.toSphereThree_ofSphereThree (hpole x hx hxc), e.symm_apply_apply]
    refine ⟨_, hz, ?_, ?_, ?_⟩
    · show 0 ≤ P.height _
      rwa [← hz]
    · show ψ _ = c
      rw [← hz, hxc]
    · rw [hval _ (show 0 ≤ P.height _ by rwa [← hz]), ← hz, hxc]
  have hW : ∀ z, readHeight P e z = 0 → z ∈ U ∧ spaceValue N κ L.sheets z = 15 / 16 ∧
      0 < fderiv ℝ (spaceValue N κ L.sheets) z (collarSpaceField N L.sheets z) := fun z hz => by
    obtain ⟨h₁, h₂, -⟩ := hedge z hz
    exact ⟨h₁, h₂, (contDiffOn_collarSpaceField hN hac).2 κ hm.pos hm.le_one z h₁
      (by rw [h₂]; norm_num)⟩
  refine ⟨hfs, fun x hx => (norm_circleShift t _).trans (hψ.norm_eq_one x hx), fun x hx h1 h0 => ?_,
    fun x hx h1 => ?_, fun x hx hS h1 => ?_, fun x hx => absurd hx (by simp [hfill])⟩
  · obtain ⟨z, rfl, hz, hzc, hgz⟩ := hpt x hx h1
    have hne : fderiv ℝ f z ≠ 0 := hfd z hz hzc ▸ (hT t hts).regular z (hzU z hz) hgz
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hne
    have hsur : Surjective (fderiv ℝ f z) := fun a =>
      ⟨(a / fderiv ℝ f z v) • v, by simp [show fderiv ℝ f z v ≠ 0 from hv]⟩
    obtain ⟨w, hw⟩ := surjective_mfderiv_of_read hfim hsur (1 : ℝ)
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hw.symm.trans (congrArg (fun T => T w) h0))
  · obtain ⟨z, rfl, hz, hzc, hgz⟩ := hpt x hx.ge h1
    have hx' : readHeight P e z = 0 := hx
    obtain ⟨hU, hF, hFW⟩ := hW z hx'
    refine surjective_mfderiv_of_read (P.isCompactSide.contMDiff.prodMk_space hfim) ?_
    show Surjective (fderiv ℝ (fun q => (readHeight P e q, f q)) z)
    rw [(contDiff_readHeight.differentiable (by simp) z).fderiv_prodMk (hdf z), hfd z hz hzc]
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 (fderiv_readHeight_ne_zero hx')
    obtain ⟨b, hb'⟩ := DFunLike.ne_iff.1 ((hT t hts).regular z hU hgz)
    set T := fderiv ℝ (spaceValue N κ L.sheets) z with hTdef
    set W := collarSpaceField N L.sheets z
    refine surjective_prod_of_ne_zero _ _ (w := b - (T b / T W) • W) ha
      ((hedge z hx').2.2 _ ?_) ?_
    · rw [← hTdef, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hFW.ne', sub_self]
    · have h0 : fderiv ℝ (turnedIm t g) z W = 0 := by
        rw [fderiv_turnedIm ((hg.contDiffAt (hUo.mem_nhds hU)).differentiableAt (by simp)),
          (hT t hts).invariant z hU hF hgz, mul_zero, Complex.zero_im]
      rw [map_sub, map_smul, h0, smul_zero, sub_zero]
      exact hb'
  · obtain ⟨z, rfl, hz, hzc, hgz⟩ := hpt x hx.ge h1
    have hx' : readHeight P e z = 0 := hx
    obtain ⟨hU, hF, -⟩ := hW z hx'
    set x := e.symm (Canon.toSphereThree z)
    have hxz : Canon.toSphereThree z = e x := (e.apply_symm_apply _).symm
    have hn : ∀ b, ¬IsPureAt N κ L z b := fun b hp => by
      cases b
      · exact (hm.sign_pos x hx z hxz hp).ne' hS
      · exact (hm.sign_neg x hx z hxz hp).ne hS
    obtain ⟨r, hr, hre, hrw⟩ := (hT t hts).straight z hU hF (hn true) (hn false) hgz
    obtain ⟨w, hws, hwF, hwS, -⟩ := hm.transverse x hx z hxz (hn true) (hn false)
    have hdF : fderiv ℝ (spaceValue N κ L.sheets) z =
        fderiv ℝ (sectorValue N κ L.sheets (vertexNear N z) (octantOf N z)) z :=
      (eventually_spaceValue_eq hac hm.pos hm.le_one hU).fderiv_eq
    have hd : ∀ q, q ≠ r → (EuclideanSpace.single (axisIndex r) (1 : ℝ)) (axisIndex q) = 0 :=
      fun q hq => by
        have : axisIndex q ≠ axisIndex r := fun h => hq (by cases q <;> cases r <;>
          first | rfl | simp [axisIndex] at h)
        simp [this]
    refine surjective_mfderiv_of_read
      (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hfim)) ?_
    show Surjective (fderiv ℝ (fun q => (readHeight P e q, readSign P e q, f q)) z)
    rw [(contDiff_readHeight.differentiable (by simp) z).fderiv_prodMk
        ((contDiff_readSign.differentiable (by simp) z).prodMk (hdf z)),
      (contDiff_readSign.differentiable (by simp) z).fderiv_prodMk (hdf z), hfd z hz hzc]
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 (fderiv_readHeight_ne_zero hx')
    refine surjective_prod_prod_of_ne_zero _ _ _ (v := w)
      (w := EuclideanSpace.single (axisIndex r) 1) ha ((hedge z hx').2.2 w (hdF ▸ hwF)) hwS.ne' ?_
      ((hedge z hx').2.2 _ (hdF ▸ fderiv_sectorValue_eq_zero_of_not_isInOverlap (hac _) hr hd)) hre
    rw [fderiv_turnedIm ((hg.contDiffAt (hUo.mem_nhds hU)).differentiableAt (by simp)),
      hrw w (hws r hr), mul_zero, Complex.zero_im]

end FloerLinks.Lattice

end
