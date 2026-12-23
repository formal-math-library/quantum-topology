/-
Killing the winding along the horizontal circle with the meridian ball.
-/
import Canon.Lemmas.Lasagna.Twist.Collar
import Canon.Lemmas.Lasagna.Twist.Handle.BandField
import Canon.Lemmas.Lasagna.Twist.Handle.Framing
import Canon.Lemmas.Lasagna.Twist.Handle.MeridianTurn
import Canon.Lemmas.Lasagna.Twist.Shells.Straighten
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The windings along the horizontal circle

A framing of the handle is brought to the field of the band in the meridian ball.  Turning it
inside the shell of the ball, which is a collar of the concentric ball, changes the winding along
the horizontal circle and, if the algebra ignores the framings of links, keeps the value.

## Main results

* `Lasagna.StandardHandle.exists_scaledBall`: concentric balls.
* `Lasagna.StandardHandle.exists_windingFree`: a framing without horizontal winding and the same
  value.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Filter Function

noncomputable section

namespace Lasagna.StandardHandle

universe v w

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The concentric ball of a smaller radius. -/
theorem exists_scaledBall (b : Ball (Manifold.Orientation.euclidean 4)) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : ∃ b' : Ball (Manifold.Orientation.euclidean 4),
      ∀ x, b'.toFun x = b.toFun (r • x) := by
  obtain ⟨U, hU, hcU, hs, hinj, hpres, -⟩ := b.exists_open'
  have hsmul : Continuous fun x : E4 => r • x := continuous_const_smul r
  refine ⟨⟨fun x => b.toFun (r • x), (fun x : E4 => r • x) ⁻¹' U, hU.preimage hsmul,
    fun x hx => hcU ?_, ?_, fun x hx y hy e => smul_right_injective E4 hr.ne' (hinj hx hy e),
    fun p hp => ?_, fun _ _ => BoundarylessManifold.isInteriorPoint⟩, fun _ => rfl⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hx)).trans hr1
  · exact hs.comp (contMDiff_iff_contDiff.2 (contDiff_id.const_smul r)).contMDiffOn fun x hx => hx
  · have hd : HasFDerivAt (fun x : E4 => r • x) (r • ContinuousLinearMap.id ℝ E4) p :=
      (hasFDerivAt_id p).const_smul r
    refine Manifold.Orientation.PreservesAt.comp (hpres _ hp)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      ((hs.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.2 hd.differentiableAt)
    rw [hd.fderiv]
    simp [ContinuousLinearMap.det, LinearMap.det_smul, hr]

/-- The horizontal direction has a logarithm where the horizontal part is on the left. -/
theorem isLogEquiv_horizDir (a : ℤ) {s : Set E4} (hs : s ⊆ carrier)
    (hneg : ∀ z ∈ s, (horiz (uninvert z)).re < 0) :
    IsLogEquiv s (fun z => horizDir (uninvert z) ^ a) fun _ => 1 := by
  refine ⟨fun z => (a : ℂ) * (((-horiz (uninvert z)).arg + Real.pi : ℝ) * Complex.I), ?_,
    fun z hz => ?_⟩
  · refine continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn ?_).mul
      continuousOn_const)
    refine fun z hz => (ContinuousAt.add ?_ continuousAt_const).continuousWithinAt
    exact ContinuousAt.comp (g := Complex.arg) (f := fun z => -horiz (uninvert z))
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (.inl (by simpa using hneg z hz))))
      (continuous_horiz.continuousAt.comp
        (contDiffAt_uninvert (mem_carrier_iff.1 (hs hz)).1).continuousAt).neg
  · have hne := horiz_ne_zero (mem_carrier_iff.1 (hs hz)).2.2
    have e := dir_eq_exp (neg_ne_zero.2 hne)
    rw [norm_neg, neg_div] at e
    have hd : horizDir (uninvert z) =
        Complex.exp (((-horiz (uninvert z)).arg + Real.pi : ℝ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, ← e, horizDir]
      ring
    simp [hd, ← Complex.exp_int_mul]

/-- The code of a field turned by two functions with squares of sum one. -/
theorem isLogEquiv_turned {S : Surface (𝓡 4) E4} {n m N M : E4 → E4} (hm : S.IsPartner n m)
    (hNM : S.IsPartner N M) {gN gM : E4 → ℂ} (hgN : S.IsCode n m N gN) (hgM : S.IsCode n m M gM)
    (hgNc : ContinuousOn gN S.carrier) (hgMc : ContinuousOn gM S.carrier) {c s : E4 → ℝ}
    (hc : ContinuousOn c S.carrier) (hs : ContinuousOn s S.carrier)
    (hcs : ∀ x ∈ S.carrier, c x ^ 2 + s x ^ 2 = 1) :
    IsLogEquiv S.carrier (fun x => c x • gN x + s x • gM x) fun x => gN x * ⟨c x, s x⟩ := by
  have hu : ∀ x ∈ S.carrier, (⟨c x, s x⟩ : ℂ) ≠ 0 := fun x hx e => by
    have h1 : c x = 0 := congrArg Complex.re e
    have h2 : s x = 0 := congrArg Complex.im e
    simpa [h1, h2] using hcs x hx
  refine IsLogEquiv.of_mem_slitPlane ((hc.smul hgNc).add (hs.smul hgMc)) (hgNc.mul ?_)
    (fun x hx => mul_ne_zero (fun e => ?_) (hu x hx)) fun x hx => ?_
  · exact (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hc.prodMk hs)).congr
      fun x _ => rfl
  · simpa [e] using hgN.det_pos hm hNM hgM hx
  · exact mem_slitPlane_of_det_pos (u := (⟨c x, s x⟩ : ℂ)) (hgN.det_pos hm hNM hgM hx) (hu x hx)

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)

/-- **A framing without horizontal winding**, if the algebra ignores the framings of the two
circles that bound the band. -/
theorem exists_windingFree
    (hI : ∀ K : SphereLink, (∀ q : sphere (0 : E4) 1, q ∈ K.carrier ↔ (q : E4) ∈ bandShell) →
      A.IgnoresFraming K) (U : DiscDiagram)
    (hU : U.surface.carrier = carrier) {m v : E4 → E4} {a b : ℤ}
    (hm : U.surface.IsPartner sliceField m) (hmc : ContinuousOn m U.surface.carrier)
    (hcl : HasClass U m v a b) :
    ∃ (U' : DiscDiagram) (v' : E4 → E4), U'.surface.carrier = carrier ∧
      U'.surface.frames = U.surface.frames ∧ HasClass U' m v' 0 b ∧
      DirectSum.of (fun p => A.space roundUnknot p)
          (U'.surface.degree N fun e : Empty => e.elim)
          (A.evaluate U' (fun e : Empty => e.elim) fun e => e.elim) =
        DirectSum.of (fun p => A.space roundUnknot p)
          (U.surface.degree N fun e : Empty => e.elim)
          (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) := by
  classical
  obtain ⟨β, hβ⟩ := exists_band
  obtain ⟨K, O₁, w₁, gw₁, hKc, hO₁, hbO₁, hw₁, hgw₁, hcl₁, hcross⟩ :=
    exists_bandField hU hm hmc hβ b
  obtain ⟨hv, hvc, hvt, g, hgc, hg, hgl⟩ := hcl
  set B : Set E4 := β.toFun '' bandShell with hBdef
  have hshim : bandShell ⊆ closedBall 0 1 := fun x hx => mem_closedBall_zero_iff.2 hx.2.2.2
  have hBim : B ⊆ β.image := image_mono hshim
  have hBn : ∀ z ∈ B, ‖z‖ < 1 / 10 := fun z hz =>
    mem_ball_zero_iff.1 (hβ.image_subset (hBim hz))
  have hBc : B ⊆ carrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hβ.mem_iff x hx.2.2.2).2 ((mem_bandShell_iff hx.2.2.1 hx.2.2.2).1 hx)
  have hbd : ∀ z ∈ U.surface.boundary, ‖z‖ = 1 := fun z hz => ((mem_boundary_iff U).1 hz).1
  have hbdc : IsCompact U.surface.boundary := by
    obtain ⟨X, _, _, _, _, _, oX, j, ν, hj, -, -, -, -, -, -, hbdr, -⟩ :=
      U.surface.exists_parametrization'
    rw [hbdr]
    exact (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := X) (n := ∞)
      (by simp)).isCompact.image hj.continuous
  have hBcl : IsClosed B := by
    obtain ⟨U₀, -, hcU₀, hs₀, -⟩ := β.exists_open'
    exact (isCompact_bandShell.image_of_continuousOn
      ((contMDiffOn_iff_contDiffOn.1 hs₀).continuousOn.mono (hshim.trans hcU₀))).isClosed
  -- the values to be taken
  set O : Set E4 := (O₁ ∩ Metric.ball 0 (1 / 5)) ∪ {z | 1 / 2 < ‖z‖} with hOdef
  let w : E4 → E4 := fun z => if ‖z‖ < 1 / 2 then w₁ z else FlatDisc.normalVector
  let gw : E4 → ℂ := fun z => if ‖z‖ < 1 / 2 then gw₁ z else g z
  have hwB : ∀ z ∈ B, w z = w₁ z ∧ gw z = gw₁ z := fun z hz => by
    have := hBn z hz
    simp only [w, gw, if_pos (show ‖z‖ < 1 / 2 by linarith), and_self]
  have hwbd : ∀ z ∈ U.surface.boundary, w z = v z ∧ gw z = g z := fun z hz => by
    have := hbd z hz
    have hn : ¬‖z‖ < 1 / 2 := by rw [this]; norm_num
    exact ⟨(if_neg hn).trans (field_of_mem_boundary U hv hz).symm, if_neg hn⟩
  have hwO : ContDiffOn ℝ ∞ w O := by
    rintro z (⟨hz, hz5⟩ | hz)
    · rw [mem_ball_zero_iff] at hz5
      refine (ContDiffAt.congr_of_eventuallyEq (hw₁.contDiffAt (hO₁.mem_nhds hz))
        ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖z‖ < 1 / 2 by linarith)] with y hy
      exact if_pos hy
    · refine ((contDiffAt_const (c := FlatDisc.normalVector)).congr_of_eventuallyEq
        (f₁ := w) ?_).contDiffWithinAt (n := ∞) (s := O)
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show 1 / 2 < ‖z‖ from hz)] with y hy
      exact if_neg (not_lt.2 (le_of_lt (show 1 / 2 < ‖y‖ from hy)))
  have hdis : Disjoint B U.surface.boundary := disjoint_left.2 fun z hz hz' => by
    linarith [hBn z hz, hbd z hz']
  obtain ⟨Nf, U₁, hNs, hNA, hU₁c, hU₁f, hcl', hiso⟩ := exists_normalForm U hU hm hmc
    ⟨hv, hvc, hvt, g, hgc, hg, hgl⟩ (A := B ∪ U.surface.boundary) (O := O) (w := w) (gw := gw)
    (hBcl.union hbdc.isClosed)
    ((hO₁.inter isOpen_ball).union (isOpen_lt continuous_const continuous_norm))
    (union_subset (fun z hz => Or.inl ⟨hbO₁ hz, mem_ball_zero_iff.2 (by linarith [hBn z hz])⟩)
      fun z hz => Or.inr (show 1 / 2 < ‖z‖ by rw [hbd z hz]; norm_num)) hwO
    (fun z hz => ⟨Or.inr hz, (hwbd z hz).1⟩)
    (fun q hq hqA => by
      rcases hqA with h | h
      · rw [(hwB _ h).1, (hwB _ h).2]
        exact hgw₁ q hq h
      · rw [(hwbd _ h).1, (hwbd _ h).2]
        exact hg q hq)
    (by
      obtain ⟨l₁, hl₁, hl₁e⟩ : IsLogEquiv B gw₁ (winding a b) := by
        obtain ⟨l, hl, hle⟩ := hcl₁
        obtain ⟨l', hl', hle'⟩ := (isLogEquiv_horizDir a hBc fun z hz => by
          obtain ⟨x, hx, rfl⟩ := hz
          exact hβ.horiz_neg x hx.2.2.2).symm
        refine ⟨fun z => l' z + l z, hl'.add hl, fun z hz => ?_⟩
        rw [hle z hz, winding, Complex.exp_add, mul_comm (horizDir _ ^ a)]
        have := hle' z hz
        rw [show meridDir (uninvert z) ^ b * horizDir (uninvert z) ^ a *
          (Complex.exp (l' z) * Complex.exp (l z)) = meridDir (uninvert z) ^ b *
          (horizDir (uninvert z) ^ a * Complex.exp (l' z)) * Complex.exp (l z) by ring, ← this,
          mul_one]
      obtain ⟨l₂, hl₂, hl₂e⟩ := hgl.mono (K' := U.surface.boundary ∩ carrier)
        fun z hz => hU.symm ▸ hz.2
      refine ⟨fun z => if ‖z‖ < 1 / 2 then l₁ z else l₂ z, ?_, fun z hz => ?_⟩
      · rw [union_inter_distrib_right]
        refine ContinuousOn.union_of_isClosed ?_ ?_ (hBcl.inter isCompact_carrier.isClosed)
          (hbdc.isClosed.inter isCompact_carrier.isClosed)
        · refine (hl₁.mono inter_subset_left).congr fun z hz => if_pos ?_
          linarith [hBn z hz.1]
        · refine hl₂.congr fun z hz => if_neg ?_
          rw [hbd z hz.1]
          norm_num
      · rcases hz.1 with h | h
        · rw [(hwB z h).2]
          simp only [show ‖z‖ < 1 / 2 by linarith [hBn z h], if_true]
          exact hl₁e z h
        · rw [(hwbd z h).2]
          simp only [hbd z h, show ¬((1 : ℝ) < 1 / 2) by norm_num, if_false]
          exact hl₂e z ⟨h, hz.2⟩)
  obtain ⟨hn₁, hNc, hNt, gN, hgNc, hgN, hgNl⟩ := hcl'
  have hNB : ∀ x ∈ bandShell, (⟨β.toFun x, w₁ (β.toFun x)⟩ : TangentBundle (𝓡 4) E4) ∈
      U₁.surface.normal := fun x hx => by
    rw [hn₁, hU₁c]
    refine ⟨β.toFun x, hBc (mem_image_of_mem _ hx), ?_⟩
    exact congrArg (fun y : E4 => (⟨β.toFun x, y⟩ : TangentBundle (𝓡 4) E4))
      ((hNA (Or.inl (mem_image_of_mem _ hx))).trans (hwB _ (mem_image_of_mem _ hx)).1)
  -- the partner of the new framing and the turn
  obtain ⟨M, hMs, hM⟩ := U₁.surface.exists_partner hNc hNt
  obtain ⟨c, s, hcS, hsS, hcs, hfar, hlow, hback, hturn⟩ := exists_turn a
  have hinside : ∀ z ∈ carrier, z ∉ β.toFun '' Metric.ball 0 1 → c z = 1 ∧ s z = 0 := by
    intro z hz hzB
    rcases le_or_gt 0 (uninvert z 0) with h | h
    · exact hback z hz h
    · exact hfar z hz h (le_of_not_gt fun h' => hzB (hβ.exists_preimage z hz h h'))
  have hinner : ∀ x : E4, ‖x‖ ≤ 4 / 5 → β.toFun x ∈ carrier →
      c (β.toFun x) = 1 ∧ s (β.toFun x) = 0 := by
    intro x hx hxc
    have hx1 : ‖x‖ ≤ 1 := by linarith
    obtain ⟨h3, hr⟩ := (hβ.mem_iff x hx1).1 hxc
    refine hlow _ hxc (by simpa [horiz] using hβ.horiz_neg x hx1) ?_
    rw [hβ.along_eq x hx1]
    by_contra hgt
    have hsq : 2 / 5 < x 0 ^ 2 := by nlinarith [not_le.1 hgt]
    rw [bandSq_of_le hsq.le] at hr
    have := norm_sq_of_three h3
    nlinarith [norm_nonneg x, not_le.1 hgt]
  have htr : ∀ q ∈ U₁.surface.frames, c q.1.proj • Nf q.1.proj + (s q.1.proj • M q.1.proj) ∉
      Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := fun q hq => by
    have hz : q.1.proj ∈ carrier := hU₁c ▸ (U₁.surface.proj_mem_carrier_of_mem_frames hq).1
    have := hM.notMem_span hq (a := 0) (b := 0) (x := c q.1.proj) (y := s q.1.proj) (by
      by_contra! h
      simpa [h.1, h.2] using hcs _ hz)
    simpa using this
  obtain ⟨S₂, hS₂c, hS₂b, hS₂f, hS₂n⟩ :=
    U₁.surface.exists_combinedField hn₁ hcS (hsS.smul hMs) htr
  obtain ⟨U₂, -, hU₂S⟩ := U₁.exists_reframed hS₂c hS₂b hS₂f fun u hu hub => by
    rw [hn₁] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    rw [hS₂n]
    refine ⟨z, hz, ?_⟩
    obtain ⟨h1, h2, h3⟩ := (mem_boundary_iff U₁).1 hub
    have hpos : 0 ≤ uninvert z 0 := by
      have ha : |z 0| ≤ ‖z‖ := PiLp.norm_apply_le z 0
      rw [h1] at ha
      simp [uninvert, h1, spot]
      linarith [neg_abs_le (z 0)]
    obtain ⟨e1, e2⟩ := hback z (hU₁c ▸ hz) hpos
    simp [e1, e2]
  have hU₂c : U₂.surface.carrier = carrier := by rw [hU₂S, hS₂c, hU₁c]
  have hU₂f : U₂.surface.frames = U₁.surface.frames := by rw [hU₂S, hS₂f]
  have hU₂n : U₂.surface.normal = (fun z => (⟨z, c z • Nf z + s z • M z⟩ :
      TangentBundle (𝓡 4) E4)) '' carrier := by
    rw [hU₂S, hS₂n, hU₁c]
    rfl
  have hsame : ∀ u : TangentBundle (𝓡 4) E4, (u.proj ∉ β.toFun '' Metric.ball 0 1 ∨
      ∃ x, ‖x‖ ≤ 4 / 5 ∧ β.toFun x = u.proj) →
      (u ∈ U₂.surface.normal ↔ u ∈ U₁.surface.normal) := fun u hu => by
    rw [hU₂n, hn₁, hU₁c]
    have key : ∀ z ∈ carrier, z = u.proj → c z • Nf z + s z • M z = Nf z := fun z hz e => by
      obtain ⟨h1, h2⟩ : c z = 1 ∧ s z = 0 := by
        rcases hu with hu | ⟨x, hx, hxu⟩
        · exact hinside z hz (e ▸ hu)
        · rw [e, ← hxu]
          exact hinner x hx (hxu ▸ e ▸ hz)
      simp [h1, h2]
    constructor <;> rintro ⟨z, hz, rfl⟩ <;> exact ⟨z, hz, by simp only [key z hz rfl]⟩
  -- the concentric ball and the cuts
  obtain ⟨β₁, hβ₁⟩ := exists_scaledBall β (show (0 : ℝ) < 4 / 5 by norm_num) (by norm_num)
  have hβ₁im : β₁.image ⊆ β.image := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(4 / 5 : ℝ) • x, ?_, (hβ₁ x).symm⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hball : β₁.image ⊆ Metric.ball 0 1 := hβ₁im.trans
    (hβ.image_subset.trans (Metric.ball_subset_ball (by norm_num)))
  have hsmall : ∀ z ∈ β₁.image, ∃ x, ‖x‖ ≤ 4 / 5 ∧ β.toFun x = z := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(4 / 5 : ℝ) • x, ?_, (hβ₁ x).symm⟩
    rw [mem_closedBall_zero_iff] at hx
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hcr₁ : U₁.surface.Crosses β K ∧ U₁.surface.Crosses β₁ K := by
    have h := hcross U₁.surface hU₁c hU₁f fun z ⟨x, hx, e⟩ => e ▸ hNB x hx
    exact ⟨h β 1 ⟨by norm_num, le_rfl⟩ fun x => by rw [one_smul],
      h β₁ (4 / 5) ⟨le_rfl, by norm_num⟩ hβ₁⟩
  have hcr₂ : U₂.surface.Crosses β₁ K :=
    hcr₁.2.congr_normal (hU₂c.trans hU₁c.symm) hU₂f fun u hu hup => (hsame u (Or.inr (by
      obtain ⟨p, hp⟩ := hup
      exact hsmall _ ⟨p, sphere_subset_closedBall p.2, hp⟩))).2 hu
  obtain ⟨W, D₁, hins₁, hb₁, -, hD₁c, hD₁f, hD₁n, hWc, hWf, hWn⟩ :=
    U₁.exists_insertion_of_crosses_outer β₁ K hball (fun e => e.elim) hcr₁.2
  obtain ⟨W', D₂, hins₂', hb₂, -, hD₂c, hD₂f, hD₂n, hW'c, hW'f, hW'n⟩ :=
    U₂.exists_insertion_of_crosses_outer β₁ K hball (fun e => e.elim) hcr₂
  -- the same diagram inside
  have hins₂ : IsInsertion W D₂.ball D₂.surface (Sum.elim (fun e : Empty => e.elim) U₂.ball)
      U₂.surface := by
    refine ⟨fun e => e.elim, fun e => e.elim, ?_⟩
    obtain ⟨hu1, hu2, hu3⟩ := hins₂'.2.2
    rw [hb₂] at hu1 hu2 hu3 ⊢
    refine ⟨by rw [hu1, hWc, hW'c, hU₂c, hU₁c], by rw [hu2, hWf, hW'f, hU₂f], ?_⟩
    rw [hu3, hWn, hW'n]
    congr 1
    ext u
    simp only [mem_ofPred_eq]
    exact and_congr_left fun hu => hsame u (Or.inr (hsmall _ hu))
  have hcol : D₁.IsCollar none β (4 / 5) := by
    refine ⟨by norm_num, by norm_num, hβ.image_subset.trans
      (Metric.ball_subset_ball (by norm_num)), fun p _ => by rw [hb₁, hβ₁], ?_, ?_⟩
    · refine hcr₁.1.of_cut (hD₁c.trans (Set.sdiff_eq _ _)) hD₁f hD₁n ?_
      rintro _ ⟨p, rfl⟩ ⟨x, hx, e⟩
      rw [hβ₁] at e
      obtain ⟨U₀, -, hcU₀, -, hinj, -⟩ := β.exists_open'
      have hxn : ‖(4 / 5 : ℝ) • x‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [mem_ball_zero_iff.1 hx]
      have := congrArg norm (hinj (hcU₀ (mem_closedBall_zero_iff.2 hxn.le))
        (hcU₀ (sphere_subset_closedBall p.2)) e)
      rw [norm_eq_of_mem_sphere] at this
      exact hxn.ne this
    · rw [hD₁c, hU₁c]
      obtain ⟨U₀, -, hcU₀, -, hinj, -⟩ := β.exists_open'
      have hcone : ∀ {x : E4}, x ∈ K.cone (4 / 5) ↔ x ∈ bandShell := fun {x} => by
        constructor
        · rintro ⟨p, hp, t, ht, rfl⟩
          exact (smul_mem_bandShell_iff ht p).2 ((hKc p).1 hp)
        · intro hx
          have hpos : 0 < ‖x‖ := by linarith [hx.2.2.1]
          let p : sphere (0 : E4) 1 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'])⟩
          have e : x = ‖x‖ • (p : E4) := (smul_inv_smul₀ hpos.ne' x).symm
          refine ⟨p, (hKc p).2 ((smul_mem_bandShell_iff ⟨hx.2.2.1, hx.2.2.2⟩ p).1 ?_), ‖x‖,
            ⟨hx.2.2.1, hx.2.2.2⟩, e⟩
          rwa [← e]
      ext z
      constructor
      · rintro ⟨⟨hz, hzi⟩, x, hx, rfl⟩
        rw [mem_closedBall_zero_iff] at hx
        have h45 : 4 / 5 ≤ ‖x‖ := by
          by_contra hlt
          refine hzi ⟨(5 / 4 : ℝ) • x, mem_ball_zero_iff.2 ?_, ?_⟩
          · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith [not_le.1 hlt]
          · rw [hβ₁, smul_smul]
            norm_num
        exact ⟨x, hcone.2 ((mem_bandShell_iff h45 hx).2 ((hβ.mem_iff x hx).1 hz)), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have hx' := hcone.1 hx
        refine ⟨⟨hBc (mem_image_of_mem _ hx'), ?_⟩, mem_image_of_mem _ (hshim hx')⟩
        rintro ⟨y, hy, e⟩
        rw [hβ₁] at e
        have hyn : ‖(4 / 5 : ℝ) • y‖ < 4 / 5 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith [mem_ball_zero_iff.1 hy]
        have := hinj (hcU₀ (mem_closedBall_zero_iff.2 (by linarith))) (hcU₀ (hshim hx')) e
        linarith [hx'.2.2.1, this ▸ hyn]
  have hsurf : D₂.surface.carrier = D₁.surface.carrier ∧
      D₂.surface.frames = D₁.surface.frames := by
    rw [hD₁c, hD₂c, hD₁f, hD₂f, hU₂c, hU₁c, hU₂f]
    exact ⟨rfl, rfl⟩
  have hout : {u | u ∈ D₂.surface.normal ∧ u.proj ∉ β.toFun '' Metric.ball 0 1} =
      {u | u ∈ D₁.surface.normal ∧ u.proj ∉ β.toFun '' Metric.ball 0 1} := by
    rw [hD₁n, hD₂n]
    ext u
    simp only [mem_ofPred_eq]
    exact and_congr_left fun hu => and_congr_left' (hsame u (Or.inl hu))
  let _ : LinearOrder (Option Empty) := optionOrder Empty
  refine ⟨U₂, fun z => c z • Nf z + s z • M z, hU₂c, hU₂f.trans hU₁f, ?_, ?_⟩
  · have hcc : U₁.surface.carrier = U₂.surface.carrier := hU₁c.trans hU₂c.symm
    obtain ⟨gM, hgMc, hgM⟩ := U.surface.exists_code hm (hU.symm ▸ continuousOn_sliceField) hmc
      hMs.continuous.continuousOn
    have hM' : U.surface.IsPartner Nf M := fun q hq => hM q (hU₁f.symm ▸ hq)
    have hgN' : U.surface.IsCode sliceField m Nf gN := fun q hq => hgN q (hU₁f.symm ▸ hq)
    rw [hU₁c] at hgNc hNc
    rw [hU] at hgMc
    refine ⟨by rw [hU₂n, hU₂c], ?_, fun q hq => htr q (hU₂f ▸ hq),
      fun z => c z • gN z + s z • gM z, ?_, fun q hq => ?_, ?_⟩
    · rw [hU₂c]
      exact (hcS.continuous.continuousOn.smul hNc).add
        (hsS.continuous.continuousOn.smul hMs.continuous.continuousOn)
    · rw [hU₂c]
      exact (hcS.continuous.continuousOn.smul hgNc).add (hsS.continuous.continuousOn.smul hgMc)
    · exact (hgN'.combine hgM c s) q ((hU₂f.trans hU₁f) ▸ hq)
    · rw [hU₂c]
      have h1 := isLogEquiv_turned hm hM' hgN' hgM (hU ▸ hgNc) (hU ▸ hgMc)
        hcS.continuous.continuousOn hsS.continuous.continuousOn (hU ▸ hcs)
      rw [hU] at h1
      rw [hU₁c] at hgNl
      refine h1.trans ((hgNl.mul_right _).trans ?_)
      obtain ⟨l, hl, hle⟩ := hturn
      refine ⟨l, hl, fun z hz => ?_⟩
      simp only [winding, hle z hz, zpow_zero, one_mul]
      have hh := horizDir_ne_zero (mem_carrier_iff.1 hz).2.2
      rw [zpow_neg]
      field_simp
  · refine Eq.trans ?_ (A.evaluate_isotopic' U U₁ hiso _ _)
    refine (A.of_evaluate_eq_of_insertion_outer W D₂ U₂ hins₂ _ _).trans
      (Eq.trans ?_ (A.of_evaluate_eq_of_insertion_outer W D₁ U₁ hins₁ _ _).symm)
    refine A.of_evaluate_eq_of_collar D₁ D₂ hcol (fun j hj => ?_) ?_ hsurf.1 hsurf.2 hout (hI _ hKc)
      _ _
    · rcases j with _ | e
      · exact absurd rfl hj
      · exact e.elim
    · funext i
      rcases i with _ | e
      · rw [hb₁, hb₂]
      · exact e.elim

end Lasagna.StandardHandle

end
