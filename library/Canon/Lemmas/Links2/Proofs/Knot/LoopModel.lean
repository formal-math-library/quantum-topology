import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Knot.SatelliteLinkUnique
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Other.Proofs.Lemmas.Knot.Satellite.LoopPattern
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame

/-!
# Thin copies of a pattern about a knot

A frame map is a system of coordinates `ℝ × ℂ → ℝ³` near a knot, its axis. The relation
`Canon.IsLoopModel` says that the copies of a pattern near the axis are isotopic to a given link.
This is the official relation `Knot.IsSatelliteLink` for the axis, whose framing is its
self-linking number with the field of the coordinates.

## Main definitions

* `Published2.Links.LoopModel.framedAxis`: the axis of a frame map as an official framed knot.
* `Published2.Links.LoopModel.angularPattern`: a pattern in the official coordinates.

## Main results

* `Published2.Links.LoopModel.isLoopModel_iff`
-/

open Set Filter Real Metric
open scoped Topology ContDiff Manifold

namespace Published2.Links.LoopModel

variable {G : ℝ → ℂ → EuclideanSpace ℝ (Fin 3)} {P : ℝ → ℝ × ℂ}

/-- A pattern of period one in the coordinates of the official solid torus, where both circles have
length `2π`. -/
noncomputable def angularPattern (P : ℝ → ℝ × ℂ) (s : ℝ) : ℝ × ℂ :=
  (2 * π * (P ((2 * π)⁻¹ * s)).1, (P ((2 * π)⁻¹ * s)).2)

/-- The axis of a frame map as an official framed knot, whose field leaves the axis along the real
direction of the plane. -/
noncomputable def framedAxis (hG : Canon.IsFrameMap G) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  .ofContDiff (fun _ t => G ((2 * π)⁻¹ * t) 0) (fun _ t => Canon.frameField G ((2 * π)⁻¹ * t))
    (fun _ => hG.contDiff_axis.comp (contDiff_const.mul contDiff_id))
    (fun _ t => by
      simp only [mul_add]
      rw [inv_mul_cancel₀ (by positivity : (2 * π) ≠ 0)]
      exact hG.periodic _ 0)
    (fun _ t => by
      rw [Knot.Link.deriv_curve_comp_const_mul (fun x => G x 0)]
      exact smul_ne_zero (by positivity) (hG.deriv_axis_ne_zero _))
    (fun i j s t h => by
      obtain ⟨k, hk⟩ := hG.injective_axis _ _ h
      refine ⟨Subsingleton.elim i j, -k, ?_⟩
      field_simp at hk
      push_cast
      linear_combination -hk)
    (fun _ => hG.isFraming_frameField.smooth.comp (contDiff_const.mul contDiff_id))
    (fun _ t => by
      simp only [mul_add]
      rw [inv_mul_cancel₀ (by positivity : (2 * π) ≠ 0)]
      exact hG.isFraming_frameField.periodic _)
    fun _ t c => by
      rw [Knot.Link.deriv_curve_comp_const_mul (fun x => G x 0), smul_smul]
      exact hG.isFraming_frameField.ne_smul_deriv _ _

/-- The official coordinates of a smooth pattern are smooth. -/
theorem contDiff_angularPattern (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (angularPattern P) := by
  have h : ContDiff ℝ ∞ fun s => P ((2 * π)⁻¹ * s) := hP.comp (contDiff_const.mul contDiff_id)
  exact (contDiff_const.mul h.fst).prodMk h.snd

/-- A tube about a knot carries every pattern to a knot. -/
theorem exists_link {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {K : Knot.Link (𝓡 3) N 1} (hP : Canon.IsLoopPattern P) (T : Knot.Tube K) :
    ∃ D : Knot.Link (𝓡 3) N 1, ∀ i s, D i s = T 0 (angularPattern P s) := by
  have h2 : (2 * π) ≠ 0 := by positivity
  have hc := contDiff_angularPattern hP.contDiff
  exact ⟨{
    isManifold := K.isManifold
    t2Space := K.t2Space
    toFun := fun _ s => T 0 (angularPattern P s)
    contMDiff' := fun _ => Knot.Tube.contMDiff_comp_curve (T.contMDiff 0) hc.fst hc.snd
    periodic' := fun _ s => by
      have h : P ((2 * π)⁻¹ * (s + 2 * π)) = P ((2 * π)⁻¹ * s) := by
        rw [mul_add, inv_mul_cancel₀ h2, hP.periodic]
      simp only [angularPattern, h]
    mfderiv_ne_zero' := fun _ s => by
      have hd := (hP.contDiff.differentiable (by simp) ((2 * π)⁻¹ * s)).hasDerivAt.scomp s
        ((hasDerivAt_id s).const_mul (2 * π)⁻¹)
      refine Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff 0)
        ((hasFDerivAt_fst.comp_hasDerivAt s hd).const_mul (2 * π))
        (hasFDerivAt_snd.comp_hasDerivAt s hd) ?_ (T.mfderiv_injective 0 _)
      by_contra hcon
      push Not at hcon
      refine hP.deriv_ne_zero ((2 * π)⁻¹ * s) (Prod.ext ?_ ?_)
      · simpa [h2] using hcon.1
      · simpa [h2] using hcon.2
    injective' := fun i j s t h => by
      obtain ⟨-, hw, k, hk⟩ := T.injective h
      have h1 : (P ((2 * π)⁻¹ * s)).1 = (P ((2 * π)⁻¹ * t)).1 + k :=
        mul_left_cancel₀ h2 (by linear_combination hk)
      obtain ⟨m, hm⟩ := hP.injective ((2 * π)⁻¹ * t) ((2 * π)⁻¹ * s) k
        (Prod.ext (by simpa using h1) (by simpa using hw))
      refine ⟨Subsingleton.elim i j, m, ?_⟩
      field_simp at hm
      linear_combination hm }, fun _ _ => rfl⟩

/-- Satellites of a framed knot are satellites of the knot with framing zero by the pattern that
turns as often as the framing says. -/
theorem twist_pattern {m : ℕ}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℤ}
    {Q : Fin m → ℝ → ℝ × ℂ} {S : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : Knot.IsSatelliteLink o K (fun _ => n) (fun _ => 0) Q S) :
    Knot.IsSatelliteLink o K 0 (fun _ => 0) (fun i s => Knot.Tube.twistMap n (Q i s)) S := by
  obtain ⟨hQ, hQ1, T, hf, ho, S', hS', hS⟩ := h
  refine ⟨fun i => (Knot.Tube.contDiff_twistMap n).comp (hQ i), fun i s => ?_,
    T.twist fun _ => -n, fun j => ?_, fun j => (Knot.Tube.twist_preserves_iff _).2 (ho j), S',
    fun i s => ?_, hS⟩
  · show ‖Complex.exp _ * (Q i s).2‖ < 1
    rw [norm_mul, Complex.norm_exp]
    simpa using hQ1 i s
  · have := (T.hasFraming_twist_iff (fun _ => -n) j n).2 (hf j)
    rwa [add_neg_cancel] at this
  · rw [hS']
    exact congrArg (T 0) (Knot.Tube.twistMap_neg_twistMap n (Q i s)).symm

/-- Every framed knot of the 3-sphere has satellites by a pattern of the open solid torus. -/
theorem exists_isSatelliteLink (hP : Canon.IsLoopPattern P) (hP1 : ∀ t, ‖(P t).2‖ < 1)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℤ) :
    ∃ S, Knot.IsSatelliteLink o K (fun _ => n) (fun _ => 0)
      (fun _ : Fin 1 => angularPattern P) S := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T₀⟩ := Knot.Tube.nonempty_sphere K
  obtain ⟨T, hz, ho, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation T₀ o
  obtain ⟨D, hD⟩ := exists_link hP (T.twist fun _ => n)
  refine ⟨D, fun _ => contDiff_angularPattern hP.contDiff, fun _ _ => hP1 _, T.twist fun _ => n,
    fun j => ?_, fun j => (Knot.Tube.twist_preserves_iff _).2 (ho j), D, hD, .refl _⟩
  have h := (T.hasFraming_twist_iff (fun _ => n) j 0).2
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hz j)
  rwa [zero_add] at h

/-- A knot of period `2π` and one of period one are isotopic after a change of the parameter of
either. -/
theorem isIsotopic_toPeriodOne_iff {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {M : Canon.Link} (e : Fin 1 ≃ Fin M.numComponents) :
    C.toPeriodOne.IsIsotopic M ↔ C.IsotopicB (Knot.Link.ofPeriodOne M e) := by
  have h : (Knot.Link.ofPeriodOne M e).toPeriodOne.IsIsotopic M :=
    Canon.Link.isIsotopic_of_curve_eq (Equiv.refl _) e fun i => funext fun t =>
      congrArg (M.curve (e i)) (inv_mul_cancel_left₀ (by positivity) t)
  rw [← Knot.Link.equivalent_iff_isotopic, ← Knot.Link.isIsotopic_toPeriodOne_iff_equivalent]
  exact ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩

/-- A pattern of the open solid torus has the same thin copies in a frame map as satellites of the
framed axis. -/
theorem isLoopModel_iff_of_norm_lt_one (hG : Canon.IsFrameMap G) {n : ℤ}
    (hn : (framedAxis hG).IsSelfLinkingNumber n) (hP : Canon.IsLoopPattern P)
    (hP1 : ∀ t, ‖(P t).2‖ < 1) {M : Canon.Link} :
    Canon.IsLoopModel G P M ↔ ∃ e : Fin 1 ≃ Fin M.numComponents,
      Knot.IsSatelliteLink (Manifold.sphereOrientation 3) (framedAxis hG).toLink.toSphere
        (fun _ => n) (fun _ => 0) (fun _ => angularPattern P)
        (Knot.Link.ofPeriodOne M e).toSphere := by
  have h2 : (2 * π) ≠ 0 := by positivity
  set K := (framedAxis hG).toLink
  set c : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => G x 0
  set A := Canon.frameField G
  set B : ℝ → EuclideanSpace ℝ (Fin 3) := fun x =>
    fderiv ℝ (Function.uncurry G) (x, 0) (0, Complex.I)
  have hKc : ∀ t, K 0 t = c ((2 * π)⁻¹ * t) := fun t => rfl
  have hdet : ∀ t, 0 < GaussLinking.det3 (Knot.coords3 (deriv (K 0) t))
      (Knot.coords3 (A ((2 * π)⁻¹ * t))) (Knot.coords3 (B ((2 * π)⁻¹ * t))) := fun t => by
    have h : 0 < Canon.GaussIntegral.triple (deriv c ((2 * π)⁻¹ * t)) (A ((2 * π)⁻¹ * t))
        (B ((2 * π)⁻¹ * t)) := by
      rw [hG.deriv_axis]
      exact hG.triple_pos _
    rw [Canon.GaussIntegral.triple_def] at h
    rw [show deriv (K 0) t = (2 * π)⁻¹ • deriv c ((2 * π)⁻¹ * t) from
      Knot.Link.deriv_curve_comp_const_mul c _ t]
    have := mul_pos (inv_pos.2 two_pi_pos) h
    simp only [GaussLinking.det3, Knot.coords3_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination this
  have hlk : ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K 0) (fun t => K 0 t + ε • A ((2 * π)⁻¹ * t)) = 4 * π * n := by
    obtain ⟨ε₀, hε₀, h⟩ := hn
    refine ⟨ε₀, hε₀, fun ε h0 h1 => ?_⟩
    obtain ⟨Q, hQ0, hQ1, hz⟩ := h ε h0 h1
    rw [← hz, ← Q.linkingIntegral_eq_four_pi_mul_linkingNumber zero_ne_one, hQ0, hQ1]
    rfl
  have hper : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)}, Function.Periodic f 1 →
      Function.Periodic (fun t => f ((2 * π)⁻¹ * t)) (2 * π) := fun {f} hf t => by
    simp only [mul_add]
    rw [inv_mul_cancel₀ h2]
    exact hf _
  obtain ⟨ε₀, hε₀, key⟩ := Knot.IsSatelliteLink.exists_frame_tube K
    ((hG.contDiff_fderiv_apply (0, 1)).comp (contDiff_const.mul contDiff_id))
    ((hG.contDiff_fderiv_apply (0, Complex.I)).comp (contDiff_const.mul contDiff_id))
    (hper (hG.periodic_fderiv_apply (0, 1))) (hper (hG.periodic_fderiv_apply (0, Complex.I)))
    hdet hlk
  -- the satellites are the thin copies
  have thin : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ S, Knot.IsSatelliteLink (Manifold.sphereOrientation 3)
      K.toSphere (fun _ => n) (fun _ => 0) (fun _ : Fin 1 => angularPattern P) S →
      ∃ C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, S.IsotopicB C.toSphere ∧
        ∀ t, C 0 (2 * π * t) = Canon.linFrame c A B (P t).1 (ε • (P t).2) := fun ε h0 h1 S hS => by
    obtain ⟨C, hC, hSC⟩ := key ε h0 h1 (twist_pattern hS) (.refl _)
    refine ⟨C, hSC, fun t => ?_⟩
    have hp : angularPattern P (2 * π * t) = (2 * π * (P t).1, (P t).2) := by
      rw [angularPattern, inv_mul_cancel_left₀ h2]
    have hθ : (Knot.Tube.twistMap n (angularPattern P (2 * π * t))).1 = 2 * π * (P t).1 :=
      congrArg Prod.fst hp
    rw [hC, Knot.Tube.twistMap_neg_twistMap, hθ, hKc, hp]
    simp only [Function.comp_apply, id_eq, inv_mul_cancel_left₀ h2, Canon.linFrame,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rfl
  rw [hG.iff_linFrame (Φ := fun G => Canon.IsLoopModel G P M)
    fun _ => Canon.isLoopModel_iff_of_family hP]
  constructor
  · intro h
    obtain ⟨S, hS⟩ := exists_isSatelliteLink hP hP1 (Manifold.sphereOrientation 3) K.toSphere n
    obtain ⟨ε, hε, h0, h1⟩ := (h.and (Ioc_mem_nhdsGT hε₀)).exists
    obtain ⟨C, hSC, hC⟩ := thin ε h0 h1 S hS
    have hM := hε C.toPeriodOne ⟨Equiv.refl _, funext fun t => hC t⟩
    obtain ⟨e, -⟩ := id hM
    obtain ⟨hQ, hQ1, T, hf, ho, S', hS', hSS'⟩ := hS
    exact ⟨e, hQ, hQ1, T, hf, ho, S', hS',
      (hSC.trans ((isIsotopic_toPeriodOne_iff e).1 hM).toSphere).symm.trans hSS'⟩
  · rintro ⟨e, h⟩
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε ⟨h0, h1⟩ L ⟨e', hL⟩
    obtain ⟨C, hSC, hC⟩ := thin ε h0 h1 _ h
    refine (Canon.Link.isIsotopic_of_curve_eq e' (Equiv.refl _) fun i => ?_).trans
      ((isIsotopic_toPeriodOne_iff e).2 (Knot.Link.isotopic_toSphere_iff.1 hSC).symm)
    rw [Subsingleton.elim i 0, hL]
    exact funext fun t => (hC t).symm

/-- A pattern and the same pattern shrunk towards the axis have the same thin copies. -/
theorem isLoopModel_thinLoop_iff {r : ℝ} (hr : 0 < r) {M : Canon.Link} :
    Canon.IsLoopModel G (Canon.thinLoop r P) M ↔ Canon.IsLoopModel G P M := by
  have ht (c : ℝ) (hc : 0 < c) : Tendsto (· * c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨(Continuous.tendsto' (by fun_prop) 0 0 (zero_mul c)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun x hx => mul_pos hx hc⟩
  have h (ε : ℝ) : Canon.thinLoop ε (Canon.thinLoop r P) = Canon.thinLoop (ε * r) P :=
    funext fun t => Prod.ext rfl (smul_smul ε r _)
  simp only [Canon.IsLoopModel, h]
  refine ⟨fun h' => ?_, fun h' => (ht r hr).eventually h'⟩
  simpa only [inv_mul_cancel_right₀ hr.ne'] using (ht r⁻¹ (inv_pos.2 hr)).eventually h'

/-- **Thin copies of a pattern are satellites.** Let the axis of a frame map, framed by the field
along which the real unit leaves it, have self-linking number `n`, and let the pattern shrunk by
`r` lie in the open solid torus. The thin copies of the pattern in this frame map are isotopic to
the link `M` exactly when `M` is a knot and, seen in the 3-sphere, the official satellite by the
shrunk pattern of the axis with framing `n`. -/
theorem isLoopModel_iff (hG : Canon.IsFrameMap G) {n : ℤ}
    (hn : (framedAxis hG).IsSelfLinkingNumber n) (hP : Canon.IsLoopPattern P) {r : ℝ} (hr : 0 < r)
    (hP1 : ∀ t, ‖r • (P t).2‖ < 1) {M : Canon.Link} :
    Canon.IsLoopModel G P M ↔ ∃ e : Fin 1 ≃ Fin M.numComponents,
      Knot.IsSatelliteLink (Manifold.sphereOrientation 3) (framedAxis hG).toLink.toSphere
        (fun _ => n) (fun _ => 0) (fun _ => angularPattern (Canon.thinLoop r P))
        (Knot.Link.ofPeriodOne M e).toSphere :=
  (isLoopModel_thinLoop_iff hr).symm.trans
    (isLoopModel_iff_of_norm_lt_one hG hn (hP.thinLoop hr.ne') hP1)

end Published2.Links.LoopModel
