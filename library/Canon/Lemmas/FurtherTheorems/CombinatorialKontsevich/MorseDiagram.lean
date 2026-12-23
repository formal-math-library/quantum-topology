/-
A Morse link has a diagram with half as many maxima as critical points.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.Kontsevich.Invariance.PictureFamilyOfKnots
import Canon.Lemmas.Kontsevich.Link.MorseStep
import Canon.Lemmas.FurtherTheorems.CombinatorialKontsevich.Maxima
import Canon.Lemmas.Tangle.ClosedLinkIsotopy
import Canon.Lemmas.Tangle.MorseBridge
import Canon.Lemmas.Tangle.MorseFamily

/-!
# Diagrams of Morse links

A Morse link becomes general with respect to the height and the plane by an arbitrarily short
motion, and a short motion keeps the number of critical points on every component.  So the link
has a diagram with half as many maxima as the link has critical points.

* `FurtherTheorems.CombinatorialKontsevich.exists_presents_of_isMorse`.
-/

open Set Filter Topology TangleB Kontsevich
open scoped Manifold ContDiff

namespace FurtherTheorems.CombinatorialKontsevich

variable {k : ℕ}

/-- **The diagram of a Morse link.** A Morse link, framed by the self-writhes, is presented by a
diagram that has on every component half as many maxima as the link has critical points. -/
theorem exists_presents_of_isMorse {L : Link3 k} (hL : L.IsMorse) :
    ∃ D : ParenthesizedDiagram k, D.Presents ⟨L, D.selfWrithe⟩ ∧
      ∀ c, numCritical L c = 2 * D.numMaxima c := by
  obtain ⟨T₀, A, B, C, -, hT₀, hiso⟩ := exists_boxTangle L
  have hv : T₀.HasVerticalEnds := fun i => i.elim0
  obtain ⟨F, hF, hE, hF0, hF1, η, ζ, hcol⟩ :=
    exists_isCollared_family (isSmoothFamily_const T₀) (hasFixedEnds_const T₀) hv hv
  obtain ⟨G, hG, -, hG0, -, -, hgen⟩ := exists_generic_heights_family hF hE hcol
    (fun u hu => (hF0 u hu).trans (hF0 0 le_rfl).symm)
    (fun u hu => (hF1 u hu).trans (hF1 1 le_rfl).symm)
  have hG0' : G 0 = T₀ := hG0.trans (hF0 0 le_rfl)
  have hN : LinkInvariance.IsSmoothFamily fun u => circleLink3 (G u) := fun i =>
    ofBoxSpace.contDiff.comp
      ((hG.2.2.2 i).comp (contDiff_fst.prodMk (contDiff_snd.div_const (2 * Real.pi))))
  -- at the time zero only the level of the height is new
  have hheight : ∀ i, deriv ((circleLink3 (G 0)).height i) = deriv (L.height i) := fun i => by
    rw [show (circleLink3 (G 0)).height i = fun t => L.height i t + B from funext fun t => by
      show circleLink3 (G 0) i t 2 = _
      rw [circleLink3_apply, ofBoxSpace_apply, hG0', hT₀, mul_div_cancel₀ _ Real.two_pi_pos.ne']
      rfl]
    exact funext fun t => deriv_add_const _
  have hM0 : (circleLink3 (G 0)).IsMorse := fun i t ht => by
    rw [hheight] at ht ⊢
    exact hL i t ht
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i, ((circleLink3 (G u)).component i).IsMorse ∧
      numCritical (circleLink3 (G u)) i = numCritical L i := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨P, ε, hε, -, -, hP⟩ := Invariance.exists_pictureFamily_presentsOn (hN.component i)
      (LinkInvariance.isMorse_component hM0 i)
    refine eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) fun u hu =>
      ⟨(hP u hu).1, ?_⟩
    have h0 := (hP 0 ⟨by linarith, by linarith⟩).2
    have hc : numCritical (circleLink3 (G 0)) i = numCritical L i := by
      unfold numCritical
      rw [hheight]
    exact (hP u hu).2.trans (h0.symm.trans hc)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
  obtain ⟨u, hu, hM⟩ := exists_isMorseAt_mem_Ioo hG (lt_min hδ one_pos)
    fun v hv => hgen v ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩
  obtain ⟨w, hw⟩ := IsMorseAt.exists_isMorseWord (G := G) hM fun i => i.elim0
  obtain ⟨D, hD⟩ := ParenthesizedDiagram.exists_draws hw
  have hu' := hball (y := u) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact hu.2.trans_le (min_le_left _ _))
  refine ⟨D, ⟨fun _ => rfl, G u, circleLink3 (G u), hD, fun c t => ofBoxSpace_apply _, ?_⟩,
    fun c => (hu' c).2.symm.trans (numCritical_circleLink3 hD (fun i t => (hu' i).1 0 t) c)⟩
  have e : T₀.circleLink.IsotopicB (G u).circleLink := by
    have h := IsSmoothFamily.isotopic_circleLink
      (hG.comp (contDiff_id.mul (contDiff_const (c := u))))
    simpa [hG0'] using h
  exact hiso.symm.trans (e.map ofBoxSpace ofBoxSpace.contDiff.contMDiff ofBoxSpace_injective
    fun x => by
      rw [mfderiv_eq_fderiv, ofBoxSpace.fderiv]
      exact ofBoxSpace_injective)

end FurtherTheorems.CombinatorialKontsevich
