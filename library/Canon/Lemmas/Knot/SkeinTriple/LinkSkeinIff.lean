/-
Skein triples of oriented links, through diagrams and in a ball of the 3-sphere.
-/
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Knot.SkeinTriple.LinkSkein
import Canon.Lemmas.Knot.SkeinTripleRealisation
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Skein triples through diagrams are skein triples in a ball

Three oriented links of the 3-sphere have diagrams that form a skein triple of diagrams
(`Diagram.IsLinkSkeinTriple`) exactly when they are equivalent to three links that are the same
outside a ball, in which they show a positive crossing, the negative crossing with the same shadow
and the smoothing that respects the orientations (`Knot.IsSkeinTriple`).

A positive crossing of a code is put in standard position over a link with this code.  The changed
crossing and the smoothing in the chart of the crossing give two further links, whose codes are
the other two codes of the skein triple of diagrams; and an oriented code determines its link.

## Main results

* `Knot.exists_isSkeinTriple_of_sign_eq_one`: a positive crossing of a code is the crossing of a
  skein triple in a ball, with the three codes of the skein triple of diagrams.
* `Diagram.isLinkSkeinTriple_iff`: skein triples through diagrams are skein triples in a ball.
-/

open scoped Manifold ContDiff Topology

open Set Diagram Skein Skein.KauffmanSphere

namespace Knot

/-- If a curve `g` runs, near the parameter `a`, with the speed `c` along the line through `p` with
the direction `v`, then its velocity at `a` is `v` divided by `c`. -/
private theorem smul_deriv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F}
    (hg : Differentiable ℝ g) {a c : ℝ} {p v : F}
    (h : ∀ t ∈ Icc (-3 : ℝ) 3, g (a + c * t) = p + t • v) : c • deriv g a = v := by
  have h1 : HasDerivAt (fun t : ℝ => a + c * t) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add a
  have h2 : HasDerivAt (fun t => g (a + c * t)) (c • deriv g (a + c * 0)) 0 :=
    (hg _).hasDerivAt.scomp 0 h1
  have h3 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  rw [mul_zero, add_zero] at h2
  refine h2.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds (show (-3 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 3 by norm_num)]
    with t ht
  exact h t ht

/-- The two strands of a positive crossing of a code in standard position are run through in the
directions of the two axes of the chart. -/
theorem pos_of_sign_eq_one {n : ℕ}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {P : PD}
    {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    (hD : D.IsProjectionOf K) (hm : P.IsMarking o D comp par) {c : P.Crossing}
    (hc : P.sign o c = 1) {q₀ : EuclideanSpace ℝ (Fin 3)} {ε η : ℝ} {i₁ i₂ : Fin n}
    {a₁ c₁ a₂ c₂ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hc₁ : 0 < c₁)
    (h₁ : ∀ t ∈ Icc (-3 : ℝ) 3, K i₁ (a₁ + c₁ * t) = boxChart q₀ ε η !₂[t, 0, hill t])
    (h₂ : ∀ t ∈ Icc (-3 : ℝ) 3, K i₂ (a₂ + c₂ * t) = boxChart q₀ ε η !₂[0, t, -hill t])
    (hx : D (comp (c, 0)) (par (c, 0)) = vertProj q₀) : 0 < c₂ := by
  have e₁ : ∀ t ∈ Icc (-3 : ℝ) 3, D i₁ (a₁ + c₁ * t) = vertProj q₀ + t • !₂[ε, 0] := by
    intro t ht
    rw [hD.1, h₁ t ht, vertProj_boxChart]
    ext k
    fin_cases k <;> simp [vertProj, mul_comm]
  have e₂ : ∀ t ∈ Icc (-3 : ℝ) 3, D i₂ (a₂ + c₂ * t) = vertProj q₀ + t • !₂[0, ε] := by
    intro t ht
    rw [hD.1, h₂ t ht, vertProj_boxChart]
    ext k
    fin_cases k <;> simp [vertProj, mul_comm]
  have h0 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have hD₁ : D i₁ a₁ = vertProj q₀ := by simpa using e₁ 0 h0
  have hD₂ : D i₂ a₂ = vertProj q₀ := by simpa using e₂ 0 h0
  have hz₁ : K i₁ a₁ 2 = q₀ 2 + η := by
    have h := h₁ 0 h0
    rw [mul_zero, add_zero] at h
    rw [h, boxChart_apply_two]
    simp [KauffmanSphere.hill_zero]
  have hz₂ : K i₂ a₂ 2 = q₀ 2 - η := by
    have h := h₂ 0 h0
    rw [mul_zero, add_zero] at h
    rw [h, boxChart_apply_two]
    simp [KauffmanSphere.hill_zero, sub_eq_add_neg]
  have hne : ¬ SameParam i₁ i₂ a₁ a₂ := by
    rintro ⟨rfl, k, hk⟩
    have hper : K i₁ a₁ = K i₁ a₂ := by
      rw [← ((K.periodic i₁).int_mul k) a₂]
      congr 1
      linarith
    rw [hper, hz₂] at hz₁
    linarith
  have hov : D.IsOver i₁ a₁ := (hD.2 i₁ i₂ a₁ a₂ (hD₁.trans hD₂.symm) hne).2 (by
    rw [hz₁, hz₂]
    linarith)
  have hd : ∀ i, Differentiable ℝ (D i) := fun i => (D.contDiff i).differentiable (by simp)
  have d₁ := smul_deriv_eq (hd i₁) e₁
  have d₂ := smul_deriv_eq (hd i₂) e₂
  have hdet : c₁ * c₂ * planeDet (deriv (D i₁) a₁) (deriv (D i₂) a₂) = ε * ε := by
    have h : planeDet (c₁ • deriv (D i₁) a₁) (c₂ • deriv (D i₂) a₂) = ε * ε := by
      rw [d₁, d₂]
      simp [planeDet]
    rw [← h]
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  have hpos : 0 < planeDet (deriv (D i₁) a₁) (deriv (D i₂) a₂) := by
    by_contra hcon
    have hw := D.localWrithe_of_over (hD₁.trans hD₂.symm) hne hov
    rw [if_neg hcon, hD₁, ← hx, hm.localWrithe_eq, hc] at hw
    norm_num at hw
  have h3 : 0 < c₁ * c₂ := by
    by_contra hcon
    nlinarith [mul_pos hε hε]
  exact (mul_pos_iff_of_pos_left hc₁).1 h3

/-- **A positive crossing of a code is the crossing of a skein triple in a ball.**  Let `(P, o)` be
a diagram of a link of `ℝ³` and let `c` be a positive crossing of `P`.  Then there is a skein
triple in a ball of `ℝ³` whose links have the diagrams `(P, o)`, the diagram with the crossing `c`
changed, and the diagram with the crossing `c` smoothed, with the directions of `(P, o)`. -/
theorem exists_isSkeinTriple_of_sign_eq_one {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {P : PD}
    {o : P.Orientation} (h : P.IsDiagramOf o L) {c : P.Crossing} (hc : P.sign o c = 1)
    {o' : (P.resolve c false).Orientation}
    (ho' : ∀ x, o'.out x = o.out (P.resolveDart c false x)) :
    ∃ (m : ℕ) (Kp Km : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (K0 : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Kp Km K0 ∧ P.IsDiagramOf o Kp ∧
      (P.crossingChange c).IsDiagramOf (o.crossingChange c) Km ∧
      (P.resolve c false).IsDiagramOf o' K0 := by
  obtain ⟨D, ⟨comp, par, hm⟩, hD⟩ := h
  obtain ⟨D', hc', hov', hm'⟩ := PD.IsMarking.exists_crossingChange hm c
  obtain ⟨K, Km, n₀, -, K0, -, D₁, q₀, ε, η, i₁, i₂, a₁, c₁, a₂, c₂, hε, hη, hc₁, -, h₁, h₂, hK,
    -, hproj, hout, hin, hD', hK0, -, hD₁, hm₁, hx, hcol⟩ :=
    exists_standard_cores hm hD c hc' hov'
  obtain ⟨δ, hT, hdir⟩ := exists_isSkeinTriple_of_standard_pos hε hη hc₁
    (pos_of_sign_eq_one hD₁ hm₁ hc hε hη hc₁ h₁ h₂ hx) h₁ h₂ hK hproj hout hin hK0
  obtain ⟨E, o₁, hE, ⟨comp', par', hZ⟩, hout'⟩ := exists_presents_resolve_of_column_of_tan hD₁ hm₁
    c hε hη hx hcol (Or.inl ⟨rfl, rfl⟩) ((Link.carrier_reorient K0 δ).trans hK0) hdir
  refine ⟨n₀, K, Km, K0.reorient δ, hT, ⟨D₁, ⟨comp, par, hm₁⟩, hD₁.isDiagramOf⟩,
    ⟨D', ⟨comp, par, hm'⟩, hD'⟩, E, ⟨comp', par', ?_⟩, hE.isDiagramOf⟩
  unfold PD.IsMarking at hZ ⊢
  rwa [show o'.out = o₁.out from funext fun x => (ho' x).trans (hout' x).symm]

end Knot

namespace Diagram

/-- **Skein triples through diagrams are skein triples in a ball.**  Three oriented links of the
3-sphere have oriented diagrams that form a skein triple of diagrams exactly when they are
equivalent to three links that are the same outside a ball, in which they show a positive
crossing, the negative crossing with the same shadow and the smoothing that respects the
orientations. -/
theorem isLinkSkeinTriple_iff {n m : ℕ}
    {Lp Lm : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} :
    IsLinkSkeinTriple Lp Lm L0 ↔
      ∃ (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        Kp.Equivalent Lp ∧ Km.Equivalent Lm ∧ K0.Equivalent L0 ∧
          Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 := by
  constructor
  · rintro ⟨⟨P, o⟩, -, -, ⟨c, hc, rfl, o', ho', rfl⟩, ⟨Jp, ip, dp⟩, ⟨Jm, im, dm⟩, ⟨J0, i0, d0⟩⟩
    have hstate : P.orientedState o c = false := P.orientedState_of_sign_eq_one o c hc
    change (P.resolve c (P.orientedState o c)).Orientation at o'
    change o.IsInduced c (P.orientedState o c) o' at ho'
    change (P.resolve c (P.orientedState o c)).IsDiagramOf o' J0 at d0
    generalize P.orientedState o c = β at hstate o' ho' d0
    subst hstate
    obtain ⟨m', Kp, Km, K0, hT, ep, em, e0⟩ :=
      Knot.exists_isSkeinTriple_of_sign_eq_one dp hc ho'.1
    obtain rfl : m = m' := d0.numComponents_eq.symm.trans e0.numComponents_eq
    exact ⟨Kp.toSphere, Km.toSphere, K0.toSphere,
      (Knot.Link.equivalent_toSphere_iff.2 (ep.equivalent dp)).trans ip.symm.equivalent,
      (Knot.Link.equivalent_toSphere_iff.2 (em.equivalent dm)).trans im.symm.equivalent,
      (Knot.Link.equivalent_toSphere_iff.2 (e0.equivalent d0)).trans i0.symm.equivalent,
      hT.toSphere⟩
  · rintro ⟨Kp, Km, K0, hp, hm, h0, hT⟩
    obtain ⟨P, M, Z, hPMZ, dp, dm, d0⟩ := hT.isLinkSkeinTriple
    exact ⟨P, M, Z, hPMZ, dp.of_equivalent hp, dm.of_equivalent hm, d0.of_equivalent h0⟩

end Diagram
