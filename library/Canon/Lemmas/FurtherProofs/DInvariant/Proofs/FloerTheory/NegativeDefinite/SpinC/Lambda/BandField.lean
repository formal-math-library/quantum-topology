import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Band
import Mathlib.Data.Rat.Star

/-!
# A field from `M` along a band

A field along a loop of the exterior, read from `M`, that turns alike against the values at the two
ends of a lift to spinors of the homotopy of glued data over the loop has at `M` the value of the
other end's primitive less the cocycle on the band less its turns against a lift over a disc of
`N`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.loopValue_band_field_eq`:
  the value. -/

open Module Set Function Metric AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass EulerVect
  PoleDegree Bundle

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC
  _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T1Space M] {D : TraceModel X M N}
  {P : Finset (ℝ × M)} {F : D.JoinData (P : Set (ℝ × M))}
  {hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}
  {l : C(Circle, M)} {hl : ∀ z, l z ∉ D.core}

/-- **The value at `M` of a field.**  The field `v` turns `k` times against either end of a lift
`Sb` of the homotopy over the band, and `m` times, changed to the frame of `N`, against a lift over
a disc there. -/
theorem loopValue_band_field_eq {ψ : singularCochain X ℚ 2}
    {η : singularCochain (pairOfFields oX g (gluedFields F hP)).Pairs ℚ 1}
    (h : IsPairPrimitive (pairOfFields oX g (gluedFields F hP)) ψ η)
    (hlow : D.lower.IsPositive oX) (hup : D.upper.IsPositive oX) (hlP : ∀ z σ, (σ, l z) ∉ P)
    {Sb : C(unitInterval × Circle, ℂ × ℂ)}
    (hSb : ∀ q, IsSpinor (F.joining (D.phase (D.band l hl q)) (l q.2)) (Sb q) ∧ Sb q ≠ 0)
    {v : C(Circle, ℝ × ℂ)} {k : ℤ}
    (hk₀ : Winds (fun θ => normal (Sb (0, Circle.exp θ)) (v (Circle.exp θ))) k)
    (hk₁ : Winds (fun θ => normal (Sb (1, Circle.exp θ)) (v (Circle.exp θ))) k)
    {jN : C(N, X)} {ξ : singularCochain N ℚ 1}
    (hξ : singularCoboundary ℚ N ℚ 1 ξ = singularCochainMap ℚ ℚ 2 jN ψ)
    {d : C(closedBall (0 : ℂ) 1, N)}
    (hdN : ∀ a, jN (d a) ∈ D.upper.domain ∧ D.upper.time (jN (d a)) = 0 ∧
      D.upper.base (jN (d a)) = d a)
    (htop : ∀ z, jN (d (discRim z)) = D.band l hl (1, z))
    (hout : ∀ a, jN (d a) ∉ (gluedFields F hP).points)
    {s : closedBall (0 : ℂ) 1 → ℂ × ℂ} (hs : Continuous s)
    (hsn : ∀ a, IsSpinor (F.upperMap (d a)) (s a) ∧ s a ≠ 0) {m : ℤ}
    (hm : Winds (fun θ => normal (s (discRim (Circle.exp θ)))
      (D.transfer (l (Circle.exp θ)) (v (Circle.exp θ)))) m)
    {C : singularChain (unitInterval × Circle) 2}
    (hC : singularChainBoundary _ 2 C =
      Finsupp.single (SingularSimplex.ofPath
        (loopPath ⟨fun z => ((1 : unitInterval), z), by fun_prop⟩)) 1 -
      Finsupp.single (SingularSimplex.ofPath
        (loopPath ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩)) 1)
    (z₀ : ℚ) :
    loopValue η ((D.lowerSection (pairOfFields oX g (gluedFields F hP)) (D.band l hl)
        (fun q => (band_spec q).1.1) (band_notMem F hP hlP)
          (v.comp ⟨Prod.snd, continuous_snd⟩)).comp
            ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩) - z₀ =
      loopValue ξ (d.comp discRim) - z₀ -
        Finsupp.linearCombination ℤ ψ (singularChainPush 2 (D.band l hl) C) - (m : ℚ) := by
  have hrot : Continuous fun a : ℂ × ℂ => spinorRotation a (0, 1) := by
    simp only [spinorRotation_apply]
    fun_prop
  set Y : C(unitInterval × Circle, ℝ × ℂ) :=
    ⟨fun q => spinorRotation (Sb q) (0, 1), hrot.comp Sb.continuous⟩ with hYdef
  set N₀ : unitInterval × Circle → ℝ := fun q =>
    (Complex.normSq (Sb q).1 + Complex.normSq (Sb q).2) ^ 2
  have hN₀ : ∀ q, 0 < N₀ q := fun q => pow_pos (normSq_add_pos (hSb q).2) 2
  have hnY : ∀ q, normal (Sb q) (Y q) = (N₀ q : ℂ) := fun q => by
    show normal (Sb q) (spinorRotation (Sb q) (0, 1)) = _
    rw [normal, spinorRotation_conj]
    simp [N₀, Complex.real_smul]
  have hread : ∀ q, D.lower.read (D.band l hl q)
      ((pairOfFields oX g (gluedFields F hP)).J (D.band l hl q) (D.T (D.band l hl q))) =
      F.joining (D.phase (D.band l hl q)) (l q.2) := fun q => by
    obtain ⟨⟨hlo, hu⟩, hbase, -⟩ := band_spec (D := D) (hl := hl) q
    rw [read_J_gluedFields_lower F hP hlo (band_notMem F hP hlP q), if_pos hu, hbase]
  have hY : ∀ q (r : ℝ), Y q ≠ r • F.joining (D.phase (D.band l hl q)) (l q.2) := fun q r e => by
    obtain ⟨h1, h2⟩ := (hSb q).1
    have hz : normal (Sb q) (F.joining (D.phase (D.band l hl q)) (l q.2)) = 0 := by
      rw [normal_eq]
      push_cast at h1 h2
      linear_combination (Sb q).1 * h2 - (Sb q).2 * h1
    have e' := congrArg (normal (Sb q)) e
    rw [hnY, normal_smul, hz, mul_zero] at e'
    exact (hN₀ q).ne' (by exact_mod_cast e')
  -- continuity along the rims
  have hT : ∀ σ : unitInterval, Continuous fun z : Circle =>
      (⟨D.band l hl (σ, z), D.T (D.band l hl (σ, z))⟩ : TangentBundle (𝓡∂ 4) X) := fun σ =>
    D.continuousOn_T.comp_continuous
      ((D.band l hl).continuous.comp (continuous_const.prodMk continuous_id)) fun z =>
        ne_centre (band_spec (σ, z)).1.1
  have hpush : ∀ (σ : unitInterval) {f : Circle → ℝ × ℂ}, Continuous f →
      Continuous fun z : Circle =>
      (⟨D.band l hl (σ, z), D.lower.push (D.band l hl (σ, z)) (f z)⟩ :
        TangentBundle (𝓡∂ 4) X) := fun σ {f} hf =>
    D.lower.continuousOn_push.comp_continuous
      (f := fun z : Circle => (D.band l hl (σ, z), f z))
      (((D.band l hl).continuous.comp (continuous_const.prodMk continuous_id)).prodMk hf)
      fun z => ⟨(band_spec (σ, z)).1.1, mem_univ _⟩
  have hli : ∀ q, LinearIndependent ℝ ![D.T (D.band l hl q),
      (pairOfFields oX g (gluedFields F hP)).J (D.band l hl q) (D.T (D.band l hl q)),
      D.lower.push (D.band l hl q) (Y q),
      (pairOfFields oX g (gluedFields F hP)).J (D.band l hl q)
        (D.lower.push (D.band l hl q) (Y q))] :=
      fun q => by
    have hlo := (band_spec (D := D) (hl := hl) q).1.1
    refine linearIndependent_of_normal_ne_zero hlo (band_notMem F hP hlP q)
      (D.T_ne_zero _ (ne_centre hlo)) (s := Sb q) (by rw [hread]; exact (hSb q).1) ?_
    rw [D.lower.read_push _ hlo, hnY]
    exact_mod_cast (hN₀ q).ne'
  have hYσ : ∀ σ : unitInterval, Continuous fun z : Circle => Y (σ, z) := fun σ =>
    Y.continuous.comp (continuous_const.prodMk continuous_id)
  -- the lower reading
  have hlowturn : ∀ σ : unitInterval,
      Winds (fun θ => normal (Sb (σ, Circle.exp θ)) (v (Circle.exp θ))) k →
      loopValue η (pairSection (pairOfFields oX g (gluedFields F hP))
          (p := fun z => D.band l hl (σ, z))
          (u := fun z => D.T (D.band l hl (σ, z)))
          (w := fun z => D.lower.push (D.band l hl (σ, z)) (v z)) (hT σ) (hpush σ v.continuous)
            fun z => band_notMem F hP hlP _) -
        loopValue η (pairSection (pairOfFields oX g (gluedFields F hP))
          (p := fun z => D.band l hl (σ, z))
          (u := fun z => D.T (D.band l hl (σ, z)))
          (w := fun z => D.lower.push (D.band l hl (σ, z)) (Y (σ, z))) (hT σ) (hpush σ (hYσ σ))
            fun z => band_notMem F hP hlP _) = -(k : ℚ) := fun σ hk => by
    have hc : Continuous fun θ : ℝ => Sb (σ, Circle.exp θ) :=
      Sb.continuous.comp (continuous_const.prodMk Circle.exp.continuous)
    have hN : Continuous fun θ : ℝ => N₀ (σ, Circle.exp θ) := by
      simp only [N₀, Complex.normSq_apply]
      fun_prop
    have h0 : Winds (fun θ => normal (Sb (σ, Circle.exp θ))
        (D.lower.read (D.band l hl (σ, Circle.exp θ))
          (D.lower.push (D.band l hl (σ, Circle.exp θ)) (Y (σ, Circle.exp θ))))) 0 := by
      refine ⟨fun θ => (Real.log (N₀ (σ, Circle.exp θ)) : ℂ),
        Complex.continuous_ofReal.comp (hN.log fun θ => (hN₀ _).ne'), fun θ => ?_, ?_⟩
      · simp only []
        rw [D.lower.read_push _ (band_spec _).1.1, hnY, ← Complex.ofReal_exp,
          Real.exp_log (hN₀ _)]
      · simp
    have hv : Winds (fun θ => normal (Sb (σ, Circle.exp θ))
        (D.lower.read (D.band l hl (σ, Circle.exp θ))
          (D.lower.push (D.band l hl (σ, Circle.exp θ)) (v (Circle.exp θ))))) k := by
      refine (funext fun θ => ?_ : _ = fun θ => normal (Sb (σ, Circle.exp θ)) _) ▸ hk
      rw [D.lower.read_push _ (band_spec _).1.1]
    have e := h.loopValue_sub_eq_turns hlow (p := fun z => D.band l hl (σ, z))
      (fun z => (band_spec (σ, z)).1.1) (fun z => band_notMem F hP hlP _) (hT σ)
      (u := fun z => D.lower.push (D.band l hl (σ, z)) (Y (σ, z)))
      (w := fun z => D.lower.push (D.band l hl (σ, z)) (v z)) (hpush σ (hYσ σ))
      (hpush σ v.continuous) (fun z => hli (σ, z)) hc
      (fun θ => by simp only [Circle.periodic_exp θ])
      (fun θ => by rw [hread]; exact hSb _) h0 hv
    refine e.trans ?_
    push_cast
    ring
  -- the reading from `N`
  set sr : ℝ → ℂ × ℂ := fun θ => s (discRim (Circle.exp θ)) with hsr
  have hsrc : Continuous sr := hs.comp (discRim.continuous.comp Circle.exp.continuous)
  have hsrp : Periodic sr (2 * π) := fun θ => by simp only [hsr, Circle.periodic_exp θ]
  have hreadN : ∀ z, D.upper.read (D.band l hl (1, z))
      ((pairOfFields oX g (gluedFields F hP)).J (D.band l hl (1, z)) (D.T (D.band l hl (1, z)))) =
      F.upperMap (d (discRim z)) := fun z => by
    rw [read_J_gluedFields_upper F hP (band_spec (1, z)).1.2 (fun _ => ?_)
      (band_notMem F hP hlP _)]
    · rw [← htop, (hdN _).2.2]
    · rw [(band_spec (1, z)).2.2]
      norm_num
  have hupread : ∀ z (u : ℝ × ℂ), D.upper.read (D.band l hl (1, z))
      (D.lower.push (D.band l hl (1, z)) u) = D.transfer (l z) u := fun z u => by
    obtain ⟨⟨hlo, hu⟩, hb, -⟩ := band_spec (D := D) (hl := hl) (1, z)
    rw [D.read_eq _ ⟨hlo, hu⟩, D.lower.read_push _ hlo, hb]
  obtain ⟨mY, hmY⟩ : ∃ mY, Winds (fun θ => normal (sr θ)
      (D.transfer (l (Circle.exp θ)) (Y (1, Circle.exp θ)))) mY := by
    refine exists_winds ?_ (fun θ => ?_) fun θ => ?_
    · exact Continuous.comp' (f := fun θ : ℝ => (sr θ,
          D.transfer (l (Circle.exp θ)) (Y (1, Circle.exp θ))))
        (g := fun q : (ℂ × ℂ) × (ℝ × ℂ) => normal q.1 q.2) continuous_normal
        (hsrc.prodMk (((D.continuousOn_transfer.comp_continuous l.continuous hl).comp
          Circle.exp.continuous).clm_apply ((hYσ 1).comp Circle.exp.continuous)))
    · have hlo := (band_spec (D := D) (hl := hl) (1, Circle.exp θ)).1
      rw [← hupread]
      refine normal_ne_zero (F.upperMap_ne_zero _) (hsn _).1 (hsn _).2 fun r e => ?_
      rw [← hreadN, ← map_smul, D.read_eq _ hlo, D.read_eq _ hlo] at e
      have hli' := hli (1, Circle.exp θ)
      obtain ⟨c, hc⟩ := D.upper.exists_eq_add _ hlo.2
        (D.lower.push (D.band l hl (1, Circle.exp θ)) (Y (1, Circle.exp θ)) -
          r • (pairOfFields oX g (gluedFields F hP)).J (D.band l hl (1, Circle.exp θ))
            (D.T (D.band l hl (1, Circle.exp θ))))
      rw [map_sub, D.read_eq _ hlo, D.read_eq _ hlo, e, sub_self, map_zero, zero_add] at hc
      have h4 := Fintype.linearIndependent_iff.1 hli' ![-c, -r, 1, 0]
        (by simp only [Fin.sum_univ_four, Matrix.cons_val]; linear_combination (norm := module) hc)
        2
      exact one_ne_zero (show (1 : ℝ) = 0 from h4)
    · simp only [hsrp θ, Circle.periodic_exp θ]
  have hY' : Winds (fun θ => normal (sr θ) (D.upper.read (D.band l hl (1, Circle.exp θ))
      (D.lower.push (D.band l hl (1, Circle.exp θ)) (Y (1, Circle.exp θ))))) mY := by
    simpa only [hupread] using hmY
  have hv' : Winds (fun θ => normal (sr θ) (D.upper.read (D.band l hl (1, Circle.exp θ))
      (D.lower.push (D.band l hl (1, Circle.exp θ)) (v (Circle.exp θ))))) m := by
    simpa only [hupread] using hm
  have eN := h.loopValue_sub_eq_turns hup (p := fun z => D.band l hl (1, z))
    (fun z => (band_spec (1, z)).1.2) (fun z => band_notMem F hP hlP _) (hT 1)
    (u := fun z => D.lower.push (D.band l hl (1, z)) (Y (1, z)))
    (w := fun z => D.lower.push (D.band l hl (1, z)) (v z)) (hpush 1 (hYσ 1))
    (hpush 1 v.continuous) (fun z => hli (1, z)) hsrc hsrp
    (fun θ => by rw [hreadN]; exact hsn _) hY' hv'
  have e1 := hlowturn 1 hk₁
  have e0 := hlowturn 0 hk₀
  have hmk : -(k : ℚ) = (mY : ℚ) - m := e1.symm.trans eN
  have hb := loopValue_band_eq h hup hlP hY hξ hdN htop hout hs hsn hmY hC z₀
  change loopValue η _ - loopValue η ((D.lowerSection (pairOfFields oX g (gluedFields F hP))
    (D.band l hl)
    (fun q => (band_spec q).1.1) (band_notMem F hP hlP) Y).comp
      ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩) = _ at e0
  change loopValue η ((D.lowerSection (pairOfFields oX g (gluedFields F hP)) (D.band l hl)
    (fun q => (band_spec q).1.1)
    (band_notMem F hP hlP) (v.comp ⟨Prod.snd, continuous_snd⟩)).comp
      ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩) - _ = _ at e0
  linarith

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

end
