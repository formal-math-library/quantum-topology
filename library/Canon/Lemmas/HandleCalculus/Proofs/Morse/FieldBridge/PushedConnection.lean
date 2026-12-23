/-
Connections into a zero whose stable set has been pushed.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Connection
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.CriticalValues
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Push

/-!
# Connections after a push

A change of all members of a family above a height does not alter the connections below it.  When
it pushes the stable set of one centre by an offset, a connection into that centre is a time and
a direction at which the invariant of the orbits out of the lower centre is the offset, and it is
transverse if this invariant has bijective derivative there.

## Main definitions

* `HandleCalculus.Cerf.connectionValue ψ cl e τ`: the invariant in the chart `e` at the time `τ`.

## Main results

* `HandleCalculus.Cerf.IsOrderedFamily.isTransverseConnection_of_low`: below the change;
* `HandleCalculus.Cerf.IsOrderedFamily.exists_pushed_value`: into the pushed centre.
-/

noncomputable section

open Set Filter Function Real Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The tube invariant, in the chart `e`, of the orbits out of the second circle of the box `cl`
at the time `τ`. -/
def connectionValue (ψ : ℝ → ℝ → M → M) (cl : ℂ × ℂ → M)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (τ : ℝ) (q : ℝ × ℝ) : Offset :=
  coordProj _ (tubeInvariant 2 (e (ψ q.1 τ (cl (0, (Circle.exp q.2 : ℂ))))))

/-- The first two coordinates are the first complex number. -/
theorem norm_stablePart_boxCoords (q : ℂ × ℂ) : ‖stablePart 2 (boxCoords q)‖ = ‖q.1‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
    Complex.sq_norm, Complex.normSq_apply]
  simp [boxCoords, Canon.saddleEquiv_apply, sq]

/-- The last two coordinates are the second complex number. -/
theorem unstablePart_boxCoords (q : ℂ × ℂ) :
    unstablePart 2 (boxCoords q) = boxCoords (0, q.2) := by
  ext l
  fin_cases l <;> simp [boxCoords, Canon.saddleEquiv_apply]

variable [T2Space M] {g : M → ℝ}

/-- An orbit piece below the height above which two fields differ is one of both. -/
theorem flow_eq_of_low {W W' : M → EuclideanSpace ℝ (Fin 4)} {φ φ' : ℝ → M → M}
    (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (hW' : IsPseudoGradient g W') (hφ : IsFlowOf φ W)
    (hW : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 4) M))
    (hφ' : IsFlowOf φ' W') {m : ℝ} (heq : ∀ x, g x ≤ m → W x = W' x) {x : M} (hx : g x < m)
    {t : ℝ} (ht : g (φ' t x) < m) : φ t x = φ' t x := by
  have key : ∀ z, g z < m → ∀ w ≤ (0 : ℝ), φ w z = φ' w z := fun z hz w hw => by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g (φ' ε z) < m :=
      ((hg.continuous.comp (hφ'.continuous.comp (continuous_id.prodMk
        continuous_const))).tendsto' 0 _ (by simp [hφ'.map_zero])).mono_left
        nhdsWithin_le_nhds (eventually_lt_nhds hz)
    obtain ⟨ε, hε0, hε⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact hφ'.eqOn_of_forall_eq hφ hW (a := w - 1) (b := ε) ⟨by linarith, hε0⟩
      (fun s hs => heq _ ((hW'.monotone_height hφ' hg z hs.2.le).trans hε.le))
      ⟨by linarith, lt_of_le_of_lt hw hε0⟩
  rcases le_total t 0 with h | h
  · exact key x hx t h
  · have h1 : φ (-t) (φ' t x) = x := by rw [key _ ht _ (neg_nonpos.2 h), hφ'.neg_apply]
    nth_rw 1 [← h1]
    rw [← hφ.map_add, add_neg_cancel, hφ.map_zero]

namespace IsOrderedFamily

variable {a b : ℝ} {m : ℕ} {W W' : ℝ → M → EuclideanSpace ℝ (Fin 4)} {ψ ψ' : ℝ → ℝ → M → M}
  {c : Fin m → ℂ × ℂ → M} (F : IsOrderedFamily g a b W ψ c)
  (F' : IsOrderedFamily g a b W' ψ' c) {h₀ : ℝ}
include F

variable [CompactSpace M]

/-- The orbits out of a second circle are smooth in parameter and angle. -/
theorem contMDiffAt_orbit (l : Fin m) (t : ℝ) (p : ℝ × ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 4) ∞
      (fun q : ℝ × ℝ => ψ q.1 t (c l (0, (Circle.exp q.2 : ℂ)))) p := by
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((0 : ℂ), (Circle.exp q.2 : ℂ)) := by
    simp only [Circle.coe_exp]
    exact contDiff_const.prodMk
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  exact ((F.smooth.contMDiff_flow F.isFlow).contMDiffAt).comp p
    (f := fun q : ℝ × ℝ => (q.1, t, c l (0, (Circle.exp q.2 : ℂ))))
    (contDiff_fst.contMDiff.contMDiffAt.prodMk (contMDiffAt_const.prodMk
      ((((F.isFlowBox p.1 l).isLocalDiffeomorphAt _
        (show ((0 : ℂ), (Circle.exp p.2 : ℂ)) ∈ boxDomain from ⟨by simp, by simp⟩)).contMDiffAt
          ).comp p hin.contMDiff.contMDiffAt)))


omit [CompactSpace M] [T2Space M] in
/-- The height along a connection stays below its end. -/
theorem height_le_of_isConnection {u : ℝ} {l k : Fin m} {e : ℂ}
    (h : IsConnection (ψ u) (c l) (c k) e) (t : ℝ) : g (ψ u t (c l (0, e))) ≤ g (c k 0) :=
  ((F.pseudo u).monotone_height (F.isFlow u) F.isMorse.1 _).ge_of_tendsto
    ((F.isMorse.1.continuous.tendsto _).comp h.2) t

include F'

omit [CompactSpace M] in
/-- A change above the end of a connection keeps it. -/
theorem isConnection_of_low (hW : ∀ u x, g x ≤ h₀ → W' u x = W u x) {u : ℝ} {l k : Fin m}
    {e : ℂ} (hk : g (c k 0) < h₀) (h : IsConnection (ψ u) (c l) (c k) e) :
    IsConnection (ψ' u) (c l) (c k) e := by
  refine ⟨h.1, h.2.congr fun t => ?_⟩
  have h0 := F.height_le_of_isConnection h 0
  rw [(F.isFlow u).map_zero] at h0
  exact (flow_eq_of_low F.isMorse.1 (F.pseudo u) (F'.isFlow u) (F'.smooth.contMDiff_field u)
    (F.isFlow u) (hW u) (h0.trans_lt hk) ((F.height_le_of_isConnection h t).trans_lt hk)).symm

/-- A change above the end of a connection keeps its transversality. -/
theorem isTransverseConnection_of_low (hW : ∀ u x, g x ≤ h₀ → W' u x = W u x) {u θ : ℝ}
    {l k : Fin m} (hk : g (c k 0) < h₀)
    (h : IsConnection (ψ u) (c l) (c k) (Circle.exp θ : ℂ))
    (htr : IsTransverseConnection ψ (c l) (c k) (u, θ)) :
    IsTransverseConnection ψ' (c l) (c k) (u, θ) := by
  obtain ⟨t, γ, hγ, hγd, hγ0, hev, hbij⟩ := htr
  refine ⟨t, γ, hγ, hγd, hγ0, ?_, hbij⟩
  have hlow : ∀ s, ∀ᶠ q in 𝓝 (u, θ), g (ψ q.1 s (c l (0, (Circle.exp q.2 : ℂ)))) < h₀ := fun s =>
    (F.isMorse.1.continuous.continuousAt.comp (F.contMDiffAt_orbit l s (u, θ)).continuousAt
      ).eventually (eventually_lt_nhds ((F.height_le_of_isConnection h s).trans_lt hk))
  filter_upwards [hev, hlow 0, hlow t] with q hq h0 ht
  rw [(F.isFlow q.1).map_zero] at h0
  rw [hq, flow_eq_of_low F.isMorse.1 (F.pseudo q.1) (F'.isFlow q.1)
    (F'.smooth.contMDiff_field q.1) (F.isFlow q.1) (hW q.1) h0 ht]

/-- A connection into a pushed centre gives a value of the invariant at a rational time, and is
transverse if the derivative is bijective there. -/
theorem exists_pushed_value {k l : Fin m}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {r ρ : ℝ} (hr : 0 < r)
    (hrt : coordBox r ⊆ e.target) (hρ : 0 < ρ)
    (hck : ∀ q, c k q = e.symm (boxCoords ((ρ / 2) • q)))
    (hc : ∀ u, IsLinearChart (W u) (c k 0) 2 e) (hW : ∀ u x, g x ≤ h₀ → W' u x = W u x)
    {β : Offset}
    (hin : ∀ u x, x ≠ c k 0 → Tendsto (fun t => ψ' u t x) atTop (𝓝 (c k 0)) →
      ∃ T y, y ∈ coordBox (r / 2) ∧ ‖stablePart 2 y‖ = r / 4 ∧
        coordProj _ (tubeInvariant 2 y) = β ∧ ψ' u T x = e.symm y ∧ g (e.symm y) < h₀)
    (hshift : ∃ T₀, ∀ T ≥ T₀, ∀ y₀, ‖stablePart 2 y₀‖ = r / 4 →
      coordProj _ (tubeInvariant 2 y₀) = β → ∀ᶠ y in 𝓝 y₀, ∀ u, ∃ y' ∈ coordBox r,
        ψ' u T (e.symm y) = e.symm y' ∧ stablePart 2 y' = exp (-T) • stablePart 2 y ∧
        tubeInvariant 2 y' = tubeInvariant 2 y - coordIncl _ β)
    {u θ : ℝ} (hl : g (c l (0, (Circle.exp θ : ℂ))) < h₀)
    (h : IsConnection (ψ' u) (c l) (c k) (Circle.exp θ : ℂ)) :
    ∃ τ : ℚ, DifferentiableAt ℝ (connectionValue ψ (c l) e τ) (u, θ) ∧
      connectionValue ψ (c l) e τ (u, θ) = β ∧
      (Bijective (fderiv ℝ (connectionValue ψ (c l) e τ) (u, θ)) →
        IsTransverseConnection ψ' (c l) (c k) (u, θ)) := by
  set p : ℝ × ℝ := (u, θ) with hp_def
  set x : ℝ × ℝ → M := fun q => c l (0, (Circle.exp q.2 : ℂ))
  have hxk : x p ≠ c k 0 := fun he => F'.not_critical_snd l h.1 (by
    rw [show c l (0, (Circle.exp θ : ℂ)) = c k 0 from he]; exact F'.critical k)
  obtain ⟨T, y₀, hy₀, hys, hyβ, hT, hym⟩ := hin u (x p) hxk h.2
  have hy₀r : y₀ ∈ coordBox r := fun i => (hy₀ i).trans (by linarith)
  have hGT : ψ u T (x p) = e.symm y₀ := by
    rw [← hT]
    exact flow_eq_of_low F.isMorse.1 (F'.pseudo u) (F.isFlow u) (F.smooth.contMDiff_field u)
      (F'.isFlow u) (fun x hx => (hW u x hx).symm) hl (by rw [hT]; exact hym)
  have hsrc : ψ u T (x p) ∈ e.source := by rw [hGT]; exact e.map_target (hrt hy₀r)
  have hea := (hc u).mem_atlas
  set y : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q => e (ψ q.1 T (x q))
  have hyp : y p = y₀ := by
    show e (ψ u T (x p)) = y₀
    rw [hGT, e.right_inv (hrt hy₀r)]
  have hyc : ContDiffAt ℝ ∞ y p := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_of_mem_maximalAtlas hea hsrc).comp p (F.contMDiffAt_orbit l T p))
  have hys0 : stablePart 2 y₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hys]; positivity)
  have hyt : Tendsto y (𝓝 p) (𝓝 y₀) := hyp ▸ hyc.continuousAt.tendsto
  set V : ℝ × ℝ → Offset := fun q => coordProj _ (tubeInvariant 2 (y q))
  have hV : DifferentiableAt ℝ V p := by
    have h1 : ContDiffAt ℝ ∞ (fun q => tubeInvariant 2 (y q)) p :=
      ContDiffAt.comp (g := tubeInvariant 2) p (contDiffAt_tubeInvariant (by rw [hyp]; exact hys0))
        hyc
    exact (ContDiffAt.comp (g := coordProj fun l : Fin 4 => 2 ≤ (l : ℕ)) p
      (ContinuousLinearMap.contDiff _).contDiffAt h1).differentiableAt (by simp)
  have hVp : V p = β := by
    show coordProj _ (tubeInvariant 2 (y p)) = β
    rw [hyp, hyβ]
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_rat_btwn (show T - log 2 < T + log 2 by
    linarith [log_pos one_lt_two])
  have hbox : ∀ i, |y₀ i| < r ∧ |linFlow 2 ((τ : ℝ) - T) y₀ i| < r := fun i => by
    have h1 := hy₀ i
    refine ⟨by linarith, ?_⟩
    rw [linFlow_apply, abs_mul, abs_exp]
    have h2 : exp (morseSign 2 i * ((τ : ℝ) - T)) < 2 := by
      rw [← exp_log two_pos]
      refine exp_lt_exp.2 ?_
      rcases morseSign_eq_or 2 i with h | h <;> rw [h] <;> linarith
    nlinarith [abs_nonneg (y₀ i), exp_pos (morseSign 2 i * ((τ : ℝ) - T))]
  have hVτ : connectionValue ψ (c l) e τ =ᶠ[𝓝 p] V := by
    have h1 : ∀ᶠ z in 𝓝 y₀, ∀ i, |z i| < r ∧ |linFlow 2 ((τ : ℝ) - T) z i| < r :=
      eventually_all.2 fun i =>
        (((PiLp.continuous_apply 2 _ i).abs.tendsto y₀).eventually
          (eventually_lt_nhds (hbox i).1)).and
          ((((PiLp.continuous_apply 2 _ i).comp ((contDiff_linFlow (i := 2)).continuous.comp
            (continuous_const.prodMk continuous_id))).abs.tendsto y₀).eventually
            (eventually_lt_nhds (hbox i).2))
    have h2 : ∀ᶠ q in 𝓝 p, ψ q.1 T (x q) ∈ e.source :=
      (F.contMDiffAt_orbit l T p).continuousAt.eventually (e.open_source.mem_nhds hsrc)
    filter_upwards [hyt.eventually h1, h2] with q hq hq'
    have h3 := (hc q.1).flow_eq (F.isFlow q.1) (F.smooth.contMDiff_field q.1) hrt hq'
      (t := (τ : ℝ) - T) (fun i => (hq i).1.le) (fun i => (hq i).2.le)
    rw [← (F.isFlow q.1).map_add, sub_add_cancel] at h3
    show coordProj _ (tubeInvariant 2 (e (ψ q.1 τ (x q)))) = V q
    rw [h3, e.right_inv (hrt fun i => (hq i).2.le), tubeInvariant_linFlow]
  refine ⟨τ, hVτ.differentiableAt_iff.2 hV, hVτ.self_of_nhds.trans hVp, fun hbij => ?_⟩
  rw [hVτ.fderiv_eq] at hbij
  obtain ⟨T₀, hT₀⟩ := hshift
  obtain ⟨S, hS, hSρ⟩ : ∃ S, T₀ ≤ S ∧ exp (-S) * r ≤ ρ := by
    refine ⟨max T₀ (log (r / ρ)), le_max_left _ _, ?_⟩
    have h1 : r / ρ ≤ exp (max T₀ (log (r / ρ))) := by
      rw [← exp_log (div_pos hr hρ)]
      exact exp_le_exp.2 (by rw [exp_log (div_pos hr hρ)]; exact le_max_right _ _)
    rw [div_le_iff₀ hρ] at h1
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    exact h1
  have hsh := hT₀ S hS y₀ hys hyβ
  have hlow : ∀ s, g (ψ u s (x p)) < h₀ → ∀ᶠ q in 𝓝 p, g (ψ q.1 s (x q)) < h₀ := fun s hs =>
    (F.isMorse.1.continuous.continuousAt.comp (F.contMDiffAt_orbit l s p).continuousAt
      ).eventually (eventually_lt_nhds hs)
  set z : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q => e (ψ' q.1 (S + T) (x q))
  have hev : ∀ᶠ q in 𝓝 p, z q ∈ coordBox r ∧ ψ' q.1 (S + T) (x q) = e.symm (z q) ∧
      stablePart 2 (z q) = exp (-S) • stablePart 2 (y q) ∧
      tubeInvariant 2 (z q) = tubeInvariant 2 (y q) - coordIncl _ β := by
    filter_upwards [hyt.eventually hsh,
      hlow T (by rw [hGT]; exact hym), hlow 0 (by rwa [(F.isFlow u).map_zero]),
      (F.contMDiffAt_orbit l T p).continuousAt.eventually (e.open_source.mem_nhds hsrc)]
      with q hq hqT hq0 hqs
    rw [(F.isFlow q.1).map_zero] at hq0
    obtain ⟨y', hy', he', hst, hinv⟩ := hq q.1
    have h1 : ψ' q.1 T (x q) = e.symm (y q) := by
      rw [flow_eq_of_low F.isMorse.1 (F.pseudo q.1) (F'.isFlow q.1)
        (F'.smooth.contMDiff_field q.1) (F.isFlow q.1) (hW q.1) hq0 hqT, e.left_inv hqs]
    have h2 : ψ' q.1 (S + T) (x q) = e.symm y' := by rw [(F'.isFlow q.1).map_add, h1, he']
    have h3 : z q = y' := by
      show e (ψ' q.1 (S + T) (x q)) = y'
      rw [h2, e.right_inv (hrt hy')]
    rw [h3]
    exact ⟨hy', h2, hst, hinv⟩
  obtain ⟨hzr, hzs, hzst, hzinv⟩ := hev.self_of_nhds
  have hzsrc : ψ' p.1 (S + T) (x p) ∈ e.source := by rw [hzs]; exact e.map_target (hrt hzr)
  have hzc : ContDiffAt ℝ ∞ z p := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_of_mem_maximalAtlas hea hzsrc).comp p (F'.contMDiffAt_orbit l (S + T) p))
  set γ : ℝ × ℝ → ℂ × ℂ := fun q => (2 / ρ) • boxCoords.symm (z q)
  have hγ : ContDiffAt ℝ ∞ γ p :=
    (boxCoords.symm.contDiff.contDiffAt.comp p hzc).const_smul (2 / ρ)
  have hzu : unstablePart 2 (z p) = 0 := by
    have h1 : tubeInvariant 2 (z p) = 0 := by
      rw [hzinv, hyp, ← hyβ, coordIncl_coordProj fun i hi => by
        simp [tubeInvariant, not_le.1 hi], sub_self]
    rw [tubeInvariant, hzst, hyp] at h1
    exact (smul_eq_zero.1 h1).resolve_left
      (norm_ne_zero_iff.2 (smul_ne_zero (exp_pos _).ne' hys0))
  have hγ2 : (γ p).2 = 0 := by
    have h1 := unstablePart_boxCoords (boxCoords.symm (z p))
    rw [boxCoords.apply_symm_apply, hzu] at h1
    have h2 := congrArg Prod.snd (boxCoords.injective
      (h1.symm.trans (map_zero boxCoords).symm))
    show (2 / ρ) • (boxCoords.symm (z p)).2 = 0
    rw [show (boxCoords.symm (z p)).2 = 0 from h2, smul_zero]
  have hγd : γ p ∈ boxDomain := by
    refine ⟨?_, by rw [hγ2]; simp⟩
    have h1 := norm_stablePart_boxCoords (boxCoords.symm (z p))
    rw [boxCoords.apply_symm_apply, hzst, hyp, norm_smul, hys, Real.norm_eq_abs, abs_exp] at h1
    show ‖(2 / ρ) • (boxCoords.symm (z p)).1‖ < 2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← h1, div_mul_eq_mul_div,
      div_lt_iff₀ hρ]
    nlinarith
  refine ⟨S + T, γ, hγ, hγd, hγ2, hev.mono fun q hq => ?_, ?_⟩
  · show c k (γ q) = ψ' q.1 (S + T) (x q)
    rw [hck, smul_smul, show ρ / 2 * (2 / ρ) = 1 by field_simp, one_smul,
      boxCoords.apply_symm_apply, hq.2.1]
  set P : ℂ →L[ℝ] Offset := (coordProj _).comp
    ((boxCoords : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  set μ : ℝ × ℝ → ℝ := fun q => ρ / 2 * exp (-S) * ‖stablePart 2 (y q)‖
  have hVeq : V =ᶠ[𝓝 p] fun q => μ q • P (γ q).2 + β := by
    filter_upwards [hev] with q ⟨_, _, hst, hinv⟩
    have h1 : coordProj _ (tubeInvariant 2 (z q)) = V q - β := by
      rw [hinv, map_sub, coordProj_coordIncl]
    have h2 : boxCoords (0, (boxCoords.symm (z q)).2) = unstablePart 2 (z q) := by
      rw [← unstablePart_boxCoords, boxCoords.apply_symm_apply]
    rw [← sub_eq_iff_eq_add, ← h1]
    show _ = μ q • P ((2 / ρ) • (boxCoords.symm (z q)).2)
    rw [map_smul, smul_smul, tubeInvariant, map_smul]
    simp only [P, ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe, h2]
    congr 2
    rw [hst, norm_smul, Real.norm_eq_abs, abs_exp]
    simp only [μ]
    field_simp
  have hz' : HasFDerivAt (fun q => (γ q).2) (fderiv ℝ (fun q => (γ q).2) p) p :=
    (hγ.snd.differentiableAt (by simp)).hasFDerivAt
  have hμ : DifferentiableAt ℝ μ p := by
    refine (((stablePart 2).contDiff.contDiffAt.comp p hyc).norm ℝ ?_).differentiableAt
      (by simp) |>.const_mul _
    rw [comp_apply, hyp]
    exact hys0
  have hd := ((hμ.hasFDerivAt.smul (P.hasFDerivAt.comp p hz')).add_const β)
  have hD : fderiv ℝ V p = μ p • P.comp (fderiv ℝ (fun q => (γ q).2) p) := by
    rw [hVeq.fderiv_eq]
    refine hd.fderiv.trans ?_
    simp [hγ2]
  have hinj : Injective (fderiv ℝ (fun q => (γ q).2) p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hbij.injective ?_
    rw [hD, map_zero, smul_apply, ContinuousLinearMap.comp_apply, hv, map_zero, smul_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun q => (γ q).2) p).toLinearMap)
    (by rw [Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self])).1 hinj⟩

end IsOrderedFamily

end HandleCalculus.Cerf

end
