/-
The half turns over the round thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.DirectCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.AxisCapping
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.CarriedStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Approximations
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DirectRound
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ModelCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Round

/-!
# Half turns of the round thin knot

A reflection that fixes a short axis of the round thin knot keeps the structure of the quadric and a
capping operator of the axis.  So it carries structures near that of the quadric to such structures,
and these count the same half turns over the axis.  But it reverses one of the two directions in
which they turn.  So the half turns in both directions are equally many, and they cancel if they are
counted with opposite signs.

## Main result

* `KnotContact.Thin.eventually_signMap_eq_zero`
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Thin

/-- **The half turns over a short axis of the round thin knot** cancel if `λ` or `μ` is `-1`. -/
theorem eventually_signMap_eq_zero {a : ℝ} (ha : 0 < a) : ∀ᶠ m : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {K : SpaceKnot} {N : SlicedChord 1 m → ReebChord K},
      IsRingKnot m a ε (fun _ => 1) (fun _ => 0) N →
      ∀ {J : ℕ → Phase → Phase →L[ℝ] Phase}, StructureTendsto 3 J modelStructure →
      ∀ {d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)},
        (∀ n, IsFramedDifferential K (J n) (d n)) → ∀ᶠ n in atTop, ∀ s (u v : ℤˣ),
          u = -1 ∨ v = -1 → signMap u v (wordCoeff [] (d n (N (.c s 0 0)))) = 0 := by
  classical
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (a + a ^ 2)] with m hm ham
  have : NeZero (2 * m) := ⟨by omega⟩
  have ha' : 0 < a + a ^ 2 := by positivity
  have hsl := isSliced_ripple_one hm ha' ham
  obtain ⟨C, -, hC⟩ := hsl.exists_isTame hm
  filter_upwards [IsKnot.exists_symmetries hm ha' ham, IsTame.eventually_isDirect hm C,
    eventually_norm_lt hsl.toIsConfLoop,
    hsl.exists_chords hm fun i j => Subsingleton.elim i j ▸ .rfl]
    with ε hsymm hdirect hnorm hchords K name hname J hJ d hd
  have hK : IsKnot (ripple (n := 1) m 0 (a + a ^ 2) fun _ _ => 1) (fun _ _ => 0) ε K := by
    convert hname.isKnot using 1 <;> funext i θ <;> simp [ripple]
    ring
  obtain ⟨N, hN, hsymm⟩ := hsymm K hK
  obtain ⟨hnd, hlines, -⟩ := hchords K hK
  replace hdirect := hdirect hC K hK
  have hK2 (s) : ‖K 0 s‖ < 2 := by
    obtain ⟨i, hi⟩ := hK
    exact hi s ▸ hnorm _ _
  obtain ⟨p, hp2, hp, hpl⟩ := exists_point_hasMorseLinkChords hnd hlines Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self two_pos⟩
  obtain ⟨J', hJ', hreg⟩ := exists_isRegularStructure (ι := Unit) (K := fun _ => K)
    (p := fun _ => p) (fun _ => hp) (fun _ => hpl)
    fun _ => ⟨fun s => (hK2 s).trans (by norm_num), (mem_ball_zero_iff.1 hp2).trans (by norm_num)⟩
  obtain ⟨Q, hQ⟩ := hN.exists_isTorusFrame
  let S : LinkCoordinates K p := ⟨N, hN, Q, hQ, hp.notMem⟩
  let path (c : ReebChord K) : FramedPath K N c := (hQ.nonempty_framedPath hN c).some
  refine eventually_all.2 fun s => ?_
  set c := name (.c s 0 0)
  have hc : c.degree = 1 := hname.isNaming.degree _
  obtain ⟨hline, htan, hsymm⟩ := hsymm c hc
  have hend (q : Space) (hq : ∃ s, K 0 s = q) : ‖q‖ < 2 := by
    obtain ⟨s, rfl⟩ := hq
    exact hK2 s
  obtain ⟨C₀, hC₀⟩ := exists_framedCapping_of_axis hc hline htan isCylindrical_modelStructure
    (hend _ (c.start_mem.imp fun _ h => h.1)) (hend _ (c.finish_mem.imp fun _ h => h.1))
    fun x _ hx => by
      have h1 : Real.smoothTransition (5 - ‖x.1‖ ^ 2) = 1 :=
        Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x.1])
      simp only [modelStructure, quadricStructure, planarStructure, h1]
  let cap₀ : ∀ c' : ReebChord K, FramedCapping modelStructure c' := Function.update
    (fun c' => (nonempty_framedCapping isCylindrical_modelStructure hp c').some) c C₀
  have hcap₀ : cap₀ c = C₀ := Function.update_self ..
  choose cap hcap using fun n c' => (hreg n ()).2 (cap₀ c')
  choose d₁ hd₁ using fun n => exists_isSumOverClasses (hreg n ()).1 hp S path (cap n)
  have hdir := hdirect c [] (by simp) fun _ => hc
  have h1 : ∀ᶠ n in atTop, Associated (wordCoeff [] (d n c)) (wordCoeff [] (d₁ n c)) := by
    have hKK : KnotTendsto (fun _ => K) K := fun m V hV =>
      .of_forall fun _ _ => refl_mem_uniformity hV
    exact eventually_associated_wordCoeff (K := fun _ => K) (K' := fun _ => K) hnd hKK hKK hJ hJ'
      isAdmissible_modelStructure hd (fun n => ⟨(hreg n ()).1, N, hN, cap n, path, hd₁ n⟩)
      (N₀ := id) (N := fun _ => id) (N' := fun _ => id) (fun _ => tendsto_const_nhds)
      (fun _ => tendsto_const_nhds) (w := []) (by simp) hdir
  have h2 (l : Fin 2) : ∀ᶠ n in atTop, ∀ u : Fin 2 → ℤˣ, u l = -1 →
      signMap (u 0) (u 1) (wordCoeff [] (d₁ n c)) = 0 := by
    obtain ⟨hjump, σ, hσ, hl⟩ := hsymm l
    have hmodel : σ.carry modelStructure = modelStructure :=
      σ.carry_quadricStructure fun r => Real.smoothTransition (5 - r ^ 2)
    have hreg' (n) := σ.isRegularStructure_carry (hreg n ()).1
    choose cap' hcap' using fun n c' => σ.exists_framedCapping_carry (J := J' n) hmodel
      (hreg n ()).2 (cap₀ c')
    choose d₂ hd₂ using fun n => exists_isSumOverClasses (hreg' n) hp S path (cap' n)
    filter_upwards [eventually_wordCoeff_eq hnd hJ' (hmodel ▸ hJ'.carry σ)
      isAdmissible_modelStructure (fun n => (hreg n ()).1) hreg' hN path hcap hcap' hd₁ hd₂
      (w := []) (by simp) hdir] with n hn u hu
    have h3 := hl.signMap_constant hσ ((hcap' n c).trans (hcap n c).symm)
      (by rw [hcap, hcap₀]; exact hC₀ σ hσ) (hjump _) (hd₁ n c) (hd₂ n c) u
    rw [← hn, hu, Units.val_neg, Units.val_one] at h3
    linarith
  filter_upwards [h1, h2 0, h2 1] with n h1 h2 h3 u v huv
  have h4 : signMap u v (wordCoeff [] (d₁ n c)) = 0 := huv.elim (h2 ![u, v]) (h3 ![u, v])
  have h5 := h1.map (signMap u v)
  rwa [h4, associated_zero_iff_eq_zero] at h5

end KnotContact.Thin

end
