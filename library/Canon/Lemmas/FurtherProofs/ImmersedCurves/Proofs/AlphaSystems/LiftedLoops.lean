/-
A diffeomorphism of the capped torus which carries the loops of one system to those of another.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.TorusCurves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.ArcClasses
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.ArcPaths
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.CornerChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.CellDiffeo
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.TorusCover
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.AlphaSystems.CappedTorus

/-!
# The loops lifted to the plane

Over a circle of genus one the loops of the two arcs in the capped torus cross once, so their
classes are a basis; two systems with one lower body have the same.  In the plane over this basis
the loops of the two systems lift to two pairs with one frame, and the map of their cells gives a
diffeomorphism of the torus.

These are lemmas of
`Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.LiftedLoops`, over fewer
files.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.exists_loopDiffeomorph`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves Sutured.Slides
  HeegaardFloer
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Baer

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Baer

/-- A unimodular change of basis of the plane keeps the lattice. -/
theorem exists_basisChange {v w : Fin 2 → ℤ}
    (h : v 0 * w 1 - v 1 * w 0 = 1 ∨ v 0 * w 1 - v 1 * w 0 = -1) :
    ∃ L : ℂ ≃L[ℝ] ℂ, L 1 = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I ∧
      L Complex.I = (w 0 : ℂ) + (w 1 : ℂ) * Complex.I ∧
      ∀ z, L z ∈ lattice ↔ z ∈ lattice := by
  set ε : ℤ := v 0 * w 1 - v 1 * w 0 with hεdef
  have hε : ε * ε = 1 := by rcases h with e | e <;> rw [e] <;> norm_num
  have hεR : (ε : ℝ) * ε = 1 := by exact_mod_cast hε
  have hεR' : (ε : ℝ) = v 0 * w 1 - v 1 * w 0 := by simp [hεdef]
  let f : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => ⟨z.re * v 0 + z.im * w 0, z.re * v 1 + z.im * w 1⟩
      map_add' := fun a b => Complex.ext (by simp; ring) (by simp; ring)
      map_smul' := fun a b => Complex.ext (by simp; ring) (by simp; ring) }
  let g : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => ⟨ε * (z.re * w 1 - z.im * w 0), ε * (z.im * v 0 - z.re * v 1)⟩
      map_add' := fun a b => Complex.ext (by simp; ring) (by simp; ring)
      map_smul' := fun a b => Complex.ext (by simp; ring) (by simp; ring) }
  have hfg : ∀ z, f (g z) = z := fun z => Complex.ext
    (by show ε * (z.re * w 1 - z.im * w 0) * v 0 + ε * (z.im * v 0 - z.re * v 1) * w 0 = z.re
        linear_combination z.re * hεR - (ε * z.re) * hεR')
    (by show ε * (z.re * w 1 - z.im * w 0) * v 1 + ε * (z.im * v 0 - z.re * v 1) * w 1 = z.im
        linear_combination z.im * hεR - (ε * z.im) * hεR')
  have hgf : ∀ z, g (f z) = z := fun z => Complex.ext
    (by show ε * ((z.re * v 0 + z.im * w 0) * w 1 - (z.re * v 1 + z.im * w 1) * w 0) = z.re
        linear_combination z.re * hεR - (ε * z.re) * hεR')
    (by show ε * ((z.re * v 1 + z.im * w 1) * v 0 - (z.re * v 0 + z.im * w 0) * v 1) = z.im
        linear_combination z.im * hεR - (ε * z.im) * hεR')
  let L : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf)).toContinuousLinearEquiv
  have hmem : ∀ z, z ∈ lattice → f z ∈ lattice ∧ g z ∈ lattice := by
    rintro z ⟨⟨m, hm⟩, n, hn⟩
    refine ⟨⟨⟨m * v 0 + n * w 0, ?_⟩, m * v 1 + n * w 1, ?_⟩,
      ⟨⟨ε * (m * w 1 - n * w 0), ?_⟩, ε * (n * v 0 - m * v 1), ?_⟩⟩
    · show _ = z.re * v 0 + z.im * w 0
      push_cast; rw [hm, hn]
    · show _ = z.re * v 1 + z.im * w 1
      push_cast; rw [hm, hn]
    · show _ = (ε : ℝ) * (z.re * w 1 - z.im * w 0)
      push_cast; rw [hm, hn]
    · show _ = (ε : ℝ) * (z.im * v 0 - z.re * v 1)
      push_cast; rw [hm, hn]
  refine ⟨L, ?_, ?_, fun z => ⟨fun hz => ?_, fun hz => (hmem z hz).1⟩⟩
  · show f 1 = _
    exact Complex.ext (by simp [f]) (by simp [f])
  · show f Complex.I = _
    exact Complex.ext (by simp [f]) (by simp [f])
  · have := (hmem _ hz).2
    rwa [show g (L z) = z from hgf z] at this

variable {Z : PointedMatchedCircle 1} {H : AnalyticBorderedDiagram Z}

/-- The ends numbered zero and one belong to the two arcs. -/
theorem exists_matching_eq (i : Fin (2 * 1)) : ∃ j : Fin 2, Z.matching (![0, 1] j) = i := by
  have hne : Z.matching 1 ≠ Z.matching 0 := by rw [Ne, matching_iff]; decide
  rcases (show ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b by decide) _ _ i hne with h | h
  exacts [⟨1, h.symm⟩, ⟨0, h.symm⟩]

/-- **The diffeomorphism of the torus.** -/
theorem exists_loopDiffeomorph {A A' : AlphaSystem H}
    (hU : ⋃ i, range (A'.2.alpha i) = ⋃ i, range (A.2.alpha i)) (hL : HaveSameLower A A')
    (C : Capping A.2.alpha) :
    ∃ g : C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface,
      (∀ᶠ y in 𝓝 (C.incl H.puncture), g y = y) ∧
      (∀ i, g '' (C.incl '' range (A.2.arc i)) = C.incl '' range (A'.2.arc i)) ∧
      (g : C(C.Surface, C.Surface)).Homotopic (ContinuousMap.id C.Surface) := by
  classical
  have := SmoothEmbedding.isManifold_real H.Surface
  obtain ⟨ψ⟩ := nonempty_diffeomorph_torus A C
  let qi : Fin 2 → Fin (4 * 1) := ![0, 1]
  -- the scale of the chart
  set c₀ := min (A.1 : ℝ) (A'.1 : ℝ)
  have hc₀ : 0 < c₀ := lt_min A.1.2.1 A'.1.2.1
  have hC₀ := isBallChart_capChart (C := C) hc₀ (min_le_left _ _)
  -- loops and their turns
  have hloops : ∀ (B : AlphaSystem H) (j : Fin 2) (c : ℝ), 0 < c →
      ∃ Γ : ℝ → H.Surface, ∃ ε > (0 : ℝ),
      (∀ t ∈ Ioo (-ε) (1 + ε), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ Γ t ∧
        mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) Γ t ≠ 0 ∧ Γ t ∉ ⋃ i, range (B.2.alpha i)) ∧
      InjOn Γ (Ico 0 1) ∧ Γ '' Icc 0 1 = range (B.2.arc (Z.matching (qi j))) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), Γ t = linePoint H (qi j) (c * t)) ∧
      (∀ᶠ t in 𝓝 (1 : ℝ), Γ t = linePoint H (Z.partner (qi j)) (c * (1 - t))) ∧
      Γ 0 = H.puncture ∧ Γ 1 = H.puncture ∧
      ∃ σ : ℝ, |σ| = 1 ∧ StartsBy B (qi j) σ ∧ ∃ u : ℝ → ℝ, Continuous u ∧ u 0 = 0 ∧ u 1 = σ ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          B.2.arc (Z.matching (qi j)) (Circle.exp (2 * Real.pi * u t)) = Γ t := by
    intro B j c hc
    obtain ⟨Γ, ε, hε, hreg, hinj, him, h0, h1⟩ := exists_systemLoop B (qi j) hc
    have hp : ∀ q, linePoint H q 0 = H.puncture := fun q => by
      rw [linePoint, Complex.ofReal_zero, zero_mul, ← H.endChart_spec.2.1,
        H.endChart.left_inv H.endChart_spec.1]
    have e0 : Γ 0 = H.puncture := by rw [h0.self_of_nhds, mul_zero, hp]
    have e1 : Γ 1 = H.puncture := by rw [h1.self_of_nhds, sub_self, mul_zero, hp]
    obtain ⟨σ, hσ, u, hu, hu0, hu1, hut⟩ := exists_turns B (fun t ht =>
      ((hreg t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1.continuousAt).continuousWithinAt)
      hinj him e0 e1
    exact ⟨Γ, ε, hε, hreg, hinj, him, h0, h1, e0, e1, σ, hσ,
      startsBy_of_turns hc hσ hu hu0 hinj h0 hu1 hut, u, hu, hu0, hu1, hut⟩
  -- the classes
  let co : Fin 2 → C(C.Surface, Circle) :=
    ![⟨fun y => (ψ y).1, continuous_fst.comp ψ.continuous⟩,
      ⟨fun y => (ψ y).2, continuous_snd.comp ψ.continuous⟩]
  let deg : (B : AlphaSystem H) → (⋃ i, range (B.2.alpha i) = ⋃ i, range (A.2.alpha i)) →
      Fin 2 → Fin 2 → ℤ :=
    fun B hB j l => Circle.degree ((co l).comp (capLoop C B hB (Z.matching (qi j))))
  have hσ : ∀ (B : AlphaSystem H) (j : Fin 2),
      ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ StartsBy B (qi j) (σ : ℝ) := fun B j => by
    obtain ⟨Γ, ε, -, -, -, -, -, -, -, -, σ, hσ, hsb, -⟩ := hloops B j 1 one_pos
    rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simpa using hsb⟩
    · exact ⟨-1, Or.inr rfl, by simpa using hsb⟩
  choose sg hsg hsb using hσ
  let v : Fin 2 → Fin 2 → ℤ := fun j l => sg A j * deg A rfl j l
  have hdet : v 0 0 * v 1 1 - v 0 1 * v 1 0 = 1 ∨ v 0 0 * v 1 1 - v 0 1 * v 1 0 = -1 := by
    let lp : Fin 2 → C(Circle, Circle × Circle) := fun j =>
      ⟨fun w => ψ (capLoop C A rfl (Z.matching (qi j)) w), ψ.continuous.comp (map_continuous _)⟩
    have hinj : ∀ j, Injective (lp j) := fun j s t h =>
      (isEmbedding_capped_arc A C (Z.matching (qi j))).injective (ψ.injective h)
    have hrange : ∀ j, range (lp j) =
        ψ.toHomeomorph '' (C.incl '' range (A.2.arc (Z.matching (qi j)))) := fun j => by
      rw [← range_comp, ← range_comp]; rfl
    have hcr : Surface.CrossOnce (range (lp 1)) (range (lp 0)) := by
      rw [hrange, hrange, Surface.crossOnce_image_homeomorph]
      exact crossOnce_capped_arcs A rfl
    have hw := BordismPresentation.Markings.TorusCurves.wedge_eq_one_or_neg_one_of_crossOnce
      (hinj 1) (hinj 0) hcr
    have hd : ∀ j l, Torus.loopClass (lp j) l = deg A rfl j l := fun j l => by
      fin_cases l <;> rfl
    simp only [hd] at hw
    rcases hsg A 0 with a | a <;> rcases hsg A 1 with b | b <;>
      rcases hw with e | e <;> simp only [v, a, b] <;>
      first | (left; linear_combination -e) | (right; linear_combination -e) |
        (left; linear_combination e) | (right; linear_combination e)
  obtain ⟨L, hL1, hLI, hLlat⟩ := exists_basisChange hdet
  have hLstep : ∀ j, L (step j) = (v j 0 : ℂ) + (v j 1 : ℂ) * Complex.I := fun j => by
    fin_cases j <;> simp [step, hL1, hLI]
  obtain ⟨π, hπ, hcov, hπ0, hper, hπψ⟩ := exists_torusCover ψ (C.incl H.puncture) L hLlat
  -- the chart upstairs
  set e := (hπ 0).localInverse
  have he0 : e (π 0) = 0 := (hπ 0).localInverse_left_inv (hπ 0).localInverse_mem_target
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), capChart A C c₀ z ∈ e.source := by
    refine (hC₀.1.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).preimage_mem_nhds
      (e.open_source.mem_nhds ?_)
    rw [capChart_zero, ← hπ0]
    exact (hπ 0).localInverse_mem_source
  obtain ⟨δ, hδ, hδe⟩ := Metric.eventually_nhds_iff.1 hnear
  set c := c₀ * min δ 1
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  have hc : 0 < c := mul_pos hc₀ hmin
  have hcc₀ : c ≤ c₀ := mul_le_of_le_one_right hc₀.le (min_le_right _ _)
  have hcA : c ≤ (A.1 : ℝ) := hcc₀.trans (min_le_left _ _)
  have hcA' : c ≤ (A'.1 : ℝ) := hcc₀.trans (min_le_right _ _)
  have hχ := isBallChart_capChart (C := C) hc hcA
  have hsrc : ∀ z ∈ ball (0 : ℂ) 1, capChart A C c z ∈ e.source := fun z hz => by
    have hm : (((min δ 1 : ℝ)) : ℂ) * z ∈ ball (0 : ℂ) δ :=
      mem_scaled_ball hmin (min_le_left _ _) hz
    have : capChart A C c z = capChart A C c₀ (((min δ 1 : ℝ) : ℂ) * z) := by
      simp only [capChart, c, Complex.ofReal_mul, mul_assoc]
    rw [this]
    exact hδe (mem_ball.1 hm)
  let χ : ℂ → ℂ := fun z => e (capChart A C c z)
  have hπχ : ∀ z ∈ ball (0 : ℂ) 1, π (χ z) = capChart A C c z := fun z hz =>
    (hπ 0).localInverse_right_inv (hsrc z hz)
  have hχs : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ z := fun z hz =>
    (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (hsrc z hz))).comp z
      (hχ.1.contMDiffAt (isOpen_ball.mem_nhds hz))
  have hangle : Injective fun p : Fin 2 × Bool => Complex.exp
      ((H.angle (bif p.2 then Z.partner (qi p.1) else qi p.1) : ℂ) * Complex.I) := by
    intro p p' h
    have h' := H.angle_spec.1.injective (EastInfinity.eq_angle_of_exp_eq
      ⟨(H.angle_spec.2 _).1, (H.angle_spec.2 _).2.le⟩ h)
    simp only [qi, partner_eq] at h'
    exact (show ∀ a b : Fin 2 × Bool, (bif a.2 then (![0, 1] a.1 : Fin 4) + 2 else ![0, 1] a.1) =
      (bif b.2 then (![0, 1] b.1 : Fin 4) + 2 else ![0, 1] b.1) → a = b by decide) _ _ h'
  let K : CornerFrame :=
    { chart := χ
      smooth := fun z hz => ((contMDiffAt_iff_contDiffAt.1 (hχs z hz))).contDiffWithinAt
      injective_fderiv := fun z hz x y hxy => by
        refine hχ.2.2 z hz ?_
        have hev : capChart A C c =ᶠ[𝓝 z] π ∘ χ :=
          mem_of_superset (isOpen_ball.mem_nhds hz) fun w hw => (hπχ w hw).symm
        rw [hev.mfderiv_eq, mfderiv_comp z ((hπ.contMDiff _).mdifferentiableAt (by simp))
          ((hχs z hz).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
        exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π (χ z)) hxy
      map_zero := by
        show e (capChart A C c 0) = 0
        rw [capChart_zero, ← hπ0, he0]
      inj := fun a ha b hb h => hχ.2.1 ha hb (by rw [← hπχ a ha, ← hπχ b hb, (hper _ _).2 h])
      angle := fun j b => H.angle (bif b then Z.partner (qi j) else qi j)
      angle_inj := hangle }
  have hdir : ∀ (q : Fin (4 * 1)) (t : ℝ), C.incl (linePoint H q (c * t)) =
      capChart A C c ((t : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I)) := fun q t => by
    simp only [capChart, linePoint, Complex.ofReal_mul, mul_assoc]
  -- the pair of lifts of a system
  have hpair : ∀ (B : AlphaSystem H) (hB : ⋃ i, range (B.2.alpha i) = ⋃ i, range (A.2.alpha i)),
      (∀ j l (σ : ℝ), StartsBy B (qi j) σ → σ * (deg B hB j l : ℝ) = v j l) →
      ∃ P : LoopPair, P.HasFrame K ∧
        ∀ j, π '' (P.path j '' Icc 0 1) = C.incl '' range (B.2.arc (Z.matching (qi j))) := by
    intro B hB hv
    choose Γ ε hε hreg hinj him h0 h1 e0 e1 σ hσ hσs u hu hu0 hu1 hut using fun j =>
      hloops B j c hc
    have hoff : ∀ j t, t ∈ Ioo (-(ε j)) (1 + ε j) → Γ j t ∉ ⋃ i, range (A.2.alpha i) :=
      fun j t ht => hB ▸ (hreg j t ht).2.2
    have hI : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (-(ε j)) (1 + ε j) := fun j t ht =>
      ⟨by linarith [ht.1, hε j], by linarith [ht.2, hε j]⟩
    have hY : ∀ j, ∀ t ∈ Ioo (-(ε j)) (1 + ε j),
        ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (C.incl ∘ Γ j) t ∧
          mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (C.incl ∘ Γ j) t ≠ 0 := fun j t ht => by
      have hi := C.contMDiffOn_incl.contMDiffAt
        (C.isClosed_circles.isOpen_compl.mem_nhds (hoff j t ht))
      exact ⟨hi.comp t (hreg j t ht).1,
        SmoothEmbedding.mfderiv_comp_ne_zero_of_injective (hi.mdifferentiableAt (by simp))
          ((hreg j t ht).1.mdifferentiableAt (by simp)) (C.injective_mfderiv_incl _ (hoff j t ht))
          (hreg j t ht).2.1⟩
    choose θ hθ0 hθ using fun j => exists_smoothLift hπ hcov (hε j) (hY j)
      (by rw [comp_apply, e0, hπ0])
    have hI' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (-(ε j / 2)) (1 + ε j / 2) := fun j t ht =>
      ⟨by linarith [ht.1, hε j], by linarith [ht.2, hε j]⟩
    have hend : ∀ j, θ j 1 = step j := by
      intro j
      have hkey : ∀ (l : Fin 2) (pr : ℂ →L[ℝ] ℝ),
          (∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * pr (L (θ j t))) * co l (π 0) =
            co l (π (θ j t))) → pr (L (θ j 1)) = v j l := by
        intro l pr hpr
        set g := (co l).comp (capLoop C B hB (Z.matching (qi j)))
        obtain ⟨G, hG⟩ := Circle.exists_lift g
        have hGu : ∀ t ∈ Icc (0 : ℝ) 1,
            Circle.exp (G (2 * Real.pi * u j t) - G 0) * co l (π 0) = co l (π (θ j t)) := by
          intro t ht
          have hg0 : g (Circle.exp 0) = co l (π 0) := by
            show co l (C.incl (B.2.arc _ (Circle.exp 0))) = _
            rw [Circle.exp_zero, (B.2.arc_spec.1 _).2.1, hπ0]
          rw [Circle.exp_sub, hG, hG, hg0, div_mul_cancel]
          show co l (C.incl (B.2.arc _ _)) = _
          rw [hut j t ht, (hθ j t (hI' j t ht)).1]
          rfl
        have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
        obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := Icc (0 : ℝ) 1)
          (F := fun t => 2 * Real.pi * pr (L (θ j t)))
          (G := fun t => G (2 * Real.pi * u j t) - G 0)
          (continuous_const.mul (pr.continuous.comp (L.continuous.comp
            ((continuousOn_iff_continuous_domRestrict.1 fun t ht =>
              ((hθ j t (hI' j t ht)).2.1.continuousAt).continuousWithinAt : _)))))
          ((G.continuous.comp (continuous_const.mul ((hu j).comp continuous_subtype_val))).sub
            continuous_const)
          fun t => mul_right_cancel ((hpr t t.2).trans (hGu t t.2).symm)
        have a0 := hm ⟨0, le_rfl, zero_le_one⟩
        have a1 := hm ⟨1, zero_le_one, le_rfl⟩
        simp only [hθ0, map_zero, mul_zero, hu0, sub_self, zero_add] at a0
        simp only [hu1] at a1
        have hturn : G (2 * Real.pi * σ j) = G 0 + σ j * Circle.degree g * (2 * Real.pi) := by
          rcases eq_or_eq_neg_of_abs_eq (hσ j) with e | e <;> rw [e]
          · have := Circle.lift_add_int_mul G.continuous hG 0 1
            simpa using this
          · have := Circle.lift_add_int_mul G.continuous hG 0 (-1)
            simpa using this
        rw [hturn] at a1
        refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
        rw [a1, ← hv j l (σ j) (hσs j)]
        linear_combination -a0
      have hre : (L (θ j 1)).re = v j 0 := hkey 0 Complex.reCLM fun t ht => by
        show _ * (ψ (π 0)).1 = (ψ (π (θ j t))).1
        rw [hπ0, hπψ]
        rfl
      have him : (L (θ j 1)).im = v j 1 := hkey 1 Complex.imCLM fun t ht => by
        show _ * (ψ (π 0)).2 = (ψ (π (θ j t))).2
        rw [hπ0, hπψ]
        rfl
      apply L.injective
      rw [hLstep]
      exact Complex.ext (by simp [hre]) (by simp [him])
    let P : LoopPair :=
      { path := θ
        smooth := fun j => ⟨ε j / 2, half_pos (hε j), fun t ht =>
          (hθ j t ht).2.1.contDiffWithinAt⟩
        deriv_ne := fun j t ht => (hθ j t (hI' j t ht)).2.2
        start := hθ0
        finish := hend
        inj := fun j j' s hs t ht h => by
          have hs' := hI' j s (Ico_subset_Icc_self hs)
          have ht' := hI' j' t (Ico_subset_Icc_self ht)
          have heq : Γ j s = Γ j' t := C.injOn_incl (hoff j s (hI j s (Ico_subset_Icc_self hs)))
            (hoff j' t (hI j' t (Ico_subset_Icc_self ht))) (by
              rw [← comp_apply (f := C.incl), ← comp_apply (f := C.incl) (g := Γ j'),
                ← (hθ j s hs').1, ← (hθ j' t ht').1, (hper _ _).2 h])
          by_cases hjj : j = j'
          · subst hjj
            exact Or.inr ⟨rfl, hinj j hs ht heq⟩
          · have hmem : Γ j s ∈ range (B.2.arc (Z.matching (qi j))) ∩
                range (B.2.arc (Z.matching (qi j'))) :=
              ⟨(him j).subset (mem_image_of_mem _ (Ico_subset_Icc_self hs)),
                heq ▸ (him j').subset (mem_image_of_mem _ (Ico_subset_Icc_self ht))⟩
            rw [B.2.arc_spec.2 _ _ (fun e => hjj ((show ∀ a b : Fin 2,
              ((![0, 1] a : Fin 4) = ![0, 1] b ∨ (![0, 1] a : Fin 4) = ![0, 1] b + 2) → a = b
              by decide) j j' ((matching_iff _ _).1 e))), mem_singleton_iff] at hmem
            exact Or.inl ⟨hinj j hs ⟨le_rfl, one_pos⟩ (hmem.trans (e0 j).symm),
              hinj j' ht ⟨le_rfl, one_pos⟩ ((heq.symm.trans hmem).trans (e0 j').symm)⟩ }
    refine ⟨P, fun j => ⟨?_, ?_⟩, fun j => ?_⟩
    · have hd : ∀ t : ℝ, (t : ℂ) * K.dir j false =
          (t : ℂ) * Complex.exp ((H.angle (qi j) : ℂ) * Complex.I) := fun t => rfl
      filter_upwards [h0 j,
        (hθ j 0 (hI' j 0 ⟨le_rfl, zero_le_one⟩)).2.1.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds ((hθ0 j).symm ▸ (hπ 0).localInverse_mem_target)),
        Ioo_mem_nhds (show -(ε j / 2) < 0 by linarith [hε j])
          (show (0 : ℝ) < 1 + ε j / 2 by linarith [hε j])] with t ht hmem hI0
      show θ j t = χ _
      rw [hd, show χ _ = e (capChart A C c _) from rfl, ← hdir, ← ht,
        show C.incl (Γ j t) = π (θ j t) from (hθ j t hI0).1.symm]
      exact ((hπ 0).localInverse_left_inv hmem).symm
    · have hd : ∀ t : ℝ, (t : ℂ) * K.dir j true =
          (t : ℂ) * Complex.exp ((H.angle (Z.partner (qi j)) : ℂ) * Complex.I) := fun t => rfl
      have hcont : ContinuousAt (fun t => θ j t - step j) 1 :=
        ((hθ j 1 (hI' j 1 ⟨zero_le_one, le_rfl⟩)).2.1.continuousAt).sub continuousAt_const
      filter_upwards [h1 j, hcont.preimage_mem_nhds (e.open_target.mem_nhds
        (show θ j 1 - step j ∈ e.target by
          rw [hend, sub_self]; exact (hπ 0).localInverse_mem_target)),
        Ioo_mem_nhds (show -(ε j / 2) < 1 by linarith [hε j])
          (show (1 : ℝ) < 1 + ε j / 2 by linarith [hε j])] with t ht hmem hI1
      show θ j t = step j + χ _
      have hshift : π (θ j t - step j) = π (θ j t) := (hper _ _).2 (by
        simpa using neg_mem (step_mem_lattice j))
      rw [hd, show χ _ = e (capChart A C c _) from rfl, ← hdir, ← ht,
        show C.incl (Γ j t) = π (θ j t) from (hθ j t hI1).1.symm, ← hshift,
        (hπ 0).localInverse_left_inv hmem, add_sub_cancel]
    · rw [image_image, ← him j, image_image]
      exact image_congr fun t ht => (hθ j t (hI' j t ht)).1
  -- the two systems
  have hvA' : ∀ j l (σ : ℝ), StartsBy A' (qi j) σ → σ * (deg A' hU j l : ℝ) = v j l :=
    fun j l σ hσ => by
      rw [Int.cast_mul]
      exact (degree_capped_arc_eq hU hL C (co l) (hsb A j) hσ).symm
  have hvA : ∀ j l (σ : ℝ), StartsBy A (qi j) σ → σ * (deg A rfl j l : ℝ) = v j l :=
    fun j l σ hσ => by
      rw [← hvA' j l _ (hsb A' j)]
      exact degree_capped_arc_eq hU hL C (co l) hσ (hsb A' j)
  obtain ⟨P, hP, hPim⟩ := hpair A rfl hvA
  obtain ⟨P', hP', hP'im⟩ := hpair A' hU hvA'
  have hgraph : ∀ (B : AlphaSystem H) (Q : LoopPair),
      (∀ j, π '' (Q.path j '' Icc 0 1) = C.incl '' range (B.2.arc (Z.matching (qi j)))) →
      π '' Q.graph = ⋃ i, range fun s => C.incl (B.2.arc i s) := by
    intro B Q hQ
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      obtain ⟨w, hw, t, ht, rfl⟩ := mem_iUnion₂.1 hj
      obtain ⟨x, ⟨s, rfl⟩, hx⟩ := (hQ j).subset ⟨_, mem_image_of_mem _ ht, rfl⟩
      refine mem_iUnion.2 ⟨_, s, hx.trans ((hper _ _).2 ?_).symm⟩
      simpa using neg_mem hw
    · intro hy
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨j, rfl⟩ := exists_matching_eq (Z := Z) i
      obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := (hQ j).symm.subset ⟨_, mem_range_self s, rfl⟩
      exact ⟨_, Q.edge_subset_graph j (zero_mem _) ⟨t, ht, zero_add _⟩, hz⟩
  have hconn : ∀ (B : AlphaSystem H) (_ : ⋃ i, range (B.2.alpha i) = ⋃ i, range (A.2.alpha i)),
      IsPreconnected (⋃ i, range fun s => C.incl (B.2.arc i s))ᶜ := by
    intro B hB
    -- the same arcs with the circles of the first system
    have hr : min (A.1 : ℝ) (B.1 : ℝ) ∈ Ioc (0 : ℝ) 1 :=
      ⟨lt_min A.1.2.1 B.1.2.1, (min_le_left _ _).trans A.1.2.2⟩
    let B' : AlphaSystem H := AlphaSystem.mk' hr
      { alpha := A.2.alpha
        arc := B.2.arc
        circle_spec := (A.2.shrink hr.1 (min_le_left _ _)).circle_spec
        arc_spec := ⟨fun i => ⟨(B.2.arc_spec.1 i).1, (B.2.arc_spec.1 i).2.1,
          (B.2.arc_spec.1 i).2.2.1, fun l => disjoint_left.2 fun x ⟨s, hs⟩ hx =>
            B.arc_notMem_circles i s (hB.symm.subset (hs ▸ mem_iUnion.2 ⟨l, hx⟩))⟩,
          B.2.arc_spec.2⟩
        arc_rays := (B.2.shrink hr.1 (min_le_right _ _)).arc_rays
        connected := hB ▸ B.2.connected }
    obtain ⟨S, hS, hSd, hSi⟩ := exists_dense_isPreconnected B' C
    refine hS.subset_closure (fun z hz h => ?_) fun z _ => hSd z
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hSi i) hz hi
  obtain ⟨g, hg, hgim, hgh⟩ := hP.exists_diffeomorph hP' hπ hper
    (hgraph A P hPim ▸ hconn A rfl) (hgraph A' P' hP'im ▸ hconn A' hU)
  refine ⟨g, hπ0 ▸ hg, fun i => ?_, hgh⟩
  obtain ⟨j, rfl⟩ := exists_matching_eq (Z := Z) i
  rw [← hPim, hgim, hP'im]

end FloerTheory.BorderedUniqueness.Baer

end FurtherProofs.ImmersedCurves
