/-
Torus coordinates round two circles that cross once.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TransitionBlend
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.SURG.BandStraighten
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Plumbing two circles

A neighbourhood of two smooth circles of a surface that cross in one point, transversally, is a
punctured torus: the two bands, one straightened against the other circle and the other one
reparametrised near the crossing, fit into one map of a neighbourhood of the lattice lines of the
plane that has the lattice as periods.

## Main results

* `FloerTheory.AbsoluteGrading.exists_plumbing`: the coordinates.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.AbsoluteGrading

open Isotopy (IsBand bandDeriv)

/-- Near an angle that is centred within `r ≤ π` the angles are so. -/
theorem eventually_abs_centred_lt {x r : ℝ} (hr : r ≤ π) (h : |centred x| < r) :
    ∀ᶠ y in 𝓝 x, |centred y| < r := by
  have hne : centred x ≠ -π := fun e => by
    rw [e, abs_neg, abs_of_pos Real.pi_pos] at h
    linarith
  obtain ⟨m, hm⟩ := eventually_centred_eq hne
  have h' := hm.self_of_nhds
  rw [h'] at h
  filter_upwards [hm, (show Continuous fun y : ℝ => |y - m * (2 * π)| by fun_prop).continuousAt
    |>.eventually_lt continuousAt_const h] with y hy hy'
  rwa [hy]

/-- A map of the plane that is smooth near a point and has bijective derivative there is a local
diffeomorphism there. -/
theorem isLocalDiffeomorphAt_plane {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hf : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y) (hd : Bijective (fderiv ℝ f p)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f p :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hf.mono fun _ hy => hy.contMDiffAt)
    (by rw [mfderiv_eq_fderiv]; exact hd)

/-- A translation of the plane is a local diffeomorphism at every point. -/
theorem isLocalDiffeomorphAt_translate (v p : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q => q + v) p :=
  isLocalDiffeomorphAt_plane (Eventually.of_forall fun _ => by fun_prop)
    (by rw [fderiv_add_const, fderiv_fun_id]; exact bijective_id)

/-- **Plumbing.**  Two smooth circles that cross in one point, transversally, and miss a closed
set are the images of the lattice lines under a map with the lattice as periods that is a local
diffeomorphism near the lines, injective there modulo the lattice, and misses the set. -/
theorem exists_plumbing {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] {b c : Circle → S}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {x : S}
    (hbc : range b ∩ range c = {x})
    (htr : ∀ u v, b u = c v → (conj (velocity b u) * velocity c v).im ≠ 0)
    {W : Set S} (hW : IsClosed W) (hbW : Disjoint (range b) W) (hcW : Disjoint (range c) W) :
    ∃ (Ψ : ℝ × ℝ → S) (ε : ℝ), 0 < ε ∧ (∀ p v, IsLatticeVector v → Ψ (p + v) = Ψ p) ∧
      (∀ p ∈ cross ε, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ Ψ p) ∧
      (∀ p ∈ cross ε, Ψ p ∉ W) ∧
      (∀ p ∈ cross ε, ∀ q ∈ cross ε, Ψ p = Ψ q → IsLatticeVector (q - p)) ∧
      range b = (range fun u : ℝ => Ψ (u, 0)) ∧ range c = range fun u : ℝ => Ψ (0, u) := by
  have hπ := Real.pi_gt_three
  obtain ⟨hγ, hγper, hγd, hγi⟩ := hb.comp_circleExp (by simp)
  obtain ⟨hδ, hδper, hδd, hδi⟩ := hc.comp_circleExp (by simp)
  obtain ⟨G₀, hG₀, hG₀0, hG₀W, -⟩ := Isotopy.exists_isBand (n := Unit)
    (γ := fun _ => b ∘ Circle.exp) (fun _ => hγ) (fun _ => hγper)
    (fun _ s h => hγd s (ContinuousLinearMap.ext_ring h)) (fun _ => hγi)
    (fun i j h => absurd (Subsingleton.elim i j) h) hW
    (fun _ => by rwa [Circle.exp_surjective.range_comp])
  obtain ⟨H, hH, hH0, hHW, -⟩ := Isotopy.exists_isBand (n := Unit)
    (γ := fun _ => c ∘ Circle.exp) (fun _ => hδ) (fun _ => hδper)
    (fun _ s h => hδd s (ContinuousLinearMap.ext_ring h)) (fun _ => hδi)
    (fun i j h => absurd (Subsingleton.elim i j) h) hW
    (fun _ => by rwa [Circle.exp_surjective.range_comp])
  obtain ⟨hxb, hxc⟩ : x ∈ range b ∩ range c := hbc ▸ mem_singleton x
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, b (Circle.exp s₀) = x := by
    obtain ⟨u, rfl⟩ := hxb
    exact (Circle.exp_surjective u).imp fun s hs => by rw [hs]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, c (Circle.exp t₀) = x := by
    obtain ⟨u, rfl⟩ := hxc
    exact (Circle.exp_surjective u).imp fun s hs => by rw [hs]
  obtain ⟨η, hη, hη1, G, hG, hGG, ⟨σ, -, -, -, hσ⟩, hrad⟩ :=
    (hG₀ ()).exists_straighten (ι := Unit) (c := fun _ => c) (fun _ => hc)
      (fun i j _ _ _ => Subsingleton.elim i j) fun _ u s hus => by
        have e : bandDeriv (G₀ ()) (s, 0) (1, 0) = velocity b (Circle.exp s) :=
          ((hG₀ ()).curveVelocity_eq ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
            (Eventually.of_forall fun t => (hG₀0 () t).symm)).symm.trans
            (RegionIndex.curveVelocity_comp_exp (hγ.of_le (by simp)) s)
        have h := htr (Circle.exp s) u (by simpa using (hus.trans (hG₀0 () s)).symm)
        rw [e]
        intro h0
        refine h ?_
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
        linarith
  have hG0 : ∀ s, G (s, 0) = b (Circle.exp s) := fun s => (hGG s).trans (hG₀0 () s)
  have hGW : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∉ W := fun p hp => by
    rw [hσ p hp]
    exact hG₀W () _ (by simpa [abs_mul, abs_of_pos hη] using
      (mul_le_mul_of_nonneg_left hp.le hη.le).trans_lt (by linarith))
  have hH0' : ∀ t, H () (t, 0) = c (Circle.exp t) := fun t => hH0 () t
  have hGc : ∀ u : ℝ, |u| < 1 → G (s₀, u) ∈ range c := fun u hu => by
    refine (hrad.mem_iff () (s₀, u) hu).2 ?_
    show G₀ () (s₀, 0) ∈ range c
    rw [hG₀0 () s₀]
    exact ⟨_, ht₀.trans hs₀.symm⟩
  -- the change of coordinates at the crossing
  set A : ℝ × ℝ → S := fun q => G (s₀ + q.1, q.2) with hA
  have hHt : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (H ()) (t₀, 0) :=
    (hH ()).isLocalDiffeomorphAt _ (by simp)
  have hA0 : A 0 = H () (t₀, 0) := by simp [A, hG0, hH0', hs₀, ht₀]
  have hAc : Continuous A := hG.contMDiff.continuous.comp (by fun_prop)
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => hHt.localInverse (A q) - (t₀, 0)
  set O : Set (ℝ × ℝ) := (A ⁻¹' hHt.localInverse.source ∩ {q | |q.2| < 1}) ∩
    (fun q => hHt.localInverse (A q)) ⁻¹' {w | |w.2| < 1}
  have hAsrc : IsOpen (A ⁻¹' hHt.localInverse.source ∩ {q | |q.2| < 1}) :=
    (hHt.localInverse_open_source.preimage hAc).inter (isOpen_lt continuous_snd.abs
      continuous_const)
  have hΛA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q => hHt.localInverse (A q))
      (A ⁻¹' hHt.localInverse.source ∩ {q | |q.2| < 1}) :=
    hHt.contmdiffOn_localInverse.comp
      ((hG.contMDiff.comp (((contDiff_const (c := s₀)).add contDiff_fst).prodMk
        contDiff_snd).contMDiff).contMDiffOn) fun q hq => hq.1
  have hO : IsOpen O :=
    hΛA.continuousOn.isOpen_inter_preimage hAsrc (isOpen_lt continuous_snd.abs continuous_const)
  have hΛA0 : hHt.localInverse (A 0) = (t₀, 0) := by
    rw [hA0]
    exact hHt.localInverse_left_inv hHt.localInverse_mem_target
  have h0O : (0 : ℝ × ℝ) ∈ O := ⟨⟨by
    show A 0 ∈ hHt.localInverse.source
    rw [hA0]; exact hHt.localInverse_mem_source, by simp⟩, by simp [hΛA0]⟩
  have hΦd : ContDiffOn ℝ ∞ Φ O :=
    ((contMDiffOn_iff_contDiffOn.1 hΛA).mono inter_subset_left).sub contDiffOn_const
  have haxis : ∀ u, ((0 : ℝ), u) ∈ O → (Φ (0, u)).2 = 0 := fun u hu => by
    obtain ⟨v, hv⟩ := hGc u hu.1.2
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    have e : A (0, u) = G (s₀, u) := by simp [A]
    have := ((hH ()).injective (hHt.localInverse (A (0, u))) (t, 0) hu.2 (by simp) (by
      rw [hHt.localInverse_right_inv hu.1.1, e, hH0', hv])).1
    simpa [Φ] using this
  have hinj : Injective (fderiv ℝ Φ 0) := by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ => q + (s₀, 0)) 0 :=
      isLocalDiffeomorphAt_translate _ _
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ A 0 := by
      have h := IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S h1
        (hG.isLocalDiffeomorphAt ((0 : ℝ × ℝ) + (s₀, 0)) (by simp))
      rwa [show G ∘ (fun q : ℝ × ℝ => q + (s₀, 0)) = A from funext fun q => by
        simp [A, add_comm s₀, Prod.add_def]] at h
    have h3 := IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) h2
      (g := hHt.localInverse) (by rw [hA0]; exact hHt.localInverse_isLocalDiffeomorphAt)
    have h4 := (h3.bijective_mfderiv (by simp)).1
    rw [mfderiv_eq_fderiv] at h4
    rw [show fderiv ℝ Φ 0 = fderiv ℝ (hHt.localInverse ∘ A) 0 from fderiv_sub_const _]
    exact h4
  obtain ⟨T, l, ρ, τ, hl, hl1, hρ, hρ1, hT, hτ, hTper, hT0, hTbij, hTd, hTΦ⟩ :=
    exists_transitionBlend hO h0O hΦd (by simp [Φ, hΛA0]) haxis hinj
  -- the two formulas and their agreement
  set Ψh : ℝ × ℝ → S := fun p => G (s₀ + p.1, l * centred p.2)
  set Ψv : ℝ × ℝ → S := fun p => H () ((t₀, 0) + T (p.2, centred p.1))
  set Ψ : ℝ × ℝ → S := fun p => if |centred p.2| < 1 then Ψh p else Ψv p
  have hΨv : ∀ p : ℝ × ℝ, |centred p.1| < ρ → Ψ p = Ψv p := fun p hp => by
    by_cases h : |centred p.2| < 1
    · obtain ⟨hmem, m, hm⟩ := hTΦ p.2 (centred p.1) h hp
      obtain ⟨k, hk⟩ := exists_centred_add p.1
      simp only [Ψ, if_pos h, Ψh, Ψv, hm, Φ]
      rw [show ((t₀, 0) : ℝ × ℝ) + (hHt.localInverse (A (centred p.1, l * centred p.2)) - (t₀, 0) +
          ((m : ℝ) * (2 * π), 0)) =
          ((hHt.localInverse (A (centred p.1, l * centred p.2))).1 + m * (2 * π),
            (hHt.localInverse (A (centred p.1, l * centred p.2))).2) by ext <;> simp; ring,
        (hH ()).periodic_int, Prod.mk.eta, hHt.localInverse_right_inv hmem.1.1]
      simp only [A]
      rw [show s₀ + p.1 = s₀ + centred p.1 + k * (2 * π) by linarith, hG.periodic_int]
    · simp only [Ψ, if_neg h]
  have hper : ∀ p v, IsLatticeVector v → Ψ (p + v) = Ψ p := by
    rintro p v ⟨m, n, rfl⟩
    simp only [Ψ, Ψh, Ψv, Prod.fst_add, Prod.snd_add, centred_add_turns]
    rw [← add_assoc s₀, hG.periodic_int, hTper p.2 (centred p.1) n, ← add_assoc]
    congr 1
    generalize ((t₀, (0 : ℝ)) + T (p.2, centred p.1)) = w
    rw [show w + (((τ * n : ℤ) : ℝ) * (2 * π), (0 : ℝ)) =
      (w.1 + ((τ * n : ℤ) : ℝ) * (2 * π), w.2) by ext <;> simp, (hH ()).periodic_int]
  -- values on the lines
  have hline : ∀ (p : ℝ × ℝ) (n : ℤ), p.2 = n * (2 * π) → Ψ p = b (Circle.exp (s₀ + p.1)) :=
    fun p n hp => by
      have h0 : centred p.2 = 0 := by
        rw [hp, ← zero_add ((n : ℝ) * (2 * π)), centred_add_turns,
          centred_of_mem ⟨by linarith, by linarith⟩]
      simp [Ψ, Ψh, h0, hG0]
  have hcol : ∀ (p : ℝ × ℝ) (n : ℤ), p.1 = n * (2 * π) →
      Ψ p = c (Circle.exp (t₀ + (T (p.2, 0)).1)) := fun p n hp => by
    have h0 : centred p.1 = 0 := by
      rw [hp, ← zero_add ((n : ℝ) * (2 * π)), centred_add_turns,
        centred_of_mem ⟨by linarith, by linarith⟩]
    rw [hΨv p (by simpa [h0] using hρ)]
    simp only [Ψv, h0]
    rw [show ((t₀, 0) : ℝ × ℝ) + T (p.2, 0) = (t₀ + (T (p.2, 0)).1, 0) by
      ext <;> simp [hT0], hH0']
  -- where it is a local diffeomorphism off the closed set
  set U : Set (ℝ × ℝ) :=
    {p | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ Ψ p ∧ Ψ p ∉ W}
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun p ⟨hp, hpW⟩ => by
    filter_upwards [hp.contMDiffAt.continuousAt.preimage_mem_nhds (hW.isOpen_compl.mem_nhds hpW),
      hp.choose.open_source.mem_nhds hp.choose_spec.1] with q hqW hq
    exact ⟨⟨hp.choose, hq, hp.choose_spec.2⟩, hqW⟩
  have hUper : ∀ p v, IsLatticeVector v → p ∈ U → p + v ∈ U := fun p v hv hp => by
    refine ⟨?_, by rw [hper p v hv]; exact hp.2⟩
    have h := IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (isLocalDiffeomorphAt_translate (-v) (p + v))
      (g := Ψ) (by rw [add_neg_cancel_right]; exact hp.1)
    rwa [show Ψ ∘ (fun q => q + -v) = Ψ from funext fun q => hper q (-v) hv.neg] at h
  have hlU : latticeLines ⊆ U := by
    rintro p (⟨m, hm⟩ | ⟨n, hn⟩)
    · refine ⟨?_, fun h => disjoint_left.1 hcW ⟨_, rfl⟩ (hcol p m hm ▸ h)⟩
      have h0 : centred p.1 = 0 := by
        rw [hm, ← zero_add ((m : ℝ) * (2 * π)), centred_add_turns,
          centred_of_mem ⟨by linarith, by linarith⟩]
      obtain ⟨k, hk⟩ := eventually_centred_eq (show centred p.1 ≠ -π by linarith)
      have hp1 : p.1 - k * (2 * π) = 0 := hk.self_of_nhds.symm.trans h0
      set f : ℝ × ℝ → ℝ × ℝ := fun q => (t₀, 0) + T (q.2, q.1 - k * (2 * π))
      have hf : ContDiff ℝ ∞ f := contDiff_const.add
        (hT.comp (contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)))
      have hfd : HasFDerivAt f ((fderiv ℝ T (p.2, 0)).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
        have h1 : HasFDerivAt T (fderiv ℝ T (p.2, 0)) (p.2, p.1 - k * (2 * π)) := by
          rw [hp1]; exact (hT.differentiable (by simp) _).hasFDerivAt
        exact (h1.comp p (hasFDerivAt_snd.prodMk (hasFDerivAt_fst.sub_const _))).const_add _
      have hfl := isLocalDiffeomorphAt_plane (Eventually.of_forall fun q => hf.contDiffAt)
        (p := p) (by
          rw [hfd.fderiv]
          exact (hTd p.2).comp ⟨fun a a' h => by simpa [Prod.ext_iff, and_comm] using h,
            fun a => ⟨(a.2, a.1), rfl⟩⟩)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S hfl ((hH ()).isLocalDiffeomorphAt (f p)
          (by simp [f, hp1, hT0]))) ?_
      filter_upwards [continuous_fst.continuousAt.tendsto.eventually
        (eventually_abs_centred_lt (r := ρ) (by linarith) (show |centred p.1| < ρ by
          simpa [h0] using hρ)), continuous_fst.continuousAt.tendsto.eventually hk] with q hq hqk
      rw [hΨv q hq]
      simp [Ψv, f, hqk]
    · refine ⟨?_, fun h => disjoint_left.1 hbW ⟨_, rfl⟩ (hline p n hn ▸ h)⟩
      have h0 : centred p.2 = 0 := by
        rw [hn, ← zero_add ((n : ℝ) * (2 * π)), centred_add_turns,
          centred_of_mem ⟨by linarith, by linarith⟩]
      obtain ⟨k, hk⟩ := eventually_centred_eq (show centred p.2 ≠ -π by linarith)
      have hp2 : p.2 - k * (2 * π) = 0 := hk.self_of_nhds.symm.trans h0
      set f : ℝ × ℝ → ℝ × ℝ := fun q => (s₀ + q.1, l * (q.2 - k * (2 * π)))
      have hfd : HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (l • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
        (hasFDerivAt_fst.const_add _).prodMk ((hasFDerivAt_snd.sub_const _).const_mul l)
      have hfl := isLocalDiffeomorphAt_plane (p := p)
        (Eventually.of_forall fun q => (show ContDiff ℝ ∞ f by fun_prop).contDiffAt) (by
          rw [hfd.fderiv]
          exact ⟨fun a a' h => by simpa [Prod.ext_iff, hl.ne'] using h,
            fun a => ⟨(a.1, l⁻¹ * a.2), by simp [hl.ne']⟩⟩)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S hfl (hG.isLocalDiffeomorphAt (f p)
          (by simp [f, hp2]))) ?_
      filter_upwards [continuous_snd.continuousAt.tendsto.eventually
        (eventually_abs_centred_lt (r := 1) (by linarith) (show |centred p.2| < 1 by simp [h0])),
        continuous_snd.continuousAt.tendsto.eventually hk] with q hq hqk
      simp only [Ψ, if_pos hq, Ψh, f, comp_apply, hqk]
  obtain ⟨ε₁, hε₁, hsub⟩ := exists_cross_subset hUo hlU hUper
  -- the parameters of the two circles
  have hτ2 : (τ : ℝ) * τ = 1 := by rcases hτ with rfl | rfl <;> simp
  have hTinj : ∀ u u' : ℝ, ∀ j : ℤ, (T (u, 0)).1 = (T (u', 0)).1 + j * (2 * π) →
      u = u' + (τ * j : ℤ) * (2 * π) := fun u u' j h => hTbij.1 (by
    simp only [hTper, Prod.fst_add, h]
    push_cast
    linear_combination (-(j : ℝ) * (2 * π)) * hτ2)
  obtain ⟨k₀, hk₀⟩ : ∃ k : ℤ, (T ((0 : ℝ), 0)).1 = k * (2 * π) := by
    have h1 := hline (0, 0) 0 (by simp)
    rw [hcol (0, 0) 0 (by simp)] at h1
    simp only [add_zero, hs₀, ← ht₀] at h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.isEmbedding.injective h1)
    exact ⟨m, by linarith⟩
  have hexp : ∀ {f : Circle → S}, Injective f → ∀ a a' : ℝ,
      f (Circle.exp a) = f (Circle.exp a') → ∃ k : ℤ, a = a' + k * (2 * π) :=
    fun hf a a' h => Circle.exp_eq_exp.1 (hf h)
  have hmeet : ∀ (p : ℝ × ℝ) (m : ℤ), p.1 = m * (2 * π) → ∀ (q : ℝ × ℝ) (n : ℤ),
      q.2 = n * (2 * π) → Ψ p = Ψ q → IsLatticeVector (q - p) := fun p m hm q n hn he => by
    rw [hcol p m hm, hline q n hn] at he
    have hx' : c (Circle.exp (t₀ + (T (p.2, 0)).1)) = x :=
      hbc.subset ⟨he ▸ ⟨_, rfl⟩, ⟨_, rfl⟩⟩
    obtain ⟨i, hi⟩ := hexp hc.isEmbedding.injective _ _ (hx'.trans ht₀.symm)
    obtain ⟨j, hj⟩ := hexp hb.isEmbedding.injective _ _ ((he.symm.trans hx').trans hs₀.symm)
    have hp2 := hTinj p.2 0 (i - k₀) (by push_cast; linarith)
    refine ⟨j - m, n - τ * (i - k₀), Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_sub]
      push_cast
      linarith
    · simp only [Prod.snd_sub, hp2, hn]
      push_cast
      ring
  obtain ⟨ε₂, hε₂, hinj₂⟩ := exists_cross_injective hper
    (fun p hp => (hlU hp).1.contMDiffAt.continuousAt)
    (fun p hp => ⟨(hlU hp).1.choose.source,
      (hlU hp).1.choose.open_source.mem_nhds (hlU hp).1.choose_spec.1,
      fun a ha a' ha' h => (hlU hp).1.choose.toPartialEquiv.injOn ha ha'
        (((hlU hp).1.choose_spec.2 ha).symm.trans (h.trans ((hlU hp).1.choose_spec.2 ha')))⟩)
    (by
      rintro p (⟨m, hm⟩ | ⟨m, hm⟩) q (⟨n, hn⟩ | ⟨n, hn⟩) he
      · rw [hcol p m hm, hcol q n hn] at he
        obtain ⟨i, hi⟩ := hexp hc.isEmbedding.injective _ _ he
        have h := hTinj p.2 q.2 i (by linarith)
        exact ⟨n - m, -(τ * i), Prod.ext
          (by simp only [Prod.fst_sub]; push_cast; linarith)
          (by simp only [Prod.snd_sub]; push_cast; push_cast at h; linarith)⟩
      · exact hmeet p m hm q n hn he
      · have h := (hmeet q n hn p m hm he.symm).neg
        rwa [neg_sub] at h
      · rw [hline p m hm, hline q n hn] at he
        obtain ⟨i, hi⟩ := hexp hb.isEmbedding.injective _ _ he
        exact ⟨-i, n - m, Prod.ext
          (by simp only [Prod.fst_sub]; push_cast; linarith)
          (by simp only [Prod.snd_sub]; push_cast; linarith)⟩)
  have hmono : ∀ p ∈ cross (min ε₁ ε₂), p ∈ cross ε₁ ∧ p ∈ cross ε₂ := fun p hp =>
    ⟨hp.imp (·.trans_le (min_le_left _ _)) (·.trans_le (min_le_left _ _)),
      hp.imp (·.trans_le (min_le_right _ _)) (·.trans_le (min_le_right _ _))⟩
  refine ⟨Ψ, min ε₁ ε₂, lt_min hε₁ hε₂, hper, fun p hp => (hsub (hmono p hp).1).1,
    fun p hp => (hsub (hmono p hp).1).2,
    fun p hp q hq => hinj₂ p (hmono p hp).2 q (hmono q hq).2, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective v
      exact ⟨s - s₀, (hline (s - s₀, 0) 0 (by simp)).trans (by simp)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, (hline (u, 0) 0 (by simp)).symm⟩
  · ext y
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective v
      obtain ⟨u, hu⟩ := hTbij.2 (t - t₀)
      exact ⟨u, (hcol (0, u) 0 (by simp)).trans (by simp only [hu, add_sub_cancel])⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, (hcol (0, u) 0 (by simp)).symm⟩

end FloerTheory.AbsoluteGrading
