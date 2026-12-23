/-
The normal form of a circle and its translate.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TranslateLens
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateSweep
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining

/-!
# The normal form of a translate

Let the circle `b i` and the circle `c j` of two attaching families meet twice and let a function
vanish on the basepoint and the other circles and change by one or minus one across each of the
two.  If it takes both values one and minus one next to a crossing, then there is a band about
`b i` off the basepoint and the other circles in which `c j` is the wave of height a quarter: the
pair is that of a circle and its small translate.

## Main results

* `FloerTheory.AbsoluteGrading.exists_band_wave_of_unitJump`: the band, from bands about the two.
* `FloerTheory.AbsoluteGrading.exists_translate_band`: the band.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric FloerAnalysis HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv wave exists_isBand)
open HeegaardFloer.CurveFamily (IsCurveFamily)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- The height of a band is a height of its core. -/
theorem isSided_height {G : ℝ × ℝ → S} (hG : IsBand G) {g : S → ℝ}
    (hg : ∀ p : ℝ × ℝ, |p.2| < 1 → g (G p) = p.2) : IsSided (range fun s => G (s, 0)) g := by
  rintro K hK x ⟨s, rfl⟩ hx
  obtain ⟨N, hN, hsub, hd, hp, hm, hcp, hcm⟩ := exists_sides_of_core hG hg hK hx
  exact ⟨N, hN, hd, fun y hy => height_eq_zero_iff hG hg (hsub hy), hp, hm, hcp, hcm⟩

/-- A jump by one across a circle is a unit jump across the core of a band about it. -/
theorem hasUnitJump_of_hasCircleJump {G : ℝ × ℝ → S} (hG : IsBand G) {g : S → ℝ}
    (hg : ∀ p : ℝ × ℝ, |p.2| < 1 → g (G p) = p.2) {e : Circle → S} (hinj : Injective e)
    (he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => e (Circle.exp θ))
    (hv : ∀ s, velocity e s ≠ 0) (hcore : (range fun s => G (s, 0)) = range e) {P : S → ℤ}
    {C : Set S} (hC : IsClosed C) {k : ℤ} (hP : HasCircleJump P C e k) (hk : k.natAbs = 1) :
    HasUnitJump (range fun s => G (s, 0)) C g P := by
  intro x hx hxC N hN p m hp hm
  obtain ⟨u, rfl⟩ : x ∈ range e := hcore ▸ hx
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hO : IsOpen (G '' {p : ℝ × ℝ | |p.2| < 1}) := isOpen_image_band hG isOpen_strip fun _ h => h
  have hmem : e (Circle.exp θ) ∈ G '' {p : ℝ × ℝ | |p.2| < 1} := by
    obtain ⟨s, hs⟩ := hx
    exact ⟨(s, 0), by simp, hs⟩
  rw [← hk]
  exact natAbs_sub_of_hasCircleJump hinj he hv hC hP (by omega) hxC
    (inter_mem hN (hO.mem_nhds hmem))
    (fun y hy h0 => hcore ▸ (height_eq_zero_iff hG hg hy.2).1 h0)
    (fun y hy => hp y hy.1) fun y hy => hm y hy.1

omit [RiemannSurface S] in
/-- Two bands whose cores cross transversally at a point have crossing heights there. -/
theorem exists_isHeightCrossing {G H : ℝ × ℝ → S} (hG : IsBand G) (hH : IsBand H) {g h : S → ℝ}
    (hg : ∀ p : ℝ × ℝ, |p.2| < 1 → g (G p) = p.2)
    (hgs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ g (G '' {p | |p.2| < 1}))
    (hh : ∀ p : ℝ × ℝ, |p.2| < 1 → h (H p) = p.2)
    (hhs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h (H '' {p | |p.2| < 1})) {a b : ℝ}
    (hab : H (b, 0) = G (a, 0))
    (hx : signedArea (bandDeriv G (a, 0) (1, 0)) (bandDeriv H (b, 0) (1, 0)) ≠ 0) :
    ∃ U, IsHeightCrossing (fun s => G (s, 0)) (fun r => H (r, 0)) g h (G (a, 0)) U := by
  obtain ⟨e, ε, D, hε, hD, hder, hec, hopen, he0, he⟩ :=
    exists_crossing_coordinates hG hH hg hh hhs hab hx
  have hswap : signedArea (bandDeriv H (b, 0) (1, 0)) (bandDeriv G (a, 0) (1, 0)) ≠ 0 := fun h0 =>
    hx (by simp only [signedArea] at h0 ⊢; linarith)
  obtain ⟨-, -, D', -, hD', hder', -⟩ := exists_crossing_coordinates hH hG hh hg hgs hab.symm hswap
  refine ⟨e '' ball 0 ε, hopen, ⟨0, mem_ball_self hε, he0⟩,
    hgs.continuousOn.mono (image_subset_iff.2 fun u hu => (he u hu).1),
    hhs.continuousOn.mono (image_subset_iff.2 fun u hu => (he u hu).2.1), ?_, ?_, ?_,
    ⟨a, D, rfl, hD, hder⟩, b, D', hab, hD', hder'⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact height_eq_zero_iff hG hg (he u hu).1
  · rintro _ ⟨u, hu, rfl⟩
    exact height_eq_zero_iff hH hh (he u hu).2.1
  · intro σ τ _ _
    have himg : e '' ball 0 ε ∩ {x | 0 < σ * g x ∧ 0 < τ * h x} =
        e '' (ball 0 ε ∩ ({u | 0 < σ * u.2} ∩ {u | 0 < τ * u.1})) := by
      ext x
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, h1, h2⟩
        rw [(he u hu).2.2.2] at h1
        rw [(he u hu).2.2.1] at h2
        exact ⟨u, ⟨hu, h1, h2⟩, rfl⟩
      · rintro ⟨u, ⟨hu, h1, h2⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, ?_, ?_⟩
        · rw [(he u hu).2.2.2]
          exact h1
        · rw [(he u hu).2.2.1]
          exact h2
    rw [himg]
    exact ((convex_ball (0 : ℝ × ℝ) ε).inter
      ((convex_halfSpace_gt (σ • LinearMap.snd ℝ ℝ ℝ).isLinear 0).inter
        (convex_halfSpace_gt (τ • LinearMap.fst ℝ ℝ ℝ).isLinear 0))).isPreconnected.image e
      (hec.mono inter_subset_left)

omit [RiemannSurface S] in
/-- A height rises along some vector at the core. -/
theorem exists_rate_pos {G : ℝ × ℝ → S} (hG : IsBand G) {g₀ g : S → ℝ}
    (hg₀ : ∀ p : ℝ × ℝ, |p.2| < 1 → g₀ (G p) = p.2)
    (hgs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ g (G '' {p | |p.2| < 1})) (hg : g = g₀ ∨ g = -g₀) {x : S}
    (hx : x ∈ range fun s => G (s, 0)) : ∃ v : TangentSpace 𝓘(ℝ, ℂ) x, 0 < rate g x v := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨σ, hσ, hgσ⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ g = fun x => σ * g₀ x := by
    rcases hg with rfl | rfl
    exacts [⟨1, one_ne_zero, by simp⟩, ⟨-1, by norm_num, by ext; simp⟩]
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, 0) (0, σ), ?_⟩
  rw [rate_mfderiv (hG.contMDiff.mdifferentiableAt (by simp))
    ((hgs.contMDiffAt ((isOpen_image_band hG isOpen_strip fun _ h => h).mem_nhds
      ⟨(s, 0), by simp, rfl⟩)).mdifferentiableAt (by simp))]
  have hd : HasFDerivAt (g ∘ G) (σ • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) := by
    refine ((hasFDerivAt_snd (p := ((s, 0) : ℝ × ℝ))).const_smul σ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_strip.mem_nhds (show |((s, 0) : ℝ × ℝ).2| < 1 by simp)] with p hp
    simp [hgσ, hg₀ p hp]
  rw [hd.fderiv]
  simpa using mul_self_pos.2 hσ

/-- **The wave of two circles with a unit jump across each**, from bands about them. -/
theorem exists_band_wave_of_unitJump [CompactSpace S] {d : ℕ} (hS : Surface.IsOfType S d 0 0)
    {b : Fin d → Circle → S} (hb : MOV.IsSystem ∅ b) {i : Fin d} {G H : ℝ × ℝ → S} (hG : IsBand G)
    (hH : IsBand H) (hcore : (range fun s => G (s, 0)) = range (b i)) {W : Set S} (hW : IsClosed W)
    (hbW : ∀ m, m ≠ i → range (b m) ⊆ W) (hGW : Disjoint (G '' {p | |p.2| < 1}) W)
    (hWd : Disjoint W ((range fun s => G (s, 0)) ∪ range fun r => H (r, 0))) {g₀ h₀ : S → ℝ}
    (hg₀ : ∀ p : ℝ × ℝ, |p.2| < 1 → g₀ (G p) = p.2)
    (hg₀s : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ g₀ (G '' {p | |p.2| < 1}))
    (hh₀ : ∀ p : ℝ × ℝ, |p.2| < 1 → h₀ (H p) = p.2)
    (hh₀s : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h₀ (H '' {p | |p.2| < 1}))
    (htrans : ∀ s r, H (r, 0) = G (s, 0) →
      signedArea (bandDeriv G (s, 0) (1, 0)) (bandDeriv H (r, 0) (1, 0)) ≠ 0)
    (htwo : ((range fun s => G (s, 0)) ∩ range fun r => H (r, 0)).ncard = 2) {P : S → ℤ}
    (hloc : ∀ x ∉ (range fun s => G (s, 0)) ∪ (range fun r => H (r, 0)), ∀ᶠ y in 𝓝 x, P y = P x)
    (hP0 : ∀ x ∈ W, P x = 0)
    (hjB : HasUnitJump (range fun s => G (s, 0)) (range fun r => H (r, 0)) g₀ P)
    (hjC : HasUnitJump (range fun r => H (r, 0)) (range fun s => G (s, 0)) h₀ P)
    (hpm : ∃ x ∈ (range fun s => G (s, 0)) ∩ (range fun r => H (r, 0)),
      x ∈ closure (((range fun s => G (s, 0)) ∪ range fun r => H (r, 0))ᶜ ∩ {y | P y = 1}) ∧
        x ∈ closure (((range fun s => G (s, 0)) ∪ range fun r => H (r, 0))ᶜ ∩ {y | P y = -1})) :
    ∃ G' : ℝ × ℝ → S, IsBand G' ∧ (∀ p, G' p ∉ W) ∧
      (range fun s => G' (s, 0)) = (range fun s => G (s, 0)) ∧
      (range fun s => G' (s, wave (1 / 4, 0) s)) = range fun r => H (r, 0) := by
  have := SmoothEmbedding.isManifold_real S
  have hderiv : ∀ {K : ℝ × ℝ → S}, IsBand K → ∀ s,
      curveVelocity (fun u => K (u, 0)) s = bandDeriv K (s, 0) (1, 0) := fun hK s =>
    hK.curveVelocity_eq (q := fun u => (u, (0 : ℝ)))
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))) (Eventually.of_forall fun _ => rfl)
  have hvel : ∀ {K : ℝ × ℝ → S}, IsBand K → ∀ s, curveVelocity (fun u => K (u, 0)) s ≠ 0 :=
    fun hK s h0 => one_ne_zero (congrArg Prod.fst
      (hK.bandDeriv_injective (p := (s, 0)) (by simp)
        (((hderiv hK s).symm.trans h0).trans (map_zero _).symm)))
  have hsm : ∀ {K : ℝ × ℝ → S}, IsBand K →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun u : ℝ => K (u, 0) := fun hK =>
    hK.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hclosed : ∀ {K : ℝ × ℝ → S}, IsBand K → IsClosed (range fun u : ℝ => K (u, 0)) := fun hK =>
    ((show Periodic (fun u : ℝ => _) (2 * π) from fun u => hK.periodic u 0).compact_of_continuous
      Real.two_pi_pos.ne' (hsm hK).continuous).isClosed
  have hcr : ∀ x ∈ (range fun s => G (s, 0)) ∩ range fun r => H (r, 0),
      ∃ U, IsHeightCrossing (fun s => G (s, 0)) (fun r => H (r, 0)) g₀ h₀ x U := by
    rintro x ⟨⟨s, rfl⟩, r, hr⟩
    exact exists_isHeightCrossing hG hH hg₀ hg₀s hh₀ hh₀s hr (htrans s r hr)
  have hsB := isSided_height hG hg₀
  have hsC := isSided_height hH hh₀
  have hcont : ∀ {K : ℝ × ℝ → S}, IsBand K → Continuous fun s => K (s, 0) := fun hK =>
    hK.contMDiff.continuous.comp (by fun_prop)
  have hinjK : ∀ {K : ℝ × ℝ → S}, IsBand K → ∀ s t, K (s, 0) = K (t, 0) →
      ∃ n : ℤ, s - t = n * (2 * π) := fun hK s t he =>
    (hK.injective (s, 0) (t, 0) (by simp) (by simp) he).2
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨g, h, Rp, Rm, hg, hh, hRp, hRm, hsub⟩ := exists_isLensRegion (W := W)
    (γ := fun s => G (s, 0)) (δ := fun r => H (r, 0))
    hloc (hcont hG) (hcont hH) (hclosed hG)
    (hclosed hH) (fun s => hG.periodic s 0) (fun s => hH.periodic s 0)
    (hinjK hG) (hinjK hH) hsB hsC hjB hjC hcr htwo hP0 hWd hpm
  have hOG := isOpen_image_band hG isOpen_strip fun _ h => h
  have hOH := isOpen_image_band hH isOpen_strip fun _ h => h
  have hsigns : ∀ {f f₀ : S → ℝ}, (f = f₀ ∨ f = -f₀) → (-f = f₀ ∨ -f = -f₀) := fun {f f₀} h => by
    rcases h with rfl | rfl
    exacts [Or.inr rfl, Or.inl (neg_neg _)]
  have hsided : ∀ {B : Set S} {f f₀ : S → ℝ}, IsSided B f₀ → (f = f₀ ∨ f = -f₀) → IsSided B f :=
    fun {B f f₀} hs h => by rcases h with rfl | rfl; exacts [hs, hs.neg]
  have hsmooth : ∀ {O : Set S} {f f₀ : S → ℝ}, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f₀ O →
      (f = f₀ ∨ f = -f₀) → ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f O :=
    fun {O f f₀} hs h => by rcases h with rfl | rfl; exacts [hs, hs.neg]
  have hzero : ∀ {K : ℝ × ℝ → S} {f f₀ : S → ℝ}, IsBand K →
      (∀ p : ℝ × ℝ, |p.2| < 1 → f₀ (K p) = p.2) → (f = f₀ ∨ f = -f₀) →
      ∀ x ∈ K '' {p | |p.2| < 1}, f x = 0 ↔ x ∈ range fun s => K (s, 0) :=
    fun {K f f₀} hK hf₀ h x hx => by
      rw [← height_eq_zero_iff hK hf₀ hx]
      rcases h with rfl | rfl <;> simp
  obtain ⟨G', hG', hW', hc', hw'⟩ := exists_sweep_wave (γ := fun s => G (s, 0))
    (δ := fun r => H (r, 0)) (W := W)
    (hsm hG) (fun s => hG.periodic s 0) (hinjK hG)
    (hvel hG)
    (hsm hH) (fun s => hH.periodic s 0) (hinjK hH)
    (hvel hH)
    hOG (fun x ⟨s, hs⟩ => ⟨(s, 0), by simp, hs⟩) (hsmooth hg₀s hg) (hzero hG hg₀ hg)
    (fun x hx => exists_rate_pos hG hg₀ (hsmooth hg₀s hg) hg hx)
    hOH (fun x ⟨s, hs⟩ => ⟨(s, 0), by simp, hs⟩) (hsmooth hh₀s hh) (hzero hH hh₀ hh)
    (hsided hsC hh) hRp hRm hsub
    (exists_lens_function hS hb i hG hH hcore hGW hbW hg₀ hg₀s hh₀ hh₀s hg hh (hsided hsB hg)
      (hsided hsC hh) htrans hRp)
    (exists_lens_function hS hb i hG hH hcore hGW hbW hg₀ hg₀s hh₀ hh₀s (hsigns hg) (hsigns hh)
      (hsided hsB (hsigns hg)) (hsided hsC (hsigns hh)) htrans hRm)
    hW hWd
    (fun r s he h0 => by
      refine htrans s r he.symm ?_
      rw [hderiv hH, hderiv hG] at h0
      simp only [signedArea] at h0 ⊢
      linarith)
    (by rw [inter_comm]; exact htwo)
  exact ⟨G', hG', hW', hc', hw'⟩

/-- **The normal form of a translate.** -/
theorem exists_translate_band [CompactSpace S] {d : ℕ} (hS : Surface.IsOfType S d 0 0)
    {b c : Fin d → Circle → S} {z : S} (hb : IsAttachingFamily b z) (hc : IsAttachingFamily c z)
    (htr : IsTransversePair b c) {i j : Fin d}
    (hbc : ∀ k, k ≠ i → Disjoint (range (b k)) (range (c j)))
    (hcb : ∀ l, l ≠ j → Disjoint (range (b i)) (range (c l)))
    (htwo : (range (b i) ∩ range (c j)).ncard = 2) {P : S → ℤ}
    (hloc : ∀ x ∉ range (b i) ∪ range (c j), ∀ᶠ y in 𝓝 x, P y = P x)
    (hP0 : ∀ x ∈ insert z (otherCircles b ∅ i ∪ otherCircles c ∅ j), P x = 0) {k l : ℤ}
    (hjb : HasCircleJump P (range (c j)) (b i) k) (hjc : HasCircleJump P (range (b i)) (c j) l)
    (hk : k.natAbs = 1) (hl : l.natAbs = 1)
    (hpm : ∃ x ∈ range (b i) ∩ range (c j),
      x ∈ closure ((range (b i) ∪ range (c j))ᶜ ∩ {y | P y = 1}) ∧
        x ∈ closure ((range (b i) ∪ range (c j))ᶜ ∩ {y | P y = -1})) :
    ∃ G : ℝ × ℝ → S, IsBand G ∧
      (∀ p, G p ∉ insert z (otherCircles b ∅ i ∪ otherCircles c ∅ j)) ∧
      (range fun s => G (s, 0)) = range (b i) ∧
      (range fun s => G (s, wave (1 / 4, 0) s)) = range (c j) := by
  have := SmoothEmbedding.isManifold_real S
  have hbf := Diag.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2.1
  have hcf := Diag.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2.1
  set W := insert z (otherCircles b ∅ i ∪ otherCircles c ∅ j)
  have hcl : ∀ {f : Fin d → Circle → S}, IsCurveFamily f → ∀ m, IsClosed (range (f m)) :=
    fun hf m => (isCompact_range (hf.continuous m)).isClosed
  have hother : ∀ {f : Fin d → Circle → S} (m : Fin d), IsCurveFamily f →
      IsClosed (otherCircles f ∅ m) := fun {f} m hf => by
    simp only [otherCircles, empty_union]
    exact Set.Finite.isClosed_biUnion (toFinite _) fun n _ => hcl hf n
  have hW : IsClosed W := isClosed_singleton.union ((hother i hbf).union (hother j hcf))
  -- the two circles on the line
  set γ₀ : ℝ → S := fun s => b i (Circle.exp s)
  set δ₀ : ℝ → S := fun s => c j (Circle.exp s)
  have hrange : ∀ f : Circle → S, (range fun s : ℝ => f (Circle.exp s)) = range f := fun f =>
    Circle.exp_surjective.range_comp f
  have hWd : Disjoint W (range (b i) ∪ range (c j)) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    simp only [W, mem_insert_iff, otherCircles, empty_union, mem_union, mem_iUnion,
      exists_prop, mem_ofPred_eq] at hx
    rcases hx with rfl | ⟨m, hm, hxm⟩ | ⟨m, hm, hxm⟩
    · rcases hx' with hx' | hx'
      · exact hb.2.2.2 (mem_iUnion.2 ⟨i, hx'⟩)
      · exact hc.2.2.2 (mem_iUnion.2 ⟨j, hx'⟩)
    · rcases hx' with hx' | hx'
      · exact disjoint_left.1 (hb.2.1 hm) hxm hx'
      · exact disjoint_left.1 (hbc m hm) hxm hx'
    · rcases hx' with hx' | hx'
      · exact disjoint_left.1 (hcb m hm) hx' hxm
      · exact disjoint_left.1 (hc.2.1 hm) hxm hx'
  have hsm : ∀ {f : Fin d → Circle → S}, (∀ m, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (f m)) →
      ∀ m, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun s : ℝ => f m (Circle.exp s) :=
    fun hf m => (hf m).contMDiff.comp (contMDiff_circleExp.of_le le_top)
  have hinj : ∀ {f : Fin d → Circle → S}, IsCurveFamily f → ∀ m (s t : ℝ),
      f m (Circle.exp s) = f m (Circle.exp t) → ∃ n : ℤ, s - t = n * (2 * π) := fun hf m s t he =>
    (Circle.exp_eq_exp.1 (hf.injective m he)).imp fun n hn => sub_eq_iff_eq_add'.2 hn
  have hper : ∀ (f : Circle → S), Periodic (fun s : ℝ => f (Circle.exp s)) (2 * π) := fun f s => by
    simp
  have hvel : ∀ {f : Fin d → Circle → S}, IsCurveFamily f → ∀ m s,
      curveVelocity (fun s : ℝ => f m (Circle.exp s)) s ≠ 0 := fun hf m s => by
    rw [FloerAnalysis.RegionIndex.curveVelocity_comp_exp (hf.contMDiff m)]
    exact hf.velocity_ne_zero m _
  obtain ⟨G₁, hG₁, hG₀, hGW, -⟩ := exists_isBand (n := Unit) (γ := fun _ => γ₀)
    (fun _ => hsm hb.1 i) (fun _ => hper _) (fun _ => hvel hbf i) (fun _ => hinj hbf i)
    (fun u v huv => absurd (Subsingleton.elim u v) huv) hW
    (fun _ => by rw [hrange (b i)]; exact disjoint_left.2 fun x hx hxW =>
      disjoint_left.1 hWd hxW (Or.inl hx))
  obtain ⟨H₁, hH₁, hH₀, hHW, -⟩ := exists_isBand (n := Unit) (γ := fun _ => δ₀)
    (fun _ => hsm hc.1 j) (fun _ => hper _) (fun _ => hvel hcf j) (fun _ => hinj hcf j)
    (fun u v huv => absurd (Subsingleton.elim u v) huv) hW
    (fun _ => by rw [hrange (c j)]; exact disjoint_left.2 fun x hx hxW =>
      disjoint_left.1 hWd hxW (Or.inr hx))
  set G := G₁ ()
  set H := H₁ ()
  have hG := hG₁ ()
  have hH := hH₁ ()
  have eG : (fun s => G (s, 0)) = γ₀ := funext (hG₀ ())
  have eH : (fun s => H (s, 0)) = δ₀ := funext (hH₀ ())
  have hcore : (range fun s => G (s, 0)) = range (b i) := by rw [eG]; exact hrange (b i)
  have hcore' : (range fun s => H (s, 0)) = range (c j) := by rw [eH]; exact hrange (c j)
  obtain ⟨g₀, hg₀s, hg₀⟩ := exists_height hG
  obtain ⟨h₀, hh₀s, hh₀⟩ := exists_height hH
  have hderiv : ∀ {K : ℝ × ℝ → S}, IsBand K → ∀ s,
      curveVelocity (fun u => K (u, 0)) s = bandDeriv K (s, 0) (1, 0) := fun hK s =>
    hK.curveVelocity_eq (q := fun u => (u, (0 : ℝ)))
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))) (Eventually.of_forall fun _ => rfl)
  have htrans : ∀ s r, H (r, 0) = G (s, 0) →
      signedArea (bandDeriv G (s, 0) (1, 0)) (bandDeriv H (r, 0) (1, 0)) ≠ 0 := fun s r he h0 => by
    rw [← hderiv hG, ← hderiv hH, eG, eH, FloerAnalysis.RegionIndex.curveVelocity_comp_exp (hbf.contMDiff i),
      FloerAnalysis.RegionIndex.curveVelocity_comp_exp (hcf.contMDiff j)] at h0
    have he' : b i (Circle.exp s) = c j (Circle.exp r) :=
      ((hG₀ () s).symm.trans he.symm).trans (hH₀ () r)
    refine htr i j _ _ he' ?_
    have e0 : ((starRingEnd ℂ) (velocity (b i) (Circle.exp s)) *
        velocity (c j) (Circle.exp r)).im = 0 := by
      rw [← h0]
      simp [signedArea]
      exact rfl
    simp [crossingSign, e0]
  have hjB : HasUnitJump (range fun s => G (s, 0)) (range fun r => H (r, 0)) g₀ P :=
    hasUnitJump_of_hasCircleJump hG hg₀ (hbf.injective i) (hbf.contMDiff i)
      (hbf.velocity_ne_zero i) hcore (hcore'.symm ▸ hcl hcf j) (by rwa [hcore']) hk
  have hjC : HasUnitJump (range fun r => H (r, 0)) (range fun s => G (s, 0)) h₀ P :=
    hasUnitJump_of_hasCircleJump hH hh₀ (hcf.injective j) (hcf.contMDiff j)
      (hcf.velocity_ne_zero j) hcore' (hcore.symm ▸ hcl hbf i) (by rwa [hcore]) hl
  obtain ⟨G', hG', hW', hc', hw'⟩ := exists_band_wave_of_unitJump (W := W) hS
    ⟨hb.1, hb.2.1, fun _ => disjoint_empty _, hb.2.2.1⟩ hG hH hcore hW
    (fun m hm x hx => Or.inr (Or.inl (Or.inr (mem_iUnion₂.2 ⟨m, hm, hx⟩))))
    (disjoint_left.2 fun x ⟨p, hp, e⟩ hxW => hGW () p hp (show G₁ () p ∈ W from e ▸ hxW))
    (by rw [hcore, hcore']; exact hWd) hg₀ hg₀s hh₀ hh₀s htrans (by rwa [hcore, hcore'])
    (by rw [hcore, hcore']; exact hloc) hP0 hjB hjC (by rw [hcore, hcore']; exact hpm)
  exact ⟨G', hG', hW', hc'.trans hcore, hw'.trans hcore'⟩

end FloerTheory.AbsoluteGrading
