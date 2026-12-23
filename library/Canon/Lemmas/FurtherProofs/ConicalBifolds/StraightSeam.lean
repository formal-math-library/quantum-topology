/-
Radial data along a straight seam are unique up to homeomorphisms which lift.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FrameChange
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FrameFamilies
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LineInverse
import Canon.Lemmas.FurtherProofs.ConicalBifolds.TameIsotopy

/-!
# Radial data along a straight seam

Two radial data along a straight seam are joined by a segment of radial data.  The coordinates in
which these are standard, composed with the maps which carry the model rays to the rays of the
coordinates, form an isotopy along the seam.  It ends in a homeomorphism which lifts to the
quotients by the even sign changes of three axes.

## Main results

* `FoamBifolds.exists_homeomorph_of_isFrameFamily`: families of coordinates give homeomorphisms.
* `FoamBifolds.exists_homeomorph_isFoldMap_of_flat`: two radial data along a straight seam which
  agree at its ends differ by a homeomorphism which lifts.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb GaugeAnalysis.WebAtlas

set_option maxSynthPendingDepth 3

noncomputable section

namespace FoamBifolds

variable {S Z : Set SpaceTime} {E : ℝ → SpaceTime → SpaceTime} {E₁ : SpaceTime → SpaceTime}
  {G : ℝ → SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ}
  {G₁ : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {Ψ : (ℝ × ℝ) × Space → SpaceTime}
  {m : ℝ × ℝ → Fin 3 → Space} {θ : ℝ → ℝ} {s₀ : ℝ}

/-- In a family of coordinates one may choose the parameter at each point of the line. -/
theorem isNormalFrame_of_isFrameFamily (hZ : Z = {q | q.2 = 0}) (hθ : ContDiff ℝ ∞ θ)
    (h : ∀ᶠ q in 𝓝 ((θ s₀, s₀), (0 : Space)), IsFrameFamily S E G Ψ m q)
    (hE : ∀ᶠ q : ℝ × SpaceTime in 𝓝 (s₀, (s₀, 0)),
      E (θ q.1) q.2 = E₁ q.2 ∧ G (θ q.1) q.2 = G₁ q.2) :
    IsNormalFrame S Z E₁ G₁ (fun q => Ψ ((θ (q.1 + s₀), q.1 + s₀), q.2))
      fun s => m (θ (s + s₀), s + s₀) := by
  let κ (q : SpaceTime) : (ℝ × ℝ) × Space := ((θ (q.1 + s₀), q.1 + s₀), q.2)
  have hκ : ContDiff ℝ ∞ κ := by fun_prop
  have hκ0 : Tendsto κ (𝓝 0) (𝓝 ((θ s₀, s₀), 0)) := hκ.continuous.tendsto' _ _ (by simp [κ])
  have h1 : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (fun q => Ψ (κ q)) q ∧ IsFrameFamily S E G Ψ m (κ q) ∧
      ∀ v, fderiv ℝ (fun q => Ψ (κ q)) q (0, v) = fderiv ℝ Ψ (κ q) (0, v) := by
    filter_upwards [hκ0.eventually h] with q hq
    have h2 := hq.contDiffAt.comp q hκ.contDiffAt
    exact ⟨h2, hq, fun v => (fderiv_apply_zero_left (h2.differentiableAt (by simp)) v).trans
      (fderiv_apply_zero_left (hq.contDiffAt.differentiableAt (by simp)) v).symm⟩
  have hs : Tendsto (fun s : ℝ => ((s, 0) : SpaceTime)) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  have hΨ : Tendsto (fun q : SpaceTime => (q.1 + s₀, Ψ (κ q))) (𝓝 0) (𝓝 (s₀, (s₀, 0))) := by
    have h2 := h1.self_of_nhds
    have h3 : Ψ (κ 0) = (s₀, 0) := by simpa [κ] using h2.2.1.fixed
    refine ((continuous_fst.add continuous_const).tendsto' _ _ (zero_add _)).prodMk_nhds ?_
    simpa only [ContinuousAt, h3] using h2.1.continuousAt
  refine ⟨⟨?_, ?_, h1.mono fun q hq => ?_⟩, ?_, ?_⟩
  · refine isLocalDiffeomorphAt_of_apply_zero (c := s₀) (h1.mono fun q hq => hq.1) ?_ fun v hv => ?_
    · exact (hs.eventually h1).mono fun r hr => hr.2.1.fixed
    · obtain ⟨-, h2, h3⟩ := h1.self_of_nhds
      exact h2.injective v ((congrArg Prod.snd (h3 v)).symm.trans hv)
  · filter_upwards [hs.eventually h1] with s h2
    exact ⟨h2.2.1.contDiffAt_directions.comp (f := fun s => (θ (s + s₀), s + s₀)) s (by fun_prop),
      h2.2.1.norm_eq_one, h2.2.1.ne⟩
  · subst hZ
    exact hq.2.1.mem_iff
  · filter_upwards [h1, hΨ.eventually hE] with q h2 h3
    exact h3.1.symm.trans (h2.2.1.radial.symm.trans (h2.2.2 _).symm)
  · filter_upwards [hs.eventually h1, hs.eventually (hΨ.eventually hE)] with s h2 h3 v w
    have h4 : Ψ (κ (s, 0)) = (s + s₀, 0) := h2.2.1.fixed
    have h5 := h2.2.1.inner v w
    rw [← h3.2, h2.2.2, h2.2.2, h4]
    exact h5

/-- The rays in the directions `m` come from the model rays. -/
theorem radial_rayMap_mem_rays_iff {m : Fin 3 → Space} (hm : ∀ i, ‖m i‖ = 1)
    (hne : ∀ i j, i ≠ j → m i ≠ m j) (x : Space) :
    radial (rayMap m) x ∈ rays m ↔ x ∈ rays modelDirections := by
  obtain ⟨R, hR⟩ := exists_inverse_radial_rayMap
  refine exists_congr fun i => exists_congr fun t => and_congr_right fun ht => ?_
  rw [← radial_rayMap_modelDirections hm hne, ← radial_smul _ ht]
  exact ⟨fun h => by rw [← (hR m hm hne x).1, h, (hR m hm hne _).1], fun h => by rw [h]⟩

/-- **Families of coordinates along a straight seam give homeomorphisms.** -/
theorem exists_homeomorph_of_isFrameFamily {O : Set SpaceTime} {a b : ℝ} {β : ℝ → ℝ} (hO : IsOpen O)
    (hab : Icc a b ×ˢ {0} ⊆ O) (hβ : ContDiff ℝ ∞ β) (hβ1 : ∀ s, β s ∈ Icc (0 : ℝ) 1)
    (hβ0 : ∀ s ∈ Icc a b, s ∉ Ioo a b → ∀ᶠ σ in 𝓝 s, β σ = 0)
    (h : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, ∀ᶠ q in 𝓝 (p, (0 : Space)), IsFrameFamily S E G Ψ m q) :
    ∃ H : SpaceTime ≃ₜ SpaceTime, (∀ x, H x ∈ S ↔ x ∈ S) ∧
      (∀ x, x ∉ O ∩ Icc a b ×ˢ univ → H x = x) ∧
      (∀ x, x.2 ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ H x) ∧
      ∀ s ∈ Icc a b, H (s, 0) = (s, 0) ∧ ∀ᶠ x in 𝓝 (s, 0),
        H (Ψ ((0 * β x.1, x.1), radial (rayMap (m (0 * β x.1, x.1))) x.2)) =
          Ψ ((1 * β x.1, x.1), radial (rayMap (m (1 * β x.1, x.1))) x.2) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨R, hR⟩ := exists_inverse_radial_rayMap
  let κ (q : (ℝ × ℝ) × Space) : (ℝ × ℝ) × Space := ((q.1.1 * β q.1.2, q.1.2), q.2)
  have hκ : ContDiff ℝ ∞ κ := by fun_prop
  have hF (p) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b) : ∀ᶠ q in 𝓝 (p, (0 : Space)),
      IsFrameFamily S E G Ψ m (κ q) :=
    (hκ.continuous.tendsto (p, 0)).eventually (h _ ⟨⟨mul_nonneg hp.1.1 (hβ1 _).1,
      mul_le_one₀ hp.1.2 (hβ1 _).1 (hβ1 _).2⟩, hp.2⟩)
  -- the maps and their inverses
  let f (q : (ℝ × ℝ) × Space) : (ℝ × ℝ) × Space := ((q.1.1, (Ψ (κ q)).1), (Ψ (κ q)).2)
  have hf (q) (hq : IsFrameFamily S E G Ψ m (κ q)) : ContDiffAt ℝ ∞ f q := by
    have h1 : ContDiffAt ℝ ∞ (fun q => Ψ (κ q)) q := hq.contDiffAt.comp q hκ.contDiffAt
    exact (contDiffAt_fst.fst.prodMk h1.fst).prodMk h1.snd
  have hf0 (r) (hr : IsFrameFamily S E G Ψ m (κ (r, 0))) : f (r, 0) = (r, 0) := by
    have h1 : Ψ (κ (r, 0)) = (r.2, 0) := hr.fixed
    simp only [f, h1]
  obtain ⟨g, hg⟩ := exists_inverse_near (f := f) (C := (Icc (0 : ℝ) 1 ×ˢ Icc a b) ×ˢ {0})
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton) (by
      rintro ⟨p, y⟩ ⟨hp, rfl : y = 0⟩
      have h1 := hF p hp
      have h2 := h1.self_of_nhds
      refine ⟨hf0 p h2, isLocalDiffeomorphAt_of_apply_zero (c := 0) (h1.mono hf) ?_ fun v hv => ?_⟩
      · filter_upwards [((Continuous.prodMk_left (0 : Space)).tendsto p).eventually h1] with r hr
        rw [hf0 r hr, add_zero]
      · have h3 := HasFDerivAt.comp (f := fun y => (p, y)) 0
          ((hf _ h2).differentiableAt (by simp)).hasFDerivAt.snd
            (hasFDerivAt_prodMk_right p (0 : Space))
        have h4 := HasFDerivAt.comp (f := fun y => ((κ (p, 0)).1, y)) 0
          (h2.contDiffAt.differentiableAt (by simp)).hasFDerivAt.snd
            (hasFDerivAt_prodMk_right _ (0 : Space))
        exact h2.injective v ((DFunLike.congr_fun (h3.unique h4) v).symm.trans hv))
  have hI {P : (ℝ × ℝ) × Space → Prop}
      (hP : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, ∀ᶠ q in 𝓝 (p, (0 : Space)), P q) (s)
      (hs : s ∈ Icc a b) :
      ∀ᶠ x : SpaceTime in 𝓝 (s, 0), ∀ t ∈ Icc (0 : ℝ) 1, P ((t, x.1), x.2) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h1 : Continuous fun z : SpaceTime × ℝ => ((z.2, z.1.1), z.1.2) := by fun_prop
    exact (h1.tendsto ((s, 0), t)).eventually (hP (t, s) ⟨ht, hs⟩)
  let ι (q : ℝ × SpaceTime) : (ℝ × ℝ) × Space := ((q.1, q.2.1), q.2.2)
  have hι : ContDiff ℝ ∞ ι := by fun_prop
  have hg (p) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b) := hg (p, 0) ⟨hp, rfl⟩
  let ψ (t : ℝ) (x : SpaceTime) : SpaceTime := Ψ (κ (ι (t, x)))
  let χ (t : ℝ) (x : SpaceTime) : SpaceTime := ((g (ι (t, x))).1.2, (g (ι (t, x))).2)
  have hψ (s) (hs : s ∈ Icc a b) : IsTameAt ψ s := isTameAt_of_contDiffAt fun t ht => by
    filter_upwards [(hι.continuous.tendsto (t, (s, 0))).eventually (hF (t, s) ⟨ht, hs⟩)] with q hq
    exact ⟨hq.contDiffAt.comp q (hκ.comp hι).contDiffAt, hq.fixed⟩
  have hχ (s) (hs : s ∈ Icc a b) : IsTameAt χ s := isTameAt_of_contDiffAt fun t ht => by
    have h1 : Continuous fun q : ℝ × SpaceTime => ((q.1, q.2.1), (0 : Space)) := by fun_prop
    have h2 := h1.tendsto (t, (s, 0))
    filter_upwards [(hι.continuous.tendsto (t, (s, 0))).eventually (hg (t, s) ⟨ht, hs⟩),
      h2.eventually (hF (t, s) ⟨ht, hs⟩), h2.eventually (hg (t, s) ⟨ht, hs⟩)] with q hq h3 h4
    have h5 := hq.1.comp q hι.contDiffAt
    have h6 := h4.2.2
    rw [hf0 _ h3] at h6
    exact ⟨h5.fst.snd.prodMk h5.snd, by simp only [χ, ι, h6]⟩
  -- the maps which carry the model rays to the rays in the directions `m`
  let μ (p : ℝ × ℝ) : Fin 3 → Space := m (p.1 * β p.2, p.2)
  let ρ (t : ℝ) (x : SpaceTime) : SpaceTime := (x.1, radial (rayMap (μ (t, x.1))) x.2)
  let ρ' (t : ℝ) (x : SpaceTime) : SpaceTime := (x.1, R (μ (t, x.1)) x.2)
  have hμ (s) (hs : s ∈ Icc a b) : ∀ᶠ σ in 𝓝 s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ μ (t, σ) ∧
      (∀ i, ‖μ (t, σ) i‖ = 1) ∧ ∀ i j, i ≠ j → μ (t, σ) i ≠ μ (t, σ) j := by
    filter_upwards [((Continuous.prodMk_left (0 : Space)).tendsto s).eventually (hI hF s hs)]
      with σ h1 t ht
    have h2 := h1 t ht
    exact ⟨h2.contDiffAt_directions.comp (f := fun p : ℝ × ℝ => (p.1 * β p.2, p.2)) (t, σ)
      (by fun_prop), h2.norm_eq_one, h2.ne⟩
  have hρ (s) (hs : s ∈ Icc a b) : IsTameAt ρ s ∧ IsTameAt ρ' s := by
    refine ⟨isTameAt_of_smul (A := fun p => radial (rayMap (μ p))) ?_,
      isTameAt_of_smul (A := fun p => R (μ p)) ?_⟩
    · filter_upwards [hμ s hs] with σ h1 t ht
      obtain ⟨h2, h3, h4⟩ := h1 t ht
      exact ⟨fun r y hr => radial_smul _ hr _, fun y hy => (contDiffAt_radial_rayMap h3 h4 hy).comp
        (f := fun q : (ℝ × ℝ) × Space => (μ q.1, q.2)) ((t, σ), y)
        ((h2.comp ((t, σ), y) contDiffAt_fst).prodMk contDiffAt_snd)⟩
    · filter_upwards [hμ s hs] with σ h1 t ht
      obtain ⟨h2, h3, h4⟩ := h1 t ht
      exact ⟨fun r y hr => (hR _ h3 h4 y).2.2.2.1 r hr, fun y hy => ((hR _ h3 h4 y).2.2.2.2 hy).comp
        (f := fun q : (ℝ × ℝ) × Space => (μ q.1, q.2)) ((t, σ), y)
        ((h2.comp ((t, σ), y) contDiffAt_fst).prodMk contDiffAt_snd)⟩
  have hμ' (s) (hs : s ∈ Icc a b) : ∀ᶠ x : SpaceTime in 𝓝 (s, 0), ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ μ (t, x.1) ∧ (∀ i, ‖μ (t, x.1) i‖ = 1) ∧
        ∀ i j, i ≠ j → μ (t, x.1) i ≠ μ (t, x.1) j :=
    (continuous_fst.tendsto (s, (0 : Space))).eventually (hμ s hs)
  have hψχ (s) (hs : s ∈ Icc a b) : ∀ᶠ x : SpaceTime in 𝓝 (s, 0), ∀ t ∈ Icc (0 : ℝ) 1,
      ψ t (χ t x) = x := by
    filter_upwards [hI hg s hs] with x hx t ht
    have h1 : f (g (ι (t, x))) = ι (t, x) := (hx t ht).2.1
    have h2 : (g (ι (t, x))).1.1 = t := congrArg (fun q => q.1.1) h1
    have h3 : ι (t, χ t x) = g (ι (t, x)) := Prod.ext (Prod.ext h2.symm rfl) rfl
    simp only [ψ, h3]
    exact congrArg (fun q => (q.1.2, q.2)) h1
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_homeomorph_of_isTameAt (D := fun t => ψ t ∘ ρ t)
    (D' := fun t => ρ' t ∘ χ t) (S₀ := {x | x.2 ∈ rays modelDirections}) (S := S) hO hab
    (fun s hs => ⟨(hψ s hs).comp (hρ s hs).1, (hρ s hs).2.comp (hχ s hs)⟩) (fun s hs => by
      have h5 := (hρ s hs).1.eventually (p := fun t x => ψ t x ∈ S ↔ x.2 ∈ rays (μ (t, x.1)))
        ((hI hF s hs).mono fun x hx t ht => (hx t ht).mem_iff.1)
      have h6 := (hρ s hs).1.eventually (p := fun t x => χ t (ψ t x) = x)
        ((hI hg s hs).mono fun x hx t ht => congrArg (fun q => (q.1.2, q.2)) (hx t ht).2.2)
      have h7 := (hχ s hs).eventually (p := fun t x => ρ t (ρ' t x) = x) ((hμ' s hs).mono
        fun x hx t ht => Prod.ext rfl (hR _ (hx t ht).2.1 (hx t ht).2.2 x.2).2.1)
      filter_upwards [h5, h6, h7, hμ' s hs, hψχ s hs] with x h8 h9 h10 h11 h12 t ht
      obtain ⟨-, h13, h14⟩ := h11 t ht
      refine ⟨?_, ?_, (h8 t ht).trans (radial_rayMap_mem_rays_iff h13 h14 x.2)⟩
      · exact (congrArg (ρ' t) (h9 t ht)).trans (Prod.ext rfl (hR _ h13 h14 x.2).1)
      · exact (congrArg (ψ t) (h10 t ht)).trans (h12 t ht))
    (fun s hs => by
      have h5 := (hρ s hs).1.eventually (p := fun t x => IsFrameFamily S E G Ψ m (κ (ι (t, x))))
        (hI hF s hs)
      have h6 := (hχ s hs).eventually (p := fun t x => IsFrameFamily S E G Ψ m (κ (ι (t, x))) ∧
        ContDiffAt ℝ ∞ μ (t, x.1) ∧ (∀ i, ‖μ (t, x.1) i‖ = 1) ∧
          ∀ i j, i ≠ j → μ (t, x.1) i ≠ μ (t, x.1) j) (by
        filter_upwards [hI hF s hs, hμ' s hs] with x h6 h7 t ht using ⟨h6 t ht, h7 t ht⟩)
      filter_upwards [h5, h6, hI hg s hs, hμ' s hs, hψχ s hs] with x h7 h8 h9 h10 h11 hx
      refine ⟨?_, fun t ht => ?_⟩
      · obtain ⟨h12, h13, h14, h15⟩ := h8 0 h01
        have h16 : (χ 0 x).2 ≠ 0 := fun e => hx (by
          have h17 : (ψ 0 (χ 0 x)).2 = 0 := h12.mem_iff.2.2 e
          rwa [h11 0 h01] at h17)
        have h17 : ContDiffAt ℝ ∞ (χ 0) x := by
          have h18 := (h9 0 h01).1.comp (f := fun x => ι (0, x)) x (by fun_prop)
          exact h18.fst.snd.prodMk h18.snd
        refine ContDiffAt.comp x ?_ h17
        exact contDiffAt_fst.prodMk (((hR _ h14 h15 _).2.2.2.2 h16).comp
          (f := fun x : SpaceTime => (μ (0, x.1), x.2)) (χ 0 x)
          ((h13.comp (f := fun x : SpaceTime => (0, x.1)) (χ 0 x) (by fun_prop)).prodMk
            contDiffAt_snd))
      · obtain ⟨h12, h13, h14⟩ := h10 t ht
        refine (h7 t ht).contDiffAt.comp
          (f := fun q : ℝ × SpaceTime => κ (ι (q.1, ρ q.1 q.2))) (t, x)
          ((hκ.comp hι).contDiffAt.comp (f := fun q : ℝ × SpaceTime => (q.1, ρ q.1 q.2)) (t, x)
            (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk ?_)))
        exact (contDiffAt_radial_rayMap h13 h14 hx).comp
          (f := fun q : ℝ × SpaceTime => (μ (q.1, q.2.1), q.2.2)) (t, x)
          ((h12.comp (f := fun q : ℝ × SpaceTime => (q.1, q.2.1)) (t, x) (by fun_prop)).prodMk
            contDiffAt_snd.snd))
    (fun s hs hs' => by
      filter_upwards [(continuous_fst.tendsto (s, (0 : Space))).eventually (hβ0 s hs hs')]
        with x hx t _
      simp only [Function.comp_apply, ψ, ρ, κ, ι, μ, hx, mul_zero])
  exact ⟨H, h1, h2, h3, h4⟩

/-- Two radial data along a straight seam which agree at its ends differ by a homeomorphism which
moves only points near the seam and keeps the half-planes. -/
theorem exists_homeomorph_isFoldMap_of_flat {O : Set SpaceTime} {E E' : SpaceTime → SpaceTime}
    {G G' : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {d : Fin 3 → Space} (hd : ∀ i, d i ≠ 0)
    (hr : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) (hS : S = {q | q.2 ∈ rays d})
    (hZ : Z = {q | q.2 = 0}) {a b : ℝ} (hO : IsOpen O) (hab : Icc a b ×ˢ {0} ⊆ O)
    (h : ∀ s ∈ Icc a b, IsRadialData S Z E G (s, 0))
    (h' : ∀ s ∈ Icc a b, IsRadialData S Z E' G' (s, 0))
    (ha : ∀ᶠ q in 𝓝 (a, 0), E' q = E q ∧ G' q = G q)
    (hb : ∀ᶠ q in 𝓝 (b, 0), E' q = E q ∧ G' q = G q) :
    ∃ H : SpaceTime ≃ₜ SpaceTime, (∀ x, H x ∈ S ↔ x ∈ S) ∧
      (∀ x, x ∉ O ∩ Icc a b ×ˢ univ → H x = x) ∧
      (∀ x ∉ Z, IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ H x) ∧
      ∀ s ∈ Icc a b, H (s, 0) = (s, 0) ∧ ∀ ψ m ψ' m', ψ 0 = (s, 0) → ψ' 0 = (s, 0) →
        IsNormalFrame S Z E G ψ m → IsNormalFrame S Z E' G' ψ' m' → IsFoldMap H ψ m ψ' m' := by
  let c := Real.smoothTransition
  have hc : ContDiff ℝ ∞ c := Real.smoothTransition.contDiff
  obtain ⟨Ψ, m, hΨ⟩ := exists_isFrameFamily (E := fun t x => E x + c t • (E' x - E x))
    (G := fun t x => G x + c t • (G' x - G x)) hd hr hS hZ
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc a b)) fun p hp => by
      filter_upwards [(h p.2 hp.2).eventually, (h' p.2 hp.2).eventually] with x hx hx' t
      have h1 := hx.smooth.self_of_nhds
      have h2 := hx'.smooth.self_of_nhds
      refine ⟨hx.convex hx' (.of_forall fun _ => ⟨contDiffAt_const, Real.smoothTransition.nonneg t,
        Real.smoothTransition.le_one t⟩), ?_, ?_⟩
      · exact (h1.1.comp (t, x) contDiffAt_snd).add ((hc.contDiffAt.comp (t, x) contDiffAt_fst).smul
          ((h2.1.comp (t, x) contDiffAt_snd).sub (h1.1.comp (t, x) contDiffAt_snd)))
      · exact (h1.2.comp (t, x) contDiffAt_snd).add ((hc.contDiffAt.comp (t, x) contDiffAt_fst).smul
          ((h2.2.comp (t, x) contDiffAt_snd).sub (h1.2.comp (t, x) contDiffAt_snd)))
  -- the parameter is `0` near the ends, and `1` where the data differ
  let A : Set ℝ := {s | ∀ᶠ q in 𝓝 (s, (0 : Space)), E' q = E q ∧ G' q = G q}
  have hA : IsOpen A :=
    isOpen_setOfPred_eventually_nhds.preimage (Continuous.prodMk_left (0 : Space))
  obtain ⟨β, hβ, hβ1, hβA, C, hC, hCU, hβC⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_Icc.diff hA : IsCompact (Icc a b \ A)) (U := {a, b}ᶜ) (by
      exact (toFinite _).isClosed.isOpen_compl) (by
      rintro s hs (rfl | rfl)
      exacts [hs.2 ha, hs.2 hb])
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_homeomorph_of_isFrameFamily hO hab hβ hβ1 (fun s hs hs' => by
    have h1 : s ∉ C := fun h => hCU h (by
      obtain h1 | h1 := hs.1.eq_or_lt
      · exact .inl h1.symm
      · exact .inr (hs.2.antisymm (not_lt.1 fun h2 => hs' ⟨h1, h2⟩)))
    exact eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds h1) fun σ hσ => hβC σ hσ) hΨ
  refine ⟨H, h1, h2, fun x hx => h3 x fun h => hx (hZ ▸ h), fun s hs => ⟨(h4 s hs).1, ?_⟩⟩
  have hN (t) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᶠ q in 𝓝 ((t * β s, s), (0 : Space)), IsFrameFamily S
      (fun t x => E x + c t • (E' x - E x)) (fun t x => G x + c t • (G' x - G x)) Ψ m q :=
    hΨ _ ⟨⟨mul_nonneg ht.1 (hβ1 _).1, mul_le_one₀ ht.2 (hβ1 _).1 (hβ1 _).2⟩, hs⟩
  have hN0 := isNormalFrame_of_isFrameFamily (θ := fun s => 0 * β s) (E₁ := E) (G₁ := G) hZ
    (by fun_prop) (hN 0 (by simp)) (.of_forall fun q => by simp [c])
  have hN1 := isNormalFrame_of_isFrameFamily (θ := fun s => 1 * β s) (E₁ := E') (G₁ := G') hZ
    (by fun_prop) (hN 1 (by simp)) (by
      by_cases hsA : s ∈ A
      · filter_upwards [(continuous_snd.tendsto (s, (s, (0 : Space)))).eventually hsA] with q hq
        simp [hq.1, hq.2]
      · have h5 := (eventually_nhdsSet_iff_forall.1 hβA s ⟨hs, hsA⟩).prod_inl_nhds (s, (0 : Space))
        filter_upwards [h5] with q hq
        simp [hq, c])
  have h0 (t) (ht : t ∈ Icc (0 : ℝ) 1) : Ψ ((t * β (0 + s), 0 + s), 0) = (s, 0) := by
    rw [zero_add]
    exact (hN t ht).self_of_nhds.fixed
  intro ψ m₀ ψ' m₁ h5 h6 h7 h8
  refine ((h7.isFoldMap_id hN0 (h5.trans (h0 0 (by simp)).symm)).trans (H' := H) ⟨id, rfl,
    (Diffeomorph.refl 𝓘(ℝ, SpaceTime) _ ∞).isLocalDiffeomorph 0, ?_⟩).trans
      (hN1.isFoldMap_id h8 ((h0 1 (by simp)).trans h6.symm))
  have h9 : Continuous fun q : SpaceTime => (q.1 + s, corner q.2) :=
    (continuous_fst.add continuous_const).prodMk (continuous_corner.comp continuous_snd)
  filter_upwards [(h9.tendsto' 0 (s, 0) (by simp [corner_zero])).eventually (h4 s hs).2] with q hq
  exact hq.symm

end FoamBifolds
