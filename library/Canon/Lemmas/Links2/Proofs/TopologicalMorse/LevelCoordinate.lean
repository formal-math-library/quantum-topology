/-
Level coordinates of a function on a plane domain and topologically regular points.
-/
import Canon.Knot.StateSurface.Witnesses.Kink
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.LevelBand
import Canon.Published2.TopologicalMorse

/-!
# Level coordinates

A continuous function on a subset of the plane is a coordinate at a point in the sense of
`Canon.IsLevelCoordinateAt`, with a chart of the surrounding plane, exactly when the point is a
topologically regular point of the function in the official sense, with a chart of the subset itself
in the half plane.  The chart of the plane is found with the theorem of Schoenflies.

## Main results

* `Published2.Links.TopologicalMorse.isLevelCoordinateAt_iff`
-/

open Set Topology Filter Complex

namespace Published2.Links.TopologicalMorse

/-- A continuous injective map of the plane to itself is an open embedding. -/
theorem isOpenEmbedding_plane {f : ℂ → ℂ} (hc : Continuous f) (hi : Function.Injective f) :
    IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hc hi fun _ hU =>
    Complex.isOpen_image_of_continuousOn_of_injOn hU hc.continuousOn hi.injOn

/-- The chart in the half plane given by an injective map of the plane. -/
theorem isOpenEmbedding_halfPlane {S : Set ℂ} {X : ℂ → ℂ} (hc : Continuous X)
    (hi : Function.Injective X) (hS : ∀ w, w ∈ S ↔ 0 ≤ (X w).im) :
    IsOpenEmbedding fun w : S => ((X w).re, (⟨(X w).im, (hS w).1 w.2⟩ : Ici (0 : ℝ))) := by
  refine .of_continuous_injective_isOpenMap (by fun_prop) (fun w w' h => ?_) fun U hU => ?_
  · exact Subtype.ext (hi (Complex.ext (congrArg Prod.fst h)
      (congrArg (fun p : ℝ × Ici (0 : ℝ) => (p.2 : ℝ)) h)))
  · obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    have hj : Continuous fun p : ℝ × Ici (0 : ℝ) => equivRealProdCLM.symm (p.1, (p.2 : ℝ)) := by
      fun_prop
    convert ((isOpenEmbedding_plane hc hi).isOpenMap V hV).preimage hj using 1
    ext ⟨x, y⟩
    constructor
    · rintro ⟨w, hw, h⟩
      refine ⟨w, hw, Complex.ext (congrArg Prod.fst h) ?_⟩
      exact congrArg (fun p : ℝ × Ici (0 : ℝ) => (p.2 : ℝ)) h
    · rintro ⟨w, hw, h⟩
      have him : (X w).im = y := congrArg Complex.im h
      exact ⟨⟨w, (hS w).2 (him ▸ y.2)⟩, hw,
        Prod.ext (congrArg Complex.re h) (Subtype.ext him)⟩

/-- Coordinates on an open piece of a space, given by open embeddings of a third space, make a point
regular. -/
theorem isRegularAt_of_isOpenEmbedding {S M N : Type*} [TopologicalSpace S] [TopologicalSpace M]
    [TopologicalSpace N] {θ : S → M} (hθ : IsOpenEmbedding θ) {χ : S → ℝ × N}
    (hχ : IsOpenEmbedding χ) {f : M → ℝ} (h : ∀ s, (χ s).1 = f (θ s)) (s : S) :
    Published2.TopologicalMorse.IsRegularAt N f (θ s) := by
  have : Nonempty S := ⟨s⟩
  refine ⟨(hθ.toOpenPartialHomeomorph θ).symm.trans (hχ.toOpenPartialHomeomorph χ), ?_, ?_⟩
  · simp
  · intro x hx
    simp at hx
    obtain ⟨t, rfl⟩ := hx
    simp [h, hθ.toOpenPartialHomeomorph_left_inv]

/-- A level coordinate makes the point regular. -/
theorem isRegularAt_of_isLevelCoordinateAt {Ω : Set ℂ} {G : ℂ → ℝ} (hG : ContinuousOn G Ω) {z : ℂ}
    (h : Canon.IsLevelCoordinateAt Ω G z) : ∃ hz : z ∈ Ω,
      Published2.TopologicalMorse.IsRegularAt (Ici (0 : ℝ)) (fun x : Ω => G x) ⟨z, hz⟩ := by
  obtain ⟨ψ, φ, hψ, rfl, hφ, hΩ, hlev⟩ := h
  obtain ⟨κ, hκ, hκi, hκ₀, hκΩ⟩ : ∃ κ : ℝ → ℝ, Continuous κ ∧ Function.Injective κ ∧ 0 ≤ κ 0 ∧
      ∀ w, ψ w ∈ Ω ↔ 0 ≤ κ w.im := by
    rcases hΩ with h | h
    · exact ⟨Real.exp, Real.continuous_exp, Real.exp_injective, (Real.exp_pos _).le, fun w =>
        iff_of_true (h w) (Real.exp_pos _).le⟩
    · exact ⟨id, continuous_id, Function.injective_id, le_rfl, h⟩
  have hreal (t : ℝ) : ψ t ∈ Ω := (hκΩ _).2 (by rwa [ofReal_im])
  have hφc : Continuous φ := by
    refine (hG.comp_continuous (hψ.continuous.comp continuous_ofReal) hreal).congr fun t => ?_
    exact (hlev _ (hreal t)).trans (by rw [ofReal_re])
  let X (w : ℂ) : ℂ := equivRealProdCLM.symm (φ w.re, κ w.im)
  have hX : Continuous X := by fun_prop
  have hXi : Function.Injective X := fun w w' h => Complex.ext
    (hφ.injective (congrArg Complex.re h)) (hκi (congrArg Complex.im h))
  have h₀ : ψ 0 ∈ Ω := by simpa using hreal 0
  exact ⟨h₀, isRegularAt_of_isOpenEmbedding (hψ.restrictPreimage Ω)
    (isOpenEmbedding_halfPlane hX hXi hκΩ) (f := fun x : Ω => G x)
    (fun w => (hlev w w.2).symm) ⟨0, h₀⟩⟩

/-- A chart of a small disc in the plane in which the function is the real part gives a level
coordinate. -/
theorem isLevelCoordinateAt_of_chart {Ω : Set ℂ} {G : ℂ → ℝ} {Ψ : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hc : ContinuousOn Ψ (Metric.ball c r)) (hi : InjOn Ψ (Metric.ball c r))
    (hΩ : (∀ w ∈ Metric.ball c r, Ψ w ∈ Ω) ∨
      c.im = 0 ∧ ∀ w ∈ Metric.ball c r, Ψ w ∈ Ω ↔ 0 ≤ w.im)
    (hG : ∀ w ∈ Metric.ball c r, Ψ w ∈ Ω → G (Ψ w) = w.re) :
    Canon.IsLevelCoordinateAt Ω G (Ψ c) := by
  have hδ : 0 < r / 4 := by linarith
  let k (w : ℂ) : ℂ :=
    equivRealProdCLM.symm (c.re + r / 4 * Real.arctan w.re, c.im + r / 4 * Real.arctan w.im)
  have hkc : Continuous k := by fun_prop
  have hki : Function.Injective k := fun w w' h => Complex.ext
    (Real.arctan_injective (mul_left_cancel₀ hδ.ne' (add_left_cancel (congrArg Complex.re h))))
    (Real.arctan_injective (mul_left_cancel₀ hδ.ne' (add_left_cancel (congrArg Complex.im h))))
  have hk (w : ℂ) : k w ∈ Metric.ball c r := by
    have h (t : ℝ) : |r / 4 * Real.arctan t| < r / 2 := by
      rw [abs_mul, abs_of_pos hδ]
      have h₁ := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
      nlinarith [Real.pi_lt_four]
    have hre : (k w - c).re = r / 4 * Real.arctan w.re := add_sub_cancel_left _ _
    have him : (k w - c).im = r / 4 * Real.arctan w.im := add_sub_cancel_left _ _
    rw [Metric.mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [hre, him]
    linarith [h w.re, h w.im]
  have hk₀ : k 0 = c := by
    simp [k, Complex.ext_iff]
  refine ⟨Ψ ∘ k, fun t => c.re + r / 4 * Real.arctan t,
    isOpenEmbedding_plane (hc.comp_continuous hkc hk)
      fun w w' h => hki (hi (hk w) (hk w') h), congrArg Ψ hk₀,
    fun t t' h => by have := Real.arctan_strictMono h; nlinarith, ?_, fun w h => hG _ (hk w) h⟩
  refine hΩ.imp (fun h w => h _ (hk w)) fun h w => (h.2 _ (hk w)).trans ?_
  change 0 ≤ c.im + r / 4 * Real.arctan w.im ↔ _
  rw [h.1, zero_add, mul_nonneg_iff_of_pos_left hδ, Real.arctan_nonneg]

/-- The homeomorphism of the plane which lifts every vertical line until the unit disc stands on the
real line. -/
noncomputable def liftDisc : ℂ ≃ₜ ℂ where
  toFun w := equivRealProdCLM.symm (w.re, w.im + √(1 - w.re ^ 2))
  invFun w := equivRealProdCLM.symm (w.re, w.im - √(1 - w.re ^ 2))
  left_inv w := by simp [Complex.ext_iff]
  right_inv w := by simp [Complex.ext_iff]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The lifted unit disc lies in the upper half plane. -/
theorem liftDisc_mem {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    0 ≤ (liftDisc u).im ∧ ‖liftDisc u‖ ≤ 3 := by
  have h₁ : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
    rw [mem_closedBall_zero_iff] at hu
    have := Complex.sq_norm u ▸ pow_le_one₀ (norm_nonneg u) hu (n := 2)
    rw [Complex.normSq_apply] at this
    linarith
  have h₂ := abs_le.1 (Real.abs_le_sqrt (x := u.im) (y := 1 - u.re ^ 2) (by linarith))
  have h₃ : √(1 - u.re ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith [sq_nonneg u.re])
  have h₄ : |u.re| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg u.im]) zero_le_one
  have him : (liftDisc u).im = u.im + √(1 - u.re ^ 2) := rfl
  have h₅ : |(liftDisc u).im| ≤ 2 := by
    rw [him, abs_le]
    constructor <;> linarith
  exact ⟨by rw [him]; linarith, (Complex.norm_le_abs_re_add_abs_im _).trans (by
    change |u.re| + _ ≤ _
    linarith)⟩

/-- The lifted unit disc contains a half disc. -/
theorem liftDisc_symm_mem {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) (hv₀ : 0 ≤ v.im) :
    liftDisc.symm v ∈ Metric.closedBall (0 : ℂ) 1 := by
  have h₁ : |v.re| ≤ 1 / 2 := (Complex.abs_re_le_norm v).trans hv
  have h₂ : v.im ≤ 1 / 2 := (le_abs_self _).trans ((Complex.abs_im_le_norm v).trans hv)
  have h₃ : v.re ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg v.re]
  have h₄ := Real.sq_sqrt (show 0 ≤ 1 - v.re ^ 2 by linarith)
  have h₅ : 1 / 2 ≤ √(1 - v.re ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
    Complex.normSq_apply]
  change v.re * v.re + (v.im - √(1 - v.re ^ 2)) * (v.im - √(1 - v.re ^ 2)) ≤ 1
  nlinarith

/-- A regular point of a function on a subset of the plane has a level coordinate. -/
theorem isLevelCoordinateAt_of_isRegularAt {Ω : Set ℂ} {G : ℂ → ℝ} {z : ℂ} (hz : z ∈ Ω)
    (h : Published2.TopologicalMorse.IsRegularAt (Ici (0 : ℝ)) (fun x : Ω => G x) ⟨z, hz⟩) :
    Canon.IsLevelCoordinateAt Ω G z := by
  obtain ⟨φ, hs, hG⟩ := h
  let q (w : ℂ) : ℝ × Ici (0 : ℝ) := (w.re, ⟨max w.im 0, mem_Ici.2 (le_max_right _ _)⟩)
  have hq : Continuous q := by fun_prop
  have him {w : ℂ} (h : 0 ≤ w.im) : ((q w).2 : ℝ) = w.im := max_eq_left h
  let e (w : ℂ) : ℂ := φ.symm (q w)
  let T : Set ℂ := {w | 0 ≤ w.im ∧ q w ∈ φ.target}
  have hec : ContinuousOn e T := continuous_subtype_val.comp_continuousOn
    (φ.continuousOn_symm.comp hq.continuousOn fun w h => h.2)
  have hei : InjOn e T := fun w hw w' hw' h => by
    have hqq : q w = q w' := φ.symm.injOn hw.2 hw'.2 (Subtype.ext h)
    exact Complex.ext (congrArg Prod.fst hqq) (by rw [← him hw.1, ← him hw'.1, hqq])
  have heG {w : ℂ} (hw : w ∈ T) : G (e w) = w.re := by
    have := hG _ (φ.map_target hw.2)
    rw [φ.right_inv hw.2] at this
    exact this.symm
  let j (p : ℝ × Ici (0 : ℝ)) : ℂ := equivRealProdCLM.symm (p.1, (p.2 : ℝ))
  have hj : Continuous j := by fun_prop
  have hqj (p : ℝ × Ici (0 : ℝ)) : q (j p) = p :=
    Prod.ext rfl (Subtype.ext (max_eq_left p.2.2))
  obtain ⟨c, hc⟩ : ∃ c, c = j (φ ⟨z, hz⟩) := ⟨_, rfl⟩
  have hqc : q c = φ ⟨z, hz⟩ := hc ▸ hqj _
  have hecz : e c = z := by
    change (φ.symm (q c) : ℂ) = z
    rw [hqc, φ.left_inv hs]
  have hcT : q ⁻¹' φ.target ∈ 𝓝 c :=
    hq.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds (hqc ▸ φ.map_source hs))
  have hc₀ : 0 ≤ c.im := hc ▸ (φ ⟨z, hz⟩).2.2
  rcases hc₀.eq_or_lt with hc₀ | hc₀
  · obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 hcT
    have hρ : 0 < r / 4 := by linarith
    let g (u : ℂ) : ℂ := c + (r / 4 : ℝ) • liftDisc u
    have hg : Continuous g := by fun_prop
    have hgT : MapsTo g (Metric.closedBall 0 1) T := fun u hu => by
      have him : (g u).im = r / 4 * (liftDisc u).im := by simp [g, ← hc₀]
      refine ⟨him ▸ mul_nonneg hρ.le (liftDisc_mem hu).1, hrT ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
      nlinarith [(liftDisc_mem hu).2]
    obtain ⟨Φ, hΦ⟩ := Diagram.StateKink.exists_homeomorph_extend (g := e ∘ g)
      (hec.comp hg.continuousOn hgT) (hei.comp (fun u _ u' _ h => liftDisc.injective
        (smul_right_injective ℂ hρ.ne' (add_left_cancel h))) hgT)
    let Ψ (w : ℂ) : ℂ := Φ (liftDisc.symm ((r / 4)⁻¹ • (w - c)))
    have hΨc : Continuous Ψ := by fun_prop
    have hΨi : Function.Injective Ψ := fun w w' h => sub_left_injective
      (smul_right_injective ℂ (inv_ne_zero hρ.ne') (liftDisc.symm.injective (Φ.injective h)))
    have hΨ {w : ℂ} (hw : w ∈ Metric.ball c (r / 8)) (hw₀ : 0 ≤ w.im) : w ∈ T ∧ Ψ w = e w := by
      have hv : ‖(r / 4)⁻¹ • (w - c)‖ ≤ 1 / 2 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ]
        linarith [mem_ball_iff_norm.1 hw]
      have hu := liftDisc_symm_mem hv (by
        simpa [← hc₀] using mul_nonneg (inv_nonneg.2 hρ.le) hw₀)
      have hgw : g (liftDisc.symm ((r / 4)⁻¹ • (w - c))) = w := by
        change c + (r / 4) • liftDisc (liftDisc.symm _) = w
        rw [liftDisc.apply_symm_apply, smul_inv_smul₀ hρ.ne', add_sub_cancel]
      exact ⟨hgw ▸ hgT hu, (hΦ hu).trans (congrArg e hgw)⟩
    have hcB : c ∈ Metric.ball c (r / 8) := Metric.mem_ball_self (by linarith)
    have hΨz : Ψ c = z := (hΨ hcB hc₀.le).2.trans hecz
    -- points of `Ω` near `z` have their coordinates in the half disc
    have hev : ∀ᶠ x : Ω in 𝓝 ⟨z, hz⟩, x ∈ φ.source ∧ j (φ x) ∈ Metric.ball c (r / 8) :=
      (φ.open_source.eventually_mem hs).and ((hj.continuousAt.comp (φ.continuousAt hs)).eventually
        (Metric.isOpen_ball.eventually_mem (hc ▸ hcB)))
    obtain ⟨V, hV, hVx⟩ := (mem_nhds_subtype _ _ _).1 hev
    obtain ⟨r', hr', hr'V⟩ := Metric.mem_nhds_iff.1 (inter_mem
      (hΨc.continuousAt.preimage_mem_nhds (by rwa [hΨz])) (Metric.isOpen_ball.mem_nhds hcB))
    have hiff : ∀ w ∈ Metric.ball c r', Ψ w ∈ Ω ↔ 0 ≤ w.im := fun w hw => by
      refine ⟨fun h => ?_, fun h => (hΨ (hr'V hw).2 h).2 ▸ (φ.symm (q w)).2⟩
      obtain ⟨hx, hx'⟩ := hVx (a := ⟨Ψ w, h⟩) (hr'V hw).1
      have hw' : Ψ (j (φ ⟨Ψ w, h⟩)) = Ψ w := by
        refine (hΨ hx' (φ ⟨Ψ w, h⟩).2.2).2.trans ?_
        change (φ.symm (q (j _)) : ℂ) = _
        rw [hqj, φ.left_inv hx]
      exact hΨi hw' ▸ (φ ⟨Ψ w, h⟩).2.2
    rw [← hΨz]
    refine isLevelCoordinateAt_of_chart hr' hΨc.continuousOn hΨi.injOn
      (Or.inr ⟨hc₀.symm, hiff⟩) fun w hw h => ?_
    obtain ⟨hwT, hw'⟩ := hΨ (hr'V hw).2 ((hiff w hw).1 h)
    rw [hw', heG hwT]
  · obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1
      (inter_mem hcT ((isOpen_lt continuous_const continuous_im).mem_nhds hc₀))
    have hrT' : Metric.ball c r ⊆ T := fun w hw => ⟨(hrT hw).2.le, (hrT hw).1⟩
    rw [← hecz]
    exact isLevelCoordinateAt_of_chart hr (hec.mono hrT') (hei.mono hrT')
      (Or.inl fun w _ => (φ.symm (q w)).2) fun w hw _ => heG (hrT' hw)

/-- **Level coordinates.**  A continuous function on a subset of the plane is a coordinate at a
point exactly when the point is a topologically regular point of the function in the official
sense. -/
theorem isLevelCoordinateAt_iff {Ω : Set ℂ} {G : ℂ → ℝ} (hG : ContinuousOn G Ω) {z : ℂ} :
    Canon.IsLevelCoordinateAt Ω G z ↔ ∃ hz : z ∈ Ω,
      Published2.TopologicalMorse.IsRegularAt (Ici (0 : ℝ)) (fun x : Ω => G x) ⟨z, hz⟩ :=
  ⟨isRegularAt_of_isLevelCoordinateAt hG, fun ⟨hz, h⟩ => isLevelCoordinateAt_of_isRegularAt hz h⟩

end Published2.Links.TopologicalMorse
