/-
The frame of a surgery triangle whose longitude is a meridian twisted along its framing.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.CoreParam
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.FrameOfCurves

/-!
# The twisted frame of a triple of one two-handle

Let the family `c` of a Heegaard triple hold the meridian of a knot, and the family `b` its framing,
which crosses the meridian once.  The meridian twisted once along the framing is the longitude of a
frame for the surgery triangle whose own meridian is the framing.  The twist is made in a positive
band about the framing in which the meridian and the lower circles are radii.

## Main results

* `FurtherProofs.OpenBook.exists_crossing_radius`: the band.
* `FurtherProofs.OpenBook.transverse_bandShift`: what the twisted meridian crosses.
* `FurtherProofs.OpenBook.exists_twistedFrame`: the frame.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S}

/-- **A band with radii.**  A circle `b i₀` that crosses `c k₀` once has a positive band, off a
closed set, which `c k₀` crosses along the radius at the angle zero, and in which transverse circles
are other radii. -/
theorem exists_crossing_radius (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hc : IsAttachingFamily c z) (hab : IsTransversePair a b) (hcb : IsTransversePair c b)
    {i₀ k₀ : Fin d} {x : S} (hx : range (c k₀) ∩ range (b i₀) = {x}) (hxa : x ∉ circleSet a)
    {K : Set S} (hK : IsClosed K) (hbK : Disjoint (range (b i₀)) K) :
    ∃ (G : ℝ × ℝ → S) (γ : Circle → S) (L : Fin d → Set ℝ), IsBand G ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 →
        0 < signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ)))) ∧
      range (graphCircle G 0) = range (b i₀) ∧ range γ = range (c k₀) ∧ IsBandRadius G γ 0 ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → G p ∉ K) ∧ IsRadialFamily G a L ∧
      ∀ i (m : ℤ), (m : ℝ) * (2 * π) ∉ L i := by
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℝ, b i₀ (Circle.exp s₁) = x := by
    obtain ⟨-, u, hu⟩ := hx.symm.subset rfl
    exact (Circle.exp_surjective u).imp fun s hs => by rw [hs, hu]
  obtain ⟨G₀, hG₀, hG₀0, hG₀K, -⟩ := FloerTheory.TorsionNonvanishing.exists_familyBands hb
    (k := 1) ⟨fun _ => i₀, fun _ _ _ => Subsingleton.elim _ _⟩ hK fun _ => hbK
  obtain ⟨G₁, hG₁, hG₁pos, hG₁0, hG₁G⟩ :=
    FloerTheory.TorsionNonvanishing.exists_positive_sameCore (INV.isBand_shift (hG₀ 0) s₁)
  have hcore : ∀ s, G₁ (s, 0) = b i₀ (Circle.exp (s + s₁)) := fun s => (hG₁0 s).trans (hG₀0 0 _)
  have hmem : ∀ s, b i₀ (Circle.exp (s + s₁)) ∈ range (c k₀) ↔ ∃ m : ℤ, s = m * (2 * π) := by
    refine fun s => ⟨fun h => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hb.isCurveFamily.injective i₀
        ((hx.subset ⟨h, mem_range_self _⟩ : _ = x).trans hs₁.symm))
      exact ⟨m, by linarith⟩
    · rintro ⟨m, rfl⟩
      rw [Circle.exp_eq_exp.2 ⟨m, add_comm _ _⟩, hs₁]
      exact (hx.symm.subset rfl).1
  -- the radii
  set e : Option (Fin d) → Circle → S := fun o => o.elim (c k₀) a with he
  have hG₁c : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle G₁ 0) :=
    hG₁.isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  have hr₁ : range (graphCircle G₁ 0) = range (b i₀) := by
    rw [range_graphCircle (hG₁.periodic_graph fun _ => rfl),
      ← Circle.exp_surjective.range_comp (b _),
      ← (Equiv.addRight s₁).surjective.range_comp (b _ ∘ Circle.exp)]
    exact congrArg range (funext hcore)
  have hnot : ∀ s k, G₁ (s, 0) ∈ range (c k₀) → G₁ (s, 0) ∉ range (a k) := fun s k h h' =>
    hxa (mem_iUnion.2 ⟨k, (hx.subset ⟨h, hcore s ▸ mem_range_self _⟩ : _ = x) ▸ h'⟩)
  obtain ⟨η, hη, hη1, σ, G₂, hG₂, hG₂pos, hG₂0, -, -, hσ0, hG₂σ, hrad⟩ :=
    exists_positive_straighten hG₁ hG₁pos (c := e)
      (fun o => by cases o; exacts [hc.1 k₀, ha.1 _])
      (fun o o' s h h' => by
        cases o <;> cases o'
        · rfl
        · exact absurd h' (hnot s _ h)
        · exact absurd h (hnot s _ h')
        · exact congrArg some (by_contra fun hne => disjoint_left.1 (ha.2.1 hne) h h'))
      fun o u v huv => HS.transverse_of_range_eq (by cases o; exacts [hc.1 k₀, ha.1 _]) (hb.1 i₀)
        hG₁c hr₁ (by cases o; exacts [hcb.crosses k₀ i₀, hab.crosses _ i₀]) huv
  have hlev : ∀ p : ℝ × ℝ, |p.2| < 1 → (G₂ p ∈ range (c k₀) ↔ ∃ m : ℤ, p.1 = m * (2 * π)) :=
    fun p hp => (hrad.mem_iff none p hp).trans (by rw [← hmem, ← hcore]; rfl)
  -- the parameter
  obtain ⟨γ, hγ, hγp, hγi, hγr, hγ1, hγv⟩ := FloerTheory.TorsionNonvanishing.exists_coreParam hc
    (j := k₀) hG₂ (fun t ht => (hlev (0, t) ht).2 ⟨0, by simp⟩) (T := fun t => 1 / 2 * t)
    (by fun_prop) (fun t => by simp) fun t ht => by
      rw [abs_mul]
      norm_num
      linarith
  have hexp := Manifold.circleDescent_exp hγp
  have hhalf : ∀ {t : ℝ}, |t| < 1 → |1 / 2 * t| < 1 := abs_mul_lt (by norm_num) (by norm_num)
  have hrγ : range (Manifold.circleDescent γ) = range (c k₀) := by
    rw [← hγr, ← Circle.exp_surjective.range_comp]
    exact congrArg range (funext hexp)
  refine ⟨fun p => G₂ (p.1, 1 / 2 * p.2), Manifold.circleDescent γ,
    fun i => {s | G₁ (s, 0) ∈ range (a i)}, isBand_scale hG₂ (by norm_num) (by norm_num),
    signedArea_pos_of_change hG₂ (isBand_scale hG₂ (by norm_num) (by norm_num)) (σ := Prod.fst)
      (c := 1 / 2) (by norm_num) contDiff_fst (fun _ => rfl) (fun _ _ => rfl) hG₂pos,
    (congrArg range (graphCircle_zero_congr fun s => by simp [hG₂0])).trans hr₁, hrγ,
    ⟨Manifold.isSmoothEmbedding_circleDescent (by simp) hγ hγp (fun s h0 => ?_) hγi,
      fun θ hθ => (hexp θ).trans (hγ1 θ hθ.le), fun u p hp h => ?_⟩, fun p hp => ?_,
    IsRadialFamily.scale (c := 1 / 2) ⟨fun i => hrad.isSmoothEmbedding (some i),
      fun i => hrad.mem_iff (some i), fun i => hrad.discrete (some i)⟩ (by norm_num) (by norm_num),
    fun i m h => hnot _ i (hcore _ ▸ (hmem _).2 ⟨m, rfl⟩) h⟩
  · obtain ⟨u, r, hr, -, e⟩ := hγv s
    refine smul_ne_zero hr (hc.isCurveFamily.velocity_ne_zero k₀ u) (e.symm.trans ?_)
    rw [curveVelocity, h0]
    rfl
  · obtain ⟨m, hm⟩ := (hlev (p.1, 1 / 2 * p.2) (hhalf hp)).1 (h ▸ hrγ ▸ mem_range_self u)
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    refine ⟨p.2, hp, ?_⟩
    have e : γ s = γ p.2 := by
      rw [hγ1 _ hp.le, ← hexp, h]
      simp only at hm ⊢
      rw [hm, ← hG₂.periodic_int m 0, zero_add]
    obtain ⟨l, hl⟩ := hγi _ _ e
    exact Circle.exp_eq_exp.2 ⟨l, by linarith⟩
  · have h1 := hG₂σ (p.1, 1 / 2 * p.2) (hhalf hp)
    obtain ⟨q, hq, e⟩ := hG₁G (σ (p.1, 1 / 2 * p.2), η * (1 / 2 * p.2))
    simp only at h1 ⊢
    rw [h1, e]
    refine hG₀K 0 _ ?_
    simp only at hq ⊢
    rw [hq]
    exact abs_mul_lt hη hη1.le (hhalf hp)

/-- **One turn above the core.** -/
theorem exists_turn : ∃ (δ : ℝ) (χ : ℝ → ℝ), IsShift δ χ ∧ (∀ r ≤ 0, χ r = 0) ∧
    (∀ r, δ ≤ r → χ r = -(2 * π)) ∧ ∀ r, (∀ m : ℤ, χ r ≠ m * (2 * π)) → deriv χ r ≠ 0 := by
  have h : IsMiddle (1 / 4) (1 / 8) := ⟨by norm_num, by norm_num⟩
  set χ : ℝ → ℝ := fun r => windingShift (1 / 4) (1 / 8) 0 0 (r - 1 / 4)
  have h0 : ∀ r ≤ 0, χ r = 0 := fun r hr => by
    simp only [χ, windingShift, h.windingTurns_of_le 0 0 (show r - 1 / 4 ≤ -(1 / 4) by linarith)]
    simp
  have h1 : ∀ r, 1 / 2 ≤ r → χ r = -(2 * π) := fun r hr => by
    simp only [χ, windingShift, h.windingTurns_of_ge 0 0 (show 1 / 4 ≤ r - 1 / 4 by linarith)]
    simp
  have hd := contDiff_windingTurns (1 / 4) (1 / 8) 0 0
  refine ⟨1 / 2, χ, ⟨by norm_num,
    (contDiff_const.mul (hd.comp (contDiff_id.sub contDiff_const))).neg, fun r hr => ?_⟩, h0, h1,
    fun r hr => ?_⟩
  · rcases le_abs'.1 hr with h | h
    exacts [⟨0, by simp [h0 r (by linarith)]⟩, ⟨-1, by simp [h1 r h]⟩]
  · have hr0 : 0 < r := not_le.1 fun h => hr 0 (by simp [h0 r h])
    have hr1 : r < 1 / 2 := not_le.1 fun h => hr (-1) (by simp [h1 r h])
    have hχ : HasDerivAt χ (-(2 * π * deriv (windingTurns (1 / 4) (1 / 8) 0 0) (r - 1 / 4))) r :=
      (HasDerivAt.comp_sub_const r (1 / 4)
        ((hd.differentiable (by simp)) (r - 1 / 4)).hasDerivAt |>.const_mul (2 * π)).neg
    rw [hχ.deriv, neg_ne_zero]
    exact mul_ne_zero Real.two_pi_pos.ne'
      (h.deriv_windingTurns_pos 0 0 ⟨by linarith, by linarith⟩).ne'

section Twist

variable {G : ℝ × ℝ → S} {γ : Circle → S} {δ : ℝ} {χ : ℝ → ℝ}

omit [CompactSpace S] in
/-- A twisted circle is smoothly embedded. -/
theorem isSmoothEmbedding_bandShift (hG : IsBand G) (hχ : IsShift δ χ)
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (bandShift G χ ∘ γ) := by
  obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hγ
  set e := hG.shiftDiffeomorph hχ
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨e.contMDiff.comp h1, e.injective.comp h2, fun x => ?_⟩
  rw [show bandShift G χ ∘ γ = e ∘ γ from rfl,
    mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _) (h1.mdifferentiable (by simp) _)]
  refine Injective.comp (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (γ x)) ?_ (h3 x)
  rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (e.mfderivToContinuousLinearEquiv (by simp) (γ x)).injective

omit [CompactSpace S] in
/-- In the band the twisted radius runs along the graph of the shift. -/
theorem velocity_bandShift (hG : IsBand G) (hχ : IsShift δ χ) (hγ : IsBandRadius G γ 0) {θ : ℝ}
    (hθ : |θ| < 1) : (bandShift G χ ∘ γ) (Circle.exp θ) = G (χ θ, θ) ∧
      velocity (bandShift G χ ∘ γ) (Circle.exp θ) = bandDeriv G (χ θ, θ) (deriv χ θ, 1) := by
  have h : ∀ φ : ℝ, |φ| < 1 → (bandShift G χ ∘ γ) (Circle.exp φ) = G (χ φ, φ) := fun φ hφ => by
    rw [comp_apply, hγ.apply_exp φ hφ, hG.bandShift_apply χ (p := (0, φ)) hφ, zero_add]
  refine ⟨h θ hθ, hG.velocity_eq (q := fun φ => (χ φ, φ)) ?_ ?_ ?_⟩
  · exact ((isSmoothEmbedding_bandShift hG hχ hγ.isSmoothEmbedding).contMDiff.comp
      contMDiff_circleExp).of_le (by simp)
  · exact ((hχ.contDiff.differentiable (by simp)) θ).hasDerivAt.prodMk (hasDerivAt_id θ)
  · filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hθ)] with φ hφ
    exact h φ hφ

omit [CompactSpace S] in
/-- **The twisted radius crosses what the radius crosses and the other radii**, if the shift moves
wherever it is not a whole number of turns. -/
theorem transverse_bandShift (hG : IsBand G) (hχ : IsShift δ χ) (hγ : IsBandRadius G γ 0)
    (hslope : ∀ r, (∀ m : ℤ, χ r ≠ m * (2 * π)) → deriv χ r ≠ 0) (ha : IsAttachingFamily a z)
    {L : Fin d → Set ℝ} (hrad : IsRadialFamily G a L) (hL : ∀ i (m : ℤ), (m : ℝ) * (2 * π) ∉ L i)
    {k : Fin d} (haγ : ∀ u v, a k u = γ v → (conj (velocity (a k) u) * velocity γ v).im ≠ 0)
    {u v : Circle} (e : a k u = (bandShift G χ ∘ γ) v) :
    (conj (velocity (a k) u) * velocity (bandShift G χ ∘ γ) v).im ≠ 0 := by
  by_cases hv : ∃ θ : ℝ, |θ| < 1 ∧ v = Circle.exp θ
  · obtain ⟨θ, hθ, rfl⟩ := hv
    obtain ⟨h1, h2⟩ := velocity_bandShift hG hχ hγ hθ
    rw [h1] at e
    obtain ⟨w, hw, h3⟩ := hrad.exists_velocity_eq hG ha.isCurveFamily.velocity_ne_zero
      (p := (χ θ, θ)) hθ e
    have hd := hslope θ fun m hm =>
      hL k m (hm ▸ (hrad.mem_iff k (χ θ, θ) hθ).1 (e ▸ mem_range_self u))
    rw [h2, h3]
    refine hG.im_conj_mul_ne_zero hθ ?_
    simpa using ⟨hw, hd⟩
  · have hoff : γ v ∉ G '' (univ ×ˢ Icc (-δ) δ) := by
      rintro ⟨p, ⟨-, hp⟩, h⟩
      exact hv (hγ.eq_exp v p ((abs_le.2 hp).trans_lt hχ.lt_one) h.symm)
    have hfix : ∀ y ∉ G '' (univ ×ˢ Icc (-δ) δ), bandShift G χ y = y := fun y hy =>
      hG.bandShift_eq_self hχ fun p hp h => hy ⟨p, ⟨trivial, abs_le.1 hp.le⟩, h⟩
    have hv' : (bandShift G χ ∘ γ) v = γ v := hfix _ hoff
    have hvel : velocity (bandShift G χ ∘ γ) v = velocity γ v := by
      rw [velocity, velocity, hv']
      refine Filter.EventuallyEq.deriv_eq ?_
      have hc : Continuous fun θ : ℝ => γ (v * Circle.exp θ) :=
        hγ.isSmoothEmbedding.isEmbedding.continuous.comp (by fun_prop)
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        (hG.isClosed_image_middle.isOpen_compl.mem_nhds
          (show γ (v * Circle.exp 0) ∉ G '' (univ ×ˢ Icc (-δ) δ) by simpa using hoff))] with θ hθ
      exact congrArg _ (hfix _ hθ)
    rw [hvel]
    exact haγ u v (e.trans hv')

omit [CompactSpace S] in
/-- **The twisted radius crosses the core.** -/
theorem transverse_bandShift_core (hG : IsBand G) (hχ : IsShift δ χ) (hγ : IsBandRadius G γ 0)
    (h0 : χ 0 = 0) {u v : Circle} (e : (bandShift G χ ∘ γ) u = graphCircle G 0 v) :
    (conj (velocity (bandShift G χ ∘ γ) u) * velocity (graphCircle G 0) v).im ≠ 0 := by
  obtain ⟨s, rfl, hs⟩ := exists_graphCircle_zero_eq hG v
  have e' : γ u = G (s, 0) := by
    have h1 : bandShift G χ (G (s, 0)) = G (s, 0) := by
      rw [hG.bandShift_apply χ (p := (s, 0)) (by simp), h0, add_zero]
    exact (hG.shiftDiffeomorph hχ).injective ((e.trans hs).trans h1.symm)
  obtain ⟨θ, hθ, rfl⟩ := hγ.eq_exp u (s, 0) (by simp) e'
  obtain ⟨h1, h2⟩ := velocity_bandShift hG hχ hγ hθ
  rw [hγ.apply_exp θ hθ] at e'
  obtain ⟨h3, m, hm⟩ := hG.injective (0, θ) (s, 0) hθ (by simp) e'
  simp only at h3 hm
  subst h3
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  rw [h2, velocity_graphCircle_zero hG, h0, show s = 0 + ((-m : ℤ) : ℝ) * (2 * π) by
    push_cast; linarith, hG.bandDeriv_periodic_int]
  exact hG.im_conj_mul_ne_zero (by simp) (by simp)

end Twist

/-- **The twisted frame** of a triple of one two-handle. -/
theorem exists_twistedFrame {t : ℕ} {a b c : Fin (t + 1) → Circle → S} {z : S}
    (h : IsTwoHandleTriple a c b z 1) :
    ∃ (F : TriangleFrame S t) (i₀ k₀ : Fin (t + 1)) (e : Fin t ≃ {i // i ≠ i₀}) (G : ℝ × ℝ → S)
      (γ : Circle → S) (s₀ δ : ℝ) (χ : ℝ → ℝ), F.lower = a ∧ F.base = z ∧
      (∀ i, range (graphCircle (F.band i) 0) = range (b (e i))) ∧
      range (graphCircle F.meridianChart 0) = range (b i₀) ∧ IsBand G ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 →
        0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((1 : ℝ), (0 : ℝ)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((0 : ℝ), (1 : ℝ)))) ∧
      range (graphCircle G 0) = range (b i₀) ∧ range γ = range (c k₀) ∧ IsBandRadius G γ s₀ ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ z ∧ (∀ i ≠ i₀, G p ∉ range (b i)) ∧
        ∀ k ≠ k₀, G p ∉ range (c k)) ∧
      IsShift δ χ ∧ (∀ r ≤ 0, χ r = 0) ∧ (∀ r, δ ≤ r → χ r = -(2 * π)) ∧
      range (graphCircle F.longitudeChart 0) = range (bandShift G χ ∘ γ) := by
  obtain ⟨⟨-, ha, hc, hb, hac, hab, hcb, hno⟩, σ, L, hL, hdis, hone, -⟩ := h
  obtain ⟨k₀, rfl⟩ := Finset.card_eq_one.1 hL
  obtain ⟨x, hx⟩ := ncard_eq_one.1 (hone k₀ (Finset.mem_singleton_self _))
  obtain ⟨hxc, hxb⟩ := hx.symm.subset rfl
  have hxa : x ∉ circleSet a := fun h => (hno.subset
    ⟨⟨h, mem_iUnion.2 ⟨k₀, hxc⟩⟩, mem_iUnion.2 ⟨σ k₀, hxb⟩⟩ : x ∈ (∅ : Set S))
  have hcl : ∀ {f : Fin (t + 1) → Circle → S}, IsAttachingFamily f z → ∀ j,
      IsClosed (⋃ i ∈ {i | i ≠ j}, range (f i)) := fun hf j => (toFinite _).isClosed_biUnion
    fun i _ => (isCompact_range (hf.1 i).isEmbedding.continuous).isClosed
  obtain ⟨G, γ, lev, hG, hGpos, hGb, hγc, hγ, hGK, hrad, hlev⟩ := exists_crossing_radius ha hb hc
    hab hcb hx hxa
    (K := {z} ∪ ((⋃ i ∈ {i | i ≠ σ k₀}, range (b i)) ∪ ⋃ k ∈ {k | k ≠ k₀}, range (c k)))
    (isClosed_singleton.union ((hcl hb _).union (hcl hc _))) <| by
      refine disjoint_union_right.2 ⟨disjoint_singleton_right.2 fun h => hb.2.2.2
        (mem_iUnion.2 ⟨_, h⟩), disjoint_union_right.2 ⟨disjoint_iUnion₂_right.2 fun i hi =>
          hb.2.1 (Ne.symm hi), disjoint_iUnion₂_right.2 fun k hk => (hdis k _ ?_).symm⟩⟩
      exact fun h => hk (σ.injective h).symm
  obtain ⟨δ, χ, hχ, hχ0, hχ1, hslope⟩ := exists_turn
  have hGK' : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ z ∧ (∀ i ≠ σ k₀, G p ∉ range (b i)) ∧
      ∀ k ≠ k₀, G p ∉ range (c k) := fun p hp =>
    ⟨fun h => hGK p hp (Or.inl h), fun i hi h => hGK p hp (Or.inr (Or.inl (mem_biUnion hi h))),
      fun k hk h => hGK p hp (Or.inr (Or.inr (mem_biUnion hk h)))⟩
  -- the points that the twist fixes
  have hfix : ∀ {y}, bandShift G χ y = y → (y ∈ range (bandShift G χ ∘ γ) ↔ y ∈ range (c k₀)) :=
    fun {y} hy => by
    rw [← hγc]
    refine exists_congr fun u => ⟨fun h => (hG.shiftDiffeomorph hχ).injective (h.trans hy.symm),
      fun h => ?_⟩
    rw [comp_apply, h, hy]
  have hcore : ∀ {y}, y ∈ range (b (σ k₀)) → bandShift G χ y = y := fun {y} hy => by
    rw [← hGb, range_graphCircle (hG.periodic_graph fun _ => rfl)] at hy
    obtain ⟨s, rfl⟩ := hy
    simpa [hχ0 0 le_rfl] using hG.bandShift_apply χ (p := (s, 0)) (by simp)
  have hemb := isSmoothEmbedding_bandShift hG hχ hγ.isSmoothEmbedding
  obtain ⟨F, hFa, hFz, hFB, hFm, hFl⟩ := exists_frame_of_curves ha hb hab (i₀ := σ k₀) hemb
    (fun h => hc.2.2.2 (mem_iUnion.2 ⟨k₀, (hfix (bandShift_of_notMem χ fun p hp =>
      (hGK' p hp).1)).1 h⟩))
    (fun i hi => disjoint_left.2 fun y hy h => disjoint_left.1 (hdis k₀ i hi)
      ((hfix (bandShift_of_notMem χ fun p hp e => (hGK' p hp).2.1 i hi (e ▸ hy))).1 h) hy)
    (x := x) (by
      rw [← hx]
      ext y
      exact and_congr_left fun hy => hfix (hcore hy)) hxa
    (fun u v e => HS.transverse_of_range_eq hemb (hG.isSmoothEmbedding_graph (h := 0)
      contDiff_const (fun _ => rfl) fun _ => by simp) (hb.1 _) hGb.symm
        (fun _ _ => transverse_bandShift_core hG hχ hγ (hχ0 0 le_rfl)) e)
    fun k u v e => transverse_bandShift hG hχ hγ hslope ha hrad hlev (fun _ _ =>
      HS.transverse_of_range_eq (ha.1 k) (hc.1 k₀) hγ.isSmoothEmbedding hγc (hac.crosses k k₀)) e
  exact ⟨F, σ k₀, k₀, finSuccAboveEquiv _, G, γ, 0, δ, χ, hFa, hFz, hFB, hFm, hG, hGpos, hGb, hγc,
    hγ, hGK', hχ, hχ0, hχ1, hFl⟩

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
