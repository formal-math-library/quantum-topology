/-
The Euler term of a periodic domain from a tangent field with poles on the circles.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.TupleBands
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.TupleField
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerNumberField
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerTurns.FieldFill

/-!
# The Euler term from a tangent field with poles on the circles

The Euler term of a triply periodic domain is four times the sum of its values at the zeros and
poles of a tangent field times the indices and of its jumps times the turns of the circles against
the field.  If the field has poles on the circles, the circles are pushed to the left and the poles
to the right.

## Main results

* `FloerAnalysis.TriangleSpinClass.eventually_eulerValue_eq`: the Euler term.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily PoleDegree FloerTheory.NegativeDefinite
open FloerAnalysis.IND FloerAnalysis.TransverseField
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {V : S → ℂ} {Φ : ℝ → S → S} {g : Fin d → Circle → S} {z : S}

/-- The ratio of two tangent fields is continuous where the second has no zeros. -/
theorem continuousOn_div_field (hV : IsContinuousField V) {Y : S → ℂ} {Q : Set S}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (component Y φ) (φ.source \ Q))
    (hY0 : ∀ p ∉ Q, Y p ≠ 0) : ContinuousOn (fun p => V p / Y p) Qᶜ := fun p hp => by
  set ψ := chartAt ℂ p
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas p
  have hs : ψ.source ∈ 𝓝 p := ψ.open_source.mem_nhds (mem_chart_source ℂ p)
  have hd : ∀ q ∈ ψ.source, deriv (ψ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) ≠ 0 := fun q hq =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas q) hψ (mem_chart_source ℂ q) hq
  have h := (((hV ψ hψ).mono sdiff_subset).div (hY ψ hψ) fun q hq =>
    mul_ne_zero (hd q hq.1) (hY0 q hq.2)) p ⟨mem_chart_source ℂ p, hp⟩
  rw [sdiff_eq, inter_comm] at h
  refine ((continuousWithinAt_inter hs).1 h).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hs] with q hq
    exact (mul_div_mul_left _ _ (hd q hq)).symm
  · exact (mul_div_mul_left _ _ (hd p (mem_chart_source ℂ p))).symm

/-- **A point pushed to the right** misses the curves pushed to the left, for small times. -/
theorem exists_forall_push_ne (hΦ : IsPush Φ V) (hg : IsCurveFamily g)
    (hP : PointsTo g (fun _ => 1) V) (p : S) :
    ∃ ε > 0, ∀ r t : ℝ, 0 ≤ r → r < ε → 0 ≤ t → t < ε → (r = 0 → t ≠ 0) →
      ∀ k u, Φ t (g k u) ≠ Φ (-r) p := by
  by_cases hp : ∃ k u, g k u = p
  · obtain ⟨k₀, u₀, rfl⟩ := hp
    obtain ⟨ε, hε, h⟩ := hΦ.exists_separation hg hP
    exact ⟨ε, hε, fun r t hr hrε ht htε h0 k u => h t (-r) (by rwa [abs_of_nonneg ht])
      (by rwa [abs_neg, abs_of_nonneg hr]) (mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.2 hr))
      (fun h1 => h0 (neg_eq_zero.1 h1.2) h1.1) k k₀ u u₀⟩
  · push Not at hp
    have h : ∀ k, ∀ᶠ x : ℝ × ℝ in 𝓝 0, ∀ u ∈ (univ : Set Circle),
        Φ x.2 (g k u) ≠ Φ (-x.1) p := fun k => by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
      have h1 : Continuous fun x : (ℝ × ℝ) × Circle => Φ x.1.2 (g k x.2) :=
        hΦ.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
          ((hg.continuous k).comp continuous_snd))
      have h2 : Continuous fun x : (ℝ × ℝ) × Circle => Φ (-x.1.1) p :=
        hΦ.continuous.comp (by fun_prop : Continuous fun x : (ℝ × ℝ) × Circle => (-x.1.1, p))
      exact (isOpen_ne_fun h1 h2).mem_nhds (x := (((0 : ℝ), (0 : ℝ)), u))
        (by simpa [hΦ.apply_zero] using hp k u)
    obtain ⟨ε, hε, hx⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h)
    refine ⟨ε, hε, fun r t hr hrε ht htε _ k u => hx (y := (r, t)) ?_ k u trivial⟩
    simpa [Prod.dist_eq, abs_of_nonneg hr, abs_of_nonneg ht] using ⟨hrε, htε⟩

/-- **Small pushes to the left** move the curves off given points, and keep them off these points
pushed to the right. -/
theorem eventually_push (hV : IsContinuousField V) (hΦ : IsPush Φ V) (hg : IsCurveFamily g)
    (hP : PointsTo g (fun _ => 1) V) (hz : z ∉ Manifold3.circleSet g) {m : ℕ} (q : Fin m → S) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (∀ k u, Φ s (g k u) ∉ insert z (range q)) ∧
      (∀ t ∈ Icc 0 s, ∀ k u, V (Φ t (g k u)) ≠ 0 ∧ Φ t (g k u) ≠ z) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 s, ∀ k u j, Φ t (g k u) ≠ Φ (-r) (q j) := by
  have h : ∀ k, ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ (univ : Set Circle),
      Φ t (g k u) ∈ {p | V p ≠ 0} ∩ {z}ᶜ := fun k => by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    have h1 : Continuous fun x : ℝ × Circle => Φ x.1 (g k x.2) :=
      hΦ.continuous.comp (continuous_fst.prodMk ((hg.continuous k).comp continuous_snd))
    refine (((FurtherNotions.TriangleChern.isOpen_setOf_ne_zero hV).inter
      isClosed_singleton.isOpen_compl).preimage h1).mem_nhds (x := ((0 : ℝ), u)) ?_
    rw [mem_preimage, hΦ.apply_zero]
    exact ⟨hP.ne_zero k u, fun e => hz (mem_iUnion.2 ⟨k, u, e⟩)⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h)
  choose ε hε hε' using fun j => exists_forall_push_ne hΦ hg hP (q j)
  filter_upwards [Ioo_mem_nhdsGT hδ, eventually_all.2 fun j => Ioo_mem_nhdsGT (hε j)] with s hs hsj
  have h₂ : ∀ t ∈ Icc 0 s, ∀ k u, V (Φ t (g k u)) ≠ 0 ∧ Φ t (g k u) ≠ z := fun t ht k u =>
    hδ' (by simpa [abs_of_nonneg ht.1] using ht.2.trans_lt hs.2) k u trivial
  refine ⟨fun k u hu => ?_, h₂, ?_⟩
  · rcases hu with hu | ⟨j, hj⟩
    · exact (h₂ s ⟨hs.1.le, le_rfl⟩ k u).2 hu
    · have h3 := hε' j 0 s le_rfl (hε j) hs.1.le (hsj j).2 (fun _ => hs.1.ne') k u
      rw [neg_zero, hΦ.apply_zero] at h3
      exact h3 hj.symm
  · filter_upwards [eventually_all.2 fun j => Ioo_mem_nhdsGT (hε j),
      self_mem_nhdsWithin] with r hr hr0 t ht k u j
    exact hε' j r t (le_of_lt hr0) (hr j).2 ht.1 (ht.2.trans_lt (hsj j).2)
      (fun h0 => absurd h0 (ne_of_gt hr0)) k u

/-- **The turns of a circle** against a field are those of the transverse field along the circle
pushed to the left, if no pole lies between the two. -/
theorem winds_velocity_of_push (hV : IsContinuousField V) (hΦ : IsPush Φ V) {e : Circle → S}
    (he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => e (Circle.exp θ)) {se : ℝ}
    (hVe : ∀ t, 0 < se * (conj (velocity e t) * V (e t)).im) {Y : S → ℂ} {Q : Set S}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (component Y φ) (φ.source \ Q))
    (hY0 : ∀ p ∉ Q, Y p ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (hst : ∀ t ∈ Icc 0 s, ∀ u, V (Φ t (e u)) ≠ 0 ∧ Φ t (e u) ∉ Q) {n : ℤ}
    (hn : Winds (fun θ => V (Φ s (e (Circle.exp θ))) / Y (Φ s (e (Circle.exp θ)))) n) :
    Winds (fun θ => velocity e (Circle.exp θ) / Y (e (Circle.exp θ))) n := by
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, s * (1 - τ) ∈ Icc 0 s := fun τ hτ =>
    ⟨mul_nonneg hs (by linarith [hτ.2]), mul_le_of_le_one_right hs (by linarith [hτ.1])⟩
  have hc : Continuous fun x : ℝ × ℝ => Φ (s * (1 - x.1)) (e (Circle.exp x.2)) :=
    hΦ.continuous.comp ((by fun_prop : Continuous fun x : ℝ × ℝ => s * (1 - x.1)).prodMk
      (he.continuous.comp continuous_snd))
  have h1 := SpinClass.winds_of_homotopy
    (G := fun τ θ => V (Φ (s * (1 - τ)) (e (Circle.exp θ))) /
      Y (Φ (s * (1 - τ)) (e (Circle.exp θ))))
    ((continuousOn_div_field hV hY hY0).comp hc.continuousOn fun x hx =>
      (hst _ (hmem _ hx.1) _).2)
    (fun τ hτ θ => div_ne_zero (hst _ (hmem τ hτ) _).1 (hY0 _ (hst _ (hmem τ hτ) _).2))
    (fun τ _ θ => by simp only [Circle.exp_add, Circle.exp_two_pi, mul_one])
    (n := n) (by simpa using hn)
  have h2 := (winds_velocity_div_field hV he hVe).mul h1
  simp only [sub_self, mul_zero, hΦ.apply_zero, zero_add] at h2
  convert h2 using 2 with θ
  exact (div_mul_div_cancel₀ fun h => by simpa [h] using hVe (Circle.exp θ)).symm

/-- **The Euler term from a field with poles on the circles.**  Let a tangent field have the index
`-2` at the points `q` and no other zeros or poles off the basepoint.  Then the Euler term of a
triply periodic domain is four times the sum of its jumps times the turns of the circles pushed to
the left, less twice its values at the points `q` pushed to the right. -/
theorem eventually_eulerValue_eq {a b c : Fin d → Circle → S} (h : IsPointedTriple a b c z)
    {σ : S → ℂ} (hV : IsContinuousField V) (hPa : PointsTo a (fun _ => 1) V)
    (hPb : PointsTo b (fun _ => 1) V) (hPc : PointsTo c (fun _ => 1) V) (hΦ : IsPush Φ V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hZoff : ∀ q ∈ Z, q ∈ offTriple a b c) {m : ℕ} {q : Fin m → S} (hq : Function.Injective q)
    (hqz : ∀ k, q k ≠ z) {Y : S → ℂ}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (component Y φ) (φ.source \ insert z (range q)))
    (hY0 : ∀ p ∉ insert z (range q), Y p ≠ 0)
    (hind : ∀ k, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component Y (chartAt ℂ (q k))
      ((chartAt ℂ (q k)).symm (chartAt ℂ (q k) (q k) + r * rim θ))) (-2))
    {α β γ : Fin d → ℤ} (hα : ∀ i, IsPushedTurn V Φ Y (a i) (α i))
    (hβ : ∀ i, IsPushedTurn V Φ Y (b i) (β i)) (hγ : ∀ i, IsPushedTurn V Φ Y (c i) (γ i))
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, eulerValue a b c V σ Z sgn P ja jb jc =
      ((4 * (∑ i, ja i * α i + ∑ i, jb i * β i + ∑ i, jc i * γ i -
        2 * ∑ k, P (Φ (-r) (q k))) : ℤ) : ℂ) * (2 * π * Complex.I) := by
  classical
  have := h.1.compactSpace
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := id h
  -- the push of the circles
  obtain ⟨s, hs, ⟨hsa, hsa', hsa''⟩, ⟨hsb, hsb', hsb''⟩, ⟨hsc, hsc', hsc''⟩, hαs, hβs, hγs⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((eventually_push hV hΦ ha.isCurveFamily hPa ha.2.2.2 q).and
        ((eventually_push hV hΦ hb.isCurveFamily hPb hb.2.2.2 q).and
          ((eventually_push hV hΦ hc.isCurveFamily hPc hc.2.2.2 q).and
            ((eventually_all.2 hα).and
              ((eventually_all.2 hβ).and (eventually_all.2 hγ))))))).exists
  -- the discs about the poles
  set K : Set S := (⋃ k, range (Φ s ∘ a k)) ∪ (⋃ k, range (Φ s ∘ b k)) ∪ ⋃ k, range (Φ s ∘ c k)
  have hKc : IsClosed K := by
    have key : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → IsClosed (⋃ k, range (Φ s ∘ g k)) :=
      fun hg => isClosed_iUnion_of_finite fun k => (isCompact_range
        ((hΦ.continuous.comp (continuous_const.prodMk continuous_id)).comp
          (hg.continuous k))).isClosed
    exact ((key ha.isCurveFamily).union (key hb.isCurveFamily)).union (key hc.isCurveFamily)
  have hKq : ∀ p ∈ insert z (range q), p ∉ K := by
    rintro p hp ((hK | hK) | hK) <;> obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hK
    exacts [hsa k u hp, hsb k u hp, hsc k u hp]
  choose e he he' using fun k => mem_nhdsGT_iff_exists_Ioo_subset.1 (hind k)
  set cc : Option (Fin m) → S := fun o => o.elim z q
  have hcc : Function.Injective cc := by
    rintro (_ | k) (_ | l) hkl
    exacts [rfl, absurd hkl.symm (hqz l), absurd hkl (hqz k), congrArg some (hq hkl)]
  have hcr : ∀ o, cc o ∈ insert z (range q) := by
    rintro (_ | k)
    exacts [mem_insert z _, Or.inr ⟨k, rfl⟩]
  obtain ⟨ρ, hρ, hρt, hρW, hρd⟩ := SpinPairing.exists_disc_radii hcc
    (W := fun o => Kᶜ ∩ o.elim univ fun k => (chartAt ℂ (q k)).source ∩
      chartAt ℂ (q k) ⁻¹' Metric.ball (chartAt ℂ (q k) (q k)) (e k)) fun o =>
    inter_mem (hKc.isOpen_compl.mem_nhds (hKq _ (hcr o))) (by
      rcases o with _ | k
      · exact univ_mem
      · exact ((chartAt ℂ (q k)).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
          ⟨mem_chart_source ℂ _, Metric.mem_ball_self (he k)⟩)
  set B : Set S := ⋃ o, (chartAt ℂ (cc o)).symm '' Metric.ball (chartAt ℂ (cc o) (cc o)) (ρ o)
  have hBq : insert z (range q) ⊆ B := by
    have key : ∀ o, cc o ∈ B := fun o => mem_iUnion.2 ⟨o, _, Metric.mem_ball_self (hρ o),
      (chartAt ℂ (cc o)).left_inv (mem_chart_source ℂ _)⟩
    rintro _ (rfl | ⟨k, rfl⟩)
    exacts [key none, key (some k)]
  have hBK : ∀ p ∈ K, p ∉ B := fun p hp hpB => by
    obtain ⟨o, ho⟩ := mem_iUnion.1 hpB
    exact (hρW o (image_mono Metric.ball_subset_closedBall ho)).1 hp
  have hYc : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (component Y φ) (φ.source ∩ Bᶜ) := fun φ hφ =>
    (hY φ hφ).mono fun p hp => ⟨hp.1, fun h => hp.2 (hBq h)⟩
  have hYB : ∀ p ∉ B, Y p ≠ 0 := fun p hp => hY0 p fun h => hp (hBq h)
  obtain ⟨n, hn⟩ := FurtherProofs.FloerNaturality.exists_winds_rim hρ hρt hρd hYc hYB
  have hn2 : ∀ k, n (some k) = -2 := fun k => (hn (some k)).unique (he' k ⟨hρ (some k), by
    have h1 : chartAt ℂ (q k) (q k) + ρ (some k) ∈
        Metric.closedBall (chartAt ℂ (q k) (q k)) (ρ (some k)) := by
      simp [abs_of_pos (hρ (some k))]
    have h2 := (hρW (some k) ⟨_, h1, rfl⟩).2.2
    rw [mem_preimage] at h2
    erw [(chartAt ℂ (q k)).right_inv (hρt (some k) h1)] at h2
    simpa [abs_of_pos (hρ (some k))] using h2⟩)
  -- the poles are pushed to the right
  have hdisc : ∀ k, ∀ᶠ r : ℝ in 𝓝[>] 0, Φ (-r) (q k) ∈
      (chartAt ℂ (q k)).symm '' Metric.ball (chartAt ℂ (q k) (q k)) (ρ (some k)) := fun k => by
    have h1 : Continuous fun r : ℝ => Φ (-r) (q k) :=
      hΦ.continuous.comp (continuous_neg.prodMk continuous_const)
    refine mem_nhdsWithin_of_mem_nhds ((((chartAt ℂ (q k)).symm.isOpen_image_of_subset_source
      Metric.isOpen_ball (Metric.ball_subset_closedBall.trans (hρt (some k)))).preimage
        h1).mem_nhds ?_)
    rw [mem_preimage, neg_zero, hΦ.apply_zero]
    exact ⟨_, Metric.mem_ball_self (hρ (some k)), (chartAt ℂ (q k)).left_inv (mem_chart_source ℂ _)⟩
  filter_upwards [hsa'', hsb'', hsc'', eventually_all.2 hdisc] with r hra hrb hrc hrd
  set q' : Option (Fin m) → S := fun o => o.elim z fun k => Φ (-r) (q k)
  have hq' : ∀ o, q' o ∈ (chartAt ℂ (cc o)).symm ''
      Metric.ball (chartAt ℂ (cc o) (cc o)) (ρ o) := by
    rintro (_ | k)
    exacts [⟨_, Metric.mem_ball_self (hρ none), (chartAt ℂ z).left_inv (mem_chart_source ℂ _)⟩,
      hrd k]
  have hqi : Function.Injective q' := fun o o' hoo => by_contra fun hne =>
    disjoint_left.1 (hρd hne) (image_mono Metric.ball_subset_closedBall (hq' o))
      (hoo ▸ image_mono Metric.ball_subset_closedBall (hq' o'))
  obtain ⟨Y', hYc', hY0', hYe, hYi⟩ :=
    FurtherProofs.FloerNaturality.exists_field_fill hρt hρd hq' hYc hYB hn
  -- the turns of the circles
  have key : ∀ {g : Fin d → Circle → S} {T : Fin d → ℤ} (hg : IsAttachingFamily g z),
      PointsTo g (fun _ => 1) V → (∀ k u, Φ s (g k u) ∈ K) →
      (∀ t ∈ Icc 0 s, ∀ k u, V (Φ t (g k u)) ≠ 0 ∧ Φ t (g k u) ≠ z) →
      (∀ t ∈ Icc 0 s, ∀ k u j, Φ t (g k u) ≠ Φ (-r) (q j)) →
      (∀ i, Winds (fun θ => V (Φ s (g i (Circle.exp θ))) / Y (Φ s (g i (Circle.exp θ)))) (T i)) →
      (∀ k u, g k u ∉ range q') ∧
        ∀ i, Winds (fun θ => velocity (g i) (Circle.exp θ) / Y' (g i (Circle.exp θ))) (T i) := by
    intro g T hg hPg hgK h1 h2 hT
    have h3 : ∀ t ∈ Icc 0 s, ∀ k u, Φ t (g k u) ∉ range q' := by
      rintro t ht k u ⟨_ | j, hj⟩
      exacts [(h1 t ht k u).2 hj.symm, h2 t ht k u j hj.symm]
    refine ⟨fun k u => ?_, fun i => winds_velocity_of_push hV hΦ (hg.isCurveFamily.contMDiff i)
      (hPg i) hYc' hY0' (le_of_lt hs)
      (fun t ht u => ⟨(h1 t ht i u).1, h3 t ht i u⟩) ?_⟩
    · have := h3 0 ⟨le_rfl, le_of_lt hs⟩ k u
      rwa [hΦ.apply_zero] at this
    · convert hT i using 4 with θ
      exact hYe _ (hBK _ (hgK _ _))
  obtain ⟨hoa, hTa⟩ := key ha hPa (fun k u => Or.inl (Or.inl (mem_iUnion.2 ⟨k, u, rfl⟩)))
    hsa' hra hαs
  obtain ⟨hob, hTb⟩ := key hb hPb (fun k u => Or.inl (Or.inr (mem_iUnion.2 ⟨k, u, rfl⟩)))
    hsb' hrb hβs
  obtain ⟨hoc, hTc⟩ := key hc hPc (fun k u => Or.inr (mem_iUnion.2 ⟨k, u, rfl⟩)) hsc' hrc hγs
  have hZY : ((Finset.univ.image q' : Finset S) : Set S) = range q' := by simp
  have hoff : ∀ p ∈ Finset.univ.image q', p ∈ offTriple a b c := fun p hp => by
    rw [← Finset.mem_coe, hZY] at hp
    rintro ((hK | hK) | hK) <;> obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hK
    exacts [hoa k u hp, hob k u hp, hoc k u hp]
  rw [eulerValue_eq_sum_of_field ha.isCurveFamily hb.isCurveFamily hc.isCurveFamily hab.crosses
    hac.crosses hbc.crosses hV hPa hPb hPc hσ hzero hsgn hZoff hoff (by rwa [hZY])
    (fun p hp => hY0' p fun h => hp (by rwa [← Finset.mem_coe, hZY]))
    (ind := Function.extend q' n 0) (fun p hp => ?_) hTa hTb hTc hP]
  · have hsum : ∑ p ∈ Finset.univ.image q', Function.extend q' n 0 p * P p =
        -(2 * ∑ k, P (Φ (-r) (q k))) := by
      rw [Finset.sum_image hqi.injOn, Fintype.sum_option, Finset.mul_sum, ← Finset.sum_neg_distrib]
      simp only [hqi.extend_apply, hn2]
      rw [show P (q' none) = 0 from hP.2.1, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun k _ => neg_mul _ _
    rw [hsum]
    congr 3
    ring
  · obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hp
    simpa only [hqi.extend_apply] using hYi o

end FloerAnalysis.TriangleSpinClass

end
