/-
Branched sheets as families of points with positive half twists.
-/
import Canon.Lemmas.Braid.PointFamily.Vertex
import Canon.Lemmas.Knot.Filling.BraidedRays

/-!
# Half turns over small circles

A proper set over the plane whose points over `v` are sheet points, branch points or, more
generally, points near which at most two points come together with a half turn
(`Knot.Filling.HalfTurnAt`) makes positive half twists at `v` as a family of points.

* `Knot.Filling.SheetAt.halfTurnAt`, `Knot.Filling.BranchAt.halfTurnAt`: sheets and branch points.
* `Knot.Filling.isHalfTwistsAt_of_halfTurnAt`: the half twists.
-/

open Topology Filter Set Braid Function
open scoped Real

noncomputable section

namespace Knot.Filling

/-- Over arbitrarily small circles around `x.1` at most two points of `T` are near `x`, and the
difference of two of them has a logarithm that grows by half a turn over the circle. -/
def HalfTurnAt (T : Set (ℂ × ℂ)) (x : ℂ × ℂ) : Prop :=
  ∃ N ∈ 𝓝 x, (∀ p, (x.1, p) ∈ T → (x.1, p) ∈ N → p = x.2) ∧
    ∀ M ∈ 𝓝 x, M ⊆ N → ∀ ε > 0, ∃ ρ ∈ Ioo (0 : ℝ) ε, ∀ (k : ℕ) (e : Fin k → ℝ → ℂ),
      (∀ c, Continuous (e c)) → (∀ θ, Injective (e · θ)) →
      (∀ θ, range (e · θ) =
        {p | (circleMap x.1 ρ θ, p) ∈ T ∧ (circleMap x.1 ρ θ, p) ∈ M}) →
      k ≤ 2 ∧ ∀ a b, a ≠ b → ∃ L : ℝ → ℂ, Continuous L ∧
        (∀ θ, Complex.exp (L θ) = e b θ - e a θ) ∧
        ∀ θ, L (θ + 2 * π) = L θ + π * Complex.I

/-- Small circles around the first coordinate of a point stay in a neighbourhood of it. -/
theorem exists_circle_subset {v : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 v) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioc 0 ε, ∀ ρ ∈ Ioo 0 r, ∀ θ, circleMap v ρ θ ∈ U := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨min r ε, ⟨lt_min hr hε, min_le_right _ _⟩, fun ρ hρ θ => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ.1]
  exact hρ.2.trans_le (min_le_left _ _)

/-- Sheets have one point over small circles. -/
theorem SheetAt.halfTurnAt {T : Set (ℂ × ℂ)} {x : ℂ × ℂ} (h : SheetAt T x Set.univ) :
    HalfTurnAt T x := by
  obtain ⟨N, hN, hinj⟩ := h.exists_injective
  obtain ⟨σ, U, hU, N', hN', -, hx, hS⟩ := h
  refine ⟨N, hN, fun p hp hpN => hinj _ _ _ hp hpN ?_ (mem_of_mem_nhds hN),
    fun M _ hMN ε hε => ⟨ε / 2, ⟨half_pos hε, half_lt_self hε⟩, fun k e _ hei her => ?_⟩⟩
  · exact (hS x.1 (mem_of_mem_nhds hU) x.2 (mem_of_mem_nhds hN')).2 ⟨trivial, hx.symm⟩
  have hmem : ∀ θ c, (circleMap x.1 (ε / 2) θ, e c θ) ∈ T ∧
      (circleMap x.1 (ε / 2) θ, e c θ) ∈ N := fun θ c => by
    have h1 := (her θ).le (mem_range_self c)
    exact ⟨h1.1, hMN h1.2⟩
  have hsub : ∀ a b : Fin k, a = b := fun a b =>
    hei 0 (hinj _ _ _ (hmem 0 a).1 (hmem 0 a).2 (hmem 0 b).1 (hmem 0 b).2)
  refine ⟨?_, fun a b hab => absurd (hsub a b) hab⟩
  rcases Nat.lt_or_ge k 3 with hk | hk
  · omega
  · exact absurd (hsub ⟨0, by omega⟩ ⟨1, by omega⟩) (by simp)

/-- The two points of a branch point make a half turn over small circles. -/
theorem BranchAt.halfTurnAt {T : Set (ℂ × ℂ)} {x : ℂ × ℂ} (h : BranchAt T x) :
    HalfTurnAt T x := by
  obtain ⟨N, hN, huniq, hcirc⟩ := h
  refine ⟨N, hN, huniq, fun M hM hMN ε hε => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hM
  obtain ⟨ρ, hρ, φ, P, hPc, hPper, hP, hre, hre0, him⟩ := hcirc (min ε r) (lt_min hε hr)
  refine ⟨ρ, ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩, fun k e hec hei her => ?_⟩
  set P' : Fin 2 → ℝ → ℂ := ![P, fun θ => P (θ + 2 * π)] with hP'
  have hrange : ∀ θ, range (P' · θ) =
      {p | (circleMap x.1 ρ θ, p) ∈ T ∧ (circleMap x.1 ρ θ, p) ∈ M} := fun θ => by
    have hPM : ∀ p, p = P θ ∨ p = P (θ + 2 * π) → (circleMap x.1 ρ θ, p) ∈ M := fun p hp => by
      refine hball ?_
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ.1]
        exact hρ.2.trans_le (min_le_right _ _)
      · rcases hp with rfl | rfl <;> exact (hP _).2.1.trans_le (min_le_right _ _)
    ext p
    simp only [mem_range, Fin.exists_fin_two, hP', Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_ofPred_eq]
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have hp' := hp.imp Eq.symm Eq.symm
      exact ⟨(((hP θ).2.2 p).2 hp').1, hPM p hp'⟩
    · exact (((hP θ).2.2 p).1 ⟨hp.1, hMN hp.2⟩).imp Eq.symm Eq.symm
  have hPi : ∀ θ, Injective (P' · θ) := fun θ a b hab => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab (hP θ).1
    · exact absurd hab.symm (hP θ).1
    · rfl
  have hPc' : ∀ a, Continuous (P' a) := fun a => by
    fin_cases a
    · exact hPc
    · exact hPc.comp (continuous_add_const _)
  obtain rfl : k = 2 := by
    have h1 := Set.ncard_range_of_injective (hei 0)
    rw [her 0, ← hrange 0, Set.ncard_range_of_injective (hPi 0)] at h1
    simpa using h1.symm
  refine ⟨le_rfl, fun a b hab => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_perm_of_range_eq (isPreconnected_univ (α := ℝ))
    (fun c => (hPc' c).continuousOn) (fun c => (hec c).continuousOn) (fun θ _ => hPi θ)
    (fun θ _ => hei θ) fun θ _ => (her θ).trans (hrange θ).symm
  have hW0 : ∀ θ, P (θ + 2 * π) - P θ ≠ 0 := fun θ => sub_ne_zero.2 (hP θ).1.symm
  have hWper : ∀ θ, P (θ + 2 * π + 2 * π) - P (θ + 2 * π) = -(P (θ + 2 * π) - P θ) := fun θ => by
    rw [show θ + 2 * π + 2 * π = θ + 4 * π by ring, hPper, neg_sub]
  have hslit : ∀ θ ∈ Icc φ (φ + 2 * π), P (θ + 2 * π) - P θ ∈ Complex.slitPlane := fun θ hθ => by
    have h1 := hre θ hθ
    rw [Complex.mem_slitPlane_iff]
    rcases h1.lt_or_eq with h2 | h2
    · refine Or.inl ?_
      simp only [Complex.sub_re] at h2 ⊢
      linarith
    · refine Or.inr fun h3 => hW0 θ (Complex.ext ?_ ?_)
      · simp only [Complex.sub_re, Complex.zero_re] at h2 ⊢
        linarith
      · simpa using h3
  obtain ⟨L, hLc, hL, hLper⟩ := exists_log_add_pi_I (W := fun θ => P (θ + 2 * π) - P θ)
    ((hPc.comp (continuous_add_const _)).sub hPc) hW0 hWper (φ := φ) hslit (by
      simp only [Complex.sub_im] at him ⊢
      linarith)
  -- the numbering of the pair
  have hcases : ∀ i j : Fin 2, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by decide
  rcases hcases _ _ (τ.injective.ne hab) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨L, hLc, fun θ => ?_, hLper⟩
    rw [hτ θ trivial a, hτ θ trivial b, ha, hb, hL]
    rfl
  · refine ⟨fun θ => L θ + π * Complex.I, hLc.add continuous_const, fun θ => ?_,
      fun θ => congrArg (· + π * Complex.I) (hLper θ)⟩
    rw [hτ θ trivial a, hτ θ trivial b, ha, hb, Complex.exp_add, hL, Complex.exp_pi_mul_I]
    simp [hP']

/-- Two continuous functions on a preconnected space with the same exponential that agree at one
point agree. -/
theorem eq_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Complex.exp (f x) = Complex.exp (g x)) {x₀ : X} (h0 : f x₀ = g x₀) (x : X) :
    f x = g x := by
  refine sub_eq_zero.1 (.trans ?_ (sub_eq_zero.2 h0))
  refine isPreconnected_univ.constant_of_mapsTo
    (T := (AddSubgroup.zmultiples (2 * π * Complex.I : ℂ) : Set ℂ))
    (isDiscrete_iff_discreteTopology.2
      (NormedSpace.discreteTopology_zmultiples (2 * π * Complex.I : ℂ)))
    (hf.sub hg).continuousOn (fun y _ => ?_) (mem_univ x) (mem_univ x₀)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h y)
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [zsmul_eq_mul, Pi.sub_apply, hn]; ring⟩

/-- Around a point the points of a proper set near the finitely many points over it form groups
that the strands do not leave. -/
theorem exists_strands_near {m : ℕ} {T : Set (ℂ × ℂ)}
    (hT : ∀ M, IsCompact (T ∩ {x | ‖x.1‖ ≤ M})) {V : Set ℂ} (hV : V.Finite)
    (hE : IsPointFamily m (fibre T) Vᶜ) {v : ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ p ∈ fibre T v, ∀ q ∈ fibre T v, p ≠ q → 2 * η < dist p q) :
    ∃ R ∈ Ioc 0 η, ∃ (e : Fin (m + 1) → ℝ × ℝ → ℂ) (Q : Fin (m + 1) → ℂ),
      (∀ c, Continuous (e c)) ∧ (∀ x, Injective (e · x)) ∧
      (∀ x : ℝ × ℝ, range (e · x) =
        fibre T (circleMap v (R / (1 + Real.exp x.1)) x.2)) ∧
      (∀ c, Q c ∈ fibre T v) ∧ (∀ c x, dist (e c x) (Q c) < η) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ c x, R / (1 + Real.exp x.1) < δ → dist (e c x) (Q c) < ε := by
  have hnear : ∀ ε > 0, ∀ᶠ w in 𝓝 v, ∀ p ∈ fibre T w, ∃ q ∈ fibre T v, dist p q < ε := by
    intro ε hε
    have := eventually_fibre_subset hT (w₀ := v)
      (O := Prod.snd ⁻¹' ⋃ q ∈ fibre T v, Metric.ball q ε)
      ((isOpen_biUnion fun q _ => Metric.isOpen_ball).preimage continuous_snd)
      fun p hp => mem_biUnion hp (Metric.mem_ball_self hε)
    filter_upwards [this] with w hw p hp
    simpa using hw p hp
  have hpunct : ∀ᶠ w in 𝓝 v, w ∈ (V \ {v})ᶜ :=
    hV.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨R, hR, hRball⟩ := exists_circle_subset ((hnear η hη).and hpunct) hη
  set γ : ℝ × ℝ → ℂ := fun x => circleMap v (R / (1 + Real.exp x.1)) x.2 with hγ
  have hrad : ∀ s : ℝ, R / (1 + Real.exp s) ∈ Ioo 0 R := fun s =>
    ⟨div_pos hR.1 (by positivity), div_lt_self hR.1 (by linarith [Real.exp_pos s])⟩
  have hγc : Continuous γ := by
    have h1 : Continuous fun x : ℝ × ℝ => R / (1 + Real.exp x.1) :=
      continuous_const.div₀ (by fun_prop) fun x => by positivity
    simp only [hγ, circleMap]
    fun_prop
  have hγV : ∀ x, γ x ∈ Vᶜ := fun x hx =>
    (hRball _ (hrad x.1) x.2).2 ⟨hx, circleMap_ne_center (hrad x.1).1.ne'⟩
  obtain ⟨e, he⟩ := hE.exists_lift hγc hγV
  have hec : ∀ c, Continuous (e c) := fun c => continuousOn_univ.1 (he.continuousOn c)
  have hmem : ∀ c x, e c x ∈ fibre T (γ x) := fun c x =>
    (he.range_eq x trivial).le (mem_range_self c)
  have hex : ∀ c x, ∃ q ∈ fibre T v, dist (e c x) q < η := fun c x =>
    (hRball _ (hrad x.1) x.2).1 _ (hmem c x)
  choose f hfmem hf using hex
  have huniq : ∀ {p q r : ℂ}, p ∈ fibre T v → q ∈ fibre T v → dist r p < η → dist r q < η →
      p = q := fun {p q r} hp hq h1 h2 => by
    by_contra hne
    linarith [hsep p hp q hq hne, dist_triangle_left p q r]
  have hconst : ∀ c, IsLocallyConstant (f c) := fun c =>
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      filter_upwards [((hec c).dist continuous_const).continuousAt.eventually
        (gt_mem_nhds (hf c x))] with y hy
      exact huniq (hfmem c y) (hfmem c x) (hf c y) hy
  have hQ : ∀ c x, f c x = f c (0, 0) := fun c x => (hconst c).apply_eq_of_preconnectedSpace _ _
  refine ⟨R, hR, e, fun c => f c (0, 0), hec, fun x => he.injective x trivial,
    fun x => he.range_eq x trivial, fun c => hfmem c _,
    fun c x => by simpa only [← hQ c x] using hf c x,
    fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδball⟩ := exists_circle_subset (hnear (min ε η) (lt_min hε hη)) one_pos
  refine ⟨δ, hδ.1, fun c x hx => ?_⟩
  obtain ⟨q, hq, hd⟩ := hδball _ ⟨(hrad x.1).1, hx⟩ x.2 _ (hmem c x)
  show dist (e c x) (f c (0, 0)) < ε
  rw [← hQ c x, huniq (hfmem c x) hq (hf c x) (hd.trans_le (min_le_right _ _))]
  exact hd.trans_le (min_le_left _ _)

/-- **Half twists.**  A proper set over the plane that near each of its points over `v` makes at
most a half turn of two points makes positive half twists at `v`. -/
theorem isHalfTwistsAt_of_halfTurnAt {m : ℕ} {T : Set (ℂ × ℂ)}
    (hT : ∀ M, IsCompact (T ∩ {x | ‖x.1‖ ≤ M})) {V : Set ℂ} (hV : V.Finite)
    (hE : IsPointFamily m (fibre T) Vᶜ) {v : ℂ} (hv : ∀ p ∈ fibre T v, HalfTurnAt T (v, p)) :
    IsHalfTwistsAt m (fibre T) v := by
  classical
  choose N hN huniq hcirc using hv
  have hfin : (fibre T v).Finite := finite_fibre hT fun p hp =>
    ⟨N p hp, hN p hp, fun q hq hqN => huniq p hp q hq hqN⟩
  obtain ⟨η, hη, hsep, hηN⟩ : ∃ η > 0, (∀ p ∈ fibre T v, ∀ q ∈ fibre T v, p ≠ q →
      2 * η < dist p q) ∧ ∀ p (hp : p ∈ fibre T v), Metric.ball (v, p) η ⊆ N p hp := by
    have hset : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p : fibre T v, (∀ q : fibre T v, p.1 ≠ q.1 →
        2 * η < dist p.1 q.1) ∧ Metric.ball (v, p.1) η ⊆ N p.1 p.2 := by
      have : Finite (fibre T v) := hfin.to_subtype
      refine eventually_all.2 fun p => (eventually_all.2 fun q => ?_).and ?_
      · by_cases h : p.1 = q.1
        · exact Eventually.of_forall fun η h' => absurd h h'
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos (dist_pos.2 h)))] with η hη _
        linarith
      · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hN p.1 p.2)
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hr)] with η hη
        exact (Metric.ball_subset_ball hη.le).trans hball
    obtain ⟨η, hη, h1⟩ :=
      ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and hset).exists
    exact ⟨η, hη, fun p hp q hq => (h1 ⟨p, hp⟩).1 ⟨q, hq⟩, fun p hp => (h1 ⟨p, hp⟩).2⟩
  obtain ⟨R, hR, e, Q, hec, hei, her, hQ, hQd, hQlim⟩ :=
    exists_strands_near hT hV hE hη hsep
  have hsame : ∀ {c x} {p : ℂ}, p ∈ fibre T v → dist (e c x) p < η → Q c = p :=
      fun {c x p} hp h => by
    by_contra hne
    linarith [hsep _ (hQ c) p hp hne, dist_triangle_left (Q c) p (e c x), hQd c x]
  have hsurj : ∀ ρ ∈ Ioo 0 R, ∃ s : ℝ, R / (1 + Real.exp s) = ρ := fun ρ hρ =>
    ⟨Real.log (R / ρ - 1), by
      rw [Real.exp_log (sub_pos.2 ((one_lt_div hρ.1).2 hρ.2)), add_sub_cancel,
        div_div_cancel₀ hR.1.ne']⟩
  -- the strands of one group
  have hgroup : ∀ p ∈ fibre T v, ∃ s : ℝ, Nat.card {c // Q c = p} ≤ 2 ∧
      ∀ c d, c ≠ d → Q c = p → Q d = p → ∃ L : ℝ → ℂ, Continuous L ∧
        (∀ θ, Complex.exp (L θ) = e d (s, θ) - e c (s, θ)) ∧
        ∀ θ, L (θ + 2 * π) = L θ + π * Complex.I := by
    intro p hp
    obtain ⟨ρ, hρ, hk⟩ := hcirc p hp (Metric.ball (v, p) η) (Metric.ball_mem_nhds _ hη) (hηN p hp)
      R hR.1
    obtain ⟨s, hs⟩ := hsurj ρ hρ
    set g := (Finite.equivFin {c // Q c = p}).symm with hg
    obtain ⟨hcard, hlog⟩ := hk _ (fun i θ => e (g i).1 (s, θ))
      (fun i => (hec _).comp (Continuous.prodMk_right s))
      (fun θ i j h => g.injective (Subtype.ext (hei _ h))) fun θ => by
        have h1 : range (e · (s, θ)) = fibre T (circleMap v ρ θ) := hs ▸ her (s, θ)
        have hdist : dist (circleMap v ρ θ) v < η := by
          rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ.1]
          exact hρ.2.trans_le hR.2
        ext q
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨h1.le (mem_range_self _), ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq]
          exact max_lt hdist (by simpa only [(g i).2] using hQd (g i).1 (s, θ))
        · rintro ⟨hq, hqM⟩
          obtain ⟨c, hc⟩ := h1.ge hq
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hqM
          exact ⟨g.symm ⟨c, hsame hp (hc ▸ hqM.2)⟩, by simpa using hc⟩
    refine ⟨s, hcard, fun c d hcd hc hd => ?_⟩
    obtain ⟨L, hL⟩ := hlog (g.symm ⟨c, hc⟩) (g.symm ⟨d, hd⟩) fun h =>
      hcd (congrArg Subtype.val (g.symm.injective h))
    exact ⟨L, by simpa using hL⟩
  have hpair : ∀ c d x, c ≠ d → Q c = Q d → Q x = Q c → x = c ∨ x = d := fun c d x hcd hQcd hx => by
    by_contra hne
    push Not at hne
    obtain ⟨s, hle, -⟩ := hgroup _ (hQ c)
    have h1 : ({c, d, x} : Set (Fin (m + 1))).ncard ≤ {y | Q y = Q c}.ncard :=
      ncard_le_ncard (insert_subset rfl (insert_subset hQcd.symm (singleton_subset_iff.2 hx)))
    have h2 : ({c, d, x} : Set (Fin (m + 1))).ncard = 3 :=
      ncard_eq_three.2 ⟨c, d, x, hcd, hne.1.symm, hne.2.symm, rfl⟩
    rw [← Nat.card_coe_set_eq {y | Q y = Q c}] at h1
    change _ ≤ Nat.card {y // Q y = Q c} at h1
    omega
  obtain ⟨τ, hτ⟩ := exists_perm_of_range_eq (isPreconnected_univ (α := ℝ × ℝ))
    (fun c => (hec c).continuousOn)
    (fun c => ((hec c).comp (f := fun x : ℝ × ℝ => (x.1, x.2 + 2 * π)) (by fun_prop)).continuousOn)
    (fun x _ => hei x) (fun x _ => hei _) fun x _ => by
      refine (her (x.1, x.2 + 2 * π)).trans ?_
      rw [periodic_circleMap v (R / (1 + Real.exp x.1)) x.2, her x]
  have hτQ : ∀ c, Q (τ c) = Q c := fun c => hsame (x := (0, 0)) (hQ c) (by
    have h1 : e c ((0 : ℝ), 0 + 2 * π) = e (τ c) (0, 0) := hτ (0, 0) trivial c
    rw [← h1]
    exact hQd c _)
  refine ⟨Q, Finset.univ.filter fun p => p.1 < p.2 ∧ Q p.1 = Q p.2, fun p hp => ?_,
    fun p hp q hq hpq => ?_, fun c d hcd h => ?_, fun ε hε => ?_⟩
  · simp only [Finset.mem_filter] at hp
    exact ⟨hp.2.1.ne, hp.2.2⟩
  · simp only [Finset.mem_filter] at hp hq
    obtain ⟨-, hp1, hp2⟩ := hp
    obtain ⟨-, hq1, hq2⟩ := hq
    rcases hpair _ _ q.1 hp1.ne hp2 hpq.symm with h1 | h1 <;>
      rcases hpair _ _ q.2 hp1.ne hp2 (hq2.symm.trans hpq.symm) with h2 | h2
    · exact absurd (h1.trans h2.symm) hq1.ne
    · exact Prod.ext h1.symm h2.symm
    · rw [h1, h2] at hq1
      exact absurd hq1 hp1.not_gt
    · exact absurd (h1.trans h2.symm) hq1.ne
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne hcd with h1 | h1
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h1, h.symm⟩
  obtain ⟨δ, hδ, hclose⟩ := hQlim ε hε
  set ρ := min (min δ ε) R / 2 with hρdef
  have hm : 0 < min (min δ ε) R := lt_min (lt_min hδ hε) hR.1
  have hρ : 0 < ρ := half_pos hm
  have hρm : ρ < min (min δ ε) R := half_lt_self hm
  simp only [lt_min_iff] at hρm
  obtain ⟨s, hs⟩ := hsurj ρ ⟨hρ, hρm.2⟩
  refine ⟨ρ, ⟨hρ, hρm.1.2⟩, fun c θ => e c (s, θ),
    fun c => (hec c).comp (Continuous.prodMk_right s), fun θ => ⟨hei _, hs ▸ her (s, θ),
      fun c => ?_⟩, fun p hp => ?_⟩
  · rw [← dist_eq_norm]
    exact hclose c (s, θ) (hs.trans_lt hρm.1.1)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨c, d⟩ := p
  obtain ⟨hlt, hQcd⟩ := hp
  obtain ⟨s₁, -, hlog⟩ := hgroup _ (hQ c)
  obtain ⟨L₁, hL₁c, hL₁, hL₁per⟩ := hlog c d hlt.ne rfl hQcd.symm
  -- the pair changes places
  have hswap : τ c = d ∧ τ d = c := by
    rcases hpair c d (τ c) hlt.ne hQcd (hτQ c) with h1 | h1
    · have h2 : τ d = d := by
        rcases hpair c d (τ d) hlt.ne hQcd ((hτQ d).trans hQcd.symm) with h2 | h2
        · exact absurd (τ.injective (h2.trans h1.symm)) hlt.ne'
        · exact h2
      have h3 := hL₁ (0 + 2 * π)
      have e1 : e d (s₁, 0 + 2 * π) = e (τ d) (s₁, 0) := hτ (s₁, 0) trivial d
      have e2 : e c (s₁, 0 + 2 * π) = e (τ c) (s₁, 0) := hτ (s₁, 0) trivial c
      rw [hL₁per, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, hL₁, e1, e2, h1, h2,
        neg_eq_self] at h3
      exact absurd (hei _ (sub_eq_zero.1 h3)) hlt.ne'
    · refine ⟨h1, ?_⟩
      rcases hpair c d (τ d) hlt.ne hQcd ((hτQ d).trans hQcd.symm) with h2 | h2
      · exact h2
      · exact absurd (τ.injective (h2.trans h1.symm)) hlt.ne'
  have hW0 : ∀ x, e d x - e c x ≠ 0 := fun x => sub_ne_zero.2 fun h => hlt.ne' (hei x h)
  obtain ⟨L, ⟨hLa, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨fun x => e d x - e c x, (hec d).sub (hec c)⟩ : C(ℝ × ℝ, ℂ)) (a₀ := (s₁, (0 : ℝ)))
    (e₀ := L₁ 0) (hL₁ 0) hW0
  have hL' : ∀ x, Complex.exp (L x) = e d x - e c x := fun x => congrFun hL x
  have hrow : ∀ θ, L (s₁, θ) = L₁ θ :=
    eq_of_exp_eq (L.continuous.comp (Continuous.prodMk_right s₁)) hL₁c
      (fun θ => (hL' _).trans (hL₁ θ).symm) (x₀ := (0 : ℝ)) hLa
  have hper : ∀ x : ℝ × ℝ, L (x.1, x.2 + 2 * π) = L x + π * Complex.I :=
    eq_of_exp_eq (L.continuous.comp (by fun_prop)) (L.continuous.add continuous_const)
      (fun x => by
        have e1 : e d (x.1, x.2 + 2 * π) = e (τ d) x := hτ x trivial d
        have e2 : e c (x.1, x.2 + 2 * π) = e (τ c) x := hτ x trivial c
        rw [Complex.exp_add, Complex.exp_pi_mul_I, hL' x, hL', e1, e2, hswap.1, hswap.2]
        ring)
      (x₀ := (s₁, (0 : ℝ))) (by rw [hrow, hrow, hL₁per])
  exact ⟨fun θ => L (s, θ), L.continuous.comp (Continuous.prodMk_right s), fun θ => hL' _,
    fun θ => hper (s, θ)⟩

end Knot.Filling
