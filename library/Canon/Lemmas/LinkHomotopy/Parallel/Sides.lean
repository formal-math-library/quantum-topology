/-
Sides of a strand of a smooth string link.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.LinkHomotopy.Parallel.Meridians
import Canon.Lemmas.LinkHomotopy.Parallel.Parallels

/-!
# Sides of a strand

A strand that is pushed off the link sweeps out a side: a map of a half plane whose boundary line
runs along the strand.  The values of a cocycle along two sides of the same strand are compared near
every point of the strand.  If they differ by elements of a subgroup at the bottom, they do so all
along the strand, because near each point the small loops are powers of one circle.

## Main definitions and results

* `LinkHomotopy.Side`, `LinkHomotopy.Side.Agree`.
* `LinkHomotopy.Side.agree_of_zero`: sides that agree at the bottom agree everywhere.
-/

open Set Metric Filter
open scoped Topology unitInterval
open DiscStringLink (complement IsSmoothStringLink)

noncomputable section

namespace LinkHomotopy

section Potential

variable {E F G : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G]
  {C : Set E} {Φ : ∀ a b : E, Path a b → G}

/-- A cocycle has a potential along every map of a convex set. -/
theorem exists_potential_of_convex (hΦ : VanKampen.IsCocycleOn C Φ) {T : Set F} (hT : Convex ℝ T)
    (κ : C(F, E)) (hκ : ∀ x ∈ T, κ x ∈ C) {x₀ : F} (hx₀ : x₀ ∈ T) (c : G) :
    ∃ w : F → G, w x₀ = c ∧ ∀ x y (e : Path x y), (∀ t, e t ∈ T) →
      w y = w x * Φ _ _ (e.map κ.continuous) := by
  have : ContractibleSpace T := hT.contractibleSpace ⟨x₀, hx₀⟩
  let g : C(T, E) := κ.comp ⟨Subtype.val, continuous_subtype_val⟩
  have key : ∀ {x y : F} (e e' : Path x y), (∀ t, e t ∈ T) → (∀ t, e' t ∈ T) →
      Φ _ _ (e.map κ.continuous) = Φ _ _ (e'.map κ.continuous) := fun e e' he he' => by
    rw [VanKampen.congr_of_forall_eq Φ (e.map κ.continuous)
        ((e.subtypeMk he).map g.continuous) fun t => rfl,
      VanKampen.congr_of_forall_eq Φ (e'.map κ.continuous)
        ((e'.subtypeMk he').map g.continuous) fun t => rfl]
    exact hΦ.map_eq g (fun z => hκ z z.2) _ _
  refine ⟨fun x => c * Φ _ _ ((Path.segment x₀ x).map κ.continuous), ?_, fun x y e he => ?_⟩
  · show c * _ = c
    rw [hΦ.of_forall_eq_const (hκ x₀ hx₀) _ fun t => by simp, mul_one]
  · have hs : ∀ t, Path.segment x₀ x t ∈ T :=
      Path.segment_mem_of_convex hT hx₀ (by simpa using he 0)
    rw [mul_assoc, ← hΦ.1 _ _ (fun t => hκ _ (hs t)) (fun t => hκ _ (he t)), ← Path.map_trans]
    exact congrArg (c * ·) (key _ _ (Path.segment_mem_of_convex hT hx₀ (by simpa using he 1))
      (Path.trans_mem hs he))

end Potential

section Side

variable {n : ℕ} {p : Fin n → ℂ} {L : Fin n → ℝ → ℂ × ℝ} {j : Fin n} {G : Type*} [Group G]
  {Φ : ∀ a b : ℂ × ℝ, Path a b → G}

/-- A side of a strand: a map of a half plane whose boundary runs along the strand, with a
potential of a cocycle. -/
structure Side (L : Fin n → ℝ → ℂ × ℝ) (j : Fin n) (Φ : ∀ a b : ℂ × ℝ, Path a b → G) where
  /-- The map of the half plane. -/
  map : C(ℝ × ℝ, ℂ × ℝ)
  /-- The potential. -/
  val : ℝ × ℝ → G
  map_mem : ∀ x, 0 < x.1 → map x ∈ complement L
  map_zero : ∀ s : I, map (0, s) = L j s
  val_eq : ∀ x y (e : Path x y), (∀ t, 0 < (e t).1) →
    val y = val x * Φ _ _ (e.map map.continuous)

namespace Side

/-- The half plane is convex. -/
theorem convex_half : Convex ℝ {x : ℝ × ℝ | 0 < x.1} :=
  (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)

variable (S S' : Side L j Φ) (Z : Subgroup G)

/-- Near a point of the strand the potentials of two sides differ by elements of `Z`, along every
short path in the complement. -/
def Agree (s : I) : Prop :=
  ∃ ρ > 0, ∀ x x' : ℝ × ℝ, 0 < x.1 → 0 < x'.1 → dist x (0, (s : ℝ)) < ρ →
    dist x' (0, (s : ℝ)) < ρ → ∀ q : Path (S.map x) (S'.map x'),
      (∀ t, q t ∈ complement L ∧ dist (q t) (L j s) < ρ) →
        S.val x * Φ _ _ q * (S'.val x')⁻¹ ∈ Z

variable {S S' Z}

/-- If the potentials of two sides differ by an element of `Z` along one path of a chart, and a
circle of the chart lies in `Z`, then they do so along every path of the chart. -/
theorem mem_of_chart (hΦ : VanKampen.IsCocycleOn (complement L) Φ)
    (K : PolarChart (complement L)) {N : Set (ℝ × ℝ)} (hN : Convex ℝ N)
    (hpos : ∀ x ∈ N, 0 < x.1) (hS : ∀ x ∈ N, S.map x ∈ K.W) (hS' : ∀ x ∈ N, S'.map x ∈ K.W)
    {x₁ x₁' : ℝ × ℝ} (hx₁ : x₁ ∈ N) (hx₁' : x₁' ∈ N) (q₁ : Path (S.map x₁) (S'.map x₁'))
    (hq₁ : ∀ t, q₁ t ∈ K.W ∩ complement L) (h₁ : S.val x₁ * Φ _ _ q₁ * (S'.val x₁')⁻¹ ∈ Z)
    {τ r : ℝ} (h : (τ, r, (0 : ℝ)) ∈ K.dom) (d : Path (S'.map x₁') (K.polarMap ⟨_, h⟩))
    (hd : ∀ t, d t ∈ K.W ∩ complement L)
    (hc : S'.val x₁' * (Φ _ _ d * Φ _ _ (K.circle h) * (Φ _ _ d)⁻¹) * (S'.val x₁')⁻¹ ∈ Z)
    {x x' : ℝ × ℝ} (hx : x ∈ N) (hx' : x' ∈ N) (q : Path (S.map x) (S'.map x'))
    (hq : ∀ t, q t ∈ K.W ∩ complement L) : S.val x * Φ _ _ q * (S'.val x')⁻¹ ∈ Z := by
  have hN₁ := Path.segment_mem_of_convex hN hx₁ hx
  have hN₂ := Path.segment_mem_of_convex hN hx' hx₁'
  let e := (Path.segment x₁ x).map S.map.continuous
  let e' := (Path.segment x' x₁').map S'.map.continuous
  have he : ∀ t, e t ∈ K.W ∩ complement L := fun t => ⟨hS _ (hN₁ t), S.map_mem _ (hpos _ (hN₁ t))⟩
  have he' : ∀ t, e' t ∈ K.W ∩ complement L := fun t =>
    ⟨hS' _ (hN₂ t), S'.map_mem _ (hpos _ (hN₂ t))⟩
  obtain ⟨k, hk⟩ := K.exists_zpow hΦ h d hd ((q₁.symm.trans e).trans (q.trans e'))
    (Path.trans_mem (Path.trans_mem (Path.symm_mem hq₁) he) (Path.trans_mem hq he'))
  have hC : ∀ {a b : ℂ × ℝ} {m : Path a b}, (∀ t, m t ∈ K.W ∩ complement L) →
      ∀ t, m t ∈ complement L := fun hm t => (hm t).2
  rw [hΦ.1 _ _ (Path.trans_mem (Path.symm_mem (hC hq₁)) (hC he)) (Path.trans_mem (hC hq) (hC he')),
    hΦ.1 _ _ (Path.symm_mem (hC hq₁)) (hC he), hΦ.1 _ _ (hC hq) (hC he'), hΦ.symm q₁ (hC hq₁)] at hk
  have hx1 : S.val x = S.val x₁ * Φ _ _ e := S.val_eq _ _ _ fun t => hpos _ (hN₁ t)
  have hx2 : S'.val x₁' = S'.val x' * Φ _ _ e' := S'.val_eq _ _ _ fun t => hpos _ (hN₂ t)
  have := Z.mul_mem h₁ (Z.zpow_mem hc k)
  convert this using 1
  rw [hx1, eq_mul_inv_of_mul_eq hx2.symm, conj_zpow, conj_zpow, ← hk]
  group

/-- **Two sides that agree at the bottom agree all along the strand.** -/
theorem agree_of_zero (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1)
    (hΦ : VanKampen.IsCocycleOn (complement L) Φ) (h0 : Agree S S' Z 0) (s : I) :
    Agree S S' Z s := by
  have hmap : ∀ s : I, Tendsto S.map (𝓝 (0, (s : ℝ))) (𝓝 (L j s)) := fun s =>
    S.map_zero s ▸ S.map.continuous.continuousAt
  have hmap' : ∀ s : I, Tendsto S'.map (𝓝 (0, (s : ℝ))) (𝓝 (L j s)) := fun s =>
    S'.map_zero s ▸ S'.map.continuous.continuousAt
  have hι : ∀ s : I, Tendsto (fun s' : I => ((0 : ℝ), (s' : ℝ))) (𝓝 s) (𝓝 (0, (s : ℝ))) := fun s =>
    (by fun_prop : Continuous fun s' : I => ((0 : ℝ), (s' : ℝ))).continuousAt
  have hL' : ∀ s : I, Tendsto (fun s' : I => L j s') (𝓝 s) (𝓝 (L j s)) := fun s =>
    ((hmap s).comp (hι s)).congr S.map_zero
  have hopen : IsOpen {s | Agree S S' Z s} := isOpen_iff_mem_nhds.2 fun s ⟨ρ, hρ, h⟩ => by
    filter_upwards [(hι s).eventually (ball_mem_nhds _ (half_pos hρ)),
      (hL' s).eventually (ball_mem_nhds _ (half_pos hρ))] with s' h1 h2
    exact ⟨ρ / 2, half_pos hρ, fun x x' hx hx' hd hd' q hq => h x x' hx hx'
      (by linarith [dist_triangle x (0, (s' : ℝ)) (0, (s : ℝ))])
      (by linarith [dist_triangle x' (0, (s' : ℝ)) (0, (s : ℝ))]) q fun t => ⟨(hq t).1, by
        linarith [(hq t).2, dist_triangle (q t) (L j s') (L j s)]⟩⟩
  have hclosed : IsClosed {s | Agree S S' Z s} := isClosed_iff_frequently.2 fun s hs => by
    obtain ⟨K, -, hK, -, -, hev⟩ := exists_strandChart hL hp j s one_pos
    obtain ⟨η, hη, hηK⟩ := Metric.mem_nhdsWithin_iff.1 hK
    obtain ⟨δ, hδ, hδS⟩ := Metric.eventually_nhds_iff.1
      (((hmap s).eventually (ball_mem_nhds _ hη)).and ((hmap' s).eventually (ball_mem_nhds _ hη)))
    by_contra hn
    have hfreq : ∃ᶠ s' in 𝓝[≠] s, Agree S S' Z s' := by
      rw [frequently_nhdsWithin_iff]
      exact hs.mono fun s' hs' => ⟨hs', fun e => hn (e ▸ hs')⟩
    obtain ⟨s', ⟨⟨ρ, hρ, hag⟩, hcirc⟩, h1, h2⟩ := ((hfreq.and_eventually hev).and_eventually
      (nhdsWithin_le_nhds (((hι s).eventually (ball_mem_nhds _ hδ)).and
        ((hL' s).eventually (ball_mem_nhds _ hη))))).exists
    -- a small ball about the nearby point of the strand
    obtain ⟨ε, hε, hεη⟩ : ∃ ε > 0, ball (L j s') ε ⊆ ball (L j s) η ∩ ball (L j s') ρ :=
      Metric.mem_nhds_iff.1 (Filter.inter_mem (isOpen_ball.mem_nhds h2) (ball_mem_nhds _ hρ))
    obtain ⟨η', hη', hjoin⟩ :=
      (isLocallyJoined_complement hL hp).2.2 (L j s') (strand_mem_cylinder hL hp j s') ε hε
    obtain ⟨τ, r, h, hc⟩ := hcirc (ball (L j s') (min η' ε))
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (lt_min hη' hε)))
    have hev : ∀ᶠ x in 𝓝 ((0 : ℝ), (s' : ℝ)), (dist x (0, (s : ℝ)) < δ ∧
        dist x (0, (s' : ℝ)) < ρ) ∧ dist (S.map x) (L j s') < η' ∧ dist (S'.map x) (L j s') < η' :=
      ((isOpen_ball.eventually_mem h1).and (isOpen_ball.eventually_mem (mem_ball_self hρ))).and
        (((hmap s').eventually (ball_mem_nhds _ hη')).and
          ((hmap' s').eventually (ball_mem_nhds _ hη')))
    obtain ⟨u, ⟨⟨hxδ, hxρ⟩, hxS, hxS'⟩, hu⟩ := (((((by fun_prop : Continuous fun u : ℝ =>
      (u, (s' : ℝ))).tendsto' 0 _ rfl).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
        hev).and self_mem_nhdsWithin).exists
    have hx : 0 < ((u, (s' : ℝ)) : ℝ × ℝ).1 := hu
    obtain ⟨q, hq⟩ := hjoin _ (S.map_mem _ hx) _ (S'.map_mem _ hx) hxS hxS'
    obtain ⟨d, hd⟩ := hjoin _ (S'.map_mem _ hx) _ (K.polarMap_mem ⟨_, h⟩).2 hxS' (by
      simpa using (mem_ball.1 (hc 0)).trans_le (min_le_left _ _))
    have hc' : ∀ t, K.circle h t ∈ complement L ∧ dist (K.circle h t) (L j s') < ε := fun t =>
      ⟨(K.polarMap_mem _).2, (mem_ball.1 (hc t)).trans_le (min_le_right _ _)⟩
    have hW : ∀ {a b : ℂ × ℝ} {m : Path a b}, (∀ t, m t ∈ complement L ∧ dist (m t) (L j s') < ε) →
        ∀ t, m t ∈ K.W ∩ complement L := fun hm t =>
      ⟨hηK ⟨(hεη (hm t).2).1, (hm t).1.1⟩, (hm t).1⟩
    have hag' := fun (m : Path (S.map _) (S'.map _))
      (hm : ∀ t, m t ∈ complement L ∧ dist (m t) (L j s') < ε) =>
        hag _ _ hx hx hxρ hxρ m fun t => ⟨(hm t).1, (hεη (hm t).2).2⟩
    have hd' : ∀ t, d t ∈ {y | y ∈ complement L ∧ dist y (L j s') < ε} := hd
    have hm := Path.trans_mem (Path.trans_mem hd' hc') (Path.symm_mem hd')
    have h2 := Z.mul_mem (Z.inv_mem (hag' q hq)) (hag' _ (Path.trans_mem (s := {y | _}) hq hm))
    refine hn ⟨min δ η, lt_min hδ hη, fun y y' hy hy' hyd hyd' q₂ hq₂ => ?_⟩
    refine mem_of_chart hΦ K (convex_half.inter (convex_ball ((0 : ℝ), (s : ℝ)) δ))
      (fun x hx => hx.1) (fun x hx => hηK ⟨(hδS hx.2).1, (S.map_mem x hx.1).1⟩)
      (fun x hx => hηK ⟨(hδS hx.2).2, (S'.map_mem x hx.1).1⟩) ⟨hx, hxδ⟩ ⟨hx, hxδ⟩ q (hW hq)
      (hag' q hq) h d (hW hd) ?_ ⟨hy, hyd.trans_le (min_le_left _ _)⟩
      ⟨hy', hyd'.trans_le (min_le_left _ _)⟩ q₂ fun t =>
        ⟨hηK ⟨(hq₂ t).2.trans_le (min_le_right _ _), (hq₂ t).1.1⟩, (hq₂ t).1⟩
    convert h2 using 1
    rw [hΦ.1 q _ (fun t => (hq t).1) fun t => (hm t).1,
      hΦ.1 _ _ (fun t => (Path.trans_mem hd' hc' t).1) fun t => (Path.symm_mem hd' t).1,
      hΦ.1 _ _ (fun t => (hd t).1) fun t => (hc' t).1, hΦ.symm d fun t => (hd t).1]
    group
  exact eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩) s

end Side

end Side

end LinkHomotopy

end
