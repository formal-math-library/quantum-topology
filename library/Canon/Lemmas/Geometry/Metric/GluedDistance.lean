/-
The distance of a space glued from finitely many metric pieces with local models.
-/
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# The glued distance

Let finitely many metric spaces be mapped to a space `M` so that every point `x` has a chart: a map
to a model space that is injective near `x` and distance preserving near each preimage of `x` in a
piece, onto a ball.  The infimum of the lengths of chains in the pieces is a distance on `M`; the
charts are isometries on balls, and a function that is `1`-Lipschitz on each piece is
`1`-Lipschitz.

## Main results

* `Metric.Glued.dist_chart_eq`, `Metric.Glued.image_ball_chart`: the charts are isometries.
* `Metric.Glued.exists_metricSpace`: the distance gives back the topology.
* `Metric.Glued.completeSpace_of_isCompact_sublevel`: completeness from an exhaustion.
-/

noncomputable section

open Set Metric Filter Topology

namespace Metric.Glued

variable {ι : Type*} {P : ι → Type*} [∀ i, MetricSpace (P i)] {M : Type*} (κ : ∀ i, P i → M)

/-- There is a chain of points from `y` to `z`, consecutive ones in one piece, of total length
`L`. -/
inductive Chain (y : M) : M → ℝ → Prop
  | refl : Chain y y 0
  | step {L : ℝ} (i : ι) (p q : P i) (h : Chain y (κ i p) L) : Chain y (κ i q) (L + dist p q)

/-- The glued distance: the infimum of the lengths of the chains. -/
def gluedDist (y z : M) : ℝ := sInf {L | Chain κ y z L}

/-- The points near a point `x` in some piece. -/
def near (x : M) (r : ℝ) : Set M :=
  {y | ∃ i p₀ p, κ i p₀ = x ∧ dist p p₀ < r ∧ κ i p = y}

/-- A chart at `x`: a map to a model space, distance preserving near each preimage of `x`,
injective near `x` and onto a ball, in which near points are joined by segments. -/
structure Chart (x : M) (C : Type*) [MetricSpace C] where
  /-- The radius of the chart. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The map to the model space. -/
  toFun : M → C
  dist_eq : ∀ i p₀, κ i p₀ = x → ∀ p q, dist p p₀ < radius → dist q p₀ < radius →
    dist (toFun (κ i p)) (toFun (κ i q)) = dist p q
  mem_near : ∀ i p, κ i p ∈ near κ x radius → ∃ p₀, κ i p₀ = x ∧ dist p p₀ < radius
  injOn : InjOn toFun (near κ x radius)
  image_eq : toFun '' near κ x radius = ball (toFun x) radius
  segment : ∀ a ∈ ball (toFun x) (radius / 4), ∀ b ∈ ball (toFun x) (radius / 4),
    ∃ γ : ℝ → C, γ 0 = a ∧ γ (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (γ s) (γ t) = |s - t|

variable {κ} {x y z w : M}

/-- The lengths of chains are nonnegative. -/
theorem Chain.nonneg {L : ℝ} (h : Chain κ y z L) : 0 ≤ L := by
  induction h with
  | refl => exact le_rfl
  | step i p q _ ih => exact add_nonneg ih dist_nonneg

/-- Chains compose. -/
theorem Chain.trans {L L' : ℝ} (h : Chain κ y z L) (h' : Chain κ z w L') :
    Chain κ y w (L + L') := by
  induction h' with
  | refl => simpa using h
  | step i p q _ ih => simpa [add_assoc] using ih.step i p q

/-- Chains reverse. -/
theorem Chain.symm {L : ℝ} (h : Chain κ y z L) : Chain κ z y L := by
  induction h with
  | refl => exact .refl
  | step i p q _ ih =>
    have := ((Chain.refl (κ := κ) (y := κ i q)).step i q p).trans ih
    simpa [dist_comm, add_comm] using this

/-- The glued distance is at most the length of a chain. -/
theorem gluedDist_le {L : ℝ} (h : Chain κ y z L) : gluedDist κ y z ≤ L :=
  csInf_le ⟨0, fun _ hL => hL.nonneg⟩ h

/-- Within a piece the glued distance is at most the distance. -/
theorem gluedDist_le_dist (i : ι) (p q : P i) : gluedDist κ (κ i p) (κ i q) ≤ dist p q :=
  gluedDist_le (by simpa using (Chain.refl (κ := κ) (y := κ i p)).step i p q)

/-- The glued distance of a point to itself vanishes. -/
theorem gluedDist_self (y : M) : gluedDist κ y y = 0 :=
  le_antisymm (gluedDist_le .refl) (le_csInf ⟨0, .refl⟩ fun _ hL => hL.nonneg)

/-- A function that is `1`-Lipschitz on the pieces changes at most by the length of a chain. -/
theorem Chain.abs_sub_le {L : ℝ} (h : Chain κ y z L) (F : M → ℝ)
    (hF : ∀ i (p q : P i), |F (κ i p) - F (κ i q)| ≤ dist p q) : |F y - F z| ≤ L := by
  induction h with
  | refl => simp
  | step i p q _ ih =>
    exact (_root_.abs_sub_le _ _ _).trans (add_le_add ih (hF i p q))

variable {C : Type*} [MetricSpace C]

/-- The centre of a chart is near itself. -/
theorem Chart.mem_near_self (c : Chart κ x C) (hsurj : ∀ y, ∃ i p, κ i p = y) :
    x ∈ near κ x c.radius := by
  obtain ⟨i, p, hp⟩ := hsurj x
  exact ⟨i, p, p, hp, by simpa using c.radius_pos, hp⟩

/-- **A short chain stays in the chart and is no shorter there.** -/
theorem Chart.dist_le_of_chain (c : Chart κ x C) {L : ℝ} (h : Chain κ y z L)
    (hy : y ∈ near κ x c.radius) (hy' : dist (c.toFun y) (c.toFun x) < c.radius / 4)
    (hL : L < c.radius / 2) :
    z ∈ near κ x c.radius ∧ dist (c.toFun y) (c.toFun z) ≤ L := by
  induction h with
  | refl => exact ⟨hy, by simp⟩
  | @step L i p q h ih =>
    have hpq := dist_nonneg (x := p) (y := q)
    obtain ⟨hp, hd⟩ := ih (by linarith)
    obtain ⟨p₀, hp₀, hpp⟩ := c.mem_near i p hp
    have h1 : dist p p₀ = dist (c.toFun (κ i p)) (c.toFun x) := by
      rw [← congrArg c.toFun hp₀]
      exact (c.dist_eq i p₀ hp₀ p p₀ hpp (by simpa using c.radius_pos)).symm
    have h2 : dist q p₀ < c.radius := by
      have := dist_triangle q p p₀
      have := dist_triangle (c.toFun (κ i p)) (c.toFun y) (c.toFun x)
      rw [dist_comm (c.toFun (κ i p)) (c.toFun y)] at this
      rw [dist_comm q p] at *
      linarith [c.radius_pos]
    refine ⟨⟨i, p₀, q, hp₀, h2, rfl⟩, ?_⟩
    have := dist_triangle (c.toFun y) (c.toFun (κ i p)) (c.toFun (κ i q))
    rw [c.dist_eq i p₀ hp₀ p q hpp h2] at this
    linarith

/-- A number up to which a function is short along finitely many closed sets covering an
interval. -/
theorem exists_chain_of_closed_cover {γ : ℝ → M} {β : Type*} (s : Finset β) (A : β → Set ℝ)
    (hA : ∀ b ∈ s, IsClosed (A b))
    (hshort : ∀ b ∈ s, ∀ u ∈ A b, ∀ t ∈ A b, u ≤ t → ∃ L ≤ t - u, Chain κ (γ u) (γ t) L)
    {u T : ℝ} (huT : u ≤ T) (hcov : ∀ t ∈ Icc u T, ∃ b ∈ s, t ∈ A b) :
    ∃ L ≤ T - u, Chain κ (γ u) (γ T) L := by
  classical
  induction s using Finset.strongInduction generalizing u with
  | _ s ih =>
    obtain ⟨b, hb, hub⟩ := hcov u ⟨le_rfl, huT⟩
    set S := A b ∩ Icc u T with hS
    have hScpt : IsCompact S := isCompact_Icc.inter_left (hA b hb)
    obtain ⟨t₁, ht₁, hmax⟩ := hScpt.exists_isMaxOn ⟨u, hub, le_rfl, huT⟩ continuousOn_id
    obtain ⟨L₁, hL₁, hc₁⟩ := hshort b hb u hub t₁ ht₁.1 ht₁.2.1
    rcases eq_or_lt_of_le ht₁.2.2 with e | hlt
    · exact ⟨L₁, by linarith, e ▸ hc₁⟩
    have hrest : ∀ t ∈ Ioc t₁ T, ∃ b' ∈ s.erase b, t ∈ A b' := fun t ht => by
      obtain ⟨b', hb', htb'⟩ := hcov t ⟨by linarith [ht₁.2.1, ht.1], ht.2⟩
      refine ⟨b', Finset.mem_erase.2 ⟨?_, hb'⟩, htb'⟩
      rintro rfl
      have h2 : t ≤ t₁ := hmax (a := t) ⟨htb', by linarith [ht₁.2.1, ht.1], ht.2⟩
      linarith [ht.1]
    have hclosed : IsClosed (⋃ b' ∈ s.erase b, A b') :=
      isClosed_biUnion_finset fun b' hb' => hA b' (Finset.mem_of_mem_erase hb')
    have hcov' : ∀ t ∈ Icc t₁ T, ∃ b' ∈ s.erase b, t ∈ A b' := by
      intro t ht
      have hsub : Ioc t₁ T ⊆ ⋃ b' ∈ s.erase b, A b' := fun w hw => by
        simpa using hrest w hw
      have := closure_minimal hsub hclosed (by rw [closure_Ioc hlt.ne]; exact ht)
      simpa using this
    obtain ⟨L₂, hL₂, hc₂⟩ := ih _ (Finset.erase_ssubset hb)
      (fun b' hb' => hA b' (Finset.mem_of_mem_erase hb'))
      (fun b' hb' => hshort b' (Finset.mem_of_mem_erase hb')) ht₁.2.2 hcov'
    exact ⟨L₁ + L₂, by linarith, hc₁.trans hc₂⟩

variable [Finite ι] [∀ i, CompleteSpace (P i)]

/-- **Near the centre a chart distance is realised by chains.** -/
theorem Chart.exists_chain (c : Chart κ x C) (hfin : ∀ i, (κ i ⁻¹' {x}).Finite)
    (hy : y ∈ near κ x c.radius) (hy' : dist (c.toFun y) (c.toFun x) < c.radius / 4)
    (hz : z ∈ near κ x c.radius) (hz' : dist (c.toFun z) (c.toFun x) < c.radius / 4) :
    ∃ L ≤ dist (c.toFun y) (c.toFun z), Chain κ y z L := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := c.segment _ (mem_ball.2 hy') _ (mem_ball.2 hz')
  set T := dist (c.toFun y) (c.toFun z) with hT
  have hTr : T < c.radius / 2 := by
    have := dist_triangle_right (c.toFun y) (c.toFun z) (c.toFun x)
    linarith
  have hball : ∀ t ∈ Icc 0 T, dist (γ t) (c.toFun x) < 3 / 4 * c.radius := fun t ht => by
    have h1 := hγ t ht 0 ⟨le_rfl, dist_nonneg⟩
    rw [hγ0, sub_zero, abs_of_nonneg ht.1] at h1
    linarith [dist_triangle (γ t) (c.toFun y) (c.toFun x), ht.2]
  have hlift : ∀ t ∈ Icc 0 T, ∃ w ∈ near κ x c.radius, c.toFun w = γ t := fun t ht => by
    have : γ t ∈ c.toFun '' near κ x c.radius := by
      rw [c.image_eq, mem_ball]
      linarith [hball t ht, c.radius_pos]
    exact this
  choose w hw hwγ using hlift
  set g : ℝ → M := fun t => if ht : t ∈ Icc 0 T then w t ht else x with hg
  have hgmem : ∀ t ∈ Icc 0 T, g t ∈ near κ x c.radius ∧ c.toFun (g t) = γ t := fun t ht => by
    rw [hg]; simp only [dif_pos ht]; exact ⟨hw t ht, hwγ t ht⟩
  set s : Finset (Σ i, P i) :=
    Finset.univ.sigma fun i => (hfin i).toFinset with hs
  set A : (Σ i, P i) → Set ℝ := fun b =>
    {t | t ∈ Icc 0 T ∧ ∃ p, dist p b.2 < c.radius ∧ κ b.1 p = g t} with hA
  have hs' : ∀ b ∈ s, κ b.1 b.2 = x := fun b hb => by
    simpa [hs] using hb
  have hiso : ∀ b ∈ s, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ p q, dist p b.2 < c.radius →
      dist q b.2 < c.radius → κ b.1 p = g t → κ b.1 q = g t' → dist p q = |t - t'| := by
    intro b hb t ht t' ht' p q hp hq ep eq'
    rw [← c.dist_eq b.1 b.2 (hs' b hb) p q hp hq, ep, eq', (hgmem t ht).2, (hgmem t' ht').2]
    exact hγ t ht t' ht'
  have hclosed : ∀ b ∈ s, IsClosed (A b) := by
    intro b hb
    refine isClosed_of_closure_subset fun t ht => ?_
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 ht
    have htI : t ∈ Icc 0 T := isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hu n).1)
    choose p hp hpe using fun n => (hu n).2
    have hcau : CauchySeq p := by
      have h1 := hlim.cauchySeq
      rw [Metric.cauchySeq_iff] at h1 ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h1 ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [hiso b hb _ (hu m).1 _ (hu n).1 _ _ (hp m) (hp n) (hpe m) (hpe n), ← Real.dist_eq]
      exact hN m hm n hn
    obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcau
    have hbound : ∀ n, dist (p n) b.2 ≤ dist (γ (u n)) (c.toFun x) := fun n => le_of_eq <| by
      rw [← c.dist_eq b.1 b.2 (hs' b hb) _ _ (hp n) (by simpa using c.radius_pos), hpe n, hs' b hb,
        (hgmem _ (hu n).1).2]
    have hq' : dist q b.2 < c.radius := by
      refine lt_of_le_of_lt (le_of_tendsto (hq.dist tendsto_const_nhds)
        (Eventually.of_forall fun n => (hbound n).trans (hball _ (hu n).1).le))
        (by linarith [c.radius_pos])
    refine ⟨htI, q, hq', c.injOn ⟨b.1, b.2, q, hs' b hb, hq', rfl⟩ (hgmem t htI).1 ?_⟩
    rw [(hgmem t htI).2, ← dist_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hq) (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hlim) (ε / 2) (by linarith)
    set n := max N₁ N₂
    have h1 : dist (c.toFun (κ b.1 q)) (γ (u n)) = dist q (p n) := by
      rw [← (hgmem _ (hu n).1).2, ← hpe n]
      exact c.dist_eq b.1 b.2 (hs' b hb) _ _ hq' (hp n)
    have h2 := hγ _ (hu n).1 t htI
    rw [← Real.dist_eq] at h2
    have := dist_triangle (c.toFun (κ b.1 q)) (γ (u n)) (γ t)
    have := hN₁ n (le_max_left _ _)
    rw [dist_comm] at this
    linarith [hN₂ n (le_max_right _ _)]
  have hshort : ∀ b ∈ s, ∀ u ∈ A b, ∀ t ∈ A b, u ≤ t → ∃ L ≤ t - u, Chain κ (g u) (g t) L := by
    rintro b hb u ⟨hu, p, hp, hpe⟩ t ⟨ht, q, hq, hqe⟩ hut
    refine ⟨0 + dist p q, ?_, ?_⟩
    · rw [zero_add, hiso b hb u hu t ht p q hp hq hpe hqe, abs_sub_comm,
        abs_of_nonneg (by linarith)]
    · rw [← hpe, ← hqe]; exact Chain.refl.step b.1 p q
  have hcov : ∀ t ∈ Icc 0 T, ∃ b ∈ s, t ∈ A b := fun t ht => by
    obtain ⟨i, p₀, p, hp₀, hp, hpe⟩ := (hgmem t ht).1
    exact ⟨⟨i, p₀⟩, by simp [hs, hp₀], ht, p, hp, hpe⟩
  obtain ⟨L, hL, hc⟩ := exists_chain_of_closed_cover s A hclosed hshort dist_nonneg hcov
  have e0 : g 0 = y := c.injOn (hgmem 0 ⟨le_rfl, dist_nonneg⟩).1 hy
    (by rw [(hgmem 0 ⟨le_rfl, dist_nonneg⟩).2, hγ0])
  have e1 : g T = z := c.injOn (hgmem T ⟨dist_nonneg, le_rfl⟩).1 hz
    (by rw [(hgmem T ⟨dist_nonneg, le_rfl⟩).2, hγ1])
  rw [e0, e1] at hc
  exact ⟨L, by linarith, hc⟩

/-- **Near the centre the glued distance is that of the chart.** -/
theorem dist_chart_eq (c : Chart κ x C) (hfin : ∀ i, (κ i ⁻¹' {x}).Finite)
    (hy : y ∈ near κ x c.radius) (hy' : dist (c.toFun y) (c.toFun x) < c.radius / 4)
    (hz : z ∈ near κ x c.radius) (hz' : dist (c.toFun z) (c.toFun x) < c.radius / 4) :
    gluedDist κ y z = dist (c.toFun y) (c.toFun z) := by
  obtain ⟨L, hL, hc⟩ := c.exists_chain hfin hy hy' hz hz'
  refine le_antisymm ((gluedDist_le hc).trans hL) (le_csInf ⟨L, hc⟩ fun L' hL' => ?_)
  rcases lt_or_ge L' (c.radius / 2) with h | h
  · exact (c.dist_le_of_chain hL' hy hy' h).2
  · linarith [dist_triangle_right (c.toFun y) (c.toFun z) (c.toFun x)]

omit [Finite ι] [∀ i, CompleteSpace (P i)] in
/-- A point close to the centre in the glued distance is in the chart. -/
theorem mem_near_of_gluedDist_lt (c : Chart κ x C) (hsurj : ∀ y, ∃ i p, κ i p = y)
    (hne : ∃ L, Chain κ x y L) (h : gluedDist κ x y < c.radius / 4) :
    y ∈ near κ x c.radius ∧ dist (c.toFun y) (c.toFun x) < c.radius / 4 := by
  obtain ⟨L, hL, hLr⟩ := exists_lt_of_csInf_lt hne h
  have hr := c.radius_pos
  obtain ⟨h1, h2⟩ := c.dist_le_of_chain hL (c.mem_near_self hsurj) (by simp; linarith)
    (by linarith)
  exact ⟨h1, by rw [dist_comm]; linarith⟩

/-- **The chart carries a glued ball onto a ball.** -/
theorem image_ball_chart (c : Chart κ x C) (hfin : ∀ i, (κ i ⁻¹' {x}).Finite)
    (hsurj : ∀ y, ∃ i p, κ i p = y) (hconn : ∀ y, ∃ L, Chain κ x y L) {ρ : ℝ}
    (hρ : ρ ≤ c.radius / 4) :
    c.toFun '' {y | gluedDist κ x y < ρ} = ball (c.toFun x) ρ := by
  have hx := c.mem_near_self hsurj
  have hx' : dist (c.toFun x) (c.toFun x) < c.radius / 4 := by
    simp; linarith [c.radius_pos]
  ext a
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := mem_near_of_gluedDist_lt c hsurj (hconn y) (hy.trans_le hρ)
    rw [mem_ofPred_eq, dist_chart_eq c hfin hx hx' h1 h2, dist_comm] at hy
    exact hy
  · intro ha
    have ha' : a ∈ c.toFun '' near κ x c.radius := by
      rw [c.image_eq]
      exact ball_subset_ball (by linarith [c.radius_pos]) ha
    obtain ⟨y, hy, rfl⟩ := ha'
    refine ⟨y, ?_, rfl⟩
    rw [mem_ofPred_eq, dist_chart_eq c hfin hx hx' hy ((mem_ball.1 ha).trans_le hρ), dist_comm]
    exact ha

variable [t : TopologicalSpace M]

/-- **The glued distance is a metric for the topology of the glued space.** -/
theorem exists_metricSpace (hfin : ∀ x i, (κ i ⁻¹' {x}).Finite)
    (hsurj : ∀ y, ∃ i p, κ i p = y) (hconn : ∀ y z, ∃ L, Chain κ y z L)
    (hchart : ∀ x, ∃ (C : Type) (_ : MetricSpace C), Nonempty (Chart κ x C))
    (hcont : ∀ i, Continuous (κ i))
    (hopen : ∀ U : Set M, (∀ i, IsOpen (κ i ⁻¹' U)) → IsOpen U) :
    ∃ m : MetricSpace M, m.toUniformSpace.toTopologicalSpace = t ∧
      ∀ y z, m.dist y z = gluedDist κ y z := by
  have hpos : ∀ y z, gluedDist κ y z = 0 → y = z := by
    intro y z h
    obtain ⟨C, _, ⟨c⟩⟩ := hchart y
    have hr := c.radius_pos
    obtain ⟨h1, h2⟩ := mem_near_of_gluedDist_lt c hsurj (hconn y z) (by linarith)
    have hy := c.mem_near_self hsurj
    rw [dist_chart_eq c (hfin y) hy (by simp; linarith) h1 h2, dist_eq_zero] at h
    exact c.injOn hy h1 h
  let m : MetricSpace M :=
    { dist := gluedDist κ
      dist_self := gluedDist_self
      dist_comm := fun y z => by
        have : {L | Chain κ y z L} = {L | Chain κ z y L} :=
          Set.ext fun L => ⟨Chain.symm, Chain.symm⟩
        rw [gluedDist, gluedDist, this]
      dist_triangle := fun y z w => by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨L, hL, hL'⟩ := exists_lt_of_csInf_lt (hconn y z)
          (lt_add_of_pos_right (gluedDist κ y z) (half_pos hε))
        obtain ⟨L₂, hL₂, hL₂'⟩ := exists_lt_of_csInf_lt (hconn z w)
          (lt_add_of_pos_right (gluedDist κ z w) (half_pos hε))
        linarith [gluedDist_le (hL.trans hL₂)]
      eq_of_dist_eq_zero := fun h => hpos _ _ h }
  refine ⟨m, TopologicalSpace.ext_iff.2 fun U => ⟨fun hU => hopen U fun i => ?_, fun hU => ?_⟩,
    fun _ _ => rfl⟩
  · have : @LipschitzWith (P i) M _ m.toPseudoMetricSpace.toPseudoEMetricSpace 1 (κ i) :=
      LipschitzWith.of_dist_le_mul fun p q => by
        rw [NNReal.coe_one, one_mul]; exact gluedDist_le_dist i p q
    exact @IsOpen.preimage _ _ _ m.toUniformSpace.toTopologicalSpace _ this.continuous U hU
  · refine (@Metric.isOpen_iff M m.toPseudoMetricSpace U).2 fun x hx => ?_
    obtain ⟨C, _, ⟨c⟩⟩ := hchart x
    have : ∀ i, ∀ p₀ ∈ κ i ⁻¹' {x}, ∃ δ > 0, ball p₀ δ ⊆ κ i ⁻¹' U := fun i p₀ hp₀ =>
      Metric.isOpen_iff.1 (hU.preimage (hcont i)) p₀ (by
        rw [mem_preimage, mem_singleton_iff] at hp₀
        rwa [mem_preimage, hp₀])
    choose δ hδ hsub using this
    have := Fintype.ofFinite ι
    obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ i p₀ (h : p₀ ∈ κ i ⁻¹' {x}), ε ≤ δ i p₀ h := by
      have hfin' : (Set.range fun b : Σ i, κ i ⁻¹' {x} => δ b.1 b.2.1 b.2.2).Finite := by
        have : ∀ i, Finite (κ i ⁻¹' {x}) := fun i => (hfin x i).to_subtype
        exact Set.finite_range _
      obtain ⟨i, p, hp⟩ := hsurj x
      obtain ⟨e, he, hmin⟩ := hfin'.exists_minimalFor id _
        ⟨_, ⟨⟨i, p, hp⟩, rfl⟩⟩
      refine ⟨e, ?_, fun j q hq => ?_⟩
      · obtain ⟨b, rfl⟩ := he
        exact hδ _ _ _
      · rcases le_total e (δ j q hq) with h | h
        · exact h
        · exact hmin ⟨⟨j, q, hq⟩, rfl⟩ h
    refine ⟨min ε (c.radius / 4), lt_min hε (by linarith [c.radius_pos]), fun y hy => ?_⟩
    rw [@Metric.mem_ball M m.toPseudoMetricSpace] at hy
    have hy' : gluedDist κ x y < min ε (c.radius / 4) := by
      have := @dist_comm M m.toPseudoMetricSpace y x
      rw [this] at hy
      exact hy
    obtain ⟨h1, h2⟩ := mem_near_of_gluedDist_lt c hsurj (hconn x y)
      (hy'.trans_le (min_le_right _ _))
    obtain ⟨i, p₀, p, hp₀, hp, rfl⟩ := h1
    have hd : dist p p₀ = gluedDist κ x (κ i p) := by
      rw [dist_chart_eq c (hfin x) (c.mem_near_self hsurj) (by simp; linarith [c.radius_pos])
        ⟨i, p₀, p, hp₀, hp, rfl⟩ h2, ← congrArg c.toFun hp₀, dist_comm (c.toFun (κ i p₀)),
        c.dist_eq i p₀ hp₀ p p₀ hp (by simpa using c.radius_pos)]
    exact hsub i p₀ hp₀ (mem_ball.2 (by
      linarith [hεle i p₀ hp₀, min_le_left ε (c.radius / 4)]))

omit [Finite ι] [∀ i, CompleteSpace (P i)] in
/-- A function that is `1`-Lipschitz on the pieces and has compact sublevels in each makes the
glued space complete. -/
theorem completeSpace_of_isCompact_sublevel [Finite ι] (m : MetricSpace M)
    (hm : m.toUniformSpace.toTopologicalSpace = t) (hd : ∀ y z, m.dist y z = gluedDist κ y z)
    (hconn : ∀ y z, ∃ L, Chain κ y z L) (hsurj : ∀ y, ∃ i p, κ i p = y)
    (hcont : ∀ i, Continuous (κ i)) (F : M → ℝ)
    (hF : ∀ i (p q : P i), |F (κ i p) - F (κ i q)| ≤ dist p q)
    (hcpt : ∀ i R, IsCompact {p : P i | F (κ i p) ≤ R}) :
    @CompleteSpace M m.toUniformSpace := by
  subst hm
  have hFl : ∀ y z, |F y - F z| ≤ dist y z := fun y z => by
    rw [show dist y z = gluedDist κ y z from hd y z]
    exact le_csInf (hconn y z) fun L hL => hL.abs_sub_le F hF
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hu
  set K := ⋃ i, κ i '' {p | F (κ i p) ≤ F (u 0) + R}
  have hK : IsCompact K := isCompact_iUnion fun i => (hcpt i _).image (hcont i)
  have hmem : ∀ n, u n ∈ K := fun n => by
    obtain ⟨i, p, hp⟩ := hsurj (u n)
    refine mem_iUnion.2 ⟨i, p, ?_, hp⟩
    rw [mem_ofPred_eq, hp]
    linarith [le_abs_self (F (u n) - F (u 0)), hFl (u n) (u 0), hR n 0]
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  exact ⟨a, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop hlim⟩

end Metric.Glued
