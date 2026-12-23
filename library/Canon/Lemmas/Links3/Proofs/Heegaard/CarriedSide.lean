import Canon.Bridge.Proofs.Heegaard.KnotFlowArc
import Canon.Lemmas.Links3.Proofs.Heegaard.CarriedCircle
import Canon.Lemmas.Links3.Proofs.Heegaard.FlowCone

/-!
# One side of a level that cuts a carried circle

A circle carried by a flow crosses a surface, a level of the height, upwards in the points `w i` and
downwards in the points `z i`. Cut along the points that do not come from the least rest points, the
surface has one point `w i` in each component. Then each component also has one point `z i`, and the
part of the circle below the level consists of arcs that are pushed into the surface by disjoint
discs.

## Main definitions

* `Published3.Links.FlowCircle.IsSide`: the situation above.

## Main results

* `Published3.Links.FlowCircle.IsSide.component_snd`: each component has one point `z i`.
* `Published3.Links.FlowCircle.IsSide.exists_discs`: the discs.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.FlowCircle

open Canon FlowCone

variable {Y : Type*} [TopologicalSpace Y] {S : Type*} [TopologicalSpace S] {k : ℕ}

/-- One side of a level of a flow that carries the circle `K`.  The surface `S` is the level `c`,
the points off the closed set `A` come from the points of least height `lo`, of which there are
`k`, each component off `A` holds one point `w i`, and the circle meets the level in the points
`w i`, where it runs in one direction, and in the points `z i`, where it runs in one direction
too. -/
structure IsSide (ψ : ℝ → Y → Y) (g : Y → ℝ) (C : Set Y) (K : Circle → Y) (lo hi c : ℝ)
    (ι : S → Y) (A : Set S) (w z : Fin k → S) : Prop where
  carried : IsCarried ψ g C K lo hi
  lo_lt : lo < c
  lt_hi : c < hi
  lo_le : ∀ x, lo ≤ g x
  isEmbedding : IsEmbedding ι
  range_eq : range ι = {x | g x = c}
  isClosed : IsClosed A
  tendsto : ∀ y ∉ A, ∃ p ∈ C, g p = lo ∧ Tendsto (fun t => ψ t (ι y)) atBot (𝓝 p)
  card_eq : Nat.card {p // p ∈ C ∧ g p = lo} = k
  fst_notMem : ∀ i, w i ∉ A
  snd_notMem : ∀ i, z i ∉ A
  ne : ∀ i j, w i ≠ z j
  fst_injective : Injective w
  snd_injective : Injective z
  preimage_eq : ι ⁻¹' range K = range w ∪ range z
  fst_direction : ∀ i j s t, K (Circle.exp s) = ι (w i) → K (Circle.exp t) = ι (w j) →
    0 < deriv (fun θ => g (K (Circle.exp θ))) s * deriv (fun θ => g (K (Circle.exp θ))) t
  snd_direction : ∀ i j s t, K (Circle.exp s) = ι (z i) → K (Circle.exp t) = ι (z j) →
    0 < deriv (fun θ => g (K (Circle.exp θ))) s * deriv (fun θ => g (K (Circle.exp θ))) t
  component : ∀ y ∉ A, ∃! i, w i ∈ connectedComponentIn Aᶜ y

variable [CompactSpace Y] [T2Space Y] {ψ : ℝ → Y → Y} {g : Y → ℝ} {C : Set Y} {K : Circle → Y}
  {lo hi c : ℝ} {ι : S → Y} {A : Set S} {w z : Fin k → S}

/-- The points that come from a point of least height form an open set. -/
theorem isOpen_setOf_tendsto (hψ : IsLyapunovFlow ψ g C) {p : Y} (hp : p ∈ C)
    (hmin : ∀ x, g p ≤ g x) : IsOpen {x | Tendsto (fun t => ψ t x) atBot (𝓝 p)} := by
  have hlim : ∀ {x q}, Tendsto (fun t => ψ (-t) x) atTop (𝓝 q) ↔
      Tendsto (fun t => ψ t x) atBot (𝓝 q) := fun {x q} =>
    ⟨fun h => by simpa [comp_def] using h.comp tendsto_neg_atBot_atTop,
      fun h => h.comp tendsto_neg_atTop_atBot⟩
  have hd : Disjoint (basin (fun t => ψ (-t)) (C \ {p})) (basin (fun t => ψ (- -t)) {p}) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨q, ⟨hqC, hqp⟩, hq⟩ := hx
    obtain ⟨_, rfl, hp'⟩ := hx'
    simp only [neg_neg] at hp'
    by_cases hxC : x ∈ C
    · simp only [hψ.fixed x hxC] at hq hp'
      exact hqp ((tendsto_nhds_unique tendsto_const_nhds hq).symm.trans
        (tendsto_nhds_unique tendsto_const_nhds hp'))
    · exact (hψ.height_lt hxC hp').not_ge (hmin x)
  have hcl := hψ.reverse.isClosed_basin (K := C \ {p}) (K' := {p})
    (sdiff_union_of_subset (singleton_subset_iff.2 hp)) hd
  convert hcl.isOpen_compl using 1
  ext x
  constructor
  · rintro hx ⟨q, hq, hlq⟩
    exact hq.2 (tendsto_nhds_unique (hlim.1 hlq) hx)
  · intro hx
    obtain ⟨q, hq, hlq⟩ := hψ.reverse.exists_tendsto x
    by_cases hqp : q = p
    · exact hqp ▸ hlim.1 hlq
    · exact absurd ⟨q, ⟨hq, hqp⟩, hlq⟩ hx

namespace IsSide

variable (hψ : IsLyapunovFlow ψ g C) (h : IsSide ψ g C K lo hi c ι A w z)
include h

omit [CompactSpace Y] [T2Space Y] in
/-- The points of the surface have height `c`. -/
theorem height_eq (y : S) : g (ι y) = c := h.range_eq.le (mem_range_self y)

omit [CompactSpace Y] [T2Space Y] in
/-- The points `w i` and `z i` lie on the circle. -/
theorem exists_angle {y : S} (hy : y ∈ range w ∪ range z) :
    ∃ θ, K (Circle.exp θ) = ι y := by
  rw [← h.preimage_eq] at hy
  obtain ⟨u, hu⟩ := hy
  exact ⟨_, (congrArg K (Circle.exp_arg u)).trans hu⟩

include hψ

omit [CompactSpace Y] in
/-- The points of the surface off `A` are no rest points. -/
theorem notMem {y : S} (hy : y ∉ A) : ι y ∉ C := fun hyC => by
  obtain ⟨p, -, hp, hlim⟩ := h.tendsto y hy
  simp only [hψ.fixed _ hyC] at hlim
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [← this, h.height_eq] at hp
  exact h.lo_lt.ne' hp

/-- The points of one component off `A` come from one rest point. -/
theorem tendsto_of_mem {y y' : S} (hy : y ∉ A) {p : Y} (hpC : p ∈ C) (hp : g p = lo)
    (hlim : Tendsto (fun t => ψ t (ι y)) atBot (𝓝 p)) (hy' : y' ∈ connectedComponentIn Aᶜ y) :
    Tendsto (fun t => ψ t (ι y')) atBot (𝓝 p) := by
  have hopen : ∀ q ∈ C, g q = lo → IsOpen {x | Tendsto (fun t => ψ t (ι x)) atBot (𝓝 q)} :=
    fun q hq hqlo => (isOpen_setOf_tendsto hψ hq fun x => hqlo ▸ h.lo_le x).preimage
      h.isEmbedding.continuous
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen p hpC hp)
    (v := ⋃ q ∈ {q | q ∈ C ∧ g q = lo ∧ q ≠ p}, {x | Tendsto (fun t => ψ t (ι x)) atBot (𝓝 q)})
    (isOpen_biUnion fun q hq => hopen q hq.1 hq.2.1) ?_ (fun x hx => ?_)
    ⟨y, mem_connectedComponentIn hy, hlim⟩ hy'
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx'
    exact hq.2.2 (tendsto_nhds_unique hxq hx)
  · obtain ⟨q, hqC, hq, hxq⟩ := h.tendsto x (connectedComponentIn_subset _ _ hx)
    by_cases e : q = p
    · exact Or.inl (e ▸ hxq)
    · exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨hqC, hq, e⟩, hxq⟩)

/-- Each point of least height is the source of exactly one of the points `w i` and of exactly one
of the points `z i`. -/
theorem exists_sources : ∃ (p : Fin k → Y) (τ : Fin k → Fin k), Injective p ∧
    (∀ i, p i ∈ C ∧ g (p i) = lo) ∧ (∀ q ∈ C, g q = lo → ∃ i, p i = q) ∧
    (∀ i, Tendsto (fun t => ψ t (ι (w i))) atBot (𝓝 (p i))) ∧
    ∀ i j, Tendsto (fun t => ψ t (ι (z j))) atBot (𝓝 (p i)) ↔ j = τ i := by
  choose p hpC hplo hp using fun i => h.tendsto (w i) (h.fst_notMem i)
  choose q hqC hqlo hq using fun i => h.tendsto (z i) (h.snd_notMem i)
  have hlohi := h.lo_lt.trans h.lt_hi
  have key : ∀ {u : Fin k → S} {r : Fin k → Y}, Injective u → (∀ i, u i ∈ range w ∪ range z) →
      (∀ i, u i ∉ A) → (∀ i j s t, K (Circle.exp s) = ι (u i) → K (Circle.exp t) = ι (u j) →
        0 < deriv (fun θ => g (K (Circle.exp θ))) s * deriv (fun θ => g (K (Circle.exp θ))) t) →
      (∀ i, Tendsto (fun t => ψ t (ι (u i))) atBot (𝓝 (r i))) → Injective r :=
    fun {u r} hu huK huA hdir hr i j hij => by
      obtain ⟨s, hs⟩ := h.exists_angle (huK i)
      obtain ⟨t, ht⟩ := h.exists_angle (huK j)
      refine hu (h.isEmbedding.injective ?_)
      rw [← hs, ← ht]
      refine h.carried.eq_of_tendsto hψ hlohi (hdir i j s t hs ht) (hs ▸ h.notMem hψ (huA i))
        (ht ▸ h.notMem hψ (huA j)) ?_ (p := r i) (hs ▸ hr i) (ht ▸ hij ▸ hr j)
      rw [hs, ht, h.height_eq, h.height_eq]
  have hpi : Injective p := key h.fst_injective (fun i => Or.inl ⟨i, rfl⟩) h.fst_notMem
    h.fst_direction hp
  have hqi : Injective q := key h.snd_injective (fun i => Or.inr ⟨i, rfl⟩) h.snd_notMem
    h.snd_direction hq
  have hfin : Finite {p // p ∈ C ∧ g p = lo} :=
    (hψ.finite.subset fun _ hx => hx.1 : {p | p ∈ C ∧ g p = lo}.Finite).to_subtype
  have hsurj : ∀ {r : Fin k → Y} (hr : ∀ i, r i ∈ C ∧ g (r i) = lo), Injective r →
      ∀ x ∈ C, g x = lo → ∃ i, r i = x := fun {r} hr hri x hx hxlo => by
    have hb := Injective.bijective_of_nat_card_le
      (f := fun i => (⟨r i, hr i⟩ : {p // p ∈ C ∧ g p = lo}))
      (fun i j hij => hri (congrArg Subtype.val hij)) (by rw [h.card_eq, Nat.card_fin])
    obtain ⟨i, hi⟩ := hb.2 ⟨x, hx, hxlo⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  choose τ hτ using fun i => hsurj (fun j => ⟨hqC j, hqlo j⟩) hqi (p i) (hpC i) (hplo i)
  refine ⟨p, τ, hpi, fun i => ⟨hpC i, hplo i⟩, hsurj (fun i => ⟨hpC i, hplo i⟩) hpi, hp,
    fun i j => ⟨fun hj => hqi ?_, ?_⟩⟩
  · rw [hτ]
    exact tendsto_nhds_unique (hq j) hj
  · rintro rfl
    exact hτ i ▸ hq (τ i)

/-- Each component off `A` holds exactly one of the points `z i`, which comes from the same point
of least height as the point `w i` in the component. -/
theorem exists_sources_mem : ∃ (p : Fin k → Y) (τ : Fin k → Fin k), Injective p ∧
    (∀ i, p i ∈ C ∧ g (p i) = lo) ∧ (∀ q ∈ C, g q = lo → ∃ i, p i = q) ∧
    (∀ i, ∀ y ∈ connectedComponentIn Aᶜ (w i), Tendsto (fun t => ψ t (ι y)) atBot (𝓝 (p i))) ∧
    (∀ i, z (τ i) ∈ connectedComponentIn Aᶜ (w i)) ∧
    ∀ i j, Tendsto (fun t => ψ t (ι (z j))) atBot (𝓝 (p i)) → j = τ i := by
  obtain ⟨p, τ, hpi, hp, hsurj, hlim, hτ⟩ := h.exists_sources hψ
  have hcomp : ∀ i, ∀ y ∈ connectedComponentIn Aᶜ (w i),
      Tendsto (fun t => ψ t (ι y)) atBot (𝓝 (p i)) := fun i y hy =>
    h.tendsto_of_mem hψ (h.fst_notMem i) (hp i).1 (hp i).2 (hlim i) hy
  refine ⟨p, τ, hpi, hp, hsurj, hcomp, fun i => ?_, fun i j => (hτ i j).1⟩
  obtain ⟨i', hi', -⟩ := h.component (z (τ i)) (h.snd_notMem _)
  have hz : z (τ i) ∈ connectedComponentIn Aᶜ (w i') := by
    rw [← connectedComponentIn_eq hi']
    exact mem_connectedComponentIn (h.snd_notMem _)
  obtain rfl : i = i' := hpi (tendsto_nhds_unique ((hτ i (τ i)).2 rfl) (hcomp i' _ hz))
  exact hz

/-- Each component off `A` holds exactly one of the points `z i`. -/
theorem component_snd (y : S) (hy : y ∉ A) : ∃! i, z i ∈ connectedComponentIn Aᶜ y := by
  obtain ⟨p, τ, -, -, -, hcomp, hmem, hτ⟩ := h.exists_sources_mem hψ
  obtain ⟨i, hi, -⟩ := h.component y hy
  rw [connectedComponentIn_eq hi]
  exact ⟨τ i, hmem i, fun j hj => hτ i j (hcomp i _ hj)⟩

variable [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- **The circle below the level consists of unknotted arcs.**  There are `k` disjoint discs below
the level, each bounded by an arc of the circle and an arc of the surface off `A`, which meet the
surface and the circle nowhere else and contain all of the circle below the level. -/
theorem exists_discs : ∃ D : Fin k → closedBall (0 : ℂ) 1 → Y,
    (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ {x | g x ≤ c} \ ι '' A) ∧
    (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
    (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ {x | c ≤ g x} ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
    (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ range K ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
    range K ∩ {x | g x ≤ c} ⊆ ⋃ i, range (D i) := by
  obtain ⟨p, τ, hpi, hp, hsurj, hcomp, hmem, hτ⟩ := h.exists_sources_mem hψ
  have hlohi := h.lo_lt.trans h.lt_hi
  have hlc : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  -- the arcs of the surface
  have harc : ∀ i, Manifold3.IsPushedArc
      ({x | g x ≤ c} ∩ {x | Tendsto (fun t => ψ t x) atBot (𝓝 (p i))}) {x | c ≤ g x} (ι '' A)
      (ι (z (τ i))) (ι (w i))
      (insert (p i) {x | ∃ t ≤ 0, ψ t (ι (z (τ i))) = x ∨ ψ t (ι (w i)) = x}) := fun i => by
    obtain ⟨e, he, hei, heW, he0, he1⟩ := Bridge.exists_arc_of_isPreconnected (n := 2) one_lt_two
      (h.isClosed.isOpen_compl.connectedComponentIn (x := w i)) isPreconnected_connectedComponentIn
      (hmem i) (mem_connectedComponentIn (h.fst_notMem i)) (h.ne i (τ i)).symm
    have hbase : IsBase ψ g (p i) c ((fun r => ι (e r)) '' Icc (-1) 1) := by
      refine ⟨isCompact_Icc.image_of_continuousOn (h.isEmbedding.continuous.comp_continuousOn he),
        ?_, ?_, (hp i).2 ▸ h.lo_lt⟩
      · rintro _ ⟨r, hr, rfl⟩
        exact hcomp i _ (heW hr)
      · rintro _ ⟨r, hr, rfl⟩
        exact h.height_eq _
    have := hbase.isPushedArc hψ (hp i).1 (h.isEmbedding.continuous.comp_continuousOn he)
      (h.isEmbedding.injective.comp_injOn hei) (Z := ι '' A) (disjoint_left.2 ?_)
    · simpa only [comp_apply, he0, he1] using this
    · rintro _ ⟨r, hr, rfl⟩ ⟨y, hy, hyr⟩
      exact connectedComponentIn_subset _ _ (heW hr) (h.isEmbedding.injective hyr ▸ hy)
  have hA : ι '' A ⊆ {x | c ≤ g x} := by
    rintro _ ⟨y, -, rfl⟩
    exact (h.height_eq y).ge
  choose D hD hDH hDH' hDk hkD using fun i => (harc i).exists_disc hA
  -- the circle below the level
  have hK : ∀ i, ∀ x ∈ range K, g x ≤ c → Tendsto (fun t => ψ t x) atBot (𝓝 (p i)) →
      x ∈ insert (p i) {x | ∃ t ≤ 0, ψ t (ι (z (τ i))) = x ∨ ψ t (ι (w i)) = x} := by
    rintro i _ ⟨u, rfl⟩ hxc hlim
    by_cases hu : K u ∈ C
    · simp only [hψ.fixed _ hu] at hlim
      exact Or.inl (tendsto_nhds_unique tendsto_const_nhds hlim)
    refine Or.inr ?_
    obtain ⟨⟨q, hq, hqhi, -, hqlim⟩, -⟩ := h.carried.height_mem hψ hu hlohi
    obtain ⟨t, ht, htc⟩ : ∃ t ≥ 0, g (ψ t (K u)) = c := by
      have hcont : Continuous fun t => g (ψ t (K u)) :=
        hψ.continuous_height.comp (hψ.continuous_orbit _)
      have hev : ∀ᶠ t in atTop, c < g (ψ t (K u)) :=
        ((hψ.continuous_height.tendsto q).comp hqlim).eventually (lt_mem_nhds (hqhi ▸ h.lt_hi))
      obtain ⟨T, hT, hT0⟩ := (hev.and (eventually_ge_atTop 0)).exists
      obtain ⟨t, ht, htc⟩ := intermediate_value_Icc hT0 hcont.continuousOn
        (show c ∈ Icc _ _ from ⟨by simpa [hψ.map_zero] using hxc, hT.le⟩)
      exact ⟨t, ht.1, htc⟩
    obtain ⟨y, hy⟩ : ψ t (K u) ∈ range ι := h.range_eq ▸ htc
    have hback : ψ (-t) (ι y) = K u := by
      rw [hy, ← hψ.map_add, neg_add_cancel, hψ.map_zero]
    have hylim : Tendsto (fun s => ψ s (ι y)) atBot (𝓝 (p i)) := by
      rw [hy]
      simp only [← hψ.map_add]
      exact hlim.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
    refine ⟨-t, by linarith, ?_⟩
    rcases (h.preimage_eq.le (show ι y ∈ range K from hy ▸ h.carried.flow_mem t u)) with
      ⟨j, rfl⟩ | ⟨j, rfl⟩
    · right
      obtain rfl : j = i := hpi (tendsto_nhds_unique
        (hcomp j _ (mem_connectedComponentIn (h.fst_notMem j))) hylim)
      exact hback
    · left
      rw [← hτ i j hylim]
      exact hback
  have hKsub : ∀ i, insert (p i) {x | ∃ t ≤ 0, ψ t (ι (z (τ i))) = x ∨ ψ t (ι (w i)) = x} ⊆
      range K := fun i => by
    have hflow : ∀ {y}, y ∈ range w ∪ range z → ∀ t, ψ t (ι y) ∈ range K := fun {y} hy t => by
      obtain ⟨s, hs⟩ := h.exists_angle hy
      exact hs ▸ h.carried.flow_mem t _
    rintro x (rfl | ⟨t, -, rfl | rfl⟩)
    · exact (isCompact_range h.carried.continuous).isClosed.mem_of_tendsto
        (hcomp i _ (mem_connectedComponentIn (h.fst_notMem i)))
        (Eventually.of_forall (hflow (Or.inl ⟨i, rfl⟩)))
    · exact hflow (Or.inr ⟨τ i, rfl⟩) t
    · exact hflow (Or.inl ⟨i, rfl⟩) t
  refine ⟨D, fun i => ⟨hD i, fun x hx => ⟨(hDH i hx).1.1, (hDH i hx).2⟩⟩, fun i j hij => ?_, hDH',
    fun i x => ?_, ?_⟩
  · exact disjoint_left.2 fun x hx hx' =>
      hij (hpi (tendsto_nhds_unique (hDH i hx).1.2 (hDH j hx').1.2))
  · have hx := (hDH i (mem_range_self x)).1
    exact ⟨fun hxK => (hDk i x).1 (hK i _ hxK hx.1 hx.2), fun hx' => hKsub i ((hDk i x).2 hx')⟩
  · rintro x ⟨⟨u, rfl⟩, hx⟩
    obtain ⟨i, hi⟩ : ∃ i, Tendsto (fun t => ψ t (K u)) atBot (𝓝 (p i)) := by
      by_cases hu : K u ∈ C
      · have hlo : g (K u) = lo := (h.carried.height_eq u hu).resolve_right fun e =>
          (h.lt_hi.trans_eq e.symm).not_ge hx
        obtain ⟨i, hi⟩ := hsurj _ hu hlo
        exact ⟨i, by simp [hψ.fixed _ hu, hi]⟩
      · obtain ⟨-, q, hq, hqlo, -, hlim⟩ := h.carried.height_mem hψ hu hlohi
        obtain ⟨i, rfl⟩ := hsurj q hq hqlo
        exact ⟨i, hlim⟩
    exact mem_iUnion.2 ⟨i, hkD i (hK i _ (mem_range_self u) hx hi)⟩

end IsSide

end Published3.Links.FlowCircle
