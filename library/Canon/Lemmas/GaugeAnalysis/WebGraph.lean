/-
A web is a finite graph: finitely many edges and an even number of vertices.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Canon.InstantonFloer.Webs.Web

/-!
# Webs as finite graphs

Near each point a web is a star: two embedded arcs at a point of an edge, three at a vertex.
Finitely many stars cover the web; their centres and far ends cut it into finitely many open arcs
with two ends each.  Counting ends shows that the number of vertices is even, that a web has
finitely many edges and that a vertex is never a smooth point of the web.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace GaugeAnalysis.WebGraph

open InstantonWeb

/-- The union of the closed rays from the origin in the given directions. -/
def star {k : ℕ} (d : Fin k → Space) : Set Space :=
  {x | ∃ i, ∃ t : ℝ, 0 ≤ t ∧ x = t • d i}

/-- The set looks at the point like a union of `k` distinct rays. -/
def HasStarModel (K : Set Space) (p : Space) (k : ℕ) : Prop :=
  ∃ d : Fin k → Space, (∀ i, d i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
    HasLocalModel K p (star d)

/-- A star of embedded arcs at a point of a set, inside a given neighbourhood: arcs which start at
the point, meet only there, cover a neighbourhood and have relatively open interiors. -/
structure Star (K : Set Space) (p : Space) (W : Set Space) (k : ℕ) where
  /-- The arcs. -/
  arc : Fin k → ℝ → Space
  continuousOn : ∀ i, ContinuousOn (arc i) (Icc 0 1)
  injOn : ∀ i, InjOn (arc i) (Icc 0 1)
  start : ∀ i, arc i 0 = p
  mapsTo : ∀ i, MapsTo (arc i) (Icc 0 1) (K ∩ W)
  disjoint : ∀ i j, i ≠ j → Disjoint (arc i '' Ioc 0 1) (arc j '' Ioc 0 1)
  isOpen_interior : ∀ i, ∃ O : Set Space, IsOpen O ∧ arc i '' Ioo 0 1 = O ∩ K
  cover : ∃ U : Set Space, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U ∩ K, x ≠ p → ∃ i, x ∈ arc i '' Ioo 0 1

theorem exists_star {K : Set Space} {p : Space} {k : ℕ} (h : HasStarModel K p k)
    {W : Set Space} (hW : IsOpen W) (hpW : p ∈ W) : Nonempty (Star K p W k) := by
  obtain ⟨d, hd, hray, φ, hps, h0, -, -, hm⟩ := h
  have ht0 : (0 : Space) ∈ φ.target := h0 ▸ φ.map_source hps
  have hsym0 : φ.symm 0 = p := by rw [← h0, φ.left_inv hps]
  have hopen : IsOpen (φ.target ∩ φ.symm ⁻¹' W) := φ.isOpen_inter_preimage_symm hW
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (hopen.mem_nhds ⟨ht0, by simpa [hsym0] using hpW⟩)
  set a : Fin k → Space := fun i => (r / ‖d i‖) • d i with ha
  have hna : ∀ i, ‖a i‖ = r := fun i => by
    rw [ha, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (norm_pos_iff.2 (hd i))),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hd i))]
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t • a i ∈ φ.target ∩ φ.symm ⁻¹' W := fun i t ht => by
    refine hball ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hna]
    nlinarith [ht.2]
  have hstar : ∀ i (t : ℝ), 0 ≤ t → t • a i ∈ star d := fun i t ht =>
    ⟨i, t * (r / ‖d i‖), by positivity, by rw [ha, smul_smul]⟩
  have heq : ∀ {i j} {s t : ℝ}, 0 < s → 0 ≤ t → s • a i = t • a j → i = j ∧ s = t := by
    intro i j s t hs ht e
    have hn := congrArg norm e
    rw [norm_smul s (a i), norm_smul t (a j), hna, hna, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs, abs_of_nonneg ht] at hn
    obtain rfl : s = t := mul_right_cancel₀ hr.ne' hn
    refine ⟨by_contra fun hij => hray i j hij ?_, rfl⟩
    have e' := smul_right_injective Space hs.ne' e
    have hpi : 0 < r / ‖d i‖ := div_pos hr (norm_pos_iff.2 (hd i))
    have hpj : 0 < r / ‖d j‖ := div_pos hr (norm_pos_iff.2 (hd j))
    exact Or.inr (Or.inr ⟨_, _, hpi, hpj, e'⟩)
  have hinj : ∀ i j (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      φ.symm (s • a i) = φ.symm (t • a j) → s • a i = t • a j := fun i j s t hs ht e =>
    φ.symm.injOn (hmem i s hs).1 (hmem j t ht).1 e
  refine ⟨{
    arc := fun i t => φ.symm (t • a i)
    continuousOn := fun i => φ.continuousOn_symm.comp (by fun_prop) fun t ht => (hmem i t ht).1
    injOn := fun i s hs t ht e => ?_
    start := fun i => by simp [hsym0]
    mapsTo := fun i t ht => ⟨?_, (hmem i t ht).2⟩
    disjoint := fun i j hij => ?_
    isOpen_interior := fun i => ?_
    cover := ?_ }⟩
  · have e' := hinj i i s t hs ht e
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [zero_smul, eq_comm, smul_eq_zero] at e'
      refine (e'.resolve_right fun h => ?_).symm
      have := hna i
      rw [h, norm_zero] at this
      exact hr.ne this
    · exact (heq hs0 ht.1 e').2
  · refine (hm _ (φ.map_target (hmem i t ht).1)).2 ?_
    rw [φ.right_inv (hmem i t ht).1]
    exact hstar i t ht.1
  · rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    exact hij (heq hs.1 ht.1.le (hinj j i t s (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hs) e).symm).1
  · have hclosed : IsClosed (⋃ j ∈ {j | j ≠ i}, (fun t : ℝ => t • a j) '' Ici 0) :=
      (Set.toFinite _).isClosed_biUnion fun j _ =>
        (isClosedEmbedding_smul_left fun h => hr.ne' (by rw [← hna j, h, norm_zero])).isClosedMap
          _ isClosed_Ici
    refine ⟨φ.source ∩ φ ⁻¹' ((ball 0 r \ {0}) \ ⋃ j ∈ {j | j ≠ i}, (fun t : ℝ => t • a j) '' Ici 0),
      φ.isOpen_inter_preimage ((isOpen_ball.sdiff isClosed_singleton).sdiff hclosed), ?_⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have htI := Ioo_subset_Icc_self ht
      refine ⟨⟨φ.map_target (hmem i t htI).1, ?_⟩, ?_⟩
      · rw [mem_preimage, φ.right_inv (hmem i t htI).1]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hna]
          nlinarith [ht.2]
        · intro h
          have := congrArg norm (mem_singleton_iff.1 h)
          rw [norm_smul, hna, norm_zero, Real.norm_eq_abs, abs_of_pos ht.1] at this
          exact (mul_pos ht.1 hr).ne' this
        · simp only [mem_iUnion, mem_image, not_exists, not_and]
          rintro j hj s hs e
          exact hj (heq ht.1 hs e.symm).1.symm
      · refine (hm _ (φ.map_target (hmem i t htI).1)).2 ?_
        rw [φ.right_inv (hmem i t htI).1]
        exact hstar i t ht.1.le
    · rintro x ⟨⟨hxs, ⟨hxb, hx0⟩, hxo⟩, hxK⟩
      obtain ⟨j, t, ht, e⟩ := (hm x hxs).1 hxK
      obtain ⟨u, hu, e'⟩ : ∃ u : ℝ, 0 ≤ u ∧ φ x = u • a j :=
        ⟨t * (‖d j‖ / r), by positivity, by
          rw [e, ha, smul_smul, mul_assoc, div_mul_div_cancel₀ hr.ne',
            div_self (norm_ne_zero_iff.2 (hd j)), mul_one]⟩
      obtain rfl : j = i := by_contra fun hj => hxo (mem_biUnion hj ⟨u, hu, e'.symm⟩)
      have hu0 : 0 < u := hu.lt_of_ne fun h => hx0 (by simp [e', ← h])
      have hu1 : u < 1 := by
        rw [mem_ball_zero_iff, e', norm_smul, hna, Real.norm_eq_abs, abs_of_pos hu0] at hxb
        nlinarith
      exact ⟨u, ⟨hu0, hu1⟩, (congrArg φ.symm e'.symm).trans (φ.left_inv hxs)⟩
  · refine ⟨φ.source ∩ φ ⁻¹' ball 0 r, φ.isOpen_inter_preimage isOpen_ball,
      ⟨hps, by rw [mem_preimage, h0]; exact mem_ball_self hr⟩, ?_⟩
    rintro x ⟨⟨hxs, hxb⟩, hxK⟩ hxp
    obtain ⟨j, t, ht, e⟩ := (hm x hxs).1 hxK
    obtain ⟨u, hu, e'⟩ : ∃ u : ℝ, 0 ≤ u ∧ φ x = u • a j :=
      ⟨t * (‖d j‖ / r), by positivity, by
        rw [e, ha, smul_smul, mul_assoc, div_mul_div_cancel₀ hr.ne',
          div_self (norm_ne_zero_iff.2 (hd j)), mul_one]⟩
    have hu0 : 0 < u := hu.lt_of_ne fun h => hxp <| by
      rw [← φ.left_inv hxs, e', ← h, zero_smul, hsym0]
    have hu1 : u < 1 := by
      rw [mem_preimage, mem_ball_zero_iff, e', norm_smul, hna, Real.norm_eq_abs,
        abs_of_pos hu0] at hxb
      nlinarith
    exact ⟨j, u, ⟨hu0, hu1⟩, (congrArg φ.symm e'.symm).trans (φ.left_inv hxs)⟩

/-- The line in the first coordinate is a star of two rays. -/
theorem hasStarModel_of_line {K : Set Space} {p : Space}
    (h : HasLocalModel K p {x | x 1 = 0 ∧ x 2 = 0}) : HasStarModel K p 2 := by
  let u : Space := EuclideanSpace.single 0 1
  have hu : u ≠ 0 := by simp [u]
  refine ⟨![u, -u], fun i => by fin_cases i <;> simp [hu], fun i j hij hs => ?_, ?_⟩
  · have hne : ¬ SameRay ℝ u (-u) := fun h' => hu (eq_zero_of_sameRay_self_neg h')
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hne hs
    · exact hne hs.symm
    · exact hij rfl
  · have e : {x : Space | x 1 = 0 ∧ x 2 = 0} = star ![u, -u] := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        have hx : x = x 0 • u := by
          ext i
          fin_cases i <;> simp [u, h1, h2]
        rcases le_total 0 (x 0) with h0 | h0
        · exact ⟨0, x 0, h0, by simpa using hx⟩
        · exact ⟨1, -x 0, by linarith, by simpa using hx⟩
      · rintro ⟨i, t, -, rfl⟩
        fin_cases i <;> simp [u]
    exact e ▸ h

/-- A vertex has a star of three rays. -/
theorem hasStarModel_of_mem_vertices (K : Web) {v : Space} (hv : v ∈ K.vertices) :
    HasStarModel K.carrier v 3 := by
  obtain ⟨d, h1, h2, -, h3⟩ := K.planar_vertex v hv
  exact ⟨d, h1, h2, h3⟩

/-- A point off the vertices has a star of two rays. -/
theorem hasStarModel_of_notMem_vertices (K : Web) {p : Space} (hp : p ∈ K.carrier)
    (hv : p ∉ K.vertices) : HasStarModel K.carrier p 2 :=
  hasStarModel_of_line (K.smooth_edge p ⟨hp, hv⟩)

/-- A subdivision of a web: a finite set of points containing the vertices and a given point,
which cuts the web into finitely many open arcs with two ends each, with every arc lying in the
closure of one. -/
structure Subdivision (K : Web) where
  /-- The points of subdivision. -/
  points : Set Space
  finite_points : points.Finite
  points_subset : points ⊆ K.carrier
  vertices_subset : K.vertices ⊆ points
  exists_arc : ∀ x ∈ K.carrier \ points, ∃ (g : ℝ → Space) (q q' : ℝ), q < q' ∧
    ContinuousOn g (Icc q q') ∧ InjOn g (Icc q q') ∧ g q ∈ points ∧ g q' ∈ points ∧
    connectedComponentIn (K.carrier \ points) x = g '' Ioo q q' ∧
    ∀ s ∈ Ioo q q', g s ∉ points
  finite_components :
    ((fun x => connectedComponentIn (K.carrier \ points) x) '' (K.carrier \ points)).Finite

theorem exists_subdivision (K : Web) {p₀ : Space} (hp₀ : p₀ ∈ K.carrier) :
    ∃ D : Subdivision K, p₀ ∈ D.points := by
  have key : ∀ p ∈ K.carrier, ∃ (k : ℕ) (σ : Star K.carrier p (K.vertices \ {p})ᶜ k), True := by
    intro p hp
    have hW : IsOpen (K.vertices \ {p})ᶜ := (K.finite_vertices.sdiff).isClosed.isOpen_compl
    by_cases hv : p ∈ K.vertices
    · exact ⟨3, (exists_star (hasStarModel_of_mem_vertices K hv) hW (by simp)).some, trivial⟩
    · exact ⟨2, (exists_star (hasStarModel_of_notMem_vertices K hp hv) hW (by simp)).some,
        trivial⟩
  choose k σ _ using key
  choose U hUo hUp hUc using fun p hp => (σ p hp).cover
  obtain ⟨T, hT⟩ := K.isCompact_carrier.elim_nhds_subcover'
    (fun p hp => U p hp) (fun p hp => (hUo p hp).mem_nhds (hUp p hp))
  let A := Σ p : T, Fin (k p.1.1 p.1.2)
  let g : A → ℝ → Space := fun a => (σ a.1.1.1 a.1.1.2).arc a.2
  let P : Set Space := insert p₀
    (K.vertices ∪ (Subtype.val '' (T : Set K.carrier)) ∪ range fun a : A => g a 1)
  have hPfin : P.Finite :=
    ((K.finite_vertices.union (T.finite_toSet.image _)).union (finite_range _)).insert _
  have hPK : P ⊆ K.carrier := by
    rintro x (rfl | (h | ⟨y, -, rfl⟩) | ⟨a, rfl⟩)
    · exact hp₀
    · exact K.vertices_subset h
    · exact y.2
    · exact ((σ _ a.1.1.2).mapsTo a.2 (right_mem_Icc.2 zero_le_one)).1
  have hg0 : ∀ a, g a 0 ∈ P := fun a => by
    refine Or.inr (Or.inl (Or.inr ⟨a.1.1, a.1.2, ?_⟩))
    exact ((σ _ a.1.1.2).start a.2).symm
  have hg1 : ∀ a, g a 1 ∈ P := fun a => Or.inr (Or.inr ⟨a, rfl⟩)
  let Q : A → Set ℝ := fun a => Icc 0 1 ∩ g a ⁻¹' P
  have hQ : ∀ a, (Q a).Finite := fun a =>
    Set.Finite.of_finite_image (hPfin.subset (by rintro _ ⟨s, hs, rfl⟩; exact hs.2))
      (((σ _ a.1.1.2).injOn a.2).mono inter_subset_left)
  have hcover : ∀ x ∈ K.carrier \ P, ∃ a, ∃ t ∈ Ioo (0 : ℝ) 1, g a t = x := by
    rintro x ⟨hx, hxP⟩
    obtain ⟨p, hpT, hxU⟩ := mem_iUnion₂.1 (hT hx)
    obtain ⟨i, t, ht, e⟩ := hUc p.1 p.2 x ⟨hxU, hx⟩ fun h =>
      hxP (Or.inr (Or.inl (Or.inr ⟨p, hpT, h.symm⟩)))
    exact ⟨⟨⟨p, hpT⟩, i⟩, t, ht, e⟩
  have harc : ∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, g a t ∉ P → ∃ q ∈ Q a, ∃ q' ∈ Q a,
      t ∈ Ioo q q' ∧ (∀ s ∈ Ioo q q', g a s ∉ P) ∧
        connectedComponentIn (K.carrier \ P) (g a t) = g a '' Ioo q q' := by
    intro a t ht htP
    have hσ := σ a.1.1.1 a.1.1.2
    obtain ⟨q, ⟨hq, hqt⟩, hmax⟩ := Set.exists_max_image {s ∈ Q a | s ≤ t} id
      ((hQ a).subset fun s hs => hs.1)
      ⟨0, ⟨⟨le_rfl, zero_le_one⟩, hg0 a⟩, ht.1.le⟩
    obtain ⟨q', ⟨hq', htq'⟩, hmin⟩ := Set.exists_min_image {s ∈ Q a | t ≤ s} id
      ((hQ a).subset fun s hs => hs.1)
      ⟨1, ⟨⟨zero_le_one, le_rfl⟩, hg1 a⟩, ht.2.le⟩
    have hqt' : q < t := hqt.lt_of_ne fun h => htP (h ▸ hq.2)
    have htq'' : t < q' := htq'.lt_of_ne fun h => htP (h.symm ▸ hq'.2)
    have hsub : Icc q q' ⊆ Icc 0 1 := Icc_subset_Icc hq.1.1 hq'.1.2
    have hfree : ∀ s ∈ Ioo q q', g a s ∉ P := by
      intro s hs h
      have hsQ : s ∈ Q a := ⟨hsub (Ioo_subset_Icc_self hs), h⟩
      rcases le_total s t with h' | h'
      · exact absurd (hmax s ⟨hsQ, h'⟩) (not_le.2 hs.1)
      · exact absurd (hmin s ⟨hsQ, h'⟩) (not_le.2 hs.2)
    refine ⟨q, hq, q', hq', ⟨hqt', htq''⟩, hfree, Subset.antisymm ?_ ?_⟩
    · have hc : ContinuousOn (g a) (Icc q q') :=
        ((σ _ a.1.1.2).continuousOn a.2).mono hsub
      have hout : IsClosed (g a '' (Icc 0 q ∪ Icc q' 1)) :=
        ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
          (((σ _ a.1.1.2).continuousOn a.2).mono (union_subset
            (Icc_subset_Icc le_rfl hq.1.2) (Icc_subset_Icc hq'.1.1 le_rfl)))).isClosed
      have hin : IsClosed (g a '' Icc q q') :=
        (isCompact_Icc.image_of_continuousOn hc).isClosed
      obtain ⟨O, hO, hOK⟩ := (σ _ a.1.1.2).isOpen_interior a.2
      have hpre := isPreconnected_connectedComponentIn (F := K.carrier \ P) (x := g a t)
      have hCS := connectedComponentIn_subset (K.carrier \ P) (g a t)
      have htC : g a t ∈ connectedComponentIn (K.carrier \ P) (g a t) :=
        mem_connectedComponentIn
          ⟨((σ _ a.1.1.2).mapsTo a.2 (Ioo_subset_Icc_self ht)).1, htP⟩
      have hA : ∀ x ∈ K.carrier \ P, x ∈ g a '' Icc q q' → x ∈ O \ g a '' (Icc 0 q ∪ Icc q' 1) := by
        rintro x ⟨-, hxP⟩ ⟨s, hs, rfl⟩
        have h1 : q < s := hs.1.lt_of_ne fun h => hxP (h ▸ hq.2)
        have h2 : s < q' := hs.2.lt_of_ne fun h => hxP (h.symm ▸ hq'.2)
        have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.1.trans_lt h1, h2.trans_le hq'.1.2⟩
        refine ⟨((Set.ext_iff.1 hOK _).1 ⟨s, hs01, rfl⟩).1, ?_⟩
        rintro ⟨u, hu, e⟩
        have hu01 : u ∈ Icc (0 : ℝ) 1 := hu.elim
          (fun h => Icc_subset_Icc le_rfl hq.1.2 h) fun h => Icc_subset_Icc hq'.1.1 le_rfl h
        obtain rfl := (σ _ a.1.1.2).injOn a.2 hu01 (Ioo_subset_Icc_self hs01) e
        rcases hu with hu | hu <;> linarith [hu.1, hu.2]
      have hB : ∀ x ∈ K.carrier \ P, x ∈ O \ g a '' (Icc 0 q ∪ Icc q' 1) →
          x ∈ g a '' Ioo q q' := by
        rintro x ⟨hxK, -⟩ ⟨hxO, hxc⟩
        obtain ⟨s, hs, rfl⟩ := (Set.ext_iff.1 hOK x).2 ⟨hxO, hxK⟩
        refine ⟨s, ⟨?_, ?_⟩, rfl⟩ <;> by_contra! h
        · exact hxc ⟨s, Or.inl ⟨hs.1.le, h⟩, rfl⟩
        · exact hxc ⟨s, Or.inr ⟨h, hs.2.le⟩, rfl⟩
      intro x hx
      by_cases hxin : x ∈ g a '' Icc q q'
      · exact hB x (hCS hx) (hA x (hCS hx) hxin)
      obtain ⟨y, hyC, hy1, hy2⟩ := hpre (O \ g a '' (Icc 0 q ∪ Icc q' 1)) (g a '' Icc q q')ᶜ
        (hO.sdiff hout) hin.isOpen_compl
        (fun y hy => (em (y ∈ g a '' Icc q q')).imp (fun h => hA y (hCS hy) h) id)
        ⟨_, htC, hA _ (hCS htC) ⟨t, ⟨hqt'.le, htq''.le⟩, rfl⟩⟩ ⟨x, hx, hxin⟩
      exact absurd (image_mono Ioo_subset_Icc_self (hB y (hCS hyC) hy1)) hy2
    · refine (isPreconnected_Ioo.image _ (((σ _ a.1.1.2).continuousOn a.2).mono
        (Ioo_subset_Icc_self.trans hsub))).subset_connectedComponentIn
        ⟨t, ⟨hqt', htq''⟩, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨((σ _ a.1.1.2).mapsTo a.2 (hsub (Ioo_subset_Icc_self hs))).1, hfree s hs⟩
  refine ⟨{
    points := P
    finite_points := hPfin
    points_subset := hPK
    vertices_subset := fun v hv => Or.inr (Or.inl (Or.inl hv))
    exists_arc := fun x hx => ?_
    finite_components := ?_ }, Or.inl rfl⟩
  · obtain ⟨a, t, ht, rfl⟩ := hcover x hx
    obtain ⟨q, hq, q', hq', htq, hfree, hcomp⟩ := harc a t ht hx.2
    exact ⟨g a, q, q', htq.1.trans htq.2,
      ((σ _ a.1.1.2).continuousOn a.2).mono (Icc_subset_Icc hq.1.1 hq'.1.2),
      ((σ _ a.1.1.2).injOn a.2).mono (Icc_subset_Icc hq.1.1 hq'.1.2), hq.2, hq'.2, hcomp, hfree⟩
  · refine (finite_iUnion fun a : A =>
      ((hQ a).prod (hQ a)).image fun z => g a '' Ioo z.1 z.2).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, t, ht, rfl⟩ := hcover x hx
    obtain ⟨q, hq, q', hq', -, -, hcomp⟩ := harc a t ht hx.2
    exact mem_iUnion.2 ⟨a, (q, q'), ⟨hq, hq'⟩, hcomp.symm⟩

namespace Subdivision

variable {K : Web} (D : Subdivision K)

/-- The open arcs of a subdivision. -/
def segments : Finset (Set Space) := D.finite_components.toFinset

/-- An open arc has exactly two ends among the points of subdivision. -/
theorem card_ends {J : Set Space} (hJ : J ∈ D.segments) :
    {p ∈ D.points | p ∈ closure J}.ncard = 2 := by
  obtain ⟨x, hx, rfl⟩ := D.finite_components.mem_toFinset.1 hJ
  obtain ⟨g, q, q', hqq, hc, hi, hq, hq', hcomp, hfree⟩ := D.exists_arc x hx
  have hcl : closure (g '' Ioo q q') = g '' Icc q q' := by
    refine Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn hc).isClosed) ?_
    rw [← closure_Ioo hqq.ne]
    exact ContinuousOn.image_closure (by rwa [closure_Ioo hqq.ne])
  have e : {p ∈ D.points | p ∈ closure (connectedComponentIn (K.carrier \ D.points) x)} =
      {g q, g q'} := by
    rw [hcomp, hcl]
    ext p
    constructor
    · rintro ⟨hp, s, hs, rfl⟩
      rcases hs.1.eq_or_lt with h | h
      · exact Or.inl (by rw [h])
      rcases hs.2.eq_or_lt with h' | h'
      · exact Or.inr (by rw [h', mem_singleton_iff])
      exact absurd hp (hfree s ⟨h, h'⟩)
    · rintro (rfl | rfl)
      · exact ⟨hq, q, left_mem_Icc.2 hqq.le, rfl⟩
      · exact ⟨hq', q', right_mem_Icc.2 hqq.le, rfl⟩
  rw [e, ncard_pair]
  exact fun h => hqq.ne (hi (left_mem_Icc.2 hqq.le) (right_mem_Icc.2 hqq.le) h)

/-- The number of open arcs at a point of subdivision is the number of rays of any model. -/
theorem card_at {p : Space} (hp : p ∈ D.points) {k : ℕ} (h : HasStarModel K.carrier p k) :
    {J ∈ (D.segments : Set (Set Space)) | p ∈ closure J}.ncard = k := by
  obtain ⟨σ⟩ := exists_star h (W := (D.points \ {p})ᶜ)
    D.finite_points.sdiff.isClosed.isOpen_compl (by simp)
  obtain ⟨U, hUo, hpU, hU⟩ := σ.cover
  have hB : ∀ i, σ.arc i '' Ioo 0 1 ⊆ K.carrier \ D.points := by
    rintro i _ ⟨t, ht, rfl⟩
    refine ⟨(σ.mapsTo i (Ioo_subset_Icc_self ht)).1, fun hP => ?_⟩
    have hW := (σ.mapsTo i (Ioo_subset_Icc_self ht)).2
    have hne : σ.arc i t ≠ p := fun e => ht.1.ne' <| σ.injOn i (Ioo_subset_Icc_self ht)
      (left_mem_Icc.2 zero_le_one) (e.trans (σ.start i).symm)
    exact hW ⟨hP, hne⟩
  let J : Fin k → Set Space := fun i =>
    connectedComponentIn (K.carrier \ D.points) (σ.arc i (1 / 2))
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hBJ : ∀ i, σ.arc i '' Ioo 0 1 ⊆ J i := fun i =>
    (isPreconnected_Ioo.image _ ((σ.continuousOn i).mono Ioo_subset_Icc_self))
      |>.subset_connectedComponentIn ⟨_, hhalf, rfl⟩ (hB i)
  have hpB : ∀ i, p ∈ closure (σ.arc i '' Ioo 0 1) := fun i => by
    refine ContinuousOn.image_closure (by simpa using σ.continuousOn i) ⟨0, ?_, σ.start i⟩
    simp
  have hinj : Function.Injective J := by
    intro i j hij
    obtain ⟨g, q, q', hqq, hc, hi, -, -, hcomp, hfree⟩ :=
      D.exists_arc _ (hB i ⟨_, hhalf, rfl⟩)
    have hJ : J i = g '' Ioo q q' := hcomp
    obtain ⟨s₀, hs₀, hs₀p⟩ : p ∈ g '' Icc q q' :=
      closure_minimal ((hJ ▸ hBJ i).trans (image_mono Ioo_subset_Icc_self))
        (isCompact_Icc.image_of_continuousOn hc).isClosed (hpB i)
    obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, ball s₀ δ ∩ Icc q q' ⊆ g ⁻¹' U :=
      Metric.mem_nhdsWithin_iff.1 (hc s₀ hs₀ (hUo.mem_nhds (hs₀p.symm ▸ hpU)))
    set I : Set ℝ := Ioo q q' ∩ ball s₀ δ with hI
    have hIc : IsPreconnected (g '' I) := by
      refine IsPreconnected.image ?_ _ (hc.mono (inter_subset_left.trans Ioo_subset_Icc_self))
      rw [hI, Real.ball_eq_Ioo, Ioo_inter_Ioo]
      exact isPreconnected_Ioo
    have hIcov : g '' I ⊆ ⋃ l, σ.arc l '' Ioo 0 1 := by
      rintro _ ⟨s, hs, rfl⟩
      have hS : g s ∈ K.carrier \ D.points :=
        connectedComponentIn_subset _ _ ((Set.ext_iff.1 hJ (g s)).2 ⟨s, hs.1, rfl⟩)
      obtain ⟨l, hl⟩ := hU (g s) ⟨hδU ⟨hs.2, Ioo_subset_Icc_self hs.1⟩, hS.1⟩
        fun e => hS.2 (e ▸ hp)
      exact mem_iUnion.2 ⟨l, hl⟩
    have hclose : ∀ m, σ.arc m '' Ioo 0 1 ⊆ g '' Ioo q q' →
        ∃ y, y ∈ σ.arc m '' Ioo 0 1 ∩ g '' I := by
      intro m hm
      have hfar : IsClosed (g '' (Icc q q' \ ball s₀ δ)) :=
        ((isCompact_Icc.diff isOpen_ball).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
      have hpfar : p ∉ g '' (Icc q q' \ ball s₀ δ) := by
        rintro ⟨s, ⟨hs, hsb⟩, e⟩
        exact hsb (hi hs hs₀ (e.trans hs₀p.symm) ▸ mem_ball_self hδ)
      obtain ⟨y, hyn, hy⟩ := mem_closure_iff.1 (hpB m) _ hfar.isOpen_compl hpfar
      obtain ⟨s, hs, rfl⟩ := hm hy
      refine ⟨_, hy, s, ⟨hs, ?_⟩, rfl⟩
      by_contra hsb
      exact hyn ⟨s, ⟨Ioo_subset_Icc_self hs, hsb⟩, rfl⟩
    obtain ⟨y, hyi, hyI⟩ := hclose i (hJ ▸ hBJ i)
    obtain ⟨z, hzj, hzI⟩ := hclose j (hJ ▸ hij ▸ hBJ j)
    choose O hO hOK using σ.isOpen_interior
    have hIi : g '' I ⊆ σ.arc i '' Ioo 0 1 := by
      intro w hw
      by_contra hwi
      have hsub : g '' I ⊆ O i ∪ ⋃ l ∈ {l | l ≠ i}, O l := by
        intro x hx
        obtain ⟨m, hm⟩ := mem_iUnion.1 (hIcov hx)
        by_cases e : m = i
        · exact Or.inl (e ▸ ((Set.ext_iff.1 (hOK m) x).1 hm).1)
        · exact Or.inr (mem_biUnion e ((Set.ext_iff.1 (hOK m) x).1 hm).1)
      have hwo : w ∈ ⋃ l ∈ {l | l ≠ i}, O l := by
        obtain ⟨m, hm⟩ := mem_iUnion.1 (hIcov hw)
        exact mem_biUnion (fun e : m = i => hwi (e ▸ hm)) ((Set.ext_iff.1 (hOK m) w).1 hm).1
      obtain ⟨w', hw'I, hw'1, hw'2⟩ := hIc (O i) (⋃ l ∈ {l | l ≠ i}, O l) (hO i)
        (isOpen_biUnion fun l _ => hO l) hsub
        ⟨y, hyI, ((Set.ext_iff.1 (hOK i) y).1 hyi).1⟩ ⟨w, hw, hwo⟩
      obtain ⟨l, hl, hw'l⟩ := mem_iUnion₂.1 hw'2
      have hK : w' ∈ K.carrier := by
        obtain ⟨m, hm⟩ := mem_iUnion.1 (hIcov hw'I)
        exact ((Set.ext_iff.1 (hOK m) w').1 hm).2
      exact Set.disjoint_left.1 (σ.disjoint i l (Ne.symm hl))
        (image_mono Ioo_subset_Ioc_self ((Set.ext_iff.1 (hOK i) w').2 ⟨hw'1, hK⟩))
        (image_mono Ioo_subset_Ioc_self ((Set.ext_iff.1 (hOK l) w').2 ⟨hw'l, hK⟩))
    by_contra hne
    exact Set.disjoint_left.1 (σ.disjoint i j hne) (image_mono Ioo_subset_Ioc_self (hIi hzI))
      (image_mono Ioo_subset_Ioc_self hzj)
  have hrange : {J' ∈ (D.segments : Set (Set Space)) | p ∈ closure J'} = range J := by
    ext J'
    constructor
    · rintro ⟨hJ', hpJ'⟩
      obtain ⟨x, hx, rfl⟩ := D.finite_components.mem_toFinset.1 hJ'
      obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hpJ' U hUo hpU
      have hyS := connectedComponentIn_subset _ _ hy
      obtain ⟨i, hi⟩ := hU y ⟨hyU, hyS.1⟩ fun e => hyS.2 (e ▸ hp)
      exact ⟨i, (connectedComponentIn_eq (hBJ i hi)).trans (connectedComponentIn_eq hy).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨D.finite_components.mem_toFinset.2 ⟨_, hB i ⟨_, hhalf, rfl⟩, rfl⟩,
        closure_mono (hBJ i) (hpB i)⟩
  rw [hrange, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_fin]

end Subdivision

/-- A point of a web cannot look like stars with two different numbers of rays. -/
theorem hasStarModel_unique (K : Web) {p : Space} (hp : p ∈ K.carrier) {k k' : ℕ}
    (h : HasStarModel K.carrier p k) (h' : HasStarModel K.carrier p k') : k = k' := by
  obtain ⟨D, hD⟩ := exists_subdivision K hp
  exact (D.card_at hD h).symm.trans (D.card_at hD h')

/-- A vertex is not a smooth point: the vertices of a web are determined by its points. -/
theorem mem_vertices_iff (K : Web) {p : Space} (hp : p ∈ K.carrier) :
    p ∈ K.vertices ↔ ¬ HasLocalModel K.carrier p {x | x 1 = 0 ∧ x 2 = 0} := by
  refine ⟨fun hv h => ?_, fun h => by_contra fun hv => h (K.smooth_edge p ⟨hp, hv⟩)⟩
  exact absurd (hasStarModel_unique K hp (hasStarModel_of_mem_vertices K hv)
    (hasStarModel_of_line h)) (by norm_num)

/-- The number of vertices of a web is even. -/
theorem even_ncard_vertices (K : Web) : Even K.vertices.ncard := by
  classical
  rcases K.carrier.eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · have : K.vertices = ∅ := subset_empty_iff.1 (h ▸ K.vertices_subset)
    simp [this]
  obtain ⟨D, -⟩ := exists_subdivision K hp₀
  set P := D.finite_points.toFinset with hP
  have hends : ∀ J ∈ D.segments,
      (Finset.bipartiteBelow (fun p J => p ∈ closure J) P J).card = 2 := by
    intro J hJ
    rw [← D.card_ends hJ, ← ncard_coe_finset]
    congr 1
    ext p
    simp [Finset.bipartiteBelow, hP]
  have hdeg : ∀ p ∈ P, (Finset.bipartiteAbove (fun p J => p ∈ closure J) D.segments p).card =
      2 + if p ∈ K.vertices then 1 else 0 := by
    intro p hp
    have hp' := D.finite_points.mem_toFinset.1 hp
    rw [← ncard_coe_finset, show (↑(Finset.bipartiteAbove (fun p J => p ∈ closure J) D.segments p) :
      Set (Set Space)) = {J ∈ (D.segments : Set (Set Space)) | p ∈ closure J} by
        ext J; simp [Finset.bipartiteAbove]]
    split_ifs with hv
    · exact D.card_at hp' (hasStarModel_of_mem_vertices K hv)
    · exact D.card_at hp' (hasStarModel_of_notMem_vertices K (D.points_subset hp') hv)
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := P) (t := D.segments) (fun p J => p ∈ closure J)
  rw [Finset.sum_congr rfl hdeg, Finset.sum_congr rfl hends, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, Finset.sum_boole, smul_eq_mul, smul_eq_mul] at h
  have hV : (P.filter (· ∈ K.vertices)).card = K.vertices.ncard := by
    rw [← ncard_coe_finset]
    congr 1
    ext p
    simpa [hP] using fun hp => D.vertices_subset hp
  exact ⟨D.segments.card - P.card, by simp only [Nat.cast_id] at h; omega⟩

/-- A web has finitely many edges. -/
theorem finite_edge (K : Web) : Finite K.Edge := by
  rcases K.carrier.eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · exact @Finite.of_subsingleton _ ⟨fun ⟨_, x, hx, _⟩ => absurd hx.1 (by simp [h])⟩
  obtain ⟨D, -⟩ := exists_subdivision K hp₀
  have hS : K.carrier \ D.points ⊆ K.carrier \ K.vertices := sdiff_subset_sdiff_right D.vertices_subset
  let pick : Set Space → Space := fun J => open Classical in
    if h : J.Nonempty then h.some else 0
  refine Set.finite_coe_iff.2 ((D.segments.finite_toSet.image fun J =>
    connectedComponentIn (K.carrier \ K.vertices) (pick J)).subset ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyC⟩ : ∃ y ∈ K.carrier \ D.points,
      y ∈ connectedComponentIn (K.carrier \ K.vertices) x := by
    by_cases hxP : x ∈ D.points
    · obtain ⟨σ⟩ := exists_star (hasStarModel_of_notMem_vertices K hx.1 hx.2)
        (W := (D.points \ {x})ᶜ) D.finite_points.sdiff.isClosed.isOpen_compl (by simp)
      have hsub : σ.arc 0 '' Icc 0 (1 / 2) ⊆ K.carrier \ K.vertices := by
        rintro _ ⟨t, ht, rfl⟩
        have hm := σ.mapsTo 0 (Icc_subset_Icc le_rfl (by norm_num) ht)
        refine ⟨hm.1, fun hv => hm.2 ⟨D.vertices_subset hv, fun e => ?_⟩⟩
        exact hx.2 (mem_singleton_iff.1 e ▸ hv)
      refine ⟨σ.arc 0 (1 / 2), ⟨(σ.mapsTo 0 (by norm_num)).1, fun hP => ?_⟩, ?_⟩
      · refine (σ.mapsTo 0 (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)).2 ⟨hP, fun e => ?_⟩
        have := σ.injOn 0 (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) (left_mem_Icc.2 zero_le_one)
          ((mem_singleton_iff.1 e).trans (σ.start 0).symm)
        norm_num at this
      · exact (isPreconnected_Icc.image _ ((σ.continuousOn 0).mono
          (Icc_subset_Icc le_rfl (by norm_num)))).subset_connectedComponentIn
            ⟨0, left_mem_Icc.2 (by norm_num), σ.start 0⟩ hsub
            ⟨_, right_mem_Icc.2 (by norm_num), rfl⟩
    · exact ⟨x, ⟨hx.1, hxP⟩, mem_connectedComponentIn hx⟩
  refine ⟨connectedComponentIn (K.carrier \ D.points) y,
    D.finite_components.mem_toFinset.2 ⟨y, hy, rfl⟩, ?_⟩
  have hne : (connectedComponentIn (K.carrier \ D.points) y).Nonempty :=
    ⟨y, mem_connectedComponentIn hy⟩
  simp only [pick, dif_pos hne]
  have hz := hne.some_mem
  have hsubC : connectedComponentIn (K.carrier \ D.points) y ⊆
      connectedComponentIn (K.carrier \ K.vertices) y :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hy)
      ((connectedComponentIn_subset _ _).trans hS)
  rw [← connectedComponentIn_eq (hsubC hz)]
  exact (connectedComponentIn_eq hyC).symm

end GaugeAnalysis.WebGraph
