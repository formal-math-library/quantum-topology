/-
Finite graphs of smooth open arcs in closed four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SimplexTube
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ThinSet

/-!
# Finite graphs in closed four-manifolds

A finite graph in a closed four-manifold consists of finitely many points and of disjoint open
smooth arcs whose ends converge to these points.

## Main definitions

* `HandleCalculus.Gompf.IsGraph`: finite graphs.
* `HandleCalculus.Gompf.graph`: the union of the points and the arcs.

## Main results

* `HandleCalculus.Gompf.IsGraph.exists_tubes`: disjoint tubes about the middle parts of the arcs.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour squash squash_zero norm_squash_lt squash_eq_zero_iff)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {N : ClosedFour} {ι : Type*} {k l : ℕ}

/-- **Tubes about discs with an end.**  Let `c` be an injective immersion of `ℝᵏ`, the end of which
goes into the open set `U`, and let `F` be a set that is disjoint from it and closed together with
each outer part of it.  There is a tube about the part of the disc outside `U` which meets the disc
and `F` in its core only. -/
theorem exists_isCellTube_of_end (hkl : k + l = 4) {c : EuclideanSpace ℝ (Fin k) → N.carrier}
    (hc : ContMDiff (𝓡 k) (𝓡∂ 4) ∞ c) (hi : Injective c)
    (hd : ∀ x, Injective (mfderiv (𝓡 k) (𝓡∂ 4) c x)) {F U Q : Set N.carrier}
    (hF : ∀ R : ℝ, IsClosed (F ∪ c '' {w | R ≤ ‖w‖})) (hFc : Disjoint F (range c))
    (hU : ∃ R : ℝ, ∀ w, R ≤ ‖w‖ → c w ∈ U) (hQ : IsOpen Q) (hcQ : range c ⊆ Q) :
    ∃ φ : CellModel k l → N.carrier, IsCellTube N φ ∧ range φ ⊆ Q ∧
      (∀ p, φ p ∈ F ∪ range c ↔ p.2 = 0) ∧ (∀ x, φ (x, 0) ∈ range c) ∧
      (∀ x, 1 ≤ ‖x‖ → φ (x, 0) ∈ U) ∧ ∀ w, c w ∈ U ∨ ∃ x, ‖x‖ < 1 ∧ φ (x, 0) = c w := by
  obtain ⟨R, hR, hRU⟩ : ∃ R : ℝ, 0 < R ∧ ∀ w, R / 3 ≤ ‖w‖ → c w ∈ U := by
    obtain ⟨R, hR⟩ := hU
    exact ⟨3 * (|R| + 1), by positivity, fun w hw => hR w (by linarith [le_abs_self R])⟩
  obtain ⟨r, φ, hφ, hφQ, hφc⟩ := exists_isCellTube (l := l) hkl hc hi hd hR hQ
    fun x _ => hcQ (mem_range_self x)
  -- the tube is made thin
  have hW : IsOpen (φ ⁻¹' (F ∪ c '' {w | R ≤ ‖w‖})ᶜ) :=
    (hF R).isOpen_compl.preimage hφ.isLocalDiffeomorph.contMDiff.continuous
  obtain ⟨u, v, -, hv, hu1, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin l)))) hW (by
      rintro ⟨x, _⟩ ⟨-, rfl⟩
      rw [mem_preimage, hφc, mem_compl_iff, mem_union, not_or]
      refine ⟨fun h => disjoint_left.1 hFc h (mem_range_self _), fun ⟨w, hw, he⟩ => ?_⟩
      exact (norm_squash_lt hR (r x)).not_ge (hi he ▸ hw))
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  have hφW : ∀ p : CellModel k l, φ (squash 1 p.1, squash ε p.2) ∉ F ∪ c '' {w | R ≤ ‖w‖} :=
    fun p => huv ⟨hu1 (mem_closedBall_zero_iff.2 (norm_squash_lt one_pos _).le),
      hεv (mem_ball_zero_iff.2 (norm_squash_lt hε _))⟩
  have hφ0 : ∀ x, φ (squash 1 x, squash ε 0) = c (squash R (r (squash 1 x))) := fun x => by
    rw [squash_zero, hφc]
  refine ⟨φ ∘ Prod.map (squash 1) (squash ε), hφ.thin one_pos hε,
    (range_comp_subset_range _ φ).trans hφQ, fun p => ⟨fun hp => ?_, fun hp => ?_⟩,
    fun x => ⟨_, (hφ0 x).symm⟩, fun x hx => ?_, fun w => ?_⟩
  · rcases hp with hp | ⟨w, hw⟩
    · exact (hφW p (.inl hp)).elim
    · have h1 : ‖w‖ < R := lt_of_not_ge fun h => hφW p (.inr ⟨w, h, hw⟩)
      obtain ⟨y, hy⟩ := exists_squash_eq hR h1
      have h2 : φ (r.symm y, 0) = φ (squash 1 p.1, squash ε p.2) := by
        rw [hφc, r.apply_symm_apply, hy]
        exact hw
      exact (squash_eq_zero_iff hε).1 (Prod.ext_iff.1 (hφ.injective h2)).2.symm
  · obtain ⟨x, v⟩ := p
    obtain rfl : v = 0 := hp
    exact .inr ⟨_, (hφ0 x).symm⟩
  · show φ (squash 1 x, squash ε 0) ∈ U
    rw [hφ0]
    have h1 : 1 / 2 ≤ ‖r (squash 1 x)‖ := by
      rw [r.norm_map]
      exact div_le_norm_squash one_pos two_pos (by nlinarith)
    exact hRU _ (div_le_norm_squash hR three_pos (by nlinarith))
  · rcases le_or_gt (R / 3) ‖w‖ with h1 | h1
    · exact .inl (hRU w h1)
    · obtain ⟨y, hy⟩ := exists_squash_eq hR (h1.trans (by linarith))
      have h2 : ‖y‖ < 1 / 2 := lt_of_not_ge fun h => (hy ▸ h1).not_ge
        (div_le_norm_squash hR three_pos (by nlinarith))
      obtain ⟨z, hz⟩ := exists_squash_eq one_pos (y := r.symm y) (by
        rw [r.symm.norm_map]
        linarith)
      refine .inr ⟨z, lt_of_not_ge fun h => h2.not_ge ?_, ?_⟩
      · rw [← r.symm.norm_map, ← hz]
        exact div_le_norm_squash one_pos two_pos (by nlinarith)
      · show φ (squash 1 z, squash ε 0) = c w
        rw [hφ0, hz, r.apply_symm_apply, hy]

/-- The set `S` is the set of vertices, and the curves `c i` are the open edges of a finite graph:
disjoint immersed arcs off `S` whose ends converge to `S`. -/
structure IsGraph (S : Set N.carrier) (c : ι → EuclideanSpace ℝ (Fin 1) → N.carrier) : Prop where
  finite : S.Finite
  contMDiff : ∀ i, ContMDiff (𝓡 1) (𝓡∂ 4) ∞ (c i)
  injective_mfderiv : ∀ i x, Injective (mfderiv (𝓡 1) (𝓡∂ 4) (c i) x)
  injective : Injective fun p : ι × EuclideanSpace ℝ (Fin 1) => c p.1 p.2
  notMem : ∀ i x, c i x ∉ S
  tendsto : ∀ i, Tendsto (c i) (cocompact (EuclideanSpace ℝ (Fin 1))) (𝓝ˢ S)

/-- The points of a graph with vertices `S` and open edges `c i`. -/
def graph (S : Set N.carrier) (c : ι → EuclideanSpace ℝ (Fin 1) → N.carrier) : Set N.carrier :=
  S ∪ ⋃ i, range (c i)

namespace IsGraph

variable {S : Set N.carrier} {c : ι → EuclideanSpace ℝ (Fin 1) → N.carrier}

/-- Finitely many points off the edges are added to the vertices. -/
theorem union_of_finite (h : IsGraph S c) {F : Set N.carrier} (hF : F.Finite)
    (hFc : ∀ i x, c i x ∉ F) : IsGraph (S ∪ F) c where
  finite := h.finite.union hF
  contMDiff := h.contMDiff
  injective_mfderiv := h.injective_mfderiv
  injective := h.injective
  notMem i x := not_or.2 ⟨h.notMem i x, hFc i x⟩
  tendsto i := (h.tendsto i).mono_right (nhdsSet_mono subset_union_left)

/-- A closed part of an edge is closed together with the vertices. -/
theorem isClosed_union_image (h : IsGraph S c) (i : ι) {F : Set (EuclideanSpace ℝ (Fin 1))}
    (hF : IsClosed F) : IsClosed (S ∪ c i '' F) := by
  refine isClosed_of_closure_subset fun q hq => by_contra fun hqS => ?_
  rw [mem_union, not_or] at hqS
  obtain ⟨U, V, hU, hV, hSU, hqV, hUV⟩ := h.finite.isCompact.separation_of_notMem hqS.1
  obtain ⟨K, hK, hKU⟩ := mem_cocompact.1 ((h.tendsto i).eventually (hU.mem_nhdsSet.2 hSU))
  have hC : IsCompact (c i '' (K ∩ F)) := (hK.inter_right hF).image (h.contMDiff i).continuous
  obtain ⟨x, ⟨hxV, hxC⟩, hx⟩ := mem_closure_iff.1 hq (V ∩ (c i '' (K ∩ F))ᶜ)
    (hV.inter hC.isClosed.isOpen_compl)
    ⟨hqV, fun ⟨w, hw, he⟩ => hqS.2 ⟨w, hw.2, he⟩⟩
  rcases hx with hx | ⟨w, hw, rfl⟩
  · exact disjoint_left.1 hUV (hSU hx) hxV
  · exact disjoint_left.1 hUV (hKU fun hwK => hxC ⟨w, ⟨hwK, hw⟩, rfl⟩) hxV

/-- Some edges are closed together with the vertices. -/
theorem isClosed_union_iUnion [Finite ι] (h : IsGraph S c) (J : Set ι) :
    IsClosed (S ∪ ⋃ i ∈ J, range (c i)) := by
  have h1 : S ∪ ⋃ i ∈ J, range (c i) = S ∪ ⋃ i ∈ J, (S ∪ c i '' univ) := by
    simp only [image_univ]
    refine Subset.antisymm (union_subset_union_right _ (iUnion₂_mono fun i _ => subset_union_right))
      (union_subset subset_union_left (iUnion₂_subset fun i hi => union_subset subset_union_left
        (subset_union_of_subset_right (subset_biUnion_of_mem (u := fun i => range (c i)) hi) _)))
  rw [h1]
  exact h.finite.isClosed.union (J.toFinite.isClosed_biUnion fun i _ =>
    h.isClosed_union_image i isClosed_univ)

/-- A graph is closed. -/
theorem isClosed_graph [Finite ι] (h : IsGraph S c) : IsClosed (graph S c) := by
  have := h.isClosed_union_iUnion univ
  rwa [biUnion_univ] at this

/-- A finite graph is thin. -/
theorem isThin [Countable ι] (h : IsGraph S c) : IsThin (𝓡∂ 4) (graph S c) := by
  refine (IsThin.countable h.finite.countable).union (.iUnion fun i => ?_)
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ fun t : ℝ => c i (t • EuclideanSpace.single 0 1) :=
    (h.contMDiff i).comp (ContDiff.contMDiff (by fun_prop))
  refine (IsThin.range h1).mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x 0, congrArg (c i) (PiLp.ext fun j => by simp [Subsingleton.elim j 0])⟩

/-- The edges of a graph are disjoint. -/
theorem disjoint_range (h : IsGraph S c) {i j : ι} (hij : i ≠ j) :
    Disjoint (range (c i)) (range (c j)) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact hij (congrArg Prod.fst (@h.injective (j, y) (i, x) hy)).symm

/-- **Tubes about the edges.**  The middle parts of the edges of a finite graph, outside a given
neighbourhood of the vertices, have disjoint tubes, which meet the graph in their cores only. -/
theorem exists_tubes [Finite ι] (h : IsGraph S c) {W : Set N.carrier} (hW : IsOpen W) (hSW : S ⊆ W)
    {Q : ι → Set N.carrier} (hQ : ∀ i, IsOpen (Q i)) (hcQ : ∀ i, range (c i) ⊆ Q i) :
    ∃ φ : ι → CellModel 1 3 → N.carrier, (∀ i, IsCellTube N (φ i)) ∧ (∀ i, range (φ i) ⊆ Q i) ∧
      (Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) ∧
      (∀ i p, φ i p ∈ graph S c ↔ p.2 = 0) ∧ (∀ i x, 1 ≤ ‖x‖ → φ i (x, 0) ∈ W) ∧
      ∀ q ∈ graph S c, q ∈ W ∨ ∃ i x, ‖x‖ < 1 ∧ φ i (x, 0) = q := by
  -- the rest of the graph
  let F : ι → Set N.carrier := fun i => S ∪ ⋃ j ∈ ({i}ᶜ : Set ι), range (c j)
  have hF : ∀ i, IsClosed (F i) := fun i => h.isClosed_union_iUnion _
  have hFc : ∀ i, Disjoint (F i) (range (c i)) := fun i => by
    refine disjoint_union_left.2 ⟨disjoint_right.2 ?_, disjoint_iUnion₂_left.2 fun j hj =>
      h.disjoint_range hj⟩
    rintro _ ⟨x, rfl⟩
    exact h.notMem i x
  have hFg : ∀ i, F i ∪ range (c i) = graph S c := fun i => by
    refine Subset.antisymm (union_subset (union_subset_union_right _ (iUnion₂_subset fun j _ =>
      subset_iUnion (fun j => range (c j)) j)) (subset_union_of_subset_right
        (subset_iUnion (fun j => range (c j)) i) _)) (union_subset (subset_union_of_subset_left
          subset_union_left _) (iUnion_subset fun j => ?_))
    rcases eq_or_ne j i with rfl | hj
    · exact subset_union_right
    · exact subset_union_of_subset_left (subset_union_of_subset_right
        (subset_biUnion_of_mem (u := fun j => range (c j)) hj) _) _
  -- disjoint neighbourhoods of the edges
  have := Manifold.metrizableSpace (𝓡∂ 4) N.carrier
  let _ : MetricSpace N.carrier := TopologicalSpace.metrizableSpaceMetric N.carrier
  let O : ι → Set N.carrier := fun i => {q | infEDist q (range (c i)) < infEDist q (F i)}
  have hO : ∀ i, IsOpen (O i) := fun i => isOpen_lt continuous_infEDist continuous_infEDist
  have hcO : ∀ i, range (c i) ⊆ O i := fun i q hq => by
    show infEDist q _ < infEDist q _
    rw [infEDist_zero_of_mem hq]
    exact pos_iff_ne_zero.2 fun h0 => disjoint_right.1 (hFc i) hq
      ((hF i).closure_eq ▸ mem_closure_iff_infEDist_zero.2 h0)
  have hOd : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij => disjoint_left.2 fun q hi hj =>
    (hi.trans_le (infEDist_anti (subset_union_of_subset_right (subset_biUnion_of_mem
      (u := fun j => range (c j)) (show j ∈ ({i}ᶜ : Set ι) from hij.symm)) _))).not_ge
      (hj.trans_le (infEDist_anti (subset_union_of_subset_right (subset_biUnion_of_mem
        (u := fun j => range (c j)) (show i ∈ ({j}ᶜ : Set ι) from hij)) _))).le
  choose φ hφ hφQ hφg hφc hφW hcW using fun i => exists_isCellTube_of_end (l := 3) (F := F i)
    (by simp) (h.contMDiff i) (fun x y hxy => congrArg Prod.snd (@h.injective (i, x) (i, y) hxy))
    (h.injective_mfderiv i) (fun R => by
      have h1 := (hF i).union (h.isClosed_union_image i
        (isClosed_le (f := fun _ => R) continuous_const continuous_norm))
      rwa [← union_assoc, union_eq_self_of_subset_right subset_union_left] at h1) (hFc i)
    (U := W) (by
      obtain ⟨K, hK, hKW⟩ := mem_cocompact.1 ((h.tendsto i).eventually (hW.mem_nhdsSet.2 hSW))
      obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
      exact ⟨R + 1, fun w hw => hKW fun hwK => by linarith [hR w hwK]⟩) ((hQ i).inter (hO i))
    (subset_inter (hcQ i) (hcO i))
  refine ⟨φ, hφ, fun i => (hφQ i).trans inter_subset_left, fun i j hij =>
    (hOd i j hij).mono ((hφQ i).trans inter_subset_right) ((hφQ j).trans inter_subset_right),
    fun i p => by rw [← hFg i]; exact hφg i p, hφW, fun q hq => ?_⟩
  rcases hq with hq | hq
  · exact .inl (hSW hq)
  · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hq
    exact (hcW i w).imp_right fun h => ⟨i, h⟩

end IsGraph

end HandleCalculus.Gompf
