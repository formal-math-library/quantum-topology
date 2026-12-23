import Canon.Geometry.Manifold.GenericMap.Chambering

/-!
# Vertices and compactness of chambering graphs

Facts on `GenericMap.ChamberingGraph` that concern its vertices and the compactness of its
skeleta.

* The bottom member of the filtration of an open cone is its apex, and that of a local model is
  at most its origin (`PointedOpenCone.skeleton_zero_eq_singleton`,
  `Stratified.ConeProduct.skeleton_zero_subset`).
* The filtration of the Euclidean model, and a criterion for a filtration of the plane to be
  Euclidean along a vertical line (`Stratified.LocalModel.mem_euclidean_skeleton_iff`,
  `Stratified.LocalModel.isModelAt_euclidean_of_vertical`).
* A point where a filtered space is an open cone lies in the bottom member of the filtration
  (`Stratified.LocalModel.mem_skeleton_zero_of_isModelAt_cone`); a tangent cone of a set on
  which a linear functional is locally constant lies in its kernel
  (`GenericMap.tangentConeAt_subset_ker`).
* A vertex of a chambering graph lies in the interior of the region, the graph is there the
  open cone on one or on three points, and the vertex is isolated among the vertices
  (`skeleton_zero_subset_interior`, `isModelAt_cone_of_mem_skeleton_zero`,
  `exists_isOpen_inter_skeleton_zero_eq`); so a compact set of vertices is finite
  (`finite_skeleton_zero`).
* An inner point of an edge is not a highest point of the graph, so the highest point of a
  compact graph is a vertex or lies on the frontier of the region
  (`exists_lt_of_mem_diff`, `exists_isMaxOn_height`).
-/

universe u

namespace PointedOpenCone

/-- The bottom member of the filtration of an open cone is the apex alone. -/
theorem skeleton_zero_eq_singleton {X : Type u} (s : ℕ → Set X) : skeleton s 0 = {apex} := by
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases a with ⟨⟩ | p
    · rfl
    · rcases ha with h | ⟨i, hi, -⟩
      · exact Quotient.sound (Or.inr ⟨h, trivial⟩)
      · exact absurd hi i.succ_ne_zero
  · rintro rfl
    exact ⟨Sum.inl (), trivial, rfl⟩

end PointedOpenCone

namespace Stratified.LocalModel

open Set

/-- The bottom member of the filtration of a local model contains at most its origin. -/
theorem _root_.Stratified.ConeProduct.skeleton_zero_subset {n : ℕ} (M : ConeProduct.{u} n) : M.skeleton 0 ⊆ {M.origin} := by
  rintro z ⟨d, hd, hz⟩
  have hk : M.k = 0 := by omega
  have hdi : ∀ i, d i = 0 := fun i => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
    omega
  have : IsEmpty (Fin M.k) := by rw [hk]; infer_instance
  refine Prod.ext (Subsingleton.elim _ _) (funext fun i => ?_)
  have h := hz i
  rw [hdi i, PointedOpenCone.skeleton_zero_eq_singleton] at h
  exact h

/-- The filtration of the Euclidean model of dimension `n` is empty below `n` and is everything
from `n` on. -/
theorem mem_euclidean_skeleton_iff (n j : ℕ) (z : (euclidean.{u} n).Carrier) :
    z ∈ (euclidean.{u} n).skeleton j ↔ n ≤ j := by
  have hsum : ∀ d : Fin (euclidean.{u} n).m → ℕ, ∑ i, d i = 0 := fun d =>
    Finset.sum_eq_zero fun i _ => i.elim0
  constructor
  · rintro ⟨d, hd, -⟩
    rw [hsum d, add_zero] at hd
    exact hd
  · intro h
    refine ⟨fun i => i.elim0, ?_, fun i => i.elim0⟩
    rw [hsum, add_zero]
    exact h

/-- The Euclidean model of positive dimension has no point in the bottom member of its
filtration. -/
theorem euclidean_skeleton_zero (n : ℕ) : (euclidean.{u} (n + 1)).skeleton 0 = ∅ := by
  ext z
  simp [mem_euclidean_skeleton_iff]

/-- A filtration of the plane is Euclidean of dimension one at `x` if, over an open set `I` of
heights about that of `x` that is homeomorphic to the line, its bottom member is empty and its
other members are the vertical line through `x`. -/
theorem isModelAt_euclidean_of_vertical {s : ℕ → Set (Fin 2 → ℝ)} {x : Fin 2 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (φ : I ≃ₜ ℝ) (hx : x 1 ∈ I) (h0 : ∀ q : Fin 2 → ℝ, q 1 ∈ I → q ∉ s 0)
    (h1 : ∀ (j : ℕ) (q : Fin 2 → ℝ), q 1 ∈ I → (q ∈ s (j + 1) ↔ q 0 = x 0)) :
    (euclidean.{0} 1).IsModelAt s x := by
  refine ⟨{q | q 1 ∈ I}, hI.preimage (continuous_apply 1), ?_⟩
  have hmem : ∀ t : I, (![x 0, (t : ℝ)] : Fin 2 → ℝ) ∈ {q : Fin 2 → ℝ | q 1 ∈ I} ∩ s 1 :=
    fun t => ⟨by simp, (h1 0 _ (by simp)).2 (by simp)⟩
  let e : ↥({q : Fin 2 → ℝ | q 1 ∈ I} ∩ s 1) ≃ₜ (euclidean.{0} 1).Carrier :=
    { toFun := fun v => (fun _ => φ ⟨(v : Fin 2 → ℝ) 1, v.2.1⟩ - φ ⟨x 1, hx⟩, fun i => i.elim0)
      invFun := fun z => ⟨![x 0, (φ.symm (z.1 (0 : Fin 1) + φ ⟨x 1, hx⟩) : ℝ)], hmem _⟩
      left_inv := fun v => by
        have hv : (v : Fin 2 → ℝ) 0 = x 0 := (h1 0 _ v.2.1).1 v.2.2
        apply Subtype.ext; funext i
        fin_cases i
        · exact hv.symm
        · simp
      right_inv := fun z => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
        have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rw [hi]
        simp
      continuous_toFun := by
        refine Continuous.prodMk (continuous_pi fun _ => ?_) (continuous_pi fun i => i.elim0)
        exact (φ.continuous.comp (Continuous.subtype_mk
          ((continuous_apply 1).comp continuous_subtype_val) _)).sub continuous_const
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · exact continuous_const
        · exact continuous_subtype_val.comp (φ.symm.continuous.comp
            (((continuous_apply (0 : Fin 1)).comp continuous_fst).add continuous_const)) }
  refine ⟨e, ?_, fun j v => ?_⟩
  · funext i
    fin_cases i
    · rfl
    · show (φ.symm ((0 : Fin 1 → ℝ) 0 + φ ⟨x 1, hx⟩) : ℝ) = x 1
      simp
  · rw [mem_euclidean_skeleton_iff]
    rcases j with _ | j
    · simp [h0 _ v.2.1]
    · have hv : (v : Fin 2 → ℝ) ∈ s (j + 1) := (h1 j _ v.2.1).2 ((h1 0 _ v.2.1).1 v.2.2)
      simp [hv]

/-- A point at which a filtered space is the open cone on a link lies in the bottom member of
the filtration. -/
theorem mem_skeleton_zero_of_isModelAt_cone {d : ℕ} {P : FilteredSpace.{u} d} {E : Type u}
    [TopologicalSpace E] {s : ℕ → Set E} {x : E} (h : (cone P).IsModelAt s x) : x ∈ s 0 := by
  obtain ⟨V, -, e, he, h⟩ := h
  have h0 : (cone P).origin ∈ (cone P).skeleton 0 := by
    refine ⟨fun _ => 0, ?_, fun i => ?_⟩
    · show 0 + ∑ _i : Fin 1, 0 ≤ 0
      simp
    · rw [PointedOpenCone.skeleton_zero_eq_singleton]
      rfl
  have := (h 0 (e.symm (cone P).origin)).2 (by rw [e.apply_symm_apply]; exact h0)
  rwa [he] at this

end Stratified.LocalModel

namespace GenericMap

open Filter
open scoped Topology

/-- The tangent cone of a set on which a continuous linear functional is constant near the point
lies in the kernel of the functional. -/
theorem tangentConeAt_subset_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {z : E} (ℓ : E →L[ℝ] ℝ) (hs : ∀ᶠ y in 𝓝[s] z, ℓ y = ℓ z) :
    tangentConeAt ℝ s z ⊆ {w | ℓ w = 0} := by
  refine (tangentConeAt_mono_nhds (t := {y : E | ℓ y = ℓ z}) (nhdsWithin_le_iff.2
    (show {y : E | ℓ y = ℓ z} ∈ 𝓝[s] z from hs))).trans ?_
  intro w hw
  obtain ⟨α, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hw
  have h1 : Tendsto (fun n => ℓ (c n • d n)) l (𝓝 (ℓ w)) := (ℓ.continuous.tendsto w).comp hcd
  have h2 : (fun n => ℓ (c n • d n)) =ᶠ[l] fun _ => 0 := hds.mono fun n hn => by
    have hd : ℓ (d n) = 0 := by
      have : ℓ (z + d n) = ℓ z := hn
      rw [map_add] at this; linarith
    show ℓ (c n • d n) = 0
    rw [map_smul, hd, smul_zero]
  exact tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds

end GenericMap

namespace GenericMap.ChamberingGraph

open Set Filter Stratified
open scoped Topology ContDiff

variable {X : Set (Fin 2 → ℝ)} {Ψ : Graphic2D X} (Γ : ChamberingGraph Ψ)

/-- The vertices of a chambering graph lie in the interior of the region. -/
theorem skeleton_zero_subset_interior : Γ.skeleton 0 ⊆ interior X := fun p hp => by
  have hpX : p ∈ closure X := subset_closure (Γ.subset (Γ.monotone_skeleton zero_le_one hp))
  rw [closure_eq_interior_union_frontier] at hpX
  exact hpX.resolve_right fun h => Γ.disjoint_vertex_frontier.le_bot ⟨hp, h⟩

/-- At a vertex a chambering graph is the open cone on one point or on three points. -/
theorem isModelAt_cone_of_mem_skeleton_zero {p : Fin 2 → ℝ} (hp : p ∈ Γ.skeleton 0) :
    (LocalModel.cone (Link.finDiscrete 1)).IsModelAt Γ.skeleton p ∨
      (LocalModel.cone (Link.finDiscrete 3)).IsModelAt Γ.skeleton p := by
  obtain ⟨M, hM, hMp⟩ := Γ.locallyConical p
    ⟨Γ.monotone_skeleton zero_le_one hp, Γ.skeleton_zero_subset_interior hp⟩
  have hE : ¬ (LocalModel.euclidean.{0} 1).IsModelAt Γ.skeleton p := by
    rintro ⟨V, -, e, he, h⟩
    have h0 := (h 0 (e.symm (ConeProduct.origin _))).1 (he ▸ hp)
    rw [LocalModel.euclidean_skeleton_zero] at h0
    exact h0
  rcases hM with rfl | rfl | rfl | rfl
  · exact absurd hMp hE
  · exact absurd hMp hE
  · exact Or.inl hMp
  · exact Or.inr hMp

/-- A vertex of a chambering graph is isolated among the vertices. -/
theorem exists_isOpen_inter_skeleton_zero_eq {p : Fin 2 → ℝ} (hp : p ∈ Γ.skeleton 0) :
    ∃ V : Set (Fin 2 → ℝ), IsOpen V ∧ V ∩ Γ.skeleton 0 = {p} := by
  obtain ⟨M, -, V, hV, e, he, h⟩ := Γ.locallyConical p
    ⟨Γ.monotone_skeleton zero_le_one hp, Γ.skeleton_zero_subset_interior hp⟩
  refine ⟨V, hV, Subset.antisymm (fun v hv => ?_) ?_⟩
  · have hv1 : v ∈ V ∩ Γ.skeleton 1 := ⟨hv.1, Γ.monotone_skeleton zero_le_one hv.2⟩
    have h0 := M.skeleton_zero_subset ((h 0 ⟨v, hv1⟩).1 hv.2)
    have hve : (⟨v, hv1⟩ : ↥(V ∩ Γ.skeleton 1)) = e.symm M.origin := by
      rw [← h0]; exact (e.symm_apply_apply _).symm
    have := congrArg Subtype.val hve
    exact this.trans he
  · rintro v rfl
    exact ⟨he ▸ (e.symm M.origin).2.1, hp⟩

/-- A chambering graph with a compact set of vertices has finitely many vertices. -/
theorem finite_skeleton_zero (h : IsCompact (Γ.skeleton 0)) : (Γ.skeleton 0).Finite :=
  h.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun _ hy =>
    Γ.exists_isOpen_inter_skeleton_zero_eq hy)

/-- An inner point of an edge of a chambering graph that lies in the interior of the region is
not a highest point of the graph. -/
theorem exists_lt_of_mem_diff {p : Fin 2 → ℝ} (hp : p ∈ Γ.skeleton 1 \ Γ.skeleton 0)
    (hpX : p ∈ interior X) : ∃ q ∈ Γ.skeleton 1, p 1 < q 1 := by
  obtain ⟨g, hg, U, hU, hUeq⟩ := Γ.edge_isLocalGraph p hp
  have hpg : p 0 = g (p 1) := by
    have : p ∈ {q : Fin 2 → ℝ | q 0 = g (q 1)} ∩ U ∩ X := hUeq ▸ ⟨hp, mem_of_mem_nhds hU⟩
    exact this.1.1
  let c : ℝ → Fin 2 → ℝ := fun t => ![g (p 1 + t), p 1 + t]
  have hc0 : c 0 = p := by
    funext i
    fin_cases i
    · simp [c, hpg]
    · simp [c]
  have hc : ContinuousAt c 0 := by
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    · have h1 : ContinuousAt (fun t : ℝ => p 1 + t) 0 := by fun_prop
      have h2 : ContinuousAt g (p 1 + 0) := by rw [add_zero]; exact hg.continuousAt
      exact h2.comp h1
    · show ContinuousAt (fun t : ℝ => p 1 + t) 0
      fun_prop
  have hmem : U ∩ interior X ∈ 𝓝 (c 0) := by
    rw [hc0]; exact inter_mem hU (isOpen_interior.mem_nhds hpX)
  obtain ⟨t, htU, ht⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds (hc.eventually hmem)).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hct : c t ∈ (Γ.skeleton 1 \ Γ.skeleton 0) ∩ U := by
    rw [hUeq]
    exact ⟨⟨by simp [c], htU.1⟩, interior_subset htU.2⟩
  refine ⟨c t, hct.1.1, ?_⟩
  have ht0 : (0 : ℝ) < t := ht
  simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero]
  linarith

/-- A nonempty compact chambering graph has a highest point, and it is a vertex or lies on the
frontier of the region. -/
theorem exists_isMaxOn_height (h : IsCompact (Γ.skeleton 1)) (hne : (Γ.skeleton 1).Nonempty) :
    ∃ p ∈ Γ.skeleton 1, (∀ q ∈ Γ.skeleton 1, q 1 ≤ p 1) ∧
      (p ∈ Γ.skeleton 0 ∨ p ∈ frontier X) := by
  obtain ⟨p, hp, hmax⟩ := h.exists_isMaxOn hne
    (f := fun q : Fin 2 → ℝ => q 1) (continuous_apply 1).continuousOn
  refine ⟨p, hp, fun q hq => hmax hq, ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  have hpX : p ∈ closure X := subset_closure (Γ.subset hp)
  rw [closure_eq_interior_union_frontier] at hpX
  obtain ⟨q, hq, hlt⟩ := Γ.exists_lt_of_mem_diff ⟨hp, hcon.1⟩ (hpX.resolve_right hcon.2)
  exact absurd (hmax hq) (not_le.2 hlt)

end GenericMap.ChamberingGraph
