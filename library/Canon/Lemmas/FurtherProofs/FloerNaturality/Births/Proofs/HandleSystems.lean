/-
Several handles over a based surface.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CarriedDuals

/-!
# Several handles

Over every based surface there is one with a given number of further handles: disjoint circles that
do not separate it together, with disjoint dual circles.

## Main results

* `FurtherProofs.FloerNaturality.exists_dual_circles`: disjoint dual circles of disjoint circles;
* `FurtherProofs.FloerNaturality.exists_handles`: the surface with the handles.
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A ball is connected without its centre. -/
private theorem isPreconnected_ball_sdiff_centre {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : 1 < Module.rank ℝ E) (z : E) (r : ℝ) :
    IsPreconnected (Metric.ball z r \ {z}) := by
  have himg := ((isPreconnected_Ioo (a := (0 : ℝ)) (b := r)).prod
    (isPreconnected_sphere hE (0 : E) 1)).image (fun p : ℝ × E => z + p.1 • p.2)
    (continuous_const.add (continuous_fst.smul continuous_snd)).continuousOn
  convert himg using 1
  ext y
  constructor
  · rintro ⟨hy, hne⟩
    have h0 : 0 < ‖y - z‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun h => hne (mem_singleton_iff.2 h))
    refine ⟨(‖y - z‖, ‖y - z‖⁻¹ • (y - z)), ⟨⟨h0, mem_ball_iff_norm.1 hy⟩, ?_⟩, ?_⟩
    · show ‖y - z‖⁻¹ • (y - z) ∈ Metric.sphere (0 : E) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · show z + ‖y - z‖ • ‖y - z‖⁻¹ • (y - z) = y
      rw [smul_inv_smul₀ h0.ne', add_sub_cancel]
  · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    have ht' : 0 < t ∧ t < r := ht
    have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    have hn : ‖t • u‖ = t := by rw [norm_smul, hu', mul_one, Real.norm_of_nonneg ht'.1.le]
    refine ⟨?_, fun h => ?_⟩
    · show z + t • u ∈ Metric.ball z r
      rw [mem_ball_iff_norm, add_sub_cancel_left, hn]
      exact ht'.2
    · have h' : z + t • u = z := mem_singleton_iff.1 h
      have h0 : t • u = 0 := add_left_cancel (h'.trans (add_zero z).symm)
      rw [h0, norm_zero] at hn
      exact ht'.1.ne hn

/-- A connected open set of a manifold of dimension at least two is connected without a point. -/
private theorem isPreconnected_sdiff_point {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace S] [T1Space S] [ChartedSpace E S] (hE : 1 < Module.rank ℝ E) {U : Set S}
    (hU : IsOpen U) (hc : IsPreconnected U) (x : S) : IsPreconnected (U \ {x}) := by
  by_cases hx : x ∈ U
  swap
  · rwa [sdiff_singleton_eq_self hx]
  let c := chartAt E x
  have hxs : x ∈ c.source := mem_chart_source E x
  have hn : c.target ∩ c.symm ⁻¹' U ∈ nhds (c x) :=
    Filter.inter_mem (c.open_target.mem_nhds (c.map_source hxs))
      ((c.continuousAt_symm (c.map_source hxs)).preimage_mem_nhds
        (by rw [c.left_inv hxs]; exact hU.mem_nhds hx))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hn
  have hW : IsOpen (c.symm '' Metric.ball (c x) r) :=
    c.isOpen_image_symm_of_subset_target Metric.isOpen_ball fun y hy => (hb hy).1
  have hV : IsPreconnected (c.symm '' (Metric.ball (c x) r \ {c x})) :=
    (isPreconnected_ball_sdiff_centre hE (c x) r).image _
      (c.continuousOn_symm.mono fun y hy => (hb hy.1).1)
  have hVU : c.symm '' (Metric.ball (c x) r \ {c x}) ⊆ U \ {x} := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(hb hy.1).2, fun h => hy.2 (mem_singleton_iff.2
      ((c.right_inv (hb hy.1).1).symm.trans (congrArg c (mem_singleton_iff.1 h))))⟩
  have key : ∀ A B : Set S, IsOpen A → IsOpen B → U \ {x} ⊆ A ∪ B → (U \ {x} ∩ B).Nonempty →
      c.symm '' (Metric.ball (c x) r \ {c x}) ⊆ A → (U \ {x} ∩ (A ∩ B)).Nonempty := by
    intro A B hA hB hAB hnB hVA
    obtain ⟨b, hbU, hbB⟩ := hnB
    obtain ⟨z, hzU, hzA, hzB⟩ := hc (A ∪ c.symm '' Metric.ball (c x) r) (B \ {x})
      (hA.union hW) (hB.sdiff isClosed_singleton)
      (fun y hy => by
        by_cases hyx : y = x
        · exact .inl (.inr ⟨c x, Metric.mem_ball_self hr, (c.left_inv hxs).trans hyx.symm⟩)
        · exact (hAB ⟨hy, hyx⟩).elim (fun h => .inl (.inl h)) fun h => .inr ⟨h, hyx⟩)
      ⟨x, hx, .inr ⟨c x, Metric.mem_ball_self hr, c.left_inv hxs⟩⟩ ⟨b, hbU.1, hbB, hbU.2⟩
    refine ⟨z, ⟨hzU, hzB.2⟩, ?_, hzB.1⟩
    rcases hzA with h | ⟨y, hy, hyz⟩
    · exact h
    · exact hVA ⟨y, ⟨hy, fun h => hzB.2 (mem_singleton_iff.2 (hyz.symm.trans
        ((congrArg c.symm (mem_singleton_iff.1 h)).trans (c.left_inv hxs))))⟩, hyz⟩
  intro A B hA hB hAB hnA hnB
  by_contra hne
  rcases isPreconnected_iff_subset_of_disjoint.1 hV A B hA hB (hVU.trans hAB)
    (eq_empty_of_forall_notMem fun y hy => hne ⟨y, hVU hy.1, hy.2⟩) with h | h
  · exact hne (key A B hA hB hAB hnB h)
  · obtain ⟨z, hz, hzB, hzA⟩ := key B A hB hA (fun y hy => (hAB hy).symm) hnA h
    exact hne ⟨z, hz, hzA, hzB⟩

/-- **Disjoint dual circles** of disjoint circles that do not separate an open set together. -/
theorem exists_dual_circles {F : BasedSurface} {n : ℕ} {a : Fin n → SimpleClosedCurve (𝓡 2) F}
    {U : Set F} (hU : IsOpen U) (ha : ∀ i, (a i).range ⊆ U)
    (hd : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hc : IsPreconnected (U \ ⋃ i, (a i).range)) :
    ∃ e : Fin n → SimpleClosedCurve (𝓡 2) F,
      (∀ i, (e i).range ⊆ U ∧ (a i).IsTransverse (e i) ∧ ((a i).range ∩ (e i).range).ncard = 1) ∧
      Pairwise fun i j => Disjoint (e i).range (a j).range ∧ Disjoint (e i).range (e j).range := by
  induction n generalizing U with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    have hU' : IsOpen (U \ ⋃ i : Fin n, (a i.succ).range) :=
      hU.sdiff (isClosed_iUnion_of_finite fun i => (a i.succ).isCompact_range.isClosed)
    have ha' : (a 0).range ⊆ U \ ⋃ i : Fin n, (a i.succ).range := fun x hx => ⟨ha 0 hx, fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hd (Fin.succ_ne_zero i).symm) hx hi⟩
    have hc' : IsPreconnected ((U \ ⋃ i : Fin n, (a i.succ).range) \ (a 0).range) := by
      convert hc using 1
      ext x
      simp [Fin.forall_fin_succ]
      tauto
    obtain ⟨e₀, heU, het, he1⟩ := exists_dual F.surface.orientation hU' ha' hc'
    have hc₀ := isPreconnected_diff_diff_of_meetsOnce F.surface.orientation hU' ha' heU het he1 hc'
    obtain ⟨e, he, hee⟩ := ih (a := fun i => a i.succ) (U := U \ ((a 0).range ∪ e₀.range))
      (hU.sdiff ((a 0).isCompact_range.union e₀.isCompact_range).isClosed)
      (fun i x hx => ⟨ha _ hx, fun h => h.elim
        (fun h => disjoint_left.1 (hd (Fin.succ_ne_zero i)) hx h)
        fun h => (heU h).2 (mem_iUnion.2 ⟨i, hx⟩)⟩)
      (fun i j hij => hd fun h => hij (Fin.succ_injective _ h)) (by
        rwa [← sdiff_sdiff, sdiff_sdiff_comm (a := U \ (a 0).range), sdiff_sdiff_comm (a := U)])
    refine ⟨Fin.cons e₀ e, Fin.cases ⟨heU.trans sdiff_subset, het, he1⟩ fun i =>
      ⟨(he i).1.trans sdiff_subset, (he i).2⟩, ?_⟩
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact ⟨disjoint_left.2 fun x hx hx' => (heU hx).2 (mem_iUnion.2 ⟨j, hx'⟩),
          disjoint_left.2 fun x hx hx' => ((he j).1 hx').2 (.inr hx)⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ⟨disjoint_left.2 fun x hx hx' => ((he i).1 hx).2 (.inl hx'),
          disjoint_left.2 fun x hx hx' => ((he i).1 hx).2 (.inr hx')⟩
      | succ j => exact hee fun h => hij (congrArg Fin.succ h)

/-- **Handles exist**: over every based surface there is one with a given number of further handles,
whose circles do not separate it together and have disjoint dual circles. -/
theorem exists_handles (G : BasedSurface) (n : ℕ) :
    ∃ (F : BasedSurface) (K : Fin n → Cut F) (e : ∀ i, (K i).Dual),
      (∀ g, IsSurfaceOfType g 0 G → IsSurfaceOfType (g + n) 0 F) ∧
      IsConnected (⋃ i, (K i).curve.range)ᶜ ∧
      Pairwise fun i j => Disjoint (K i).curve.range (K j).curve.range ∧
        Disjoint (e i).curve.range (K j).curve.range ∧
        Disjoint (e i).curve.range (e j).curve.range := by
  obtain ⟨g, hg⟩ : ∃ g, ∀ g', IsSurfaceOfType g' 0 G → g = g' := by
    by_cases h : ∃ g, IsSurfaceOfType g 0 G
    · obtain ⟨g, hg⟩ := h
      refine ⟨g, fun g' hg' => ?_⟩
      have := (hg.unique hg').1
      omega
    · exact ⟨0, fun g' hg' => (h ⟨g', hg'⟩).elim⟩
  have : ConnectedSpace (StandardCollar.surface (g + n)).carrier :=
    (StandardSurface.isSurfaceOfType (g + n)).connectedSpace
  obtain ⟨v⟩ := StandardSurface.nonempty_cutVertex (g + n)
  obtain ⟨w, hw⟩ := v.isCutSystem.2.nonempty
  let F : BasedSurface := { surface := StandardCollar.surface (g + n), point := w }
  let a : Fin n → SimpleClosedCurve (𝓡 2) F := fun i => v.curve (i.natAdd g)
  have hwa : ∀ i, w ∉ (a i).range := fun i h => hw (mem_iUnion.2 ⟨_, h⟩)
  have hd : Pairwise fun i j => Disjoint (a i).range (a j).range := fun i j hij =>
    v.isCutSystem.1 fun h => hij (Fin.natAdd_injective _ _ h)
  have ha : IsPreconnected (⋃ i, (a i).range)ᶜ := by
    have := v.isCutSystem.isPreconnected_compl (Set.range (Fin.natAdd g))
    rwa [biUnion_range] at this
  have hc : ∀ i, IsPreconnected (a i).rangeᶜ := fun i => by
    have := v.isCutSystem.isPreconnected_compl {i.natAdd g}
    rwa [biUnion_singleton] at this
  obtain ⟨e, he, hee⟩ := exists_dual_circles (F := F) (U := {w}ᶜ) isOpen_compl_singleton
    (fun i x hx h => hwa i (mem_singleton_iff.1 h ▸ hx)) hd (by
      have := isPreconnected_sdiff_point (E := EuclideanSpace ℝ (Fin 2)) (S := F) (by
        rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
        norm_num) (isClosed_iUnion_of_finite fun i =>
        (a i).isCompact_range.isClosed).isOpen_compl ha w
      rwa [sdiff_eq, inter_comm, ← sdiff_eq] at this)
  let K : Fin n → Cut F := fun i =>
    ⟨a i, hwa i, ⟨⟨w, hwa i⟩, hc i⟩, (a i).nonempty_cutAndCap.some⟩
  refine ⟨F, K, fun i => ⟨e i, fun h => (he i).1 h rfl, (he i).2.1, ncard_eq_one.1 (he i).2.2⟩,
    fun g' hg' => ?_, ⟨⟨w, fun h => ?_⟩, ha⟩, fun i j hij => ⟨hd hij, hee hij⟩⟩
  · obtain rfl := hg g' hg'
    exact StandardSurface.isSurfaceOfType (g + n)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hwa i hi

end FurtherProofs.FloerNaturality

end
