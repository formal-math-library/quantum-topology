/-
Dragging the vertices of a triangulation along paths.
-/
import Canon.Triangulation.TwistedBoundary
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.LocallyFinite

/-!
# Dragging the vertices of a triangulation along paths

A map of a triangulated space is homotopic to one that sends each vertex to the end of a given
path from its image, so that the track of each vertex is that path.  Where the path is constant
the vertex need not move, and then neither does the subcomplex that these vertices span.

* `TriangulationB.exists_homotopy_drag_fixed`, `TriangulationB.exists_homotopy_drag`.
-/

open Set AbstractSimplicialComplex unitInterval

noncomputable section

namespace TriangulationB

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] (T : TriangulationB M)

/-- A map of a triangulated space is homotopic to a map with given values at the vertices, along
tracks homotopic to given paths there, by a homotopy that fixes the subcomplex spanned by a set
of vertices whose paths are null-homotopic. -/
theorem exists_homotopy_drag_fixed (g : C(M, X)) {y : Fin T.numVertices → X}
    (p : ∀ v, Path (g (T.vertex v)) (y v)) (A : Set (Fin T.numVertices))
    (hA : ∀ v ∈ A, ∃ h : g (T.vertex v) = y v,
      (p v).Homotopic ((Path.refl (g (T.vertex v))).cast rfl h.symm)) :
    ∃ (g' : C(M, X)) (H : g.Homotopy g'), (∀ v, ∃ h : g' (T.vertex v) = y v,
      ((H.evalAt (T.vertex v)).cast rfl h.symm).Homotopic (p v)) ∧
      ∀ z : T.complex.stdRealization, (∀ v, (z : Fin T.numVertices → ℝ) v ≠ 0 → v ∈ A) →
        ∀ t, H (t, T.toHomeomorph z) = g (T.toHomeomorph z) := by
  classical
  let e : Fin T.numVertices → Fin T.numVertices → ℝ := fun v => Pi.single v 1
  let τ : Fin T.numVertices → I × T.complex.stdRealization → ℝ := fun v z =>
    if v ∈ A then 0 else (z.1 : ℝ) * max 0 (2 * (z.2 : Fin T.numVertices → ℝ) v - 1)
  let R : I × T.complex.stdRealization → Fin T.numVertices → ℝ := fun z =>
    (z.2 : Fin T.numVertices → ℝ) + ∑ v, min 1 (2 * τ v z) • (e v - z.2)
  have hτc : ∀ v, Continuous (τ v) := fun v => by
    have : Continuous fun z : I × T.complex.stdRealization =>
        (z.2 : Fin T.numVertices → ℝ) v :=
      (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd)
    simp only [τ]; split_ifs <;> fun_prop
  have hRc : Continuous R := by simp only [R]; fun_prop
  have hτ0 : ∀ v z, 0 ≤ τ v z := fun v z => by
    simp only [τ]; split_ifs
    exacts [le_rfl, mul_nonneg z.1.2.1 (le_max_left _ _)]
  -- the parts near two vertices are disjoint
  have hsingle : ∀ {v w z}, v ≠ w → τ v z ≠ 0 → τ w z = 0 := fun {v w z} hvw hv => by
    obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 z.2.2
    have hv' : 1 / 2 < (z.2 : Fin T.numVertices → ℝ) v := by
      by_contra h
      refine hv ?_
      simp only [τ]
      rw [max_eq_left (by linarith), mul_zero, ite_self]
    have hw : (z.2 : Fin T.numVertices → ℝ) w ≤ 1 / 2 := by
      have h2 : (z.2 : Fin T.numVertices → ℝ) v + (z.2 : Fin T.numVertices → ℝ) w ≤ 1 := by
        rw [← hz.1.2, ← Finset.sum_pair hvw]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hz.1.1 i
      linarith
    simp only [τ]
    rw [max_eq_left (by linarith), mul_zero, ite_self]
  have hR : ∀ z v, (∀ w, w ≠ v → τ w z = 0) →
      R z = (z.2 : Fin T.numVertices → ℝ) + min 1 (2 * τ v z) • (e v - z.2) := fun z v h => by
    simp only [R]
    rw [Finset.sum_eq_single v (fun w _ hw => by simp [h w hw]) (by simp)]
  have hRmem : ∀ z, R z ∈ T.complex.stdRealization := fun z => by
    by_cases h : ∃ v, τ v z ≠ 0
    · obtain ⟨v, hv⟩ := h
      obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 z.2.2
      have hvs : v ∈ s := mem_of_mem_closedFace_of_ne_zero hz fun h0 => hv (by simp [τ, h0])
      rw [hR z v fun w hw => hsingle (Ne.symm hw) hv]
      exact closedFace_subset_realization T.complex hs ((convex_closedFace s).add_smul_sub_mem hz
        (single_mem_closedFace hvs) ⟨le_min zero_le_one (by have := hτ0 v z; linarith),
          min_le_left _ _⟩)
    · push Not at h
      simp [R, h]
  -- the homotopy on the realisation
  let H : I × T.complex.stdRealization → X := fun z =>
    if h : ∃ v, 1 / 2 < τ v z then (p h.choose).extend (2 * τ h.choose z - 1)
    else g (T.toHomeomorph ⟨R z, hRmem z⟩)
  have hHnone : ∀ z, (∀ v, τ v z ≤ 1 / 2) → H z = g (T.toHomeomorph ⟨R z, hRmem z⟩) :=
    fun z h => dif_neg fun ⟨v, hv⟩ => (h v).not_gt hv
  have hHat : ∀ v z, 1 / 2 ≤ τ v z → H z = (p v).extend (2 * τ v z - 1) := fun v z hv => by
    have huniq : ∀ w, w ≠ v → τ w z = 0 := fun w hw => hsingle (Ne.symm hw) (by linarith)
    by_cases h : ∃ w, 1 / 2 < τ w z
    · have : h.choose = v := by
        by_contra hne
        have := h.choose_spec
        rw [huniq _ hne] at this
        linarith
      simp only [H, dif_pos h]
      generalize h.choose = w at this ⊢
      subst this
      rfl
    · have hv' : τ v z = 1 / 2 := le_antisymm (not_lt.1 fun h' => h ⟨v, h'⟩) hv
      simp only [H, dif_neg h, hv']
      rw [show (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, (p v).extend_zero]
      refine congrArg g (congrArg T.toHomeomorph (Subtype.ext ?_))
      show R z = _
      rw [coe_vertex, hR z v huniq, hv']
      norm_num [e]
  have hHc : Continuous H := by
    let A : Option (Fin T.numVertices) → Set (I × T.complex.stdRealization) := fun o =>
      o.elim {z | ∀ v, τ v z ≤ 1 / 2} fun v => {z | 1 / 2 ≤ τ v z}
    refine (locallyFinite_of_finite A).continuous (eq_univ_of_forall fun z => ?_) (fun o => ?_)
      fun o => ?_
    · by_cases h : ∀ v, τ v z ≤ 1 / 2
      · exact mem_iUnion.2 ⟨none, h⟩
      · push Not at h
        obtain ⟨v, hv⟩ := h
        exact mem_iUnion.2 ⟨some v, hv.le⟩
    · cases o with
      | none => simpa only [A, Option.elim, ofPred_forall] using
          isClosed_iInter fun v => isClosed_le (hτc v) continuous_const
      | some v => exact isClosed_le continuous_const (hτc v)
    · cases o with
      | none =>
        exact (g.continuous.comp (T.toHomeomorph.continuous.comp
          (hRc.subtype_mk hRmem))).continuousOn.congr hHnone
      | some v =>
        exact ((p v).continuous_extend.comp (by fun_prop :
          Continuous fun z => 2 * τ v z - 1)).continuousOn.congr (hHat v)
  have hinv : Continuous fun z : I × M => H (z.1, T.toHomeomorph.symm z.2) :=
    hHc.comp (continuous_fst.prodMk (T.toHomeomorph.symm.continuous.comp continuous_snd))
  let g' : C(M, X) := ⟨fun m => H (1, T.toHomeomorph.symm m),
    hHc.comp (continuous_const.prodMk T.toHomeomorph.symm.continuous)⟩
  let K : g.Homotopy g' :=
    { toFun := fun z => H (z.1, T.toHomeomorph.symm z.2)
      continuous_toFun := hinv
      map_zero_left := fun m => by
        have h0 : ∀ v, τ v (0, T.toHomeomorph.symm m) = 0 := fun v => by simp [τ]
        rw [hHnone _ fun v => by rw [h0]; norm_num]
        refine congrArg g ((congrArg T.toHomeomorph (Subtype.ext ?_)).trans
          (T.toHomeomorph.apply_symm_apply m))
        simp [R, h0]
      map_one_left := fun m => rfl }
  have hfix : ∀ (z : T.complex.stdRealization) (t : I),
      (∀ v, (z : Fin T.numVertices → ℝ) v ≠ 0 → v ∈ A) →
        K (t, T.toHomeomorph z) = g (T.toHomeomorph z) := fun z t hz => by
    show H (t, T.toHomeomorph.symm (T.toHomeomorph z)) = _
    rw [T.toHomeomorph.symm_apply_apply]
    have hτz : ∀ v, τ v (t, z) = 0 := fun v => by
      simp only [τ]
      split_ifs with hv
      · rfl
      · rw [not_not.1 fun h => hv (hz v h), max_eq_left (by norm_num), mul_zero]
    rw [hHnone _ fun v => by rw [hτz]; norm_num]
    refine congrArg g (congrArg T.toHomeomorph (Subtype.ext ?_))
    simp [R, hτz]
  refine ⟨g', K, fun v => ?_, fun z hz t => hfix z t hz⟩
  by_cases hvA : v ∈ A
  · -- a fixed vertex stays
    obtain ⟨h, hp⟩ := hA v hvA
    have hK : ∀ t, K (t, T.vertex v) = g (T.vertex v) := fun t => hfix _ t fun w hw => by
      obtain rfl : w = v := by
        by_contra hne
        exact hw (by simp [vertex_apply, hne])
      exact hvA
    refine ⟨((K.apply_one _).symm.trans (hK 1)).trans h, ?_⟩
    rw [show (K.evalAt (T.vertex v)).cast rfl (((K.apply_one _).symm.trans (hK 1)).trans h).symm =
      (Path.refl (g (T.vertex v))).cast rfl h.symm from Path.ext (funext hK)]
    exact hp.symm
  -- the track of a vertex
  have hτv : ∀ t : I, τ v (t, T.complex.vertex v) = t := fun t => by
    norm_num [τ, vertex_apply, hvA]
  have hval : ∀ t : I, K (t, T.vertex v) = (Path.refl (g (T.vertex v))).trans (p v) t := fun t => by
    show H (t, T.toHomeomorph.symm (T.toHomeomorph (T.complex.vertex v))) = _
    rw [T.toHomeomorph.symm_apply_apply, Path.trans_apply]
    split_ifs with ht
    · have hw : ∀ w, w ≠ v → τ w (t, T.complex.vertex v) = 0 := fun w hw => by
        simp [τ, vertex_apply, hw]
      rw [hHnone _ fun w => ?_]
      · refine congrArg g (congrArg T.toHomeomorph (Subtype.ext ?_))
        show R (t, T.complex.vertex v) = _
        rw [hR _ v hw, coe_vertex]
        simp [e]
      · by_cases h : w = v
        · subst h; rw [hτv]; exact ht
        · rw [hw w h]; norm_num
    · rw [hHat v _ (by rw [hτv]; linarith), hτv, Path.extend_apply _
        (⟨by linarith, by linarith [t.2.2]⟩ : 2 * (t : ℝ) - 1 ∈ I)]
  have hend : g' (T.vertex v) = y v := by
    have h := hval 1
    rw [Path.target] at h
    exact (K.apply_one (T.vertex v)).symm.trans h
  refine ⟨hend, ?_⟩
  rw [show (K.evalAt (T.vertex v)).cast rfl hend.symm = (Path.refl _).trans (p v) from
    Path.ext (funext hval)]
  exact Path.Homotopic.refl_trans _

/-- A map of a triangulated space is homotopic to a map with given values at the vertices, along
tracks homotopic to given paths there. -/
theorem exists_homotopy_drag (g : C(M, X)) {y : Fin T.numVertices → X}
    (p : ∀ v, Path (g (T.vertex v)) (y v)) :
    ∃ (g' : C(M, X)) (H : g.Homotopy g'), ∀ v, ∃ h : g' (T.vertex v) = y v,
      ((H.evalAt (T.vertex v)).cast rfl h.symm).Homotopic (p v) :=
  let ⟨g', H, hH, _⟩ := T.exists_homotopy_drag_fixed g p ∅ fun _ h => h.elim
  ⟨g', H, hH⟩

end TriangulationB

end
