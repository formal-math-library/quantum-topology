import Canon.Lemmas.Links.Proofs.Heegaard.FingerRegion
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne

/-!
# The Euler characteristic of a pointed Heegaard diagram

The regions of a pointed Heegaard diagram are parts of the sphere, so each has Euler characteristic
two less the number of its boundary cycles. We prove the resulting formula for the genus of the
surface: fingers between different boundary cycles of one region change neither side of it, and
lead to a diagram all of whose regions are discs.

## Main results

* `Published.Links.Heegaard.euler_count`: the genus from the numbers of regions, boundary cycles and
  crossings.
-/

noncomputable section

open Set Filter Function
open Canon Canon.Floer.Heegaard CurveSystem CurveFrame FingerChart Nice
open scoped Manifold ContDiff Topology

namespace Published.Links.Heegaard

section Frame

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- The region of a boundary cycle. -/
def cycleRegion : Cycle F → H.Region := Sum.elim
  (Quot.lift (dartRegion F.isTransverse) fun x _ ⟨a, h⟩ => h ▸ (dartRegion_edgeStep a x).symm)
  fun q => (F.exists_sideMem (a := q.1.1.1) (i := q.1.1.2) (u := 0)
    (fun h => F.mem_uncrossed_iff.1 q.1.2 ⟨0, h⟩) q.2).choose

theorem sideMem_sideCycle {a : Bool} {l : Fin m} {u : ℝ} (hu : u ∉ F.times a l) (w : Bool) :
    F.SideMem a l u w (cycleRegion F (sideCycle F a l u hu w)) := by
  by_cases h : (F.times a l).Nonempty
  · obtain ⟨d, hd⟩ := F.exists_onEdge hu h w
    rw [sideCycle_eq_of_onEdge hu hd]
    exact hd.dartRegion
  · rw [sideCycle_of_uncrossed hu h]
    exact F.sideMem_congr (fun x _ hx => h ⟨x, hx⟩) (F.exists_sideMem (a := a) (i := l) (u := 0)
      (fun h' => h ⟨0, h'⟩) w).choose_spec

theorem sideCycle_congr {a : Bool} {l : Fin m} {u u' : ℝ} (h : ∀ x ∈ uIcc u u', x ∉ F.times a l)
    (w : Bool) : sideCycle F a l u (h u left_mem_uIcc) w =
      sideCycle F a l u' (h u' right_mem_uIcc) w := by
  by_cases hne : (F.times a l).Nonempty
  · obtain ⟨d, hd⟩ := F.exists_onEdge (h u left_mem_uIcc) hne w
    rw [sideCycle_eq_of_onEdge _ hd, sideCycle_eq_of_onEdge _ (hd.congr h)]
  · rw [sideCycle_of_uncrossed _ hne, sideCycle_of_uncrossed _ hne]

/-- Each region has a boundary cycle, if there are circles. -/
theorem surjective_cycleRegion [PreconnectedSpace S] (hm : 0 < m) :
    Surjective (cycleRegion F) := by
  intro R
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨⟨z₀, hz₀c⟩, hz₀R⟩ := ConnectedComponents.surjective_coe R
  have hz₀ : z₀ ∈ H.regionSet R := mem_regionSet.2 ⟨hz₀c, hz₀R⟩
  obtain ⟨y, hy, hyR⟩ : ∃ y ∈ closure (H.regionSet R), y ∉ H.regionSet R := by
    by_contra! hsub
    have huniv := IsClopen.eq_univ ⟨isClosed_of_closure_subset hsub,
      isOpen_regionSet F.isOpen_complement R⟩ ⟨z₀, hz₀⟩
    exact ((mem_complement_iff true).1 (regionSet_subset_complement R
      (huniv ▸ mem_univ (F.core true ⟨0, hm⟩ 0)))).1 (F.core_mem_circleUnion true _ 0)
  have hyc : y ∉ H.complement := fun h => hyR (F.mem_regionSet_of_mem_closure h hy)
  obtain ⟨a, ha⟩ := exists_circleUnion_of_notMem_complement hyc
  obtain ⟨i, u, v, hu, hv⟩ := F.exists_sideMem_of_closure hy ha
  exact ⟨sideCycle F a i u hu v, F.sideMem_unique (sideMem_sideCycle F hu v) hv⟩

/-- Unless every circle is crossed and each region has one boundary cycle, some region has sides of
a beta circle and of an alpha circle on different boundary cycles. -/
theorem exists_two_cycles [PreconnectedSpace S] [Finite H.Region]
    (h : H.uncrossed.Nonempty ∨ ¬Injective (cycleRegion F)) :
    ∃ (i j : Fin m) (u u' : ℝ) (v v' : Bool) (hu : u ∉ F.times false i)
      (hu' : u' ∉ F.times true j),
      cycleRegion F (sideCycle F false i u hu v) = cycleRegion F (sideCycle F true j u' hu' v') ∧
        sideCycle F false i u hu v ≠ sideCycle F true j u' hu' v' := by
  by_cases hunc : H.uncrossed.Nonempty
  · obtain ⟨⟨a, j₀⟩, hj₀⟩ := hunc
    obtain ⟨j, u, v, R, hj, hv, i, u', v', hu', hv'⟩ :=
      F.exists_uncrossed_sideMem (F.mem_uncrossed_iff.1 hj₀)
    have hu : u ∉ F.times a j := fun h => hj ⟨u, h⟩
    have hR := F.sideMem_unique (sideMem_sideCycle F hu v) hv
    have hR' := F.sideMem_unique (sideMem_sideCycle F hu' v') hv'
    have hne : sideCycle F a j u hu v ≠ sideCycle F (!a) i u' hu' v' := by
      rw [sideCycle_of_uncrossed hu hj]
      by_cases hi : (F.times (!a) i).Nonempty
      · obtain ⟨d, hd⟩ := F.exists_onEdge hu' hi v'
        rw [sideCycle_eq_of_onEdge hu' hd]
        simp
      · rw [sideCycle_of_uncrossed hu' hi]
        simp
    cases a
    · exact ⟨j, i, u, u', v, v', hu, hu', hR.trans hR'.symm, hne⟩
    · exact ⟨i, j, u', u, v', v, hu', hu, hR'.trans hR.symm, hne.symm⟩
  · have hne : ∀ a i, (F.times a i).Nonempty := fun a i => by
      by_contra h'
      exact hunc ⟨(a, i), F.mem_uncrossed_iff.2 h'⟩
    obtain ⟨x, y, hxy, hne'⟩ : ∃ x y, cycleRegion F x = cycleRegion F y ∧ x ≠ y := by
      have := h.resolve_left hunc
      simp only [Injective] at this
      push Not at this
      exact this
    have key : ∀ (b : Bool) (x : Cycle F), ∃ i u v, ∃ hu : u ∉ F.times b i,
        sideCycle F b i u hu v = x := by
      intro b x
      rcases x with x | q
      swap
      · exact absurd ⟨_, q.1.2⟩ hunc
      obtain ⟨d, rfl⟩ := Quot.exists_rep x
      obtain ⟨i, t, σ, v, hd⟩ := F.exists_dartAt b d
      obtain ⟨w, hw, hpos⟩ := (((tendsto_sgn_mul σ).eventually hd.eventually_onEdge).and
        (eventually_sgn_mul_pos σ)).exists
      exact ⟨i, _, v, (hw hpos).1, sideCycle_eq_of_onEdge _ (hw hpos)⟩
    obtain ⟨i, u, v, hu, rfl⟩ := key false x
    obtain ⟨j, u', v', hu', rfl⟩ := key true y
    exact ⟨i, j, u, u', v, v', hu, hu', hxy, hne'⟩

end Frame

attribute [local instance] Canon.Floer.Heegaard.PointedHeegaardDiagram.topologicalSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.compactSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.t2Space
  Canon.Floer.Heegaard.PointedHeegaardDiagram.chartedSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.isManifold

/-- A finger between two boundary cycles of a region of a diagram gives a diagram with two more
crossings, one more region and as many boundary cycles. -/
theorem exists_finger (D : Canon.Floer.Heegaard.PointedHeegaardDiagram)
    (F : D.curves.CurveFrame D.orientation)
    (h : D.curves.uncrossed.Nonempty ∨ ¬Injective (cycleRegion F)) :
    ∃ (D' : Canon.Floer.Heegaard.PointedHeegaardDiagram) (F' : D'.curves.CurveFrame D'.orientation),
      D'.genus = D.genus ∧ D'.numBasepoints = D.numBasepoints ∧
      Nat.card D'.curves.Region = Nat.card D.curves.Region + 1 ∧
      Nat.card (Cycle F') = Nat.card (Cycle F) ∧
      Nat.card D'.curves.crossings = Nat.card D.curves.crossings + 2 := by
  have : ConnectedSpace D.surface := D.isSurfaceOfGenus.connectedSpace
  obtain ⟨i, j, u, u', v, v', hu, hu', hR, hne⟩ := exists_two_cycles F h
  obtain ⟨c, u₁, u₂, -, h₁, h₂, h0, h1, hn, hn'⟩ := F.exists_fingerChart hu hu'
    (sideMem_sideCycle F hu v) (hR ▸ sideMem_sideCycle F hu' v') D.base_mem_complement
  obtain ⟨d, D', -, ⟨hα, hβ, hαd, hβd, ht, hw, hwα, hwβ, hD⟩, -, hf, -⟩ := D.exists_fingerMove c
  obtain ⟨F₀⟩ := exists_frame ht hα hβ hαd hβd
  obtain ⟨FF⟩ := hf.nonempty_fingerFrame F F₀ h0 h1 hn hn'
  have hdis : sideCycle F false i u₁ (h₁ _ right_mem_uIcc) v ≠
      sideCycle F true j u₂ (h₂ _ right_mem_uIcc) v' := by
    rwa [← sideCycle_congr F h₁, ← sideCycle_congr F h₂]
  have slice : ∀ e : Fin (D.genus + D.numBasepoints - 1) → Set D.surface,
      (∀ i, ∃ f : Circle → D.surface,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = e i) →
      ∀ i, IsSliceCircle (e i) := fun e he i => by
    obtain ⟨f, hf, hr⟩ := he i
    exact hr ▸ isSliceCircle_range hf
  have hfin : Finite d.Region := finite_region (slice _ hα) (slice _ hβ) ht hαd hβd
  refine ⟨D', ?_⟩
  subst hD
  refine ⟨FF.frame, rfl, rfl, card_region_finger FF hf _ _ hdis, card_cycle_finger FF _ _ hdis, ?_⟩
  have := F.finite_crossings.to_subtype
  have h := Nat.card_eq_of_bijective _ FF.bijective
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 4),
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_fin, Fintype.card_bool] at h
  show Nat.card d.crossings = _
  omega

/-- In a pointed Heegaard diagram twice the number of regions, less the numbers of their boundary
cycles and of the crossings, is the Euler characteristic of the surface. -/
theorem euler_count (D : Canon.Floer.Heegaard.PointedHeegaardDiagram)
    (F : D.curves.CurveFrame D.orientation) :
    2 * (Nat.card D.curves.Region : ℤ) - Nat.card (Cycle F) - Nat.card D.curves.crossings =
      2 - 2 * (D.genus : ℤ) := by
  by_cases hm : 0 < D.genus + D.numBasepoints - 1
  swap
  · -- a sphere without circles
    have : ConnectedSpace D.surface := D.isSurfaceOfGenus.connectedSpace
    have hpos := D.numBasepoints_pos
    have hemp : IsEmpty (Fin (D.genus + D.numBasepoints - 1)) := ⟨fun i => by have := i.2; omega⟩
    have hcompl : D.curves.complement = univ := by
      simp [complement, alphaUnion, betaUnion]
    have hcr : IsEmpty D.curves.crossings := ⟨fun p => by
      obtain ⟨i, -⟩ := mem_iUnion.1 p.2.1
      exact hemp.elim i⟩
    have : IsEmpty (Cycle F) := ⟨fun x => by
      rcases x with x | q
      · obtain ⟨d, -⟩ := Quot.exists_rep x
        exact hcr.elim d.1
      · exact hemp.elim q.1.1.2⟩
    have hR : Nat.card D.curves.Region = 1 := by
      have : PreconnectedSpace D.curves.complement :=
        Subtype.preconnectedSpace (hcompl ▸ isPreconnected_univ)
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨inferInstance, ⟨ConnectedComponents.mk ⟨_, D.base_mem_complement ⟨0, hpos⟩⟩⟩⟩
    rw [hR, Nat.card_of_isEmpty, Nat.card_of_isEmpty]
    omega
  have hcount : ∀ (D : Canon.Floer.Heegaard.PointedHeegaardDiagram)
      (F : D.curves.CurveFrame D.orientation), 0 < D.genus + D.numBasepoints - 1 →
        Nat.card D.curves.Region ≤ Nat.card (Cycle F) := by
    intro D F hm
    have : ConnectedSpace D.surface := D.isSurfaceOfGenus.connectedSpace
    have := F.finite_faces
    exact Nat.card_le_card_of_surjective _ (surjective_cycleRegion F hm)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (hcount D F hm)
  induction n using Nat.strong_induction_on generalizing D with
  | _ n ih =>
  by_cases h : D.curves.uncrossed.Nonempty ∨ ¬Injective (cycleRegion F)
  · obtain ⟨D', F', h1, h2, h3, h4, h5⟩ := exists_finger D F h
    have hm' : 0 < D'.genus + D'.numBasepoints - 1 := by omega
    have := hcount D' F' hm'
    have := ih (n - 1) (by omega) D' F' hm' (by omega)
    omega
  · push Not at h
    have hne : ∀ a i, (F.times a i).Nonempty := fun a i => by
      by_contra h'
      exact (Set.eq_empty_iff_forall_notMem.1 h.1) (a, i) (F.mem_uncrossed_iff.2 h')
    have : ConnectedSpace D.surface := D.isSurfaceOfGenus.connectedSpace
    have hcard := Nat.card_eq_of_bijective _ ⟨h.2, surjective_cycleRegion F hm⟩
    have := D.numBasepoints_pos
    have := F.card_region_sub_card_crossings D.isSurfaceOfGenus (fun R =>
      nonempty_homeomorph_ball_of_sameFace (F := F) D.isSurfaceOfGenus (by omega) hm
        (fun z hz => (D.existsUnique_base_alpha z hz).exists) hne fun d d' hd hd' =>
          Quot.eqvGen_exact (Sum.inl_injective (h.2 (a₁ := .inl (Quot.mk _ d))
            (a₂ := .inl (Quot.mk _ d')) (hd.trans hd'.symm)))) hne
    rw [hcard]
    linarith

end Published.Links.Heegaard

end
