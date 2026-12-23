/-
Nested neighbourhoods with primitives for fine triangulations.
-/
import Canon.Lemmas.Gauge.TorsionExistence.Primitives
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Nested neighbourhoods of small sets

Let every neighbourhood of a point of a compact metric space contain an open good neighbourhood.
For every `K` there is a `δ > 0` such that sets inside balls of radius `δ` have good
neighbourhoods in `K + 1` levels, each level contained in the previous one in the strong sense
that a set of one level lies in the previous set of every set of its own level that it meets.
For a triangulation whose vertex stars lie in such balls the intersections over the vertices of a
face are then neighbourhoods of the open stars in which closed forms have primitives with the
loss of one level, and the stars lie in domains of frames.

## Main results

* `Gauge.exists_pos_forall_nested`: the nested neighbourhoods.
* `Gauge.HasLocalFrames.exists_pos_hasNestedPrimitives`: primitives for fine triangulations.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set Metric IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

/-- Small sets in a compact metric space with arbitrarily small good open sets have `K + 1`
levels of good neighbourhoods: a set of the next level lies in the set of the present level of
every set whose neighbourhood of the next level it meets. -/
theorem exists_pos_forall_nested {X : Type*} [MetricSpace X] [CompactSpace X] {Good : Set X → Prop}
    (hGood : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ Good V) (K : ℕ) :
    ∃ δ > 0, ∀ {ι : Type} (S : ι → Set X), (∀ v, ∃ x, S v ⊆ ball x δ) →
      ∃ W : ℕ → ι → Set X, (∀ j ≤ K, ∀ v, IsOpen (W j v) ∧ Good (W j v) ∧ S v ⊆ W j v) ∧
        ∀ j < K, ∀ v w, (W (j + 1) v ∩ W (j + 1) w).Nonempty → W (j + 1) v ⊆ W j w := by
  have hcover : ∀ (P : Set X → Prop), (∀ x : X, ∃ V, IsOpen V ∧ x ∈ V ∧ P V) →
      ∃ δ > 0, ∀ x : X, ∃ V, IsOpen V ∧ P V ∧ ball x δ ⊆ V := by
    intro P hP
    choose V hVo hxV hPV using hP
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := X)) hVo
      fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
    refine ⟨δ, hδ, fun x => ?_⟩
    obtain ⟨i, hi⟩ := hball x (mem_univ x)
    exact ⟨V i, hVo i, hPV i, hi⟩
  induction K with
  | zero =>
    obtain ⟨δ, hδ, hball⟩ := hcover Good fun x => by
      obtain ⟨V, h1, h2, -, h4⟩ := hGood x univ Filter.univ_mem
      exact ⟨V, h1, h2, h4⟩
    refine ⟨δ, hδ, fun S hS => ?_⟩
    choose x hx using hS
    choose V hV using fun v => hball (x v)
    exact ⟨fun _ => V, fun _ _ v => ⟨(hV v).1, (hV v).2.1, (hx v).trans (hV v).2.2⟩,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ K ih =>
    obtain ⟨δ, hδ, hK⟩ := ih
    obtain ⟨δ', hδ', hball⟩ := hcover (fun V => Good V ∧ ∃ c, V ⊆ ball c (δ / 3)) fun x => by
      obtain ⟨V, h1, h2, h3, h4⟩ := hGood x _ (ball_mem_nhds x (by linarith : 0 < δ / 3))
      exact ⟨V, h1, h2, h4, x, h3⟩
    refine ⟨δ', hδ', fun {ι} S hS => ?_⟩
    choose x hx using hS
    choose V hV using fun v => hball (x v)
    choose c hc using fun v => (hV v).2.1.2
    have hclose : ∀ v w, (V v ∩ V w).Nonempty → V v ⊆ ball (c w) δ := by
      rintro v w ⟨z, hzv, hzw⟩ y hy
      have h1 : dist y (c v) < δ / 3 := hc v hy
      have h2 : dist z (c v) < δ / 3 := hc v hzv
      have h3 : dist z (c w) < δ / 3 := hc w hzw
      have h4 := dist_triangle y (c v) z
      have h5 := dist_triangle y z (c w)
      rw [dist_comm (c v) z] at h4
      exact mem_ball.2 (by linarith)
    obtain ⟨W, hW, hWn⟩ := hK (fun w => ⋃ v, ⋃ _ : (V v ∩ V w).Nonempty, V v) fun w =>
      ⟨c w, iUnion₂_subset fun v hv => hclose v w hv⟩
    have hSW : ∀ j ≤ K, ∀ v, S v ⊆ W j v := fun j hj v y hy =>
      (hW j hj v).2.2 (mem_iUnion₂.2 ⟨v, ⟨y, (hV v).2.2 (hx v hy), (hV v).2.2 (hx v hy)⟩,
        (hV v).2.2 (hx v hy)⟩)
    refine ⟨fun j => if j ≤ K then W j else V, fun j _ v => ?_, fun j hj v w hvw => ?_⟩
    · by_cases h : j ≤ K
      · simp only [if_pos h]
        exact ⟨(hW j h v).1, (hW j h v).2.1, hSW j h v⟩
      · simp only [if_neg h]
        exact ⟨(hV v).1, (hV v).2.1.1, (hx v).trans (hV v).2.2⟩
    · by_cases h : j + 1 ≤ K
      · simp only [if_pos h] at hvw ⊢
        rw [if_pos (by omega : j ≤ K)]
        exact hWn j (by omega) v w hvw
      · simp only [if_neg h] at hvw ⊢
        rw [if_pos (by omega : j ≤ K)]
        exact (subset_iUnion₂ (s := fun v _ => V v) v hvw).trans
          (hW j (by omega) w).2.2

section Gauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}

/-- **Primitives for fine triangulations.**  With local frames there is for every number of
steps a `δ > 0` such that a triangulation whose vertex stars lie in balls of radius `δ` has
nested neighbourhoods with primitives, and its open stars lie in domains of frames. -/
theorem HasLocalFrames.exists_pos_hasNestedPrimitives (hA : HasLocalFrames A B r) (K : ℕ) :
    ∃ δ > 0, ∀ T : TriangulationB M, (∀ v, ∃ x, openStarB T {v} ⊆ ball x δ) →
      (∃ W, HasNestedPrimitives A T W K) ∧
      ∀ s ∈ faces T, ∃ U : Set M, IsOpen U ∧ openStarB T s ⊆ U ∧
        ∃ e : Fin r → M → 𝔸, IsParallelFrameOn A B U e := by
  obtain ⟨δ, hδ, hnest⟩ := exists_pos_forall_nested
    (Good := fun V => IsPrimitiveSet A V ∧ ∃ e : Fin r → M → 𝔸, IsParallelFrameOn A B V e)
    (fun x U hU => by
      obtain ⟨U', hU'o, hxU', e, he⟩ := hA x
      obtain ⟨V, h1, h2, h3, h4⟩ :=
        hA.exists_isPrimitiveSet (Filter.inter_mem hU (hU'o.mem_nhds hxU'))
      exact ⟨V, h1, h2, h3.trans inter_subset_left, h4, e,
        he.mono (h3.trans inter_subset_right)⟩) K
  refine ⟨δ, hδ, fun T hT => ?_⟩
  obtain ⟨W, hW, hWn⟩ := hnest (fun v => openStarB T {v}) hT
  have hst : ∀ j s, ∀ v ∈ s, openStarB T s ⊆ W (min j K) v := fun j s v hv =>
    (openStar_anti T (Finset.singleton_subset_iff.2 hv)).trans
      (hW _ (min_le_right j K) v).2.2
  refine ⟨⟨fun j s => ⋂ v ∈ s, W (min j K) v,
    ⟨fun j s => isOpen_biInter_finset fun v _ => (hW _ (min_le_right j K) v).1,
      fun j s => subset_iInter₂ fun v hv => hst j s v hv,
      fun j s t hst' => biInter_subset_biInter_left fun v hv => hst' hv,
      fun j s x hx => mem_iInter₂.2 fun v hv => ?_, fun p j hj s hs η hη hd => ?_⟩⟩,
    fun s hs => ?_⟩
  · rcases lt_or_ge j K with hj | hj
    · have h1 := mem_iInter₂.1 hx v hv
      rw [min_eq_left (by omega : j + 1 ≤ K)] at h1
      rw [min_eq_left hj.le]
      exact hWn j hj v v ⟨x, h1, h1⟩ h1
    · rw [min_eq_right hj]
      simpa [min_eq_right (by omega : K ≤ j + 1)] using mem_iInter₂.1 hx v hv
  · obtain ⟨v₀, hv₀⟩ := T.nonempty_of_mem s (mem_faces.1 hs)
    obtain ⟨z, hz⟩ := openStar_nonempty T hs
    have hsub : W (j + 1) v₀ ⊆ ⋂ v ∈ s, W (min j K) v := subset_iInter₂ fun v hv => by
      rw [min_eq_left hj.le]
      refine hWn j hj v₀ v ⟨z, ?_, ?_⟩
      · simpa [min_eq_left (by omega : j + 1 ≤ K)] using hst (j + 1) s v₀ hv₀ hz
      · simpa [min_eq_left (by omega : j + 1 ≤ K)] using hst (j + 1) s v hv hz
    obtain ⟨θ, hθ, hθd⟩ := (hW (j + 1) (by omega) v₀).2.1.1 p η (hη.mono hsub)
      fun x hx => hd x (hsub hx)
    have hsub' : ⋂ v ∈ s, W (min (j + 1) K) v ⊆ W (j + 1) v₀ := fun x hx => by
      simpa [min_eq_left (by omega : j + 1 ≤ K)] using mem_iInter₂.1 hx v₀ hv₀
    exact ⟨θ, hθ.mono hsub', fun x hx => hθd x (hsub' hx)⟩
  · obtain ⟨v₀, hv₀⟩ := T.nonempty_of_mem s (mem_faces.1 hs)
    exact ⟨W 0 v₀, (hW 0 (Nat.zero_le K) v₀).1, by simpa using hst 0 s v₀ hv₀,
      (hW 0 (Nat.zero_le K) v₀).2.1.2⟩

end Gauge

end Gauge
