/-
Crossings are symmetric, and functions which are constant along the collars are functions on the new
manifold.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing

/-!
# The new manifold of a crossing

Cutting along the new collars and gluing crosswise gives back the old manifold.  A function which
does not depend on the distance near the middles, and is there the same function for both copies of
the surface, is a smooth function on the new manifold.

## Main results

* `FurtherProofs.InstantonKnot.Join.IsCrossing.symm`: a crossing can be undone.
* `FurtherProofs.InstantonKnot.Join.IsCrossing.dense_compl_middle`: almost all of the new manifold
  lies off the middles.
* `FurtherProofs.InstantonKnot.Join.IsCrossing.contMDiff_comp_symm`: functions on the new
  manifold.
-/

open scoped Manifold ContDiff Topology
open Set Topology Manifold
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {S Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}

namespace IsCrossing

/-- The inverse bijection is a local diffeomorphism off the new middles. -/
theorem isLocalDiffeomorphAt_symm (h : IsCrossing oS o o' u v Ψ) {z : Y'}
    (hz : z ∉ range fun p => v (p, 0)) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ.symm z := by
  have h1 := Manifold.isLocalDiffeomorphAt_of_comp_right (K := 𝓡 3) (ψ := Ψ.symm)
    (h.isLocalDiffeomorphAt (Ψ.symm z) ((h.isReglued.symm.apply_mem_iff z).not.2 hz))
    (by rw [Ψ.symm_comp_self]; exact (Diffeomorph.refl (𝓡 3) Y ∞).isLocalDiffeomorph _)
  rwa [Ψ.apply_symm_apply] at h1

/-- The middle is the set of the points at distance zero. -/
theorem notMem_range (h : IsCrossing oS o o' u v Ψ) {p : S ⊕ S} {x : ℝ} (hx : x ≠ 0) :
    u (p, x) ∉ range fun p => u (p, 0) := by
  rintro ⟨q, hq⟩
  exact hx (congrArg Prod.snd (h.isReglued.isOpenEmbedding_source.injective hq)).symm

/-- The complement of the new middles is dense. -/
theorem dense_compl_middle (h : IsCrossing oS o o' u v Ψ) : Dense (range fun p => v (p, 0))ᶜ :=
  fun y => by
    by_cases hy : y ∈ range fun p => v (p, 0)
    · obtain ⟨p, rfl⟩ := hy
      have hv := h.isReglued.isOpenEmbedding_target
      refine mem_closure_of_tendsto (f := fun x => v (p, x)) (b := 𝓝[>] (0 : ℝ))
        (((hv.continuous.comp (by fun_prop)).tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rintro ⟨p', e⟩
      exact (ne_of_gt hx) (congrArg Prod.snd (hv.injective e)).symm
    · exact subset_closure hy

/-- The new collars keep the orientation. -/
private theorem preserves_target (h : IsCrossing oS o o' u v Ψ) {e e' : S → S ⊕ S}
    (he : ∀ s, (e' s).swap = e s)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : S × ℝ => u (e p.1, p.2))
    (hu' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : S × ℝ => u (e' p.1, p.2))
    (hv : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : S × ℝ => v (e p.1, p.2))
    (ho : (oS.prod realLine).Preserves o fun p : S × ℝ => u (e p.1, p.2))
    (ho' : (oS.prod realLine).Preserves o fun p : S × ℝ => u (e' p.1, p.2)) :
    (oS.prod realLine).Preserves o' fun p : S × ℝ => v (e p.1, p.2) := by
  have key : ∀ p : S × ℝ, p.2 ≠ 0 →
      (oS.prod realLine).PreservesAt o' (fun p : S × ℝ => v (e p.1, p.2)) p := fun p hp => by
    have hΨ {q : S ⊕ S} := h.notMem_range (p := q) hp
    rcases hp.lt_or_gt with hp | hp
    · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        (Manifold.Orientation.PreservesAt.comp (g := Ψ) (h.preservesAt _ hΨ) (ho p)
          ((h.isLocalDiffeomorphAt _ hΨ).mdifferentiableAt (by simp))
          ((hu p).mdifferentiableAt (by simp))) ?_
      filter_upwards [continuous_snd.continuousAt.eventually_lt_const hp] with q hq
      exact h.isReglued.apply_of_nonpos _ _ hq.le
    · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        (Manifold.Orientation.PreservesAt.comp (g := Ψ) (h.preservesAt _ hΨ) (ho' p)
          ((h.isLocalDiffeomorphAt _ hΨ).mdifferentiableAt (by simp))
          ((hu' p).mdifferentiableAt (by simp))) ?_
      filter_upwards [continuous_snd.continuousAt.eventually_const_lt hp] with q hq
      exact (h.isReglued.apply_of_pos _ _ hq).trans (congrArg (fun s => v (s, q.2)) (he q.1))
  intro p
  refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (hv p) (closure_mono key ?_)
  have h1 : Dense {p : S × ℝ | p.2 ≠ 0} := by
    convert (dense_univ (X := S)).prod (dense_compl_singleton (0 : ℝ)) using 1
    ext p
    simp
  exact h1 p

/-- A crossing can be undone. -/
theorem symm (h : IsCrossing oS o o' u v Ψ) : IsCrossing oS o' o v u Ψ.symm where
  isReglued := h.isReglued.symm
  source_inl := h.target_inl
  source_inr := h.target_inr
  target_inl := h.source_inl
  target_inr := h.source_inr
  isLocalDiffeomorphAt _ hz := h.isLocalDiffeomorphAt_symm hz
  preserves_inl := h.preserves_target (fun _ => rfl) h.source_inl h.source_inr h.target_inl
    h.preserves_inl h.preserves_inr
  preserves_inr := h.preserves_target (fun _ => rfl) h.source_inr h.source_inl h.target_inr
    h.preserves_inr h.preserves_inl
  preservesAt z hz := by
    have hz' := (h.isReglued.symm.apply_mem_iff z).not.2 hz
    have h1 := Manifold.Orientation.PreservesAt.of_comp_right (o'' := o) (ψ := Ψ.symm)
      (h.preservesAt _ hz') (by rw [Ψ.symm_comp_self]; exact o.preservesAt_id _)
      (by
        rw [Ψ.apply_symm_apply]
        exact (h.isLocalDiffeomorphAt_symm hz).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphAt _ hz').mdifferentiableAt (by simp))
    rwa [Ψ.apply_symm_apply] at h1

/-- Functions which are constant along the collars are functions on the new manifold. -/
theorem contMDiff_comp_symm (h : IsCrossing oS o o' u v Ψ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Y → V} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g)
    {p : S → V} {c : ℝ} (hc : 0 < c)
    (hp : ∀ s x, |x| ≤ c → g (u (.inl s, x)) = p s ∧ g (u (.inr s, x)) = p s) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (g ∘ Ψ.symm) ∧
      ∀ s x, |x| ≤ c → g (Ψ.symm (v (.inl s, x))) = p s ∧ g (Ψ.symm (v (.inr s, x))) = p s := by
  have h1 : ∀ s x, |x| ≤ c → g (Ψ.symm (v (.inl s, x))) = p s ∧ g (Ψ.symm (v (.inr s, x))) = p s :=
    fun s x hx => by
      rcases le_or_gt x 0 with h0 | h0
      · rw [h.isReglued.symm.apply_of_nonpos _ _ h0, h.isReglued.symm.apply_of_nonpos _ _ h0]
        exact hp s x hx
      · rw [h.isReglued.symm.apply_of_pos _ _ h0, h.isReglued.symm.apply_of_pos _ _ h0]
        exact (hp s x hx).symm
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ p := by
    have h3 : p = fun s => g (u (.inl s, 0)) := funext fun s =>
      (hp s 0 (by rw [abs_zero]; exact hc.le)).1.symm
    rw [h3]
    exact hg.comp (h.source_inl.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  have key : ∀ e : S → S ⊕ S, (∀ s x, |x| ≤ c → g (Ψ.symm (v (e s, x))) = p s) →
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : S × ℝ => v (e p.1, p.2)) →
      ∀ s, ContMDiffAt (𝓡 3) 𝓘(ℝ, V) ∞ (g ∘ Ψ.symm) (v (e s, 0)) := fun e he hv s => by
    have hq := hv (s, 0)
    have h3 : hq.localInverse (v (e s, 0)) = (s, 0) :=
      hq.localInverse_left_inv hq.localInverse_mem_target
    refine ((h2.comp contMDiff_fst).contMDiffAt.comp _
      hq.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    have h4 : ∀ᶠ z in 𝓝 (v (e s, 0)), |(hq.localInverse z).2| < c :=
      hq.localInverse_contMDiffAt.continuousAt.snd.abs.eventually_lt_const
        (by simpa only [h3, abs_zero] using hc)
    filter_upwards [hq.localInverse_eventuallyEq_right, h4] with z hz hz'
    exact (congrArg (fun z => g (Ψ.symm z)) hz).symm.trans (he _ _ hz'.le)
  refine ⟨fun z => ?_, h1⟩
  by_cases hz : z ∈ range fun p => v (p, 0)
  · obtain ⟨s | s, rfl⟩ := hz
    · exact key _ (fun s x hx => (h1 s x hx).1) h.target_inl s
    · exact key _ (fun s x hx => (h1 s x hx).2) h.target_inr s
  · exact hg.contMDiffAt.comp z (h.isLocalDiffeomorphAt_symm hz).contMDiffAt

end IsCrossing

end FurtherProofs.InstantonKnot.Join
