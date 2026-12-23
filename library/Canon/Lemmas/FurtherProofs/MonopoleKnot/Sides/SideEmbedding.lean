/-
Two embeddings of a compact manifold with boundary differ by an embedding of an open set.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.EmbeddedExtension

/-!
# Extension of embeddings of sides

A compact manifold with boundary is embedded in two manifolds of its dimension without boundary, of
which the second is closed.  Then some embedding of an open set of the first manifold in the second
carries the first embedding to the second one.

## Main results

* `MonopoleKnot.Sides.exists_embedding_comp_eq`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

variable {n : ℕ} [NeZero n] {M X N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  [T2Space X] [SigmaCompactSpace X] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {e : M → X} {f : M → N}

/-- **Two embeddings** of a compact manifold with boundary in manifolds of its dimension differ by
an embedding of an open set. -/
theorem exists_embedding_comp_eq [Nonempty N] (he : ContMDiff (𝓡∂ n) (𝓡 n) ∞ e) (hei : Injective e)
    (hed : ∀ x, Injective (mfderiv (𝓡∂ n) (𝓡 n) e x)) (hf : ContMDiff (𝓡∂ n) (𝓡 n) ∞ f)
    (hfi : Injective f) (hfd : ∀ x, Injective (mfderiv (𝓡∂ n) (𝓡 n) f x)) :
    ∃ (W : Set X) (j : X → N), IsOpen W ∧ range e ⊆ W ∧ InjOn j W ∧
      (∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j x) ∧ ∀ m, j (e m) = f m := by
  obtain ⟨m, ι, U, r, hι, hU, hr, hιU, hrι⟩ := Manifold.exists_smooth_retraction (n := n) (M := N)
  have hσ : ∀ i : Fin m, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ fun x => ι (f x) i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.contMDiff.comp (hι.comp hf)
  choose s hs hse using fun i => PropertyP.exists_contMDiff_apply_eq (by simp) he hei hed (hσ i)
  let t : X → EuclideanSpace ℝ (Fin m) := fun x => WithLp.toLp 2 fun i => s i x
  have ht : ContMDiff (𝓡 n) (𝓡 m) ∞ t :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m => ℝ).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.2 hs)
  have hte : ∀ x, t (e x) = ι (f x) := fun x => by
    ext i
    exact hse i x
  have htU : IsOpen (t ⁻¹' U) := hU.preimage ht.continuous
  have hj : ∀ x ∈ t ⁻¹' U, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (r ∘ t) x := fun x hx =>
    (hr.contMDiffAt (hU.mem_nhds hx)).comp x (ht x)
  have hje : ∀ x, r (t (e x)) = f x := fun x => by rw [hte, hrι]
  have heU : ∀ x, e x ∈ t ⁻¹' U := fun x => by
    rw [mem_preimage, hte]
    exact hιU _
  -- the map is a local diffeomorphism along the image
  have hi : ∀ {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}, Injective L →
      Surjective L := fun {L} h => LinearMap.surjective_of_injective (f := L.toLinearMap) h
  have hsurj : ∀ x, Surjective (mfderiv (𝓡∂ n) (𝓡 n) e x) := fun x => hi (hed x)
  have hd : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 n) (r ∘ t) (e x)) := fun x => by
    have h1 := mfderiv_comp x ((hj _ (heU x)).mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp) (x := x))
    rw [show (r ∘ t) ∘ e = f from funext hje] at h1
    have h2 := hfd x
    rw [h1] at h2
    exact fun v w h => by
      obtain ⟨v, rfl⟩ := hsurj x v
      obtain ⟨w, rfl⟩ := hsurj x w
      exact congrArg _ (h2 h)
  have hl : ∀ x, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (r ∘ t) (e x) := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (eventually_of_mem (htU.mem_nhds (heU x)) hj)
      ⟨hd x, hi (hd x)⟩
  have hlo : IsOpen {x | IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (r ∘ t) x} :=
    isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, hΦ⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨V, hV, heV, hVi⟩ := InjOn.exists_isOpen_superset (f := r ∘ t) (s := range e) (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
      exact congrArg e (hfi ((hje x).symm.trans (h.trans (hje y))))) (isCompact_range he.continuous)
    (by rintro _ ⟨x, rfl⟩; exact (hl x).contMDiffAt.continuousAt)
    (by rintro _ ⟨x, rfl⟩; exact (hl x).exists_injOn)
  exact ⟨V ∩ {x | IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (r ∘ t) x}, r ∘ t, hV.inter hlo,
    range_subset_iff.2 fun x => ⟨heV (mem_range_self x), hl x⟩, hVi.mono inter_subset_left,
    fun x hx => hx.2, hje⟩

end FurtherProofs.MonopoleKnot.Sides
