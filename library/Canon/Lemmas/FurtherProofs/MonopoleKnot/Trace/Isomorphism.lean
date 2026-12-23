/-
Bordisms which are parts of a four-manifold are determined by the parts.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Parts
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Bordisms in four-manifolds

A bordism which is a part of an oriented four-manifold is determined, up to diffeomorphisms which
are the identity far out on the ends, by the part and its ends.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsEmbedded.isDiffeomorphism`: the bordism is unique.
* `FurtherProofs.MonopoleKnot.Bordism.IsEmbedded.trans`: larger manifolds.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism.IsEmbedded

open InstantonKnot

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {m n : ℕ} {Y : Fin m → FramedSlice}
  {Y' : Fin n → FramedSlice} {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {U : Set M}
  {e : ∀ i, ℝ × (Y i).Slice → M} {e' : ∀ i, ℝ × (Y' i).Slice → M} {X X' : Bordism Y Y'}
  {a : OpenPartialHomeomorph X.Space M} {a' : OpenPartialHomeomorph X'.Space M}

/-- **The bordism is determined** by the part of the manifold and the ends far out. -/
theorem isDiffeomorphism {f : ∀ i, ℝ × (Y i).Slice → M} {f' : ∀ i, ℝ × (Y' i).Slice → M}
    (h : X.IsEmbedded T U e e' a) (h' : X'.IsEmbedded T U f f' a')
    (hf : ∀ i, ∃ r, 0 ≤ r ∧ ∀ p, p.1 < -r → e i p = f i p)
    (hf' : ∀ i, ∃ r, 0 ≤ r ∧ ∀ p, r < p.1 → e' i p = f' i p) :
    X.IsDiffeomorphism X' (a.trans a'.symm) := by
  have hx (x : X.Space) : x ∈ a.source := h.source_eq ▸ mem_univ x
  have hx' (x : X'.Space) : x ∈ a'.source := h'.source_eq ▸ mem_univ x
  have hU : a.target = a'.target := h.target_eq.trans h'.target_eq.symm
  refine ⟨h.toIsPositive.trans h'.toIsPositive.symm,
    eq_univ_of_forall fun x => ⟨hx x, hU.subset (a.map_source (hx x))⟩,
    eq_univ_of_forall fun x => ⟨hx' x, hU.superset (a'.map_source (hx' x))⟩, fun i => ?_,
    fun i => ?_⟩
  · obtain ⟨r, hr, h1⟩ := hf i
    refine ⟨r, hr, fun p hp => ?_⟩
    show a'.symm (a _) = _
    rw [h.incoming i p (hp.trans_le (neg_nonpos.2 hr)), h1 p hp, ← h'.incoming i p
        (hp.trans_le (neg_nonpos.2 hr)),
        a'.left_inv (hx' _)]
  · obtain ⟨r, hr, h1⟩ := hf' i
    refine ⟨r, hr, fun p hp => ?_⟩
    show a'.symm (a _) = _
    rw [h.outgoing i p (hr.trans_lt hp), h1 p hp, ← h'.outgoing i p (hr.trans_lt hp), a'.left_inv
        (hx' _)]

/-- The manifold may be replaced by another one which contains the part. -/
theorem trans {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M']
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M'] {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4}
    (h : X.IsEmbedded T U e e' a) {b : OpenPartialHomeomorph M M'} (hb : T.IsPositive T' b)
    (hU : U ⊆ b.source) : X.IsEmbedded T' (b '' U) (fun i p => b (e i p)) (fun i p => b (e' i p))
      (a.trans b) := by
  have hx (x : X.Space) : x ∈ a.source := h.source_eq ▸ mem_univ x
  refine ⟨h.toIsPositive.trans hb,
    eq_univ_of_forall fun x => ⟨hx x, hU (h.target_eq ▸ a.map_source (hx x))⟩, ext fun z => ?_,
    fun i p hp => congrArg b (h.incoming i p hp), fun i p hp => congrArg b (h.outgoing i p hp)⟩
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨b.symm z, h.target_eq ▸ h2, b.right_inv h1⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨b.map_source (hU hx), ?_⟩
    show b.symm (b x) ∈ a.target
    rwa [b.left_inv (hU hx), h.target_eq]

end FurtherProofs.MonopoleKnot.Bordism.IsEmbedded
