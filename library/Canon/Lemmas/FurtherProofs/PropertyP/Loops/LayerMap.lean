/-
Layers of loops in an open part of a framed manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Coordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerTerm

/-!
# Layers of loops in a part

Let a framed manifold `N` be an open part of a framed manifold `N'`.  The coordinates of a layer of
loops in `N` are coordinates of one in `N'`, whose gradient on `N` is that of the first, and which
vanishes off `N`.

## Main definitions

* `FurtherProofs.PropertyP.IsFrameEmbedding I I' G f e φ`: the inclusion `φ` of an open part.

## Main results

* `FurtherProofs.PropertyP.IsFrameEmbedding.term_apply`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
  {G : Type*} [Group G] [MulAction G N] [MulAction G N']

variable (I I' G) in
/-- The map `φ` identifies the framed manifold `N` with an open part of `N'` and commutes with the
group. -/
structure IsFrameEmbedding {ι : Type*} (f : ι → (y : N) → TangentSpace I y)
    (e : ι → (y : N') → TangentSpace I' y) (φ : N → N') : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph I I' ∞ φ
  injective : Injective φ
  map_smul (g : G) (y : N) : φ (g • y) = g • φ y
  mfderiv_eq (i : ι) (y : N) : mfderiv I I' φ y (f i y) = e i (φ y)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace I y} {e : Fin 3 → (y : N') → TangentSpace I' y} {φ : N → N'}
  {c : F → N} {D K : Set F} {b : Fin 3 → F} {k : Fin 3} {r : ℝ} {v : F} {W : F → ℝ}

/-- The coordinates of a layer in the part. -/
theorem IsLoopCoordinates.comp (h : IsLoopCoordinates q f c D b k r)
    (hφ : IsFrameEmbedding I I' G f e φ) : IsLoopCoordinates q e (φ ∘ c) D b k r where
  isOpen := h.isOpen
  isLocalDiffeomorphAt x hx :=
    (h.isLocalDiffeomorphAt x hx).comp I' N' (hφ.isLocalDiffeomorph (c x))
  mfderiv_eq x i hx := by
    have h1 := (h.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp)
    have h2 := (hφ.isLocalDiffeomorph (c x)).mdifferentiableAt (by simp)
    refine (congrArg (fun T : F →L[ℝ] E' => T (b i)) (mfderiv_comp x h2 h1)).trans ?_
    exact (congrArg (mfderiv I I' φ (c x)) (h.mfderiv_eq x i hx)).trans (hφ.mfderiv_eq i (c x))
  add_mem := h.add_mem
  smul_add g x y s hx hy hxy := (hφ.map_smul _ _).symm.trans (congrArg φ
    (h.smul_add g x y s hx hy (hφ.injective ((hφ.map_smul _ _).trans hxy))))
  exists_add_period x hx := by
    obtain ⟨g, hg, hc⟩ := h.exists_add_period x hx
    exact ⟨g, (congrArg φ hg).trans (hφ.map_smul _ _), hc⟩

/-- The weight of a layer in the part. -/
theorem IsLoopWeight.comp (h : IsLoopWeight G c D v K W) (hφ : IsFrameEmbedding I I' G f e φ) :
    IsLoopWeight G (φ ∘ c) D v K W where
  contDiffOn := h.contDiffOn
  add_smul := h.add_smul
  eq_of_smul_eq g x y hx hy hxy :=
    h.eq_of_smul_eq g x y hx hy (hφ.injective ((hφ.map_smul _ _).trans hxy))
  isCompact := h.isCompact
  subset := h.subset
  exists_of_ne_zero x hx hW := by
    obtain ⟨g, y, hy, hg⟩ := h.exists_of_ne_zero x hx hW
    exact ⟨g, y, hy, (hφ.map_smul _ _).symm.trans (congrArg φ hg)⟩

namespace IsFrameEmbedding

variable (hφ : IsFrameEmbedding I I' G f e φ)
include hφ

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem mem_region_iff {y : N} : φ y ∈ IsLoopCoordinates.region G (φ ∘ c) D ↔
    y ∈ IsLoopCoordinates.region G c D :=
  exists_congr fun g => exists_congr fun x => and_congr_right fun _ =>
    ⟨fun h => hφ.injective ((hφ.map_smul g (c x)).trans h), fun h =>
      (hφ.map_smul g (c x)).symm.trans (congrArg φ h)⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem mem_range_of_mem_region {y : N'} (hy : y ∈ IsLoopCoordinates.region G (φ ∘ c) D) :
    y ∈ range φ := by
  obtain ⟨g, x, -, rfl⟩ := hy
  exact ⟨g • c x, hφ.map_smul g (c x)⟩

variable [Finite G] [T2Space N] [IsManifold I ∞ N] [FiniteDimensional ℝ E] [T2Space N']
  [IsManifold I' ∞ N'] [FiniteDimensional ℝ E'] (h : IsLoopCoordinates q f c D b k r)
  (hf : IsLocalFrameOn I E ∞ f univ) (he : IsLocalFrameOn I' E' ∞ e univ) (ht : IsTwist f q)
  (ht' : IsTwist e q) (hW : IsLoopWeight G c D (b k) K W)

/-- The weight. -/
theorem weight_apply (y : N) : ((h.comp hφ).loopLayer he ht' (hW.comp hφ)).weight (φ y) =
    (h.loopLayer hf ht hW).weight y := by
  by_cases hy : y ∈ IsLoopCoordinates.region G c D
  · obtain ⟨g, x, hx, rfl⟩ := hy
    rw [h.loopLayer_weight hf ht hW g hx, hφ.map_smul]
    exact (h.comp hφ).loopLayer_weight he ht' (hW.comp hφ) g hx
  · exact (coordinateWeight_eq_zero fun h => hy (hφ.mem_region_iff.1 h)).trans
      (coordinateWeight_eq_zero hy).symm

/-- The value of a form on the velocity of a loop. -/
theorem along_apply {A : Fin 3 → N' → ℍ[ℝ]} {y : N} (hy : y ∈ IsLoopCoordinates.region G c D) :
    ((h.comp hφ).loopLayer he ht' (hW.comp hφ)).along A (φ y) =
      (h.loopLayer hf ht hW).along (fun i y => A i (φ y)) y := by
  obtain ⟨g, x, hx, rfl⟩ := hy
  funext s
  refine congrArg (fun z => r • A k z) ?_
  rw [h.loopLayer_flow hf ht hW g hx, hφ.map_smul, hφ.map_smul]
  exact (h.comp hφ).loopLayer_flow he ht' (hW.comp hφ) g hx s

/-- **The gradient of the layer on the part.** -/
theorem term_apply (A : Fin 3 → N' → ℍ[ℝ]) (i : Fin 3) (y : N) :
    ((h.comp hφ).loopLayer he ht' (hW.comp hφ)).term A i (φ y) =
      (h.loopLayer hf ht hW).term (fun i y => A i (φ y)) i y := by
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [hφ.weight_apply h hf he ht ht' hW]
  by_cases hy : y ∈ IsLoopCoordinates.region G c D
  · rw [LoopLayer.holonomy, hφ.along_apply h hf he ht ht' hW hy]
    rfl
  · rw [(h.loopLayer hf ht hW).weight_eq_zero hy, zero_smul, zero_smul]

/-- The derivative of the gradient on the part. -/
theorem termDeriv_apply (A a : Fin 3 → N' → ℍ[ℝ]) (i : Fin 3) (y : N) :
    ((h.comp hφ).loopLayer he ht' (hW.comp hφ)).termDeriv A a i (φ y) =
      (h.loopLayer hf ht hW).termDeriv (fun i y => A i (φ y)) (fun i y => a i (φ y)) i y := by
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [hφ.weight_apply h hf he ht ht' hW]
  by_cases hy : y ∈ IsLoopCoordinates.region G c D
  · rw [LoopLayer.holonomyDeriv, hφ.along_apply h hf he ht ht' hW hy,
      hφ.along_apply h hf he ht ht' hW hy]
    rfl
  · rw [(h.loopLayer hf ht hW).weight_eq_zero hy, zero_smul, zero_smul]

omit [T2Space N] [IsManifold I ∞ N] [FiniteDimensional ℝ E] in
/-- The layer has no weight off the part. -/
theorem weight_eq_zero {y : N'} (hy : y ∉ range φ) :
    ((h.comp hφ).loopLayer he ht' (hW.comp hφ)).weight y = 0 :=
  coordinateWeight_eq_zero fun h => hy (hφ.mem_range_of_mem_region h)

end IsFrameEmbedding

end FurtherProofs.PropertyP
