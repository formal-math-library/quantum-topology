/-
The part over an edge of the cube is a crossed section.
-/
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Edge.Resolved
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.NormalCoordinates

/-!
# Sections over the edges

The structures on the product with planes restrict to the product with one plane, over an edge of
the cube.  In the directions of the other planes the lines `x + y = 0` and the shifted submanifold
cross, and the structures are multiplication by `i`.  So the part over the edge is a crossed
section, and the coordinates in the other planes are normal coordinates.

## Main definitions

* `SymplecticKhovanov.edgePath A ζ k`: the structures over an edge.

## Main results

* `SymplecticKhovanov.IsResolved.isCrossedSection_edge`: the part over an edge is a crossed section.
* `SymplecticKhovanov.isNormalCoordinate_edge`: the normal coordinates.
-/

open Function Set Metric HeegaardFloer SeidelSmith FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- The structures on the product with one plane, over the values `ζ` in the other planes. -/
def edgePath (A : EndomorphismPath 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (M × (Fin (n + 1) → ℂ)))
    (ζ : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (M × (Fin 1 → ℂ)) := fun s p =>
  (edgeSplitting d k).fst.comp
    ((A s (edgeInclusion ζ k p) : (Fin (d + (n + 1)) → ℂ) →L[ℝ] (Fin (d + (n + 1)) → ℂ)).comp
      (edgeSplitting d k).inl)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {O : Set (M × (Fin (n + 1) → ℂ))}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (M × (Fin (n + 1) → ℂ))} {k : Fin (n + 1)}

/-- The structures over an edge are sheared. -/
theorem exists_edgePath_eq (hA : IsSheared (fun _ => J) O A) (ζ : Fin (n + 1) → ℂ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (p : M × (Fin 1 → ℂ)) :
    ∃ b : (Fin 1 → ℂ) →L[ℝ] (Fin d → ℂ), edgePath A ζ k s p = shearedMap (J s p.1) b ∧
      (edgeInclusion ζ k p ∉ O → b = 0) ∧ ∀ v,
        A s (edgeInclusion ζ k p) ((edgeSplitting d k).inl v) =
          (edgeSplitting d k).inl (edgePath A ζ k s p v) := by
  obtain ⟨b, hb, hb0⟩ : ∃ b, A s (edgeInclusion ζ k p) = shearedMap (J s p.1) b ∧
      (edgeInclusion ζ k p ∉ O → b = 0) := by
    by_cases h : edgeInclusion ζ k p ∈ O
    · obtain ⟨b, hb⟩ := hA.exists_shear s hs (edgeInclusion ζ k p)
      exact ⟨b, hb, fun h' => absurd h h'⟩
    · exact ⟨0, hA.eq_product s hs _ h, fun _ => rfl⟩
  let c : (Fin 1 → ℂ) →L[ℝ] (Fin d → ℂ) := b.comp
    ((ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => ℂ) k).comp (.proj 0))
  have h1 (a : Fin d → ℂ) (t : Fin 1 → ℂ) :
      A s (edgeInclusion ζ k p) ((edgeSplitting d k).inl (joinEquiv d 1 (a, t))) =
        (edgeSplitting d k).inl (shearedMap (J s p.1) c (joinEquiv d 1 (a, t))) := by
    refine (DFunLike.congr_fun hb _).trans ((congrArg (shearedMap (J s p.1) b)
      (edgeSplitting_inl a t)).trans ((shearedMap_joinEquiv _ _ _ _).trans ?_))
    refine Eq.trans ?_ (congrArg (edgeSplitting d k).inl (shearedMap_joinEquiv _ _ _ _)).symm
    rw [edgeSplitting_inl, ← Pi.single_smul]
    rfl
  have h2 : edgePath A ζ k s p = shearedMap (J s p.1) c := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d 1).surjective v
    exact (congrArg (edgeSplitting d k).fst (h1 a t)).trans ((edgeSplitting d k).fst_inl _)
  refine ⟨c, h2, fun h => ?_, fun v => ?_⟩
  · simp only [c, hb0 h]
    exact ContinuousLinearMap.zero_comp _
  · obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d 1).surjective v
    rw [h2]
    exact h1 a t

/-- The inclusion carries the structures over an edge to those of the product. -/
theorem intertwinesPaths_edge (hA : IsSheared (fun _ => J) O A) (ζ : Fin (n + 1) → ℂ) :
    IntertwinesPaths (edgeInclusion ζ k) (edgePath A ζ k) A := fun s hs p v => by
  rw [(hasMFDerivAt_edgeInclusion ζ p).mfderiv]
  obtain ⟨-, -, -, h⟩ := exists_edgePath_eq hA ζ hs p
  exact (h v).symm

/-- **The structures over an edge** are sheared structures on the product with one plane. -/
theorem isSheared_edgePath (hA : IsSheared (fun _ => J) O A) (ζ : Fin (n + 1) → ℂ)
    {O' : Set (M × (Fin 1 → ℂ))} (hO : ∀ p, edgeInclusion ζ k p ∈ O → p ∈ O') :
    IsSheared (fun _ => J) O' (edgePath A ζ k) where
  isAlmostComplexPath := (intertwinesPaths_edge hA ζ).isAlmostComplexPath hA.isAlmostComplexPath
    (contMDiff_edgeInclusion ζ) contMDiff_edgeProjection (edgeProjection_edgeInclusion ζ)
  exists_shear s hs p := let ⟨b, hb, _⟩ := exists_edgePath_eq hA ζ hs p; ⟨b, hb⟩
  eq_product s hs p hp := by
    obtain ⟨b, hb, h0, -⟩ := exists_edgePath_eq hA ζ hs p
    rw [hb, h0 fun h => hp (hO p h)]

/-! ### The crossed section -/

/-- The tangent vectors of the product with planes depend smoothly on the point and the
coordinates. -/
theorem contMDiff_tangentVector (N : ℕ) :
    ContMDiff 𝓘(ℝ, (Fin N → ℂ) × (Fin N → ℂ)) 𝓘(ℝ, Fin N → ℂ).tangent ∞
      fun q : (Fin N → ℂ) × (Fin N → ℂ) =>
        (⟨q.1, q.2⟩ : TangentBundle 𝓘(ℝ, Fin N → ℂ) (Fin N → ℂ)) :=
  fun _ => Bundle.contMDiffAt_totalSpace.2 ⟨contDiff_fst.contMDiff.contMDiffAt,
    contDiff_snd.contMDiff.contMDiffAt.congr_of_eventuallyEq (.of_forall fun _ =>
      congrArg Prod.snd (trivializationAt_model_space_apply _ _))⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The frame of the product over an edge. -/
theorem crossedFrame_edge (W : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (ζ : Fin (n + 1) → ℂ)
    (p : M × (Fin 1 → ℂ)) : crossedFrame (edgeSplitting d k) (edgeInclusion ζ k)
      (fun _ => (edgeSplitting d k).inr.comp W) p = blockMap (edgeSplitting d k) 1 W := by
  unfold crossedFrame
  rw [(hasMFDerivAt_edgeInclusion ζ p).mfderiv]
  rfl

/-- The image of a product of subsets under a block diagonal map. -/
theorem image_blockMap_one {d n m : ℕ} (e : FibreSplitting d n m)
    (W : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (T : Set (Fin d → ℂ)) (R : Set (Fin n → ℂ)) :
    blockMap e 1 W '' {u | e.fst u ∈ T ∧ e.snd u ∈ R} = {v | e.fst v ∈ T ∧ e.snd v ∈ W '' R} := by
  ext v
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    exact ⟨by simpa using h1, by simpa using mem_image_of_mem W h2⟩
  · rintro ⟨h1, w, hw, hv⟩
    refine ⟨e.inl (e.fst v) + e.inr w, by simpa using ⟨h1, hw⟩, ?_⟩
    rw [map_add, blockMap_inl, blockMap_inr, hv]
    exact e.inl_add_inr v

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The structures are multiplication by `i` on the vectors without components in the planes near
their origins. -/
theorem apply_of_forall_single {N : ℕ}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))} {s : ℝ}
    {p : M × (Fin N → ℂ)} (h : ∀ l z, 1 / 2 ≤ ‖p.2 l‖ →
      A s p (joinEquiv d N (0, Pi.single l z)) = joinEquiv d N (0, Pi.single l (Complex.I * z)))
    {t : Fin N → ℂ} (ht : ∀ l, ‖p.2 l‖ < 1 / 2 → t l = 0) :
    A s p (joinEquiv d N (0, t)) = joinEquiv d N (0, Complex.I • t) := by
  let B : (Fin (d + N) → ℂ) →L[ℝ] (Fin (d + N) → ℂ) := A s p
  let φ : (Fin N → ℂ) →L[ℝ] (Fin (d + N) → ℂ) :=
    (joinEquiv d N : (Fin d → ℂ) × (Fin N → ℂ) →L[ℝ] Fin (d + N) → ℂ).comp (.inr ℝ _ _)
  have key : ∀ l, B (φ (Pi.single l (t l))) = φ (Pi.single l (Complex.I * t l)) := fun l => by
    by_cases hl : ‖p.2 l‖ < 1 / 2
    · simp [ht l hl]
    · exact h l (t l) (not_lt.1 hl)
  change B (φ t) = φ (Complex.I • t)
  rw [← Finset.univ_sum_single t, map_sum, map_sum, Finset.sum_congr rfl fun l _ => key l,
    ← map_sum, Finset.smul_sum]
  simp only [← Pi.single_smul, smul_eq_mul]

variable {L₀ : Set M} {L : (Fin (n + 1) → Bool) → Set M} {V : Set (M × (Fin (n + 1) → ℂ))}
  {S : Fin (n + 1) → Bool}

/-- **The part over an edge is a crossed section.** -/
theorem IsResolved.isCrossedSection_edge (hV : IsResolved (d := d) L V)
    (hA : IsSheared (fun _ => J) O A) (hfar : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p k z, 1 / 2 ≤ ‖p.2 k‖ →
      A s p (joinEquiv d (n + 1) (0, Pi.single k z)) =
        joinEquiv d (n + 1) (0, Pi.single k (Complex.I * z))) :
    IsCrossedSection (edgeSplitting d k) (axisAngle (k.removeNth S)) (edgeInclusion (vertex S) k)
      (fun _ => (edgeSplitting d k).inr.comp (axisMap (k.removeNth S))) (edgePath A (vertex S) k) A
      (L₀ ×ˢ antidiagonal 1) (shiftPlanes 1 '' edgePart V S k) (L₀ ×ˢ antidiagonal (n + 1))
      (shiftPlanes 1 '' V) where
  contMDiff := contMDiff_edgeInclusion _
  contMDiff_normal := by
    have h1 : ContMDiff (𝓘(ℝ, Fin (d + 1) → ℂ).prod 𝓘(ℝ, Fin n → ℂ))
        (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) ∞
        fun a : (M × (Fin 1 → ℂ)) × (Fin n → ℂ) => a.1 := contMDiff_ofJoined.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, Fin (d + 1) → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        fun a : (M × (Fin 1 → ℂ)) × (Fin n → ℂ) =>
          (⟨a.1.1, 0⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (M := M))).comp
        (contMDiff_fst.comp h1)
    have h3 : ContDiff ℝ ∞ fun q : (Fin 1 → ℂ) × (Fin n → ℂ) =>
        (update (vertex S) k (q.1 0), (k.insertNth 0 (axisMap (k.removeNth S) q.2) :
          Fin (n + 1) → ℂ)) := by
      have h4 := (apartEquiv k).toContinuousLinearEquiv.contDiff (n := ∞).restrict_scalars ℝ
      have h5 : ∀ q : (Fin 1 → ℂ) × (Fin n → ℂ), update (vertex S) k (q.1 0) =
          (apartEquiv k).toContinuousLinearEquiv (q.1, k.removeNth (vertex S)) :=
        fun q => (Fin.insertNth_removeNth k _ (vertex S)).symm
      simp only [h5]
      exact (h4.comp (contDiff_fst.prodMk contDiff_const)).prodMk (h4.comp
        ((contDiff_const (c := (0 : Fin 1 → ℂ))).prodMk
          ((axisMap (k.removeNth S)).contDiff.comp contDiff_snd)))
    have h5 := (contMDiff_tangentVector (n + 1)).comp
      (h3.contMDiff.comp ((contMDiff_snd.comp h1).prodMk_space contMDiff_snd))
    exact (contMDiff_joinTangent.comp (h2.prodMk h5)).congr fun a =>
      congrArg (fun v : Fin (d + (n + 1)) → ℂ => (⟨edgeInclusion (vertex S) k a.1, v⟩ :
        TangentBundle 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (M × (Fin (n + 1) → ℂ)))) (edgeSplitting_inr _)
  isUnit p := by
    obtain ⟨u, hu⟩ := isUnit_axisMap (S := k.removeNth S)
    rw [crossedFrame_edge, ← hu]
    exact (Units.mk (blockMap (edgeSplitting d k) 1 u.1) (blockMap (edgeSplitting d k) 1 u⁻¹.1)
      (by rw [blockMap_mul, one_mul, u.mul_inv, blockMap_one])
      (by rw [blockMap_mul, one_mul, u.inv_mul, blockMap_one])).isUnit
  isGeneric := isGeneric_axisAngle
  mapsTo_fst _ := edgeInclusion_mem_lines_iff.2
  mapsTo_snd _ := edgeInclusion_mem_shift_iff.2
  intertwinesPaths := intertwinesPaths_edge hA _
  normal_smul_I s hs p w := by
    have h1 := apply_of_forall_single (hfar s hs (edgeInclusion (vertex S) k p))
      (t := k.insertNth 0 (axisMap (k.removeNth S) w)) fun l hl => by
        by_cases hlk : l = k
        · subst hlk
          simp
        · have h2 := half_lt_norm_vertex S l
          simp only [edgeInclusion, ContinuousMap.coe_mk, update_of_ne hlk] at hl
          exact absurd hl h2.not_gt
    have h2 : k.insertNth 0 (axisMap (k.removeNth S) (Complex.I • w)) =
        Complex.I • (k.insertNth 0 (axisMap (k.removeNth S) w) : Fin (n + 1) → ℂ) := by
      rw [axisMap_smul_I]
      exact (Fin.insertNth_eq_iff (α := fun _ => ℂ)).2
        ⟨by simp, funext fun i => by simp [Fin.removeNth]⟩
    exact ((edgeSplitting_inr _).trans (congrArg (fun v => joinEquiv d (n + 1) (0, v)) h2)).trans
      (h1.symm.trans (congrArg _ (edgeSplitting_inr _).symm))
  tangent_fst p hp := by
    rw [crossedFrame_edge, image_blockMap_one, image_axisMap_endRotation]
    have h1 : L₀ ×ˢ antidiagonal (n + 1) = {p : M × (Fin (n + 1) → ℂ) |
        edgeProjection k p ∈ L₀ ×ˢ antidiagonal 1 ∧ k.removeNth p.2 ∈ antidiagonal n} := by
      ext q
      constructor
      · exact fun h => ⟨⟨h.1, fun _ => h.2 k⟩, fun i => h.2 (k.succAbove i)⟩
      · exact fun h => ⟨h.1.1, Fin.succAboveCases k (h.1.2 0) h.2⟩
    have h2 : k.removeNth (edgeInclusion (vertex S) k p).2 ∈ antidiagonal n := fun i => by
      simpa [edgeInclusion, Fin.removeNth] using vertex_mem_antidiagonal S (k.succAbove i)
    rw [h1, tangentVectors_apart, edgeProjection_edgeInclusion, tangentVectors_antidiagonal h2]
  tangent_snd p hp := by
    rw [crossedFrame_edge, image_blockMap_one, image_axisMap]
    exact hV.tangentVectors_shift_edge p

/-! ### The normal coordinates -/

/-- The coordinates in the other planes, turned so that the axes are real. -/
def edgeCoordinates (S : Fin (n + 1) → Bool) (k : Fin (n + 1)) (p : M × (Fin (n + 1) → ℂ)) :
    Fin n → ℂ := (corner 1 (k.removeNth S))⁻¹ * k.removeNth (p.2 - vertex S)

/-- **The coordinates in the other planes are normal coordinates** of the part over an edge. -/
theorem isNormalCoordinate_edge (hA : IsSheared (fun _ => J) O A) :
    IsNormalCoordinate A (edgeInclusion (vertex S) k)
      (fun _ => (edgeSplitting d k).inr.comp (axisMap (k.removeNth S))) (edgeCoordinates S k) := by
  let c : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.mul ℝ (Fin n → ℂ) (corner 1 (k.removeNth S))⁻¹
  have hd (p : M × (Fin (n + 1) → ℂ)) : HasMFDerivAt 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) 𝓘(ℝ, Fin n → ℂ)
      (edgeCoordinates S k) p (c.comp (edgeSplitting d k).snd) := by
    have h1 : HasFDerivAt (fun ζ => c (ζ - k.removeNth (vertex S))) c (k.removeNth p.2) :=
      c.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)
    have h2 := h1.hasMFDerivAt.comp p (hasMFDerivAt_removeNth (d := d) p)
    exact h2
  refine ⟨?_, fun p _ => ⟨_, hd p, fun s hs v => ?_⟩, fun p => ?_, fun p w => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun ζ : Fin (n + 1) → ℂ => c (k.removeNth (ζ - vertex S)) :=
      c.contDiff.comp (contDiff_pi.2 fun i =>
        (contDiff_apply ℝ ℂ (k.succAbove i)).comp (contDiff_id.sub contDiff_const))
    exact h1.contMDiff.comp (contMDiff_snd.comp contMDiff_ofJoined)
  · obtain ⟨b, hb⟩ := hA.exists_shear s hs p
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d (n + 1)).surjective v
    have h1 : (edgeSplitting d k).snd (A s p (joinEquiv d (n + 1) (a, t))) =
        Complex.I • (edgeSplitting d k).snd (joinEquiv d (n + 1) (a, t)) := by
      rw [hb]
      refine (congrArg (edgeSplitting d k).snd (shearedMap_joinEquiv _ _ _ _)).trans ?_
      rw [(edgeSplitting_joinEquiv _ _).2, (edgeSplitting_joinEquiv _ _).2]
      rfl
    exact (congrArg c h1).trans (mul_smul_comm _ _ _)
  · have h1 : k.removeNth ((edgeInclusion (vertex S) k p).2 - vertex S) = 0 := funext fun i => by
      simp [edgeInclusion, Fin.removeNth]
    exact (congrArg c h1).trans (map_zero c)
  · refine (DFunLike.congr_fun (hd _).mfderiv _).trans ((congrArg c
      ((edgeSplitting d k).snd_inr _)).trans (funext fun i => inv_mul_cancel_left₀ ?_ (w i)))
    rw [← norm_ne_zero_iff, norm_corner zero_le_one]
    exact one_ne_zero

end SymplecticKhovanov
