/-
The parts over the edges of the cube are crossed sections.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.NormalCoordinates
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Degrees
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.EdgeInclusion
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.VertexBlocks

/-!
# The parts over the edges

Over an edge of the cube of vertices the shifted submanifold is a product with lines parallel to the
axes of the other planes.  So the part over the edge is a crossed section, and the coordinates of
the other planes are normal coordinates.  The discs between points over the edge stay there, with
their signs.

## Main definitions

* `SymplecticKhovanov.edgePart V k S`: the part of a submanifold over an edge.

## Main results

* `SymplecticKhovanov.IsResolved.isCrossedSection_edge`: the crossed section.
* `SymplecticKhovanov.IsResolved.exists_edgeOrientation`: the signed numbers of strips.
-/

open Set Metric HeegaardFloer SeidelSmith FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M : Type*} [TopologicalSpace M] {k : Fin (n + 1)} {S : Fin n → Bool}
  [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type*} [Norm E] {ι : M → E}
  {R : ℝ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (M × (Fin (n + 1) → ℂ))}

/-! ### The shifted submanifold -/

section Submanifold

variable {L : (Fin (n + 1) → Bool) → Set M} {V : Set (M × (Fin (n + 1) → ℂ))} {L₀ : Set M}

/-- The part of a submanifold over an edge. -/
def edgePart (V : Set (M × (Fin (n + 1) → ℂ))) (k : Fin (n + 1)) (S : Fin n → Bool) :
    Set (M × (Fin 1 → ℂ)) := {q | (q.1, insertPlane k (q.2, corner 2 S)) ∈ V}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- Far out in the other planes the submanifold is a product. -/
theorem IsResolved.mem_insertPlane_iff (hV : IsResolved (d := d) L V) {m : M} {z : Fin 1 → ℂ}
    {w : Fin n → ℂ} (hw : ∀ l, ‖w l‖ ≤ 1 / 4) :
    (m, insertPlane k (z, corner 2 S + w)) ∈ V ↔ (m, z) ∈ edgePart V k S ∧ w ∈ axes S := by
  have key : ∀ l y, ‖y - corner 2 S l‖ ≤ 1 / 4 → 1 / 2 ≤ ‖y‖ ∧ 0 < if S l then y.re else y.im :=
      fun l y hy => by
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hy)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hy)
    have h3 := (le_abs_self _).trans (Complex.abs_re_le_norm y)
    have h4 := (le_abs_self _).trans (Complex.abs_im_le_norm y)
    unfold corner at h1 h2
    split_ifs at h1 h2 ⊢ <;> norm_num at h1 h2 <;> constructor <;> linarith
  refine (iff_of_forall_update (Q := fun ζ => (m, insertPlane k (z, ζ)) ∈ V)
    (O := fun l => {ζ | ‖ζ - corner 2 S l‖ ≤ 1 / 4})
    (P := fun l => {ζ | if S l then ζ.im = 0 else ζ.re = 0}) (ζ₀ := corner 2 S)
    (fun ξ hξ l hl => ?_) (fun l => ?_) fun l => ?_).trans (and_congr_right fun _ =>
      forall_congr' fun l => ?_)
  · obtain ⟨h1, h2⟩ := key l _ hl
    have h3 := (hV.mem_cross _ hξ (k.succAbove l)).2
    have h4 := hV.update_mem _ hξ (k.succAbove l)
    simp only [insertPlane_apply_succAbove] at h3 h4
    have h5 : ∀ c : ℝ, 1 / 2 ≤ ‖c * ξ l‖ → (m, insertPlane k (z, update ξ l (c * ξ l))) ∈ V :=
      fun c hc => (congrArg (fun ζ => (m, ζ) ∈ V)
        (Fin.insertNth_update (α := fun _ => ℂ) k (z 0) l (c * ξ l) ξ)).mpr (h4 h1 c hc)
    have h6 (y : ℂ) (hy : ‖y - corner 2 S l‖ ≤ 1 / 4) (c : ℝ) (hc : c * ξ l = y) :
        (m, insertPlane k (z, update ξ l y)) ∈ V := hc ▸ h5 c (hc ▸ (key l y hy).1)
    simp only [mem_ofPred_eq, mem_inter_iff]
    split_ifs at h2 ⊢ with hS
    · have h7 := (mul_eq_zero.1 (h3 h1)).resolve_left h2.ne'
      refine ⟨h7, fun y hy => h6 y hy.1 (y.re / (ξ l).re) (Complex.ext ?_ ?_)⟩
      · rw [Complex.re_ofReal_mul, div_mul_cancel₀ _ h2.ne']
      · rw [Complex.im_ofReal_mul, h7, mul_zero, hy.2]
    · have h7 := (mul_eq_zero.1 (h3 h1)).resolve_right h2.ne'
      refine ⟨h7, fun y hy => h6 y hy.1 (y.im / (ξ l).im) (Complex.ext ?_ ?_)⟩
      · rw [Complex.re_ofReal_mul, h7, mul_zero, hy.2]
      · rw [Complex.im_ofReal_mul, div_mul_cancel₀ _ h2.ne']
  · refine ⟨by simp, ?_⟩
    simp only [mem_ofPred_eq, corner]
    split_ifs <;> simp
  · simpa using hw l
  · simp only [mem_ofPred_eq, corner, Pi.add_apply]
    split_ifs <;> simp

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- Near an edge the shifted submanifold is a product. -/
theorem IsResolved.mem_shift_edge_iff (hV : IsResolved (d := d) L V) {p : M × (Fin (n + 1) → ℂ)}
    (hp : ∀ l, ‖p.2 (k.succAbove l) - vertex S l‖ ≤ 1 / 4) :
    p ∈ shiftPlanes 1 '' V ↔ edgeProjection M k p ∈ shiftPlanes 1 '' edgePart V k S ∧
      (fun l => p.2 (k.succAbove l)) - vertex S ∈ axes S := by
  have hi : ∀ N, Injective (shiftPlanes (M := M) (N := N) 1) := fun N =>
    LeftInverse.injective (shiftPlanes_neg_shiftPlanes 1)
  have h0 : diagonalShift 1 (diagonalShift (-1) (p.2 k)) = p.2 k := by
    simpa using diagonalShift_neg_diagonalShift (-1) (p.2 k)
  have h1 : shiftPlanes 1 (p.1, insertPlane k ((fun _ => diagonalShift (-1) (p.2 k)),
      corner 2 S + ((fun l => p.2 (k.succAbove l)) - vertex S))) = p := by
    refine Prod.ext rfl (funext (k.forall_iff_succAbove.2 ⟨?_, fun l => ?_⟩))
    · exact (congrArg (diagonalShift 1) (insertPlane_apply_same k _)).trans h0
    · exact (congrArg (diagonalShift 1) (insertPlane_apply_succAbove k _ l)).trans
        ((diagonalShift_add (hp l)).trans (add_sub_cancel _ _))
  have h2 : shiftPlanes 1 (p.1, fun _ => diagonalShift (-1) (p.2 k)) = edgeProjection M k p :=
    Prod.ext rfl (funext fun _ => h0)
  rw [← h2, (hi 1).mem_set_image,
    ← hV.mem_insertPlane_iff (w := (fun l => p.2 (k.succAbove l)) - vertex S) hp]
  refine Iff.trans ?_ (hi (n + 1)).mem_set_image
  rw [h1]

omit [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The image of a block diagonal map. -/
theorem image_blockMap_one (e : FibreSplitting (d + 1) n (d + (n + 1)))
    (W : (Fin n → ℂ) →L[ℝ] Fin n → ℂ) (T : Set (Fin (d + 1) → ℂ)) (R : Set (Fin n → ℂ)) :
    blockMap e 1 W '' {u | e.fst u ∈ T ∧ e.snd u ∈ R} = {u | e.fst u ∈ T ∧ e.snd u ∈ W '' R} := by
  ext u
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    simp only [mem_ofPred_eq, fst_blockMap, snd_blockMap]
    exact ⟨h1, mem_image_of_mem _ h2⟩
  · rintro ⟨h1, w, hw, h2⟩
    refine ⟨e.inl (e.fst u) + e.inr w, by simpa using ⟨h1, hw⟩, ?_⟩
    rw [map_add, blockMap_inl, blockMap_inr, h2]
    exact e.inl_add_inr u

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The frame of the product along an edge. -/
theorem crossedFrame_edgeInclusion (W : (Fin n → ℂ) →L[ℝ] Fin n → ℂ) (q : M × (Fin 1 → ℂ)) :
    crossedFrame (planeSplitting d k) (edgeInclusion M k S)
      (fun _ => (planeSplitting d k).inr.comp W) q = blockMap (planeSplitting d k) 1 W := by
  unfold crossedFrame
  rw [(hasMFDerivAt_edgeInclusion q).mfderiv]
  rfl

omit [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The lines over one plane and over the others. -/
theorem prod_antidiagonal_eq : L₀ ×ˢ antidiagonal (n + 1) =
    {p | edgeProjection M k p ∈ L₀ ×ˢ antidiagonal 1 ∧
      (fun l => p.2 (k.succAbove l)) ∈ antidiagonal n} :=
  ext fun _ => (and_congr_right fun _ => k.forall_iff_succAbove.trans (and_congr_left'
    ⟨fun h _ => h, fun h => h 0⟩)).trans and_assoc.symm

omit [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The projection is a left inverse of the inclusion. -/
theorem edgeProjection_edgeInclusion (q : M × (Fin 1 → ℂ)) :
    edgeProjection M k (edgeInclusion M k S q) = q :=
  edgeProjection_insertPlane q _

omit [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- Over an edge the other planes stand still. -/
theorem edgeInclusion_snd (q : M × (Fin 1 → ℂ)) :
    (fun l => (edgeInclusion M k S q).2 (k.succAbove l)) = vertex S :=
  funext fun l => insertPlane_apply_succAbove k _ l

omit [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The parts of the points over an edge. -/
theorem edgeInclusion_mem {B : Set (M × (Fin 1 → ℂ))} {C : Set (Fin n → ℂ)} {q : M × (Fin 1 → ℂ)}
    (hq : q ∈ B) (hS : vertex S ∈ C) : edgeProjection M k (edgeInclusion M k S q) ∈ B ∧
      (fun l => (edgeInclusion M k S q).2 (k.succAbove l)) ∈ C :=
  ⟨(edgeProjection_edgeInclusion q).symm ▸ hq, (edgeInclusion_snd q).symm ▸ hS⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- On the vectors of the other planes the structures are multiplication by `i`. -/
theorem apply_inr (hI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p k z, 1 / 2 ≤ ‖p.2 k‖ →
      A t p (joinEquiv d (n + 1) (0, Pi.single k z)) =
        joinEquiv d (n + 1) (0, Pi.single k (Complex.I * z))) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (q : M × (Fin 1 → ℂ)) (w : Fin n → ℂ) :
    A s (edgeInclusion M k S q) ((planeSplitting d k).inr w) =
      (planeSplitting d k).inr (Complex.I • w) := by
  have h : ∀ w, (planeSplitting d k).inr w =
      ∑ l, joinEquiv d (n + 1) (0, Pi.single (k.succAbove l) (w l)) := fun w => by
    have h1 : insertPlane k (0, w) = ∑ l, Pi.single (k.succAbove l) (w l) := by
      refine funext (k.forall_iff_succAbove.2 ⟨?_, fun l => ?_⟩)
      · simp [insertPlane_apply_same, Finset.sum_apply]
      · simp [insertPlane_apply_succAbove, Finset.sum_apply, Pi.single_apply]
    rw [planeSplitting_inr, h1]
    exact map_sum (joinSplitting d (n + 1)).inr (fun l => Pi.single (k.succAbove l) (w l))
      Finset.univ
  rw [h, h]
  refine (map_sum (A s (edgeInclusion M k S q)) _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
  exact hI s hs _ _ _ ((half_lt_norm_vertex S l).le.trans_eq
    (congrArg (‖·‖) (congrFun (edgeInclusion_snd q) l).symm))

/-- The inclusion carries the structures over the edge to those of the product. -/
theorem intertwinesPaths_edge (hA : IsSheared (fun _ => J) (planeShears (n + 1) ι R) A) :
    IntertwinesPaths (edgeInclusion M k S) (edgePath A k S) A := fun s hs q v => by
  rw [(hasMFDerivAt_edgeInclusion q).mfderiv]
  exact inl_edgePath hA hs q v

/-- **The part over an edge is a crossed section.** -/
theorem IsResolved.isCrossedSection_edge (hV : IsResolved (d := d) L V)
    (hA : IsSheared (fun _ => J) (planeShears (n + 1) ι R) A)
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p k z, 1 / 2 ≤ ‖p.2 k‖ →
      A t p (joinEquiv d (n + 1) (0, Pi.single k z)) =
        joinEquiv d (n + 1) (0, Pi.single k (Complex.I * z))) :
    IsCrossedSection (planeSplitting d k) (axisAngle S) (edgeInclusion M k S)
      (fun _ => (planeSplitting d k).inr.comp (axisMap S)) (edgePath A k S) A
      (L₀ ×ˢ antidiagonal 1) (shiftPlanes 1 '' edgePart V k S) (L₀ ×ˢ antidiagonal (n + 1))
      (shiftPlanes 1 '' V) := by
  have h0 : ∀ (q : M × (Fin 1 → ℂ)) l, ‖(edgeInclusion M k S q).2 (k.succAbove l) - vertex S l‖ <
      1 / 4 := fun q l => by
    rw [congrFun (edgeInclusion_snd q) l, sub_self, norm_zero]
    norm_num
  exact {
    contMDiff := contMDiff_edgeInclusion
    contMDiff_normal := by
      have h1 : ContMDiff (𝓘(ℝ, Fin (d + 1) → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
          fun a : (M × (Fin 1 → ℂ)) × (Fin n → ℂ) =>
            (⟨a.1.1, 0⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M) :=
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (M := M))).comp
          (contMDiff_fst.comp (contMDiff_ofJoined.comp contMDiff_fst))
      have h2 : ContMDiff (𝓘(ℝ, Fin (d + 1) → ℂ).prod 𝓘(ℝ, Fin n → ℂ))
          𝓘(ℝ, Fin (n + 1) → ℂ).tangent ∞ fun a : (M × (Fin 1 → ℂ)) × (Fin n → ℂ) =>
            (⟨insertPlane k (a.1.2, vertex S), insertPlane k (0, axisMap S a.2)⟩ :
              TangentBundle 𝓘(ℝ, Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ)) := by
        have h3 := ((insertPlane k).contDiff (n := ∞)).restrict_scalars ℝ
        refine fun a => Bundle.contMDiffAt_totalSpace.2 ⟨?_, ?_⟩
        · exact (h3.contMDiff.comp (((contMDiff_snd.comp contMDiff_ofJoined).comp
            contMDiff_fst).prodMk_space contMDiff_const)) a
        · exact ((h3.comp (contDiff_const.prodMk (axisMap S).contDiff)).contMDiff.comp
            contMDiff_snd a).congr_of_eventuallyEq (.of_forall fun b => congrArg Prod.snd
              (trivializationAt_model_space_apply _ _))
      refine (contMDiff_joinTangent.comp (h1.prodMk h2)).congr fun a => ?_
      exact congrArg (fun v : Fin (d + (n + 1)) → ℂ => (⟨edgeInclusion M k S a.1, v⟩ :
        TangentBundle 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (M × (Fin (n + 1) → ℂ))))
          (planeSplitting_inr k (axisMap S a.2))
    isUnit q := by
      obtain ⟨W, hW⟩ := isUnit_axisMap (S := S)
      rw [crossedFrame_edgeInclusion, ← hW]
      exact (Units.mk (blockMap (planeSplitting d k) 1 ↑W) (blockMap (planeSplitting d k) 1 ↑W⁻¹)
        (by rw [blockMap_mul, one_mul, W.mul_inv, blockMap_one])
        (by rw [blockMap_mul, one_mul, W.inv_mul, blockMap_one])).isUnit
    isGeneric := isGeneric_axisAngle
    mapsTo_fst q hq := prod_antidiagonal_eq.superset
      (edgeInclusion_mem hq (vertex_mem_antidiagonal S))
    mapsTo_snd q hq := (hV.mem_shift_edge_iff (k := k) (S := S) fun l => (h0 q l).le).2
      (edgeInclusion_mem (C := {ζ | ζ - vertex S ∈ axes S}) hq (by simp))
    intertwinesPaths := intertwinesPaths_edge hA
    normal_smul_I s hs q w :=
      (congrArg (planeSplitting d k).inr (axisMap_smul_I w)).trans (apply_inr hI hs q _).symm
    tangent_fst q hq := by
      rw [crossedFrame_edgeInclusion, image_blockMap_one, image_axisMap_endRotation,
        prod_antidiagonal_eq (k := k), tangentVectors_edge, edgeProjection_edgeInclusion,
        edgeInclusion_snd, tangentVectors_antidiagonal (vertex_mem_antidiagonal S)]
    tangent_snd q hq := by
      have h : ∀ᶠ p : M × (Fin (n + 1) → ℂ) in 𝓝 (edgeInclusion M k S q),
          ∀ l, ‖p.2 (k.succAbove l) - vertex S l‖ < 1 / 4 := by
        refine Filter.eventually_all.2 fun l => ?_
        have hc : Continuous fun p : M × (Fin (n + 1) → ℂ) =>
            ‖p.2 (k.succAbove l) - vertex S l‖ := by fun_prop
        exact hc.continuousAt.eventually_lt continuousAt_const (h0 q l)
      rw [crossedFrame_edgeInclusion, image_blockMap_one, image_axisMap]
      refine (tangentVectors_congr (h.mono fun p hp => hV.mem_shift_edge_iff
        fun l => (hp l).le)).trans ((tangentVectors_edge _ {ζ | ζ - vertex S ∈ axes S} _).trans ?_)
      rw [edgeProjection_edgeInclusion, edgeInclusion_snd, tangentVectors_sub_mem] }

variable (M k S) in
/-- The coordinates of the other planes, as multiples of the directions of the axes. -/
def edgeCoordinate (p : M × (Fin (n + 1) → ℂ)) : Fin n → ℂ :=
  (corner 1 S)⁻¹ * ((fun l => p.2 (k.succAbove l)) - vertex S)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- Their derivative. -/
theorem hasMFDerivAt_edgeCoordinate (p : M × (Fin (n + 1) → ℂ)) :
    HasMFDerivAt 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) 𝓘(ℝ, Fin n → ℂ) (edgeCoordinate M k S) p
      ((ContinuousLinearMap.mul ℝ (Fin n → ℂ) (corner 1 S)⁻¹).comp (planeSplitting d k).snd) := by
  have h := ((ContinuousLinearMap.mul ℝ (Fin n → ℂ) (corner 1 S)⁻¹).hasFDerivAt.comp p.2
    ((ContinuousLinearMap.pi fun l : Fin n => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) => ℂ) (k.succAbove l)).hasFDerivAt.sub_const (vertex S)))
  exact h.hasMFDerivAt.comp p (hasMFDerivAt_joinSnd p)

/-- **They are normal coordinates** of the part over the edge. -/
theorem isNormalCoordinate_edge (hA : IsSheared (fun _ => J) (planeShears (n + 1) ι R) A) :
    IsNormalCoordinate A (edgeInclusion M k S) (fun _ => (planeSplitting d k).inr.comp (axisMap S))
      (edgeCoordinate M k S) where
  contMDiff := (contDiff_const.mul ((contDiff_pi.2 fun l => contDiff_apply ℝ ℂ
    (k.succAbove l)).sub contDiff_const)).contMDiff.comp (contMDiff_snd.comp contMDiff_ofJoined)
  isHolomorphicForOn p _ := by
    refine ⟨_, hasMFDerivAt_edgeCoordinate p, fun s hs v => ?_⟩
    obtain ⟨b, hb⟩ := hA.exists_shear s hs p
    obtain ⟨v, rfl⟩ := (joinEquiv d (n + 1)).surjective v
    have h1 : A s p (joinEquiv d (n + 1) v) = joinEquiv d (n + 1) (_, Complex.I • v.2) :=
      (congrArg (fun B : (Fin (d + (n + 1)) → ℂ) →L[ℝ] Fin (d + (n + 1)) → ℂ =>
        B (joinEquiv d (n + 1) v)) hb).trans (shearedMap_joinEquiv _ b v.1 v.2)
    have h2 : (planeSplitting d k).snd (A s p (joinEquiv d (n + 1) v)) =
        Complex.I • (planeSplitting d k).snd (joinEquiv d (n + 1) v) :=
      (congrArg _ h1).trans ((planeSplitting_join k _).2.trans
        (congrArg (Complex.I • ·) (planeSplitting_join k v).2.symm))
    exact (congrArg ((corner 1 S)⁻¹ * ·) h2).trans (mul_smul_comm Complex.I _ _)
  apply_section q := by
    rw [edgeCoordinate, edgeInclusion_snd, sub_self, mul_zero]
  apply_normal q w := by
    have h (l) : corner 1 S l ≠ 0 := by
      unfold corner
      split_ifs <;> simp
    rw [SeidelSmith.derivAt, (hasMFDerivAt_edgeCoordinate _).mfderiv]
    exact (congrArg ((corner 1 S)⁻¹ * ·) ((planeSplitting d k).snd_inr (axisMap S w))).trans
      (funext fun l => inv_mul_cancel_left₀ (h l) (w l))

/-- The part over an edge is a submanifold. -/
theorem isSmoothEmbedding_edgeInclusion : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (d + 1) → ℂ)
    𝓘(ℝ, Fin (d + (n + 1)) → ℂ) ∞ (edgeInclusion M k S) :=
  ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) contMDiff_edgeInclusion fun q => by
      rw [(hasMFDerivAt_edgeInclusion q).mfderiv]
      exact LeftInverse.injective (planeSplitting d k).fst_inl,
    LeftInverse.isEmbedding edgeProjection_edgeInclusion (edgeProjection M k).continuous
      (edgeInclusion M k S).continuous⟩

/-- **The discs between points over an edge** stay there. -/
theorem IsResolved.exists_isDiscBetween_edge (hV : IsResolved (d := d) L V)
    (hA : IsSheared (fun _ => J) (planeShears (n + 1) ι R) A) {x y : M × (Fin 1 → ℂ)}
    (hx : x ∈ (L₀ ×ˢ antidiagonal 1) ∩ shiftPlanes 1 '' edgePart V k S)
    (hy : y ∈ (L₀ ×ˢ antidiagonal 1) ∩ shiftPlanes 1 '' edgePart V k S)
    {u : C(closedBall (0 : ℂ) 1, M × (Fin (n + 1) → ℂ))}
    (hu : IsDiscBetween (L₀ ×ˢ antidiagonal (n + 1)) (shiftPlanes 1 '' V) A (edgeInclusion M k S x)
      (edgeInclusion M k S y) u) :
    ∃ w, IsDiscBetween (L₀ ×ˢ antidiagonal 1) (shiftPlanes 1 '' edgePart V k S) (edgePath A k S)
      x y w ∧ (edgeInclusion M k S).comp w = u := by
  have h0 : ∀ z l, (u z).2 (k.succAbove l) = vertex S l := fun z l => by
    have h := (hV.re_sub_im_le hA hu (k.succAbove l)).2 ?_ z
    · exact h.trans (congrFun (edgeInclusion_snd x) l)
    · exact congrArg (fun z : ℂ => z.re - z.im)
        ((congrFun (edgeInclusion_snd y) l).trans (congrFun (edgeInclusion_snd x) l).symm)
  have h1 : (edgeInclusion M k S).comp ((edgeProjection M k).comp u) = u :=
    ContinuousMap.ext fun z => Prod.ext rfl (funext (k.forall_iff_succAbove.2
      ⟨insertPlane_apply_same k _, fun l => (insertPlane_apply_succAbove k _ l).trans
        (h0 z l).symm⟩))
  obtain ⟨h2, h3, h4, h5⟩ := hu.isWhitneyDisk
  refine ⟨_, ⟨hx, hy, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩,
    (isHolomorphicDisk_comp_iff isSmoothEmbedding_edgeInclusion (intertwinesPaths_edge hA)).1
      (h1.symm ▸ hu.isHolomorphicDisk)⟩, h1⟩
  · exact (congrArg (edgeProjection M k) (h2 z hz)).trans (edgeProjection_edgeInclusion x)
  · exact (congrArg (edgeProjection M k) (h3 z hz)).trans (edgeProjection_edgeInclusion y)
  · exact (prod_antidiagonal_eq.subset (h4 z hz hz')).1
  · refine ((hV.mem_shift_edge_iff (k := k) (S := S) fun l => ?_).1 (h5 z hz hz')).1
    rw [h0, sub_self, norm_zero]
    norm_num

end Submanifold

/-! ### The signed numbers -/

/-- **The signed numbers of strips between points over an edge** are those of the part over it. -/
theorem IsResolved.exists_edgeOrientation {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {ι : M → E}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (M × (Fin (n + 1) → ℂ))}
    {L : (Fin (n + 1) → Bool) → Set M} {V : Set (M × (Fin (n + 1) → ℂ))} {L₀ : Set M}
    (hV : IsResolved (d := d) L V) (hA : IsSheared (fun _ => J) (planeShears (n + 1) ι R) A)
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p k z, 1 / 2 ≤ ‖p.2 k‖ →
      A t p (joinEquiv d (n + 1) (0, Pi.single k z)) =
        joinEquiv d (n + 1) (0, Pi.single k (Complex.I * z)))
    (hT : IsStraightPair (d := d + (n + 1)) (L₀ ×ˢ antidiagonal (n + 1)) (shiftPlanes 1 '' V))
    (hAt : IsTamedPath (L₀ ×ˢ antidiagonal (n + 1)) (shiftPlanes 1 '' V) A)
    (hc : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (n + 1)) → ℂ)
      (complexStructurePath (d := d + (n + 1)) (M × (Fin (n + 1) → ℂ))))
    (hr : IsRegularFor A (L₀ ×ˢ antidiagonal (n + 1)) (shiftPlanes 1 '' V))
    (hT' : IsStraightPair (d := d + 1) (L₀ ×ˢ antidiagonal 1) (shiftPlanes 1 '' edgePart V k S))
    (hAt' : IsTamedPath (L₀ ×ˢ antidiagonal 1) (shiftPlanes 1 '' edgePart V k S) (edgePath A k S))
    (hc' : IsAlmostComplexPath 𝓘(ℝ, Fin (d + 1) → ℂ)
      (complexStructurePath (d := d + 1) (M × (Fin 1 → ℂ)))) :
    IsRegularFor (edgePath A k S) (L₀ ×ˢ antidiagonal 1) (shiftPlanes 1 '' edgePart V k S) ∧
      ((∀ x ∈ (L₀ ×ˢ antidiagonal (n + 1)) ∩ shiftPlanes 1 '' V,
        ∀ y ∈ (L₀ ×ˢ antidiagonal (n + 1)) ∩ shiftPlanes 1 '' V, (EmbeddedKahler.rigidStrips A
          (L₀ ×ˢ antidiagonal (n + 1)) (shiftPlanes 1 '' V) x y).Finite) →
        ∀ o : CoherentOrientation
          ({A} : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (M × (Fin (n + 1) → ℂ))))
            (L₀ ×ˢ antidiagonal (n + 1)) (shiftPlanes 1 '' V),
        ∃ o' : CoherentOrientation
          ({edgePath A k S} : Set (EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (M × (Fin 1 → ℂ))))
            (L₀ ×ˢ antidiagonal 1) (shiftPlanes 1 '' edgePart V k S),
          ∀ x y x' y', edgeInclusion M k S x.1 = x'.1 → edgeInclusion M k S y.1 = y'.1 →
            o'.signedCount (edgePath A k S) x y (fun _ => True) =
              o.signedCount A x' y' (fun _ => True)) := by
  have hs := hV.isCrossedSection_edge (L₀ := L₀) (k := k) (S := S) hA hI
  have hf := isNormalCoordinate_edge (k := k) (S := S) hA
  have hr' := hs.isRegularFor hf hT hAt hT' hAt' hc' hr
  refine ⟨hr', fun hfin o => ?_⟩
  obtain ⟨o', ho⟩ := hs.exists_isRestriction (mem_singleton A) hA.isAlmostComplexPath o
  refine ⟨o', fun x y x' y' hx hy => ?_⟩
  obtain rfl : hs.point x = x' := Subtype.ext hx
  obtain rfl : hs.point y = y' := Subtype.ext hy
  exact ho.signedCount_eq_of_isNormalCoordinate hf hT hAt hc (mem_singleton A)
    (isSheared_edgePath hA).isAlmostComplexPath hr'
    (LeftInverse.injective edgeProjection_edgeInclusion)
    (hfin _ (hs.point x).2 _ (hs.point y).2) fun u hu => hV.exists_isDiscBetween_edge hA x.2 y.2 hu

end SymplecticKhovanov
