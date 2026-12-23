/-
Nodes carried along by diffeomorphisms of a four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Basic
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.DiffeomorphImage

/-!
# Transport of nodes

A diffeomorphism between four-manifolds carries a node of a field to a node of the image field,
and a node of the pullback of a function to a node of the function; if it is a flow map of one
manifold the two nodes differ by an ambient move.

## Main definitions

* `HandleCalculus.Cerf.Node.map N ψ`: the image of a node.

## Main results

* `HandleCalculus.Cerf.IsFieldNode.map`, `IsNodeOf.map`: the image is a node of the image;
* `HandleCalculus.Cerf.IsNodeOf.exists_isMove`: an ambient move from the node of the pullback.
-/

noncomputable section

open Set Filter Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

section Field

variable {n : ℕ} {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) ∞ M'] {X : M → EuclideanSpace ℝ (Fin n)} {f : M' → ℝ}

omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M'] in
/-- Zeros of the image field are images of zeros. -/
theorem fieldImage_eq_zero_iff (ψ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M') {q : M'} :
    fieldImage ψ X q = 0 ↔ X (ψ.symm q) = 0 :=
  ⟨fun h => (bijective_differential (ψ.isLocalDiffeomorph _) (by simp)).1
    (h.trans (map_zero _).symm), fun h => by rw [fieldImage, h, map_zero]⟩

omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M'] in
/-- The rate of a function along an image field is that of its pullback along the field. -/
theorem differential_fieldImage (ψ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M') (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (y : M') : differential (𝓡 n) 𝓘(ℝ, ℝ) f y (fieldImage ψ X y) =
      differential (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ ψ) (ψ.symm y) (X (ψ.symm y)) := by
  rw [differential_comp (hf.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) _),
    ψ.apply_symm_apply]
  rfl

end Field

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M}
  {f : M → ℝ} {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M']

/-- The image of a node under a diffeomorphism. -/
def Node.map (N : Node M) (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M') : Node M' where
  cut := N.cut ∘ ψ.symm
  count := N.count
  tube i p := ψ (N.tube i p)

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- The lower side of the image is the image of the lower side. -/
theorem Node.low_map (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M') : (N.map ψ).low = ψ '' N.low :=
  Set.ext fun y => ⟨fun h => ⟨ψ.symm y, h, ψ.apply_symm_apply y⟩,
    fun ⟨x, hx, e⟩ => by simpa [Node.low, Node.map, ← e] using hx⟩

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- The level of the image is the image of the level. -/
theorem Node.level_map (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M') : (N.map ψ).level = ψ '' N.level :=
  Set.ext fun y => ⟨fun h => ⟨ψ.symm y, h, ψ.apply_symm_apply y⟩,
    fun ⟨x, hx, e⟩ => by simpa [Node.level, Node.map, ← e] using hx⟩

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- The image of a system of tubes. -/
theorem IsTubeSystem.image {m : ℕ} {S : Set M} {T : Fin m → ℝ × ℂ → M} (h : IsTubeSystem S T)
    (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M') : IsTubeSystem (ψ '' S) fun i p => ψ (T i p) where
  contMDiff i := ψ.contMDiff.comp (h.contMDiff i)
  periodic i t w := congrArg ψ (h.periodic i t w)
  mfderiv_injective i p := by
    rw [show (fun p => ψ (T i p)) = ψ ∘ T i from rfl,
      mfderiv_comp p (ψ.mdifferentiable (by simp) _) ((h.contMDiff i).mdifferentiable (by simp) p)]
    exact (ψ.mfderivToContinuousLinearEquiv (by simp) (T i p)).injective.comp
      (h.mfderiv_injective i p)
  injective i j s t w w' e := h.injective i j s t w w' (ψ.injective e)
  mem i p := ⟨T i p, h.mem i p, rfl⟩

/-- A linear zero is carried to one of the image field. -/
theorem isLinearZero_fieldImage_iff (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M') {q : M'} {i : ℕ} :
    IsLinearZero (fieldImage ψ X) q i ↔ IsLinearZero X (ψ.symm q) i := by
  constructor
  · intro h
    refine h.map (e := ψ.symm) isOpen_univ (mem_univ _) (ψ.symm.isLocalDiffeomorph q) fun x _ => ?_
    have hc : (differential (𝓡 4) (𝓡 4) ψ.symm x).comp (differential (𝓡 4) (𝓡 4) ψ (ψ.symm x)) =
        differential (𝓡 4) (𝓡 4) (ψ.symm ∘ ψ) (ψ.symm x) := by
      rw [differential_comp (ψ.symm.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) _),
        ψ.apply_symm_apply]
    have hid : (ψ.symm ∘ ψ : M → M) = id := funext ψ.symm_apply_apply
    show X (ψ.symm x) = differential (𝓡 4) (𝓡 4) ψ.symm x (fieldImage ψ X x)
    have := DFunLike.congr_fun hc (X (ψ.symm x))
    rw [hid] at this
    refine Eq.trans ?_ this.symm
    exact (DFunLike.congr_fun (mfderiv_id (I := 𝓡 4) (x := ψ.symm x)) (X (ψ.symm x))).symm
  · intro h
    have h' := h.map (e := ψ) (Y := fieldImage ψ X) isOpen_univ (mem_univ _)
      (ψ.isLocalDiffeomorph _) fun x _ => by rw [fieldImage, ψ.symm_apply_apply]
    rwa [ψ.apply_symm_apply] at h'

/-- The image of a node of a field is a node of the image field. -/
theorem IsFieldNode.map (h : IsFieldNode X φ N) (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M') :
    IsFieldNode (fieldImage ψ X) (fun t y => ψ (φ t (ψ.symm y))) (N.map ψ) where
  contMDiff_field := contMDiff_fieldImage ψ h.contMDiff_field
  isFlow := h.isFlow.map ψ
  isLinearZero q hq := by
    obtain ⟨i, hi⟩ := h.isLinearZero _ ((fieldImage_eq_zero_iff ψ).1 hq)
    exact ⟨i, (isLinearZero_fieldImage_iff ψ).2 hi⟩
  isFlowCut := by
    refine ⟨h.isFlowCut.contMDiff.comp ψ.symm.contMDiff, fun y hy => ?_⟩
    have hcut : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (N.cut ∘ ψ.symm) (ψ (ψ.symm y)) :=
      (h.isFlowCut.contMDiff.comp ψ.symm.contMDiff).mdifferentiable (by simp) _
    have e : differential (𝓡 4) 𝓘(ℝ, ℝ) ((N.cut ∘ ψ.symm) ∘ ψ) (ψ.symm y) (X (ψ.symm y)) =
        differential (𝓡 4) 𝓘(ℝ, ℝ) (N.cut ∘ ψ.symm) (ψ (ψ.symm y))
          (differential (𝓡 4) (𝓡 4) ψ (ψ.symm y) (X (ψ.symm y))) := by
      rw [differential_comp hcut (ψ.mdifferentiable (by simp) _)]
      rfl
    rw [show (N.cut ∘ ψ.symm) ∘ ψ = N.cut from funext fun x => by simp] at e
    have := h.isFlowCut.pos (ψ.symm y) hy
    rw [e, ψ.apply_symm_apply] at this
    exact this
  neg_iff q i hi := h.neg_iff _ i ((isLinearZero_fieldImage_iff ψ).1 hi)
  noConnection x p q i hp hi hq hbot htop := ψ.symm.injective
    (h.noConnection _ _ _ i ((isLinearZero_fieldImage_iff ψ).1 hp) hi
      ((isLinearZero_fieldImage_iff ψ).1 hq) ((tendsto_conjugate_iff ψ).1 hbot)
      ((tendsto_conjugate_iff ψ).1 htop))
  isTubeSystem := by
    rw [Node.level_map]
    exact h.isTubeSystem.image ψ
  exists_boxes := by
    obtain ⟨c, hbox, hdis, hzero, hside⟩ := h.exists_boxes
    refine ⟨fun i => ψ ∘ c i, fun i => ⟨fun p hp => ?_, fun a ha b hb e =>
      (hbox i).injOn ha hb (ψ.injective e), fun p hp t ht => ?_⟩, fun i j hij => ?_,
      fun q => ?_, fun i s w => ?_⟩
    · exact ((hbox i).isLocalDiffeomorphAt p hp).comp (K := 𝓡 4) (P := M') (ψ.isLocalDiffeomorph _)
    · simp [(hbox i).flow_eq p hp t ht]
    · simp only [image_comp]
      exact (disjoint_image_iff ψ.injective).2 (hdis hij)
    · rw [isLinearZero_fieldImage_iff, hzero]
      exact exists_congr fun i => ⟨fun e => by simp [e], fun e => by simp [← e]⟩
    · obtain ⟨t, ht⟩ := hside i s w
      refine ⟨t, ?_⟩
      show ψ (φ t (ψ.symm (ψ (c i ((Circle.exp s : ℂ), squash w))))) = ψ (N.tube i (s, w))
      rw [ψ.symm_apply_apply, ht]

/-- A pseudo-gradient of a pullback is carried to one of the function. -/
theorem isPseudoGradient_fieldImage (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M') {f : M' → ℝ}
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hX : IsPseudoGradient (f ∘ ψ) X) : IsPseudoGradient f (fieldImage ψ X) := by
  refine ⟨contMDiff_fieldImage ψ hX.contMDiff_field, fun p hp => ?_, fun x hx => ?_⟩
  · refine (fieldImage_eq_zero_iff ψ).2 (hX.eq_zero _ ?_)
    rwa [isCriticalPoint_comp_diffeomorph_iff, ψ.apply_symm_apply]
  · rw [differential_fieldImage ψ hf x]
    refine hX.pos _ fun hc => hx ?_
    rwa [isCriticalPoint_comp_diffeomorph_iff, ψ.apply_symm_apply] at hc

/-- A node of a pullback is carried to one of the function. -/
theorem IsNodeOf.map (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M') {f : M' → ℝ}
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (h : IsNodeOf (f ∘ ψ) N) : IsNodeOf f (N.map ψ) :=
  let ⟨_, _, hX, hN⟩ := h
  ⟨_, _, isPseudoGradient_fieldImage ψ hf hX, hN.map ψ⟩

/-- A node of the pullback by a flow map is one ambient move from a node of the function. -/
theorem IsNodeOf.exists_isMove (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) (hψ : IsFlowMap ψ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (h : IsNodeOf (f ∘ ψ) N) :
    ∃ N', IsNodeOf f N' ∧ Node.IsMove N N' :=
  ⟨_, h.map ψ hf, h.isRegular, (h.map ψ hf).isRegular,
    .inl ⟨ψ, Equiv.refl _, hψ, (Node.low_map ψ).symm, (Node.level_map ψ).symm, fun _ _ => rfl⟩⟩

end HandleCalculus.Cerf
