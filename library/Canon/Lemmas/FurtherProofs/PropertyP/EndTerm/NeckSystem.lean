/-
Product parts of framed four-manifolds as necks, and slab terms as terms of the slices.
-/
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductForm
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Slab
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Translates
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Continuation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation

/-!
# Product parts as necks

A part of a framed four-manifold which is a product of an interval with a closed three-manifold is a
neck in the sense of unique continuation, and the terms of the slices in a slab of it commute with
functions of the time.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isNeckSystem`: a product part is a neck.
* `FurtherProofs.PropertyP.Perturbation.IsSlabTerm.isSliced`: slab terms are terms of the slices.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {O K : Set ℝ} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductPart

variable (h : IsProductPart G f e O τ R j)
include h

/-- The group preserves the time. -/
theorem time_smul (g : G) {x : M} (hx : τ x ∈ O) : τ (g • x) = τ x := by
  obtain ⟨y, hy⟩ := h.exists_eq hx
  conv_lhs => rw [← hy, ← h.smul g _ y hx]
  exact h.height _ hx

/-- The part of the manifold with times in a set. -/
theorem preimage_eq (hKO : K ⊆ O) : τ ⁻¹' K = j '' (K ×ˢ univ) := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨y, hy⟩ := h.exists_eq (hKO hx)
    exact ⟨(τ x, y), ⟨hx, mem_univ y⟩, hy⟩
  · rintro _ ⟨p, hp, rfl⟩
    show τ (j p) ∈ K
    rw [h.height p (hKO hp.1)]
    exact hp.1

/-- Compact sets of times are compact parts of the manifold. -/
theorem isCompact_preimage [CompactSpace N] (hK : IsCompact K) (hKO : K ⊆ O) :
    IsCompact (τ ⁻¹' K) := by
  rw [h.preimage_eq hKO]
  exact (hK.prod isCompact_univ).image_of_continuousOn
    (j.continuousOn.mono fun p hp => h.mem_source (hKO hp.1))

variable [IsManifold J ∞ N] [FiniteDimensional ℝ E'] [BoundarylessManifold J N] [T2Space N]
  [CompactSpace N]

/-- The field of the time commutes with the fields of a frame which does not depend on it. -/
theorem frameDeriv_turn (hf : IsLocalFrameOn J E' ∞ f univ) (i k : Fin 4) (p : ℝ × N) :
    frameDeriv (turnedFrame f R) i (fun p => R p.2 0 k) p =
      ∑ l, R p.2 0 l * structureFunction (h.isLocalFrameOn hf) l i k p := by
  have hR : ∀ m, MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) (fun p : ℝ × N => R p.2 m k) p :=
    fun m => ((h.contMDiff_turn m k).comp contMDiff_snd).mdifferentiableAt (by simp)
  have hA : ∀ p, frameMatrix (h.isLocalFrameOn hf) (cylinderFrame f) p = R p.2 := fun p =>
    frameMatrix_eq _ fun i => cylinderFrame_eq_sum h.turn_mem i p
  have h1 : ∀ m : Fin 4, frameDeriv (cylinderFrame f) m (fun p => R p.2 0 k) p =
      ∑ a, ∑ b, R p.2 0 a * R p.2 m b * structureFunction (h.isLocalFrameOn hf) a b k p :=
    fun m => by
      have h2 := sum_structureFunction_mul_frameMatrix (h.isLocalFrameOn hf)
        (isLocalFrameOn_cylinderFrame hf) 0 m k p
      have h3 : frameDeriv (cylinderFrame f) 0 (fun p : ℝ × N => R p.2 m k) p = 0 := by
        rw [frameDeriv_cylinderFrame_zero (hR m)]
        exact deriv_const p.1 (R p.2 m k)
      simp only [hA, structureFunction_cylinderFrame_eq_zero hf (.inl rfl), zero_mul,
        Finset.sum_const_zero, h3, add_zero] at h2
      exact (sub_eq_zero.1 h2.symm).symm
  have h4 : frameDeriv (turnedFrame f R) i (fun p => R p.2 0 k) p =
      ∑ m, R p.2 m i * frameDeriv (cylinderFrame f) m (fun p => R p.2 0 k) p := by
    unfold frameDeriv turnedFrame
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [h4]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have h5 : ∀ b, ∑ m, R p.2 m i * (R p.2 0 a * R p.2 m b *
      structureFunction (h.isLocalFrameOn hf) a b k p) = (∑ m, R p.2 m i * R p.2 m b) *
        (R p.2 0 a * structureFunction (h.isLocalFrameOn hf) a b k p) := fun b => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp only [h5, sum_column_mul_column (h.turn_mem p.2), ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **A product part is a neck.** -/
theorem isNeck (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (hO : IsOpen O) (hO' : O.OrdConnected) : IsNeck he τ (τ ⁻¹' O) O where
  isOpen := (congrArg IsOpen h.target_eq).mp j.open_target
  contMDiffOn := h.contMDiffOn_time
  sum_sq x hx := by
    obtain ⟨y, hy⟩ := h.exists_eq hx
    have h1 := sum_row_mul_row (h.turn_mem y) 0 0
    rw [if_pos rfl] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← hy, h.frameDeriv_time (p := (τ x, y)) hx, sq]
  frameDeriv_frameDeriv x i k hx := by
    obtain ⟨y, hy⟩ := h.exists_eq hx
    have h1 := h.frameDeriv_turn hf i k (τ x, y)
    have h2 : τ ⁻¹' O ∈ 𝓝 x := ((congrArg IsOpen h.target_eq).mp j.open_target).mem_nhds hx
    have h3 : (fun x => R (j.symm x).2 0 k) =ᶠ[𝓝 x] frameDeriv e k τ := by
      filter_upwards [h2] with z hz
      have h4 := h.frameDeriv_time (p := j.symm z) ((h.symm_fst hz).symm ▸ hz) k
      rwa [j.right_inv (h.target_eq.superset hz), eq_comm] at h4
    have h4 : MDifferentiableAt I 𝓘(ℝ) (frameDeriv e k τ) x := by
      refine (ContMDiffAt.congr_of_eventuallyEq ?_ h3.symm).mdifferentiableAt (n := ∞) (by simp)
      exact (h.contMDiff_turn 0 k).contMDiffAt.comp x ((contMDiff_snd.comp_contMDiffOn
        (h.contMDiffOn_symm.mono h.target_eq.superset)).contMDiffAt h2)
    rw [← hy] at h4
    have h5 := h.frameDeriv_comp (p := (τ x, y)) hx h4 i
    have h6 : (fun p => frameDeriv e k τ (j p)) =ᶠ[𝓝 (τ x, y)] fun p => R p.2 0 k := by
      filter_upwards [h.eventually_mem (p := (τ x, y)) hx] with p hp using h.frameDeriv_time hp k
    rw [frameDeriv_eq_of_eventuallyEq h6, h1, hy] at h5
    rw [← h5]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h.structureFunction_eq hf he (p := (τ x, y)) hx, ← h.frameDeriv_time (p := (τ x, y)) hx, hy]
  isOpen_times := hO
  ordConnected := hO'
  mapsTo := fun _ hx => hx
  isCompact_inter K hK hKO := by
    rw [← preimage_inter, inter_eq_right.2 hKO]
    exact h.isCompact_preimage hK hKO

/-- A product part is a neck. -/
theorem isNeckSystem [PreconnectedSpace N] [T2Space M] (hf : IsLocalFrameOn J E' ∞ f univ)
    (he : IsLocalFrameOn I E ∞ e univ) (hO : IsOpen O) (hO' : O.OrdConnected) (hK : IsCompact K)
    (hKO : K ⊆ O) : IsNeckSystem G he {x | τ x ∈ O → τ x ∉ K} (fun _ : Unit => τ)
      (fun _ => τ ⁻¹' O) fun _ => O where
  isOpen := by
    have h1 : {x | τ x ∈ O → τ x ∉ K} = (τ ⁻¹' K)ᶜ := by
      ext x
      exact ⟨fun hx hxK => hx (hKO hxK) hxK, fun hx _ => hx⟩
    rw [h1]
    exact (h.isCompact_preimage hK hKO).isClosed.isOpen_compl
  isNeck _ := h.isNeck hf he hO hO'
  mem_or_exists_mem x := or_iff_not_imp_left.2 fun hx => ⟨(), (Classical.not_imp.1 hx).1⟩
  eq_of_mem _ _ _ _ _ := rfl
  smul_mem g x hx hgx := by
    have h1 := h.time_smul g⁻¹ hgx
    rw [inv_smul_smul] at h1
    rw [← h1]
    exact hx (h1 ▸ hgx)
  smul_mem_neck _ g x hx := (congrArg (· ∈ O) (h.time_smul g hx)).mpr hx
  exists_inter_eq _ := ⟨Kᶜ, hK.isClosed.isOpen_compl, by
    ext x
    exact and_congr_right fun hx => ⟨fun h1 => h1 hx, fun h1 _ => h1⟩⟩
  isPreconnected _ O' _ hO'c hO'O := by
    refine IsPreconnected.image ?_ _ continuous_quotient_mk'.continuousOn
    rw [← preimage_inter, inter_eq_right.2 hO'O, h.preimage_eq hO'O]
    exact (hO'c.isPreconnected.prod isPreconnected_univ).image _
      (j.continuousOn.mono fun p hp => h.mem_source (hO'O hp.1))

end IsProductPart

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold J ∞ N]
  {hf : IsLocalFrameOn J E' ∞ f univ}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  {T : SliceTerm hf q} {P : Perturbation (I := I) e q} {ρ : ℝ → ℝ}

/-- **A slab term depends on the slices only.** -/
theorem Perturbation.IsSlabTerm.isSliced (hP : P.IsSlabTerm T O τ R j ρ)
    (h : IsProductPart G f e O τ R j) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hK : tsupport ρ ⊆ K) :
    P.IsSliced {x | τ x ∈ O → τ x ∉ K} (fun _ : Unit => τ) fun _ => τ ⁻¹' O := by
  have h0 : ∀ {A a}, IsConnection I q A → IsConnection I q a → ∀ x, τ x ∉ O →
      ∀ i, P.deriv A a i x = 0 := fun hA ha x hx i => by
    have h1 := P.formSize_deriv_le x hA ha
    rw [hP.majorant_eq_zero _ hx, nonpos_iff_eq_zero] at h1
    exact enorm_eq_zero.1 (Finset.sum_eq_zero_iff.1 h1 i (Finset.mem_univ i))
  have hs : ∀ {A}, IsConnection I q A → ∀ {t}, t ∈ O →
      IsConnection J q fun (i : Fin 3) y => productForm R j A i.succ (t, y) := fun hA t hts =>
    (h.isConnectionPath he ht ht' hA (φ := fun _ => t) contDiff_const fun _ => hts).isConnection 0
  have h1 : ∀ {A a}, IsConnection I q A → IsConnection I q a → ∀ i x y, τ x ∈ O → j (τ x, y) = x →
      ∑ k, selfDualTurn (R y) i k • P.deriv A a k x =
        ρ (τ x) • T.deriv (fun i y => productForm R j A i.succ (τ x, y))
          (fun i y => productForm R j a i.succ (τ x, y)) i y := fun hA ha i x y hx hy => by
    have h2 := hP.deriv_eq i y hA ha hx
    rwa [hy] at h2
  refine ⟨fun {A a} hA ha ha0 => ?_, fun {A a φ} hA ha hφ => ?_⟩ <;> funext i x
  · by_cases hx : τ x ∈ O
    swap
    · exact h0 hA ha x hx i
    obtain ⟨y, hy⟩ := h.exists_eq hx
    refine congrFun (eq_zero_of_sum_selfDualTurn (h.turn_mem y) (w := fun k => P.deriv A a k x)
      fun i => ?_) i
    rw [h1 hA ha i x y hx hy]
    by_cases hρ : τ x ∈ K
    · have h3 : (fun (i : Fin 3) y => productForm R j a i.succ (τ x, y)) = 0 := by
        funext i y
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [ha0 k _ fun h4 => ?_, smul_zero]
        rw [mem_ofPred_eq, h.height (τ x, y) hx] at h4
        exact h4 hx hρ
      have h4 := T.deriv_smul 0 (hs hA hx) (hs ha hx)
      rw [zero_smul, zero_smul] at h4
      rw [h3, h4]
      exact smul_zero _
    · rw [image_eq_zero_of_notMem_tsupport fun h4 => hρ (hK h4), zero_smul]
  · have haφ := ha.fun_smul hφ.contMDiff hφ.smul
    by_cases hx : τ x ∈ O
    swap
    · rw [h0 hA haφ x hx i, h0 hA ha x hx i, smul_zero]
    obtain ⟨y, hy⟩ := h.exists_eq hx
    refine sub_eq_zero.1 (congrFun (eq_zero_of_sum_selfDualTurn (h.turn_mem y)
      (w := fun k => P.deriv A (fun i x => φ x • a i x) k x - φ x • P.deriv A a k x) fun i => ?_) i)
    have h3 : ∀ y', φ (j (τ x, y')) = φ x := fun y' => by
      have h4 := h.height (τ x, y') hx
      exact hφ.eq_of_mem () _ _ ((congrArg (· ∈ O) h4).mpr hx) hx h4
    have h4 : (fun (i : Fin 3) y => productForm R j (fun i x => φ x • a i x) i.succ (τ x, y)) =
        φ x • fun (i : Fin 3) y => productForm R j a i.succ (τ x, y) := by
      funext i y'
      simp only [productForm, h3, Pi.smul_apply, Finset.smul_sum, smul_comm _ (φ x)]
    simp only [smul_sub, Finset.sum_sub_distrib, smul_comm _ (φ x), ← Finset.smul_sum]
    rw [h1 hA haφ i x y hx hy, h1 hA ha i x y hx hy, h4, T.deriv_smul _ (hs hA hx) (hs ha hx),
      Pi.smul_apply, Pi.smul_apply, smul_comm, sub_self]

end FurtherProofs.PropertyP
