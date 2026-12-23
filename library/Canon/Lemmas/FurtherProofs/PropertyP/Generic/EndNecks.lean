/-
Torus ends are necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TorusTime
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Global

/-!
# Torus ends as necks

The torus ends of a framed four-manifold are necks, and they may be added to the other necks of the
manifold.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.isNeck`: torus ends are necks.
* `FurtherProofs.PropertyP.IsTorusTime.isNeckSystem`: torus ends and other necks.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G} [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

namespace IsTorusTime

variable (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ) (k : κ) {O : Set ℝ}
  (hO : IsOpen O) (hOc : O.OrdConnected) (hO0 : O ⊆ Ioi 0)
include h hO0

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem image_slab_inter {K : Set ℝ} (hK : K ⊆ O) :
    (Φ k).coord '' slab (Ioi 0) ∩ τ ⁻¹' K = (Φ k).coord '' slab O ∩ τ ⁻¹' K := by
  refine Subset.antisymm ?_ (inter_subset_inter_left _ (image_mono (preimage_mono hO0)))
  rintro _ ⟨⟨y, hy, rfl⟩, hyK⟩
  have h1 : τ ((Φ k).coord y) ∈ K := hyK
  rw [h.apply_coord k hy] at h1
  exact ⟨⟨y, hK h1, rfl⟩, hyK⟩

include hO hOc

/-- **Torus ends are necks.** -/
theorem isNeck : IsNeck he τ ((Φ k).coord '' slab O) O where
  isOpen := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨y, hy, rfl⟩
    exact (Φ k).image_coord_mem_nhds he hO hO0 hy)
  contMDiffOn := h.contMDiff.contMDiffOn
  sum_sq x := by
    rintro ⟨y, hy, rfl⟩
    simp only [h.frameDeriv_eq k (hO0 hy), sq, (Φ k).sum_turnAt_mul_turnAt, if_true]
  frameDeriv_frameDeriv x i n := by
    rintro ⟨y, hy', rfl⟩
    have hy : 0 < y 0 := hO0 hy'
    have hd : MDifferentiableAt I 𝓘(ℝ) (frameDeriv e n τ) ((Φ k).coord y) :=
      (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn n))
        h.contMDiff).mdifferentiableAt (by simp)
    have h1 : ∀ l, pd l (fun z => frameDeriv e n τ ((Φ k).coord z)) y =
        pd l (fun z => (Φ k).turnAt z 0 n) y := fun l =>
      pd_congr (isOpen_slab isOpen_Ioi) (fun z hz => h.frameDeriv_eq k hz n) hy l
    have h2 : ∀ l, pd 0 (fun z => (Φ k).turnAt z l n) y = 0 := fun l => by
      have h3 : ∀ s : ℝ, (Φ k).turnAt (y + s • basisVec 0) l n = (Φ k).turnAt y l n := fun s => by
        simp [TorusEnd.turnAt, torusCoord_basisVec, endBasis]
      have h4 : HasDerivAt (fun s : ℝ => y + s • (basisVec 0 : Space 4)) (basisVec 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec 0 : Space 4)).const_add y
      have h5 : HasDerivAt (fun s : ℝ => (Φ k).turnAt (y + s • basisVec 0) l n)
          (pd 0 (fun z => (Φ k).turnAt z l n) (y + (0 : ℝ) • basisVec 0)) 0 :=
        ((Φ k).differentiable_turnAt l n _).hasFDerivAt.comp_hasDerivAt 0 h4
      rw [funext h3] at h5
      replace h5 := h5.unique (hasDerivAt_const 0 _)
      rwa [zero_smul, add_zero] at h5
    have h3 : ∀ l, pd l (fun z => (Φ k).turnAt z 0 n) y = ∑ j, ∑ m, (Φ k).turnAt y 0 j *
        (Φ k).turnAt y l m * structureFunction he j m n ((Φ k).coord y) := fun l => by
      have h4 := (Φ k).pd_turnAt_sub he hy 0 l n
      rwa [h2, zero_sub, neg_inj] at h4
    rw [(Φ k).frameDeriv_eq_sum hd hy]
    simp only [h1, h3, h.frameDeriv_eq k hy, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have h4 : ∀ m, ∑ l, (Φ k).turnAt y l i * ((Φ k).turnAt y 0 j * (Φ k).turnAt y l m *
          structureFunction he j m n ((Φ k).coord y)) =
        (∑ l, (Φ k).turnAt y l i * (Φ k).turnAt y l m) *
          ((Φ k).turnAt y 0 j * structureFunction he j m n ((Φ k).coord y)) := fun m => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [h4, (Φ k).sum_turnAt_mul_turnAt', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  isOpen_times := hO
  ordConnected := hOc
  mapsTo := by
    rintro _ ⟨y, hy, rfl⟩
    exact (h.apply_coord k (hO0 hy)).symm ▸ hy
  isCompact_inter K hK hKO :=
    h.image_slab_inter k hO0 hKO ▸ h.isCompact_inter k hK (hKO.trans hO0)

omit k in
/-- **Manifolds with torus ends and other necks.**  The slabs of the torus ends with the times in
`O` are further necks, on which the times in the closed set `B` are removed from the open set. -/
theorem isNeckSystem {ν : Type*} {Ω : Set M} {t : ν → M → ℝ} {N : ν → Set M} {T : ν → Set ℝ}
    (hS : IsNeckSystem G he Ω t N T) (hN : ∀ l, ∀ x ∈ N l, τ x ∉ O) {B : Set ℝ} (hB : IsClosed B)
    (hBO : B ⊆ O) : IsNeckSystem G he (Ω ∩ {x | τ x ∉ B}) (Sum.elim t fun _ => τ)
      (Sum.elim N fun k => (Φ k).coord '' slab O) (Sum.elim T fun _ => O) where
  isOpen := hS.isOpen.inter (hB.preimage h.contMDiff.continuous).isOpen_compl
  isNeck
    | .inl l => hS.isNeck l
    | .inr k => h.isNeck he k hO hOc hO0
  mem_or_exists_mem x := by
    by_cases hx : τ x ∈ B
    · obtain ⟨k, y, hy, hyx⟩ := h.exists_coord_eq (hO0 (hBO hx))
      refine .inr ⟨.inr k, y, ?_, hyx⟩
      show y 0 ∈ O
      exact hy ▸ hBO hx
    · rcases hS.mem_or_exists_mem x with hx' | ⟨l, hl⟩
      · exact .inl ⟨hx', hx⟩
      · exact .inr ⟨.inl l, hl⟩
  eq_of_mem := by
    have h1 : ∀ l k x, x ∈ N l → x ∉ (Φ k).coord '' slab O := fun l k x hx ⟨y, hy, hyx⟩ => by
      have h2 := hN l x hx
      rw [← hyx, h.apply_coord k (hO0 hy)] at h2
      exact h2 hy
    rintro (l | k) (l' | k') x hx hx'
    · exact congrArg _ (hS.eq_of_mem l l' x hx hx')
    · exact (h1 l k' x hx hx').elim
    · exact (h1 l' k x hx' hx).elim
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨y', hy', h2⟩ := hx'
      have h3 := congrArg τ h2
      rw [h.apply_coord k' (hO0 hy'), h.apply_coord k (hO0 hy)] at h3
      have h4 : (Φ k').toFun (y' 0, (torusCoord (Φ k').length y').2) =
        (Φ k).toFun (y 0, (torusCoord (Φ k).length y).2) := h2
      rw [h3] at h4
      exact congrArg _ (h.disjoint k k' _ _ _ (hO0 hy) h4.symm)
  smul_mem g x hx := ⟨hS.smul_mem g x hx.1, by
    show τ (g • x) ∉ B
    rw [h.smul]
    exact hx.2⟩
  smul_mem_neck
    | .inl l => hS.smul_mem_neck l
    | .inr k => fun g _ hx => (Φ k).smul_mem_image_coord g hO0 hx
  exists_inter_eq
    | .inl l => by
      obtain ⟨O', hO', h1⟩ := hS.exists_inter_eq l
      refine ⟨O', hO', Subset.antisymm (fun x hx => h1.subset ⟨hx.1, hx.2.1⟩) fun x hx =>
        ⟨hx.1, (h1.superset hx).2, fun hx' => hN l x hx.1 (hBO hx')⟩⟩
    | .inr k => by
      refine ⟨Bᶜ, hB.isOpen_compl, Subset.antisymm (fun x hx => ⟨hx.1, hx.2.2⟩) fun x hx =>
        ⟨hx.1, (hS.mem_or_exists_mem x).resolve_right ?_, hx.2⟩⟩
      obtain ⟨⟨y, hy, rfl⟩, -⟩ := hx
      rintro ⟨l, hl⟩
      exact hN l _ hl ((h.apply_coord k (hO0 hy)).symm ▸ hy)
  isPreconnected
    | .inl l => hS.isPreconnected l
    | .inr k => fun O' hO' hOc' hOO' => by
      have h1 := h.isPreconnected_inter k hOc' (hOO'.trans hO0)
      rw [h.image_slab_inter k hO0 hOO'] at h1
      exact h1.image _ continuous_quotient_mk'.continuousOn

end IsTorusTime

end FurtherProofs.PropertyP
