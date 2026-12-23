/-
Ambient coordinates for maps into a compact Lie group.
-/
import Canon.Lemmas.Manifold.EmbeddedFactor
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Ambient coordinates on a compact Lie group

A compact Lie group embeds in some `ℝⁿ` in such a way that its multiplication, its inversion and
the charts obtained from one chart at the identity by left translations are restrictions of smooth
maps between vector spaces.  Composition with these maps gives the structure of groups of maps
into the group.

## Main results

* `LieGroup.exists_globalChart`: a chart at the identity as two smooth maps defined everywhere.
* `LieGroup.nonempty_ambientCoordinates`: the ambient coordinates.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G]

variable (I G) in
/-- An embedding `e` of the group in `ℝⁿ`, smooth maps on vector spaces that induce multiplication
and inversion, and smooth maps `toChart`, `ofChart` that, for each `g`, induce on a neighbourhood
of `g` a chart with values in `B` and its inverse. -/
structure AmbientCoordinates where
  /-- The dimension of the ambient space. -/
  n : ℕ
  /-- The embedding. -/
  e : G → Fin n → ℝ
  /-- The multiplication. -/
  mul : (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ
  /-- The inversion. -/
  inv : (Fin n → ℝ) → Fin n → ℝ
  /-- The charts. -/
  toChart : (Fin n ⊕ Fin n → ℝ) → Fin (Module.finrank ℝ E) → ℝ
  /-- The inverses of the charts. -/
  ofChart : (Fin n ⊕ Fin (Module.finrank ℝ E) → ℝ) → Fin n → ℝ
  /-- The pairs `(e g, e h)` with `h` in the domain of the chart at `g` lie in this set. -/
  O : Set (Fin n ⊕ Fin n → ℝ)
  /-- The range of the charts. -/
  B : Set (Fin (Module.finrank ℝ E) → ℝ)
  /-- The embedding is smooth. -/
  contMDiff_e : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ e
  /-- The embedding is closed. -/
  isClosedEmbedding_e : IsClosedEmbedding e
  /-- The embedding is an immersion. -/
  injective_mfderiv_e : ∀ g, Injective (mfderiv I 𝓘(ℝ, Fin n → ℝ) e g)
  /-- The multiplication is smooth. -/
  contDiff_mul : ContDiff ℝ ∞ mul
  /-- The multiplication is that of the group. -/
  mul_e : ∀ g h, mul (Sum.elim (e g) (e h)) = e (g * h)
  /-- The inversion is smooth. -/
  contDiff_inv : ContDiff ℝ ∞ inv
  /-- The inversion is that of the group. -/
  inv_e : ∀ g, inv (e g) = e g⁻¹
  /-- The charts are smooth. -/
  contDiff_toChart : ContDiff ℝ ∞ toChart
  /-- The inverses of the charts are smooth. -/
  contDiff_ofChart : ContDiff ℝ ∞ ofChart
  /-- The domains are open. -/
  isOpen_O : IsOpen O
  /-- The range is open. -/
  isOpen_B : IsOpen B
  /-- Each point is in the domain of its chart. -/
  mem_O : ∀ g, Sum.elim (e g) (e g) ∈ O
  /-- The inverse charts invert the charts on the right. -/
  toChart_ofChart : ∀ g, ∀ v ∈ B, ∃ h, e h = ofChart (Sum.elim (e g) v) ∧
    Sum.elim (e g) (e h) ∈ O ∧ toChart (Sum.elim (e g) (e h)) = v
  /-- The inverse charts invert the charts on the left. -/
  ofChart_toChart : ∀ g h, Sum.elim (e g) (e h) ∈ O → toChart (Sum.elim (e g) (e h)) ∈ B ∧
    ofChart (Sum.elim (e g) (toChart (Sum.elim (e g) (e h)))) = e h

variable (I G) in
/-- A chart at the identity given by smooth maps `p : G → E` and `q : E → G` that are inverse to
each other between neighbourhoods `N` of `1` and `B` of `0`. -/
theorem exists_globalChart :
    ∃ (p : G → E) (q : E → G) (N : Set G) (B : Set E),
      ContMDiff I 𝓘(ℝ, E) ∞ p ∧ ContMDiff 𝓘(ℝ, E) I ∞ q ∧ IsOpen N ∧ (1 : G) ∈ N ∧ IsOpen B ∧
      (0 : E) ∈ B ∧ p 1 = 0 ∧ (∀ g ∈ N, p g ∈ B ∧ q (p g) = g) ∧
      ∀ v ∈ B, q v ∈ N ∧ p (q v) = v := by
  let φ := extChartAt I (1 : G)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((isOpen_extChartAt_target (I := I) (1 : G)).mem_nhds (mem_extChartAt_target 1))
  let b : ContDiffBump (0 : E) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  have hb : ∀ v : E, φ 1 + b v • v ∈ Metric.ball (φ 1) δ := fun v => by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg b.nonneg]
    by_cases hv : v ∈ Metric.ball (0 : E) b.rOut
    · refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) b.le_one) ?_
      rw [Metric.mem_ball, dist_zero_right] at hv
      exact hv.trans (by simp only [b]; linarith)
    · rw [← b.support_eq, notMem_support] at hv
      rw [hv, zero_mul]
      exact hδ
  let f : SmoothBumpFunction I (1 : G) := Classical.arbitrary _
  let N₀ : Set G := interior {g | g ∈ φ.source ∧ f g = 1}
  have h1N₀ : (1 : G) ∈ N₀ := mem_interior_iff_mem_nhds.2 (inter_mem
    ((isOpen_extChartAt_source (I := I) (1 : G)).mem_nhds (mem_extChartAt_source 1))
    f.eventuallyEq_one)
  let p : G → E := fun g => f g • (φ g - φ 1)
  let q : E → G := fun v => φ.symm (φ 1 + b v • v)
  have hp : ContMDiff I 𝓘(ℝ, E) ∞ p := f.contMDiff_smul
    ((contMDiffOn_extChartAt (I := I) (x := (1 : G))).sub contMDiffOn_const)
  have hq : ContMDiff 𝓘(ℝ, E) I ∞ q := (contMDiffOn_extChartAt_symm (1 : G)).comp_contMDiff
    (contDiff_const.add (b.contDiff.smul contDiff_id)).contMDiff fun v => hball (hb v)
  have hp1 : p 1 = 0 := by simp [p]
  have hpq : ∀ v ∈ Metric.ball (0 : E) b.rIn, q v ∈ φ.source ∧ φ (q v) = φ 1 + v := fun v hv => by
    have h : b v = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hv)
    simp only [q, h, one_smul]
    have ht : φ 1 + v ∈ φ.target := hball (by
      rw [Metric.mem_ball, dist_self_add_left]
      rw [Metric.mem_ball, dist_zero_right] at hv
      exact hv.trans (by simp only [b]; linarith))
    exact ⟨φ.map_target ht, φ.right_inv ht⟩
  have hqp : ∀ g, g ∈ N₀ → p g ∈ Metric.ball (0 : E) b.rIn → q (p g) = g := fun g hg hpg => by
    obtain ⟨hs, hf⟩ := interior_subset hg
    have h : b (p g) = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hpg)
    simp only [q, h, one_smul]
    simp only [p, hf, one_smul, add_sub_cancel]
    exact φ.left_inv hs
  refine ⟨p, q, N₀ ∩ p ⁻¹' Metric.ball 0 b.rIn, Metric.ball 0 b.rIn ∩ q ⁻¹' N₀, hp, hq,
    isOpen_interior.inter (Metric.isOpen_ball.preimage hp.continuous),
    ⟨h1N₀, by simp [hp1, b.rIn_pos]⟩,
    Metric.isOpen_ball.inter (isOpen_interior.preimage hq.continuous),
    ⟨Metric.mem_ball_self b.rIn_pos, ?_⟩, hp1, fun g hg => ?_, fun v hv => ?_⟩
  · show q 0 ∈ N₀
    simp only [q, smul_zero, add_zero]
    rw [show φ.symm (φ 1) = 1 from φ.left_inv (mem_extChartAt_source 1)]
    exact h1N₀
  · have h := hqp g hg.1 hg.2
    exact ⟨⟨hg.2, show q (p g) ∈ N₀ by rw [h]; exact hg.1⟩, h⟩
  · obtain ⟨hs, hφ⟩ := hpq v hv.1
    have hpv : p (q v) = v := by
      simp only [p, (interior_subset hv.2).2, one_smul, hφ, add_sub_cancel_left]
    exact ⟨⟨hv.2, by rw [mem_preimage, hpv]; exact hv.1⟩, hpv⟩

variable [CompactSpace G]

variable (I G) in
/-- **Ambient coordinates** exist on a compact Lie group. -/
theorem nonempty_ambientCoordinates : Nonempty (AmbientCoordinates I G) := by
  obtain ⟨n, e₀, he₀, hemb₀, hd₀⟩ := exists_embedding_euclidean_of_compact (I := I) (M := G)
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let e : G → Fin n → ℝ := L ∘ e₀
  have he : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ e :=
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin n → ℝ).contMDiff.comp he₀
  have hemb : IsClosedEmbedding e := L.toHomeomorph.isClosedEmbedding.comp hemb₀
  have hd : ∀ g, Injective (mfderiv I 𝓘(ℝ, Fin n → ℝ) e g) := fun g => by
    have h := mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) g
      ((L : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin n → ℝ).contMDiff.mdifferentiableAt
        (n := ∞) (x := e₀ g) (by simp))
      ((he₀ g).mdifferentiableAt (by simp))
    rw [show e = ⇑(L : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin n → ℝ) ∘ e₀ from rfl, h,
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin n → ℝ).hasMFDerivAt.mfderiv]
    exact L.injective.comp (hd₀ g)
  -- the product group and the product with the model space, embedded
  let J₂ : ((Fin n → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin n ⊕ Fin n → ℝ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin n) (Fin n) fun _ => ℝ).symm
  let d := Module.finrank ℝ E
  let Φ : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  let J₁ : ((Fin n → ℝ) × E) ≃L[ℝ] (Fin n ⊕ Fin d → ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).prodCongr Φ).trans
      (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin n) (Fin d) fun _ => ℝ).symm
  have hinj₂ : ∀ x : G × G, Injective (mfderiv (I.prod I) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
      (Prod.map e e) x) := fun x => by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, mfderiv_prodMap
      ((he _).mdifferentiableAt (by simp)) ((he _).mdifferentiableAt (by simp))]
    exact (hd x.1).prodMap (hd x.2)
  have hinj₁ : ∀ x : G × E, Injective (mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, (Fin n → ℝ) × E)
      (Prod.map e id) x) := fun x => by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, mfderiv_prodMap
      ((he _).mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact (hd x.1).prodMap injective_id
  have he₂ : ContMDiff (I.prod I) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ∞ (Prod.map e e) :=
    (he.comp contMDiff_fst).prodMk_space (he.comp contMDiff_snd)
  have he₁ : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, (Fin n → ℝ) × E) ∞ (Prod.map e id) :=
    (he.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hemb₂ : IsClosedEmbedding (Prod.map e e) := hemb.prodMap hemb
  have hemb₁ : IsClosedEmbedding (Prod.map e (id : E → E)) := hemb.prodMap IsClosedEmbedding.id
  obtain ⟨p, q, N, B, hp, hq, hN, h1N, hB, h0B, -, hpq, hqp⟩ := exists_globalChart I G
  obtain ⟨mul, hmul, hmul'⟩ := Manifold.exists_contDiff_factor he₂ hemb₂ hinj₂
    (f := fun x : G × G => e (x.1 * x.2)) (he.comp (contMDiff_mul I ∞))
  obtain ⟨inv, hinv, hinv'⟩ := Manifold.exists_contDiff_factor he hemb hd
    (f := fun x : G => e x⁻¹) (he.comp contMDiff_id.inv)
  obtain ⟨Q, hQ, hQ'⟩ := Manifold.exists_contDiff_factor he₂ hemb₂ hinj₂
    (f := fun x : G × G => Φ (p (x.1⁻¹ * x.2)))
    ((Φ : E →L[ℝ] Fin d → ℝ).contMDiff.comp (hp.comp (contMDiff_fst.inv.mul contMDiff_snd)))
  obtain ⟨P, hP, hP'⟩ := Manifold.exists_contDiff_factor he₁ hemb₁ hinj₁
    (f := fun x : G × E => e (x.1 * q x.2))
    (he.comp (contMDiff_fst.mul (hq.comp contMDiff_snd)))
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨O, hO, hO'⟩ := hemb₂.isEmbedding.isInducing.isOpen_iff.1
    (hN.preimage ((continuous_fst.inv).mul continuous_snd : Continuous fun x : G × G =>
      x.1⁻¹ * x.2))
  have hOiff : ∀ g h, J₂.symm (Sum.elim (e g) (e h)) ∈ O ↔ g⁻¹ * h ∈ N := fun g h =>
    Iff.of_eq (congrArg (fun S : Set (G × G) => (g, h) ∈ S) hO')
  have hJ₂ : ∀ g h, J₂.symm (Sum.elim (e g) (e h)) = Prod.map e e (g, h) := fun g h => rfl
  have hJ₁ : ∀ g (v : Fin d → ℝ),
      J₁.symm (Sum.elim (e g) v) = Prod.map e id (g, Φ.symm v) := fun g v => rfl
  refine ⟨⟨n, e, mul ∘ J₂.symm, inv, Q ∘ J₂.symm, P ∘ J₁.symm, J₂.symm ⁻¹' O, Φ.symm ⁻¹' B,
    he, hemb, hd, hmul.comp J₂.symm.contDiff, fun g h => hmul' (g, h), hinv, hinv',
    hQ.comp J₂.symm.contDiff, hP.comp J₁.symm.contDiff, hO.preimage J₂.symm.continuous,
    hB.preimage Φ.symm.continuous, fun g => ?_, fun g v hv => ?_, fun g h hgh => ?_⟩⟩
  · rw [mem_preimage, hOiff, inv_mul_cancel]
    exact h1N
  · obtain ⟨hqN, hpqv⟩ := hqp _ hv
    refine ⟨g * q (Φ.symm v), (hP' (g, Φ.symm v)).symm, ?_, ?_⟩
    · rw [mem_preimage, hOiff, inv_mul_cancel_left]
      exact hqN
    · rw [comp_apply, hJ₂, hQ', inv_mul_cancel_left, hpqv, Φ.apply_symm_apply]
  · rw [mem_preimage, hOiff] at hgh
    obtain ⟨hpB, hqp'⟩ := hpq _ hgh
    simp only [comp_apply, hJ₂, hQ', mem_preimage, Φ.symm_apply_apply, hJ₁]
    refine ⟨hpB, ?_⟩
    rw [hP']
    simp only [hqp', mul_inv_cancel_left]

end LieGroup
