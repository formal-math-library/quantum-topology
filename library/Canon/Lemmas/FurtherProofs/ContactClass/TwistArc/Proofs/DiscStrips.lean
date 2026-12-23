/-
Strips across a bordered surface beside a disc.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips
import Canon.Lemmas.Surface.BorderedClassification
import Canon.Lemmas.Surface.InteriorModelUnoriented
import Canon.Lemmas.Surface.StandardGenerators.BoundaryCircles
import Canon.Lemmas.Topology.DiffOfPieces

/-!
# Strips beside a disc

A compact connected oriented surface with boundary is a disc with bands.  The middles of the bands
do not separate it, and a diffeomorphism moves any given disc off the bands.

## Main results

* `FurtherProofs.ContactClass.exists_diffeomorph_ball_mem`: a ball moves into an open set.
* `FurtherProofs.ContactClass.isPreconnected_sdiff_ball`: a disc does not separate a surface.
* `FurtherProofs.ContactClass.exists_crossStrips_ball`: strips beside a disc.
-/

open Set Function Filter Topology Metric AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact FarFloer.Contact.BandedDisc

section Move

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- **A ball moves into an open set** by a diffeomorphism with compact support in a connected open
set of interior points that contains the ball and meets the open set. -/
theorem exists_diffeomorph_ball_mem {W O : Set M} (hWo : IsOpen W) (hW : IsPreconnected W)
    (hWi : ∀ x ∈ W, I.IsInteriorPoint x) {i : EuclideanSpace ℝ (Fin n) → M}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ i) (hinj : Injective i)
    (hiW : ∀ v, i v ∈ W) (hO : IsOpen O) (hOW : (O ∩ W).Nonempty) :
    ∃ g : M ≃ₘ^∞⟮I, I⟯ M, (∃ C, IsCompact C ∧ C ⊆ W ∧ ∀ x ∉ C, g x = x) ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g (i v) ∈ O := by
  obtain ⟨a, haO, haW⟩ := hOW
  obtain ⟨φ, hφ, -, L, hL, hLW, hφL⟩ :=
    Manifold.exists_diffeomorph_apply_eq_compactlySupported hWo hW hWi (hiW 0) haW
  -- a small ball goes into the open set
  have hc : Continuous (φ ∘ i) := φ.continuous.comp hi.contMDiff.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((hO.preimage hc).mem_nhds (show φ (i 0) ∈ O from hφ ▸ haO))
  -- the given ball shrinks to it
  have hd : ∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt (fun v => (ε / 2) • v)
      ((ε / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := fun x =>
    (hasFDerivAt_id x).const_smul (ε / 2)
  have hε2 : ε / 2 ≠ 0 := (half_pos hε).ne'
  obtain ⟨σ, C, hC, hσC, hσ⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball
    (f := fun v : EuclideanSpace ℝ (Fin n) => (ε / 2) • v) isOpen_univ (subset_univ _)
    (by fun_prop) (smul_right_injective _ hε2).injOn (fun x _ => by
      rw [(hd x).fderiv]
      exact ⟨smul_right_injective _ hε2, fun y => ⟨(ε / 2)⁻¹ • y, smul_inv_smul₀ hε2 y⟩⟩) (by
      rw [(hd 0).fderiv]
      show 0 < LinearMap.det ((ε / 2) • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos (half_pos hε) _)
  obtain ⟨g, -, hg, hgC⟩ := Manifold.exists_diffeomorph_extend_ball hi hinj σ hC hσC
  refine ⟨g.trans φ, ⟨i '' C ∪ L, (hC.image hi.contMDiff.continuous).union hL,
    union_subset (image_subset_iff.2 fun v _ => hiW v) hLW, fun x hx => ?_⟩, fun v hv => ?_⟩
  · exact (congrArg φ (hgC x fun h => hx (Or.inl h))).trans (hφL x fun h => hx (Or.inr h))
  · show φ (g (i v)) ∈ O
    rw [hg, hσ v hv]
    refine hball (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le]
    nlinarith [mem_closedBall_zero_iff.1 hv, norm_nonneg v]

end Move

/-- **A closed disc does not separate a surface.** -/
theorem isPreconnected_sdiff_ball {X : Type*} [TopologicalSpace X] [T2Space X] {W : Set X}
    (hWo : IsOpen W) (hW : IsPreconnected W) {i : EuclideanSpace ℝ (Fin 2) → X}
    (hi : IsOpenEmbedding i) (hsub : i '' closedBall 0 1 ⊆ W) :
    IsPreconnected (W \ i '' closedBall 0 1) := by
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    1).exists_thickening_subset_open (hWo.preimage hi.continuous) (image_subset_iff.1 hsub)
  rw [thickening_closedBall hδ zero_le_one] at hδW
  refine hW.diff_of_pieces (N := fun _ : Unit => i '' ball 0 (δ + 1))
    ((isCompact_closedBall 0 1).image hi.continuous).isClosed
    (fun _ => hi.isOpenMap _ isOpen_ball) (fun _ => image_subset_iff.2 hδW)
    (fun j k hjk => absurd (Subsingleton.elim j k) hjk) (fun x hx =>
      mem_iUnion.2 ⟨(), image_mono (closedBall_subset_ball (by linarith)) hx.2⟩) fun _ => ?_
  -- the ring about the disc
  rw [← image_sdiff hi.injective]
  refine IsPreconnected.image ?_ i hi.continuous.continuousOn
  have h : ball (0 : EuclideanSpace ℝ (Fin 2)) (δ + 1) \ closedBall 0 1 =
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 • p.2) '' (Ioo 1 (δ + 1) ×ˢ sphere 0 1) := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      rw [mem_ball_zero_iff] at h1
      rw [mem_closedBall_zero_iff, not_le] at h2
      have h0 : ‖v‖ ≠ 0 := by linarith
      exact ⟨(‖v‖, ‖v‖⁻¹ • v), ⟨⟨h2, h1⟩, by simp [norm_smul, h0]⟩, smul_inv_smul₀ h0 v⟩
    · rintro ⟨⟨t, v⟩, ⟨⟨h1, h2⟩, hv⟩, rfl⟩
      have e : ‖t • v‖ = t := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hv, mul_one, Real.norm_of_nonneg (by linarith)]
      exact ⟨mem_ball_zero_iff.2 (e.trans_lt h2), fun hm =>
        h1.not_ge (e ▸ mem_closedBall_zero_iff.1 hm)⟩
  rw [h]
  refine (isPreconnected_Ioo.prod (isPreconnected_sphere ?_ 0 1)).image _ (by fun_prop)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- A strip of half the width has the same middle. -/
theorem image_half_middle {X : Type*} (f : ℝ × ℝ → X) :
    (fun p : ℝ × ℝ => f (p.1, p.2 / 2)) '' (Icc 0 1 ×ˢ {0}) = f '' (Icc 0 1 ×ˢ {0}) :=
  image_congr fun p hp => by rw [show p.2 / 2 = p.2 by rw [mem_singleton_iff.1 hp.2, zero_div]]

section Model

variable {X K : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K] {d : ℕ}
  {e : Fin d × Bool → Fin (2 * d)} {Q : ℂ → X} {S : Fin d → ℝ × ℝ → X} {G : Fin d → X → ℝ × ℝ}

/-- A diffeomorphism carries strips to strips. -/
theorem isCrossStrips_comp [IsManifold (𝓡∂ 2) ∞ X] [IsManifold (𝓡∂ 2) ∞ K]
    (h : IsCrossStrips S G) (Φ : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ K) :
    IsCrossStrips (fun i => Φ ∘ S i) fun i => G i ∘ Φ.symm := by
  have himage : ∀ i, (Φ ∘ S i) '' stripBox = Φ '' (S i '' stripBox) := fun i => image_comp _ _ _
  refine ⟨fun i => Φ.contMDiff.comp_contMDiffOn (h.contMDiffOn_strip i), fun i => ?_, fun i =>
    (h.contMDiffOn_inv i).comp Φ.symm.contMDiff.contMDiffOn ?_, fun i p hp => ?_,
    fun i k hik => ?_, fun i p hp => ?_⟩
  · rw [himage]
    exact Φ.toHomeomorph.isOpenMap _ (h.isOpen_image i)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, (Φ.symm_apply_apply _).symm⟩
  · show G i (Φ.symm (Φ (S i p))) = p
    rw [Φ.symm_apply_apply, h.inv_apply i p hp]
  · show Disjoint ((Φ ∘ S i) '' stripBox) ((Φ ∘ S k) '' stripBox)
    rw [himage, himage]
    exact (disjoint_image_iff Φ.injective).2 (h.disjoint_image hik)
  · rw [← h.strip_mem_boundary_iff i p hp, ← IsLocalDiffeomorph.preimage_boundary (by simp)
      Φ.isLocalDiffeomorph]
    rfl

/-- The bands as strips across the surface. -/
theorem isCrossStrips_of_isBandedModel (h : IsBandedModel e Q S G) : IsCrossStrips S G :=
  ⟨h.contMDiffOn_strip, h.isOpen_image, h.contMDiffOn_inv, h.inv_apply, h.disjoint_image,
    h.strip_mem_boundary_iff⟩

/-- A diffeomorphism carries a cut surface to a cut surface. -/
theorem isBandedModel_comp [IsManifold (𝓡∂ 2) ∞ X] [IsManifold (𝓡∂ 2) ∞ K]
    (h : IsBandedModel e Q S G) (Φ : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ K) :
    IsBandedModel e (Φ ∘ Q) (fun i => Φ ∘ S i) fun i => G i ∘ Φ.symm := by
  have hS := isCrossStrips_comp (isCrossStrips_of_isBandedModel h) Φ
  refine ⟨Φ.continuous.comp_continuousOn h.continuousOn, ?_, fun i b s hs =>
    congrArg Φ (h.apply_side i b s hs), fun hx hy hxy => h.eq_or_of_apply_eq hx hy
      (Φ.injective hxy), fun hx => ?_, hS.contMDiffOn_strip, hS.isOpen_image, hS.contMDiffOn_inv,
    hS.inv_apply, hS.disjoint_image, hS.strip_mem_boundary_iff⟩
  · rw [image_comp, h.image_eq]
    exact image_univ_of_surjective Φ.surjective
  · rw [← h.mem_boundary_iff hx, ← IsLocalDiffeomorph.preimage_boundary (by simp)
      Φ.isLocalDiffeomorph]
    rfl

/-- The middles of the bands do not separate the interior. -/
theorem isPreconnected_interior_sdiff (h : IsBandedModel e Q S G) :
    IsPreconnected ((𝓡∂ 2).interior X \ ⋃ l, S l '' (Icc 0 1 ×ˢ {0})) := by
  have hside : ∀ p s, side e p s ∈ closedBall (0 : ℂ) 1 := fun p s =>
    mem_closedBall_zero_iff.2 (norm_side p s).le
  have heq : (𝓡∂ 2).interior X \ ⋃ l, S l '' (Icc 0 1 ×ˢ {0}) = Q '' ball 0 1 := by
    ext x
    rw [← ModelWithCorners.compl_boundary]
    constructor
    · rintro ⟨hx, hl⟩
      obtain ⟨z, hz, rfl⟩ := h.image_eq.ge (mem_univ x)
      refine ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 =>
        ?_), rfl⟩
      rw [mem_compl_iff, h.mem_boundary_iff hz] at hx
      push Not at hx
      obtain ⟨⟨i, c⟩, s, hs, rfl⟩ := hx h1
      rw [h.apply_side i c s (Ioo_subset_Icc_self hs)] at hl
      exact hl (mem_iUnion.2 ⟨i, ((s + 1) / 2, 0), ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩,
        rfl⟩)
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      have hzc := ball_subset_closedBall hz
      refine ⟨fun h' => hz1.ne ((h.mem_boundary_iff hzc).1 h').1, fun hl => ?_⟩
      obtain ⟨k, ⟨p, q⟩, ⟨hp, hq⟩, hpz⟩ := mem_iUnion.1 hl
      obtain rfl : q = 0 := hq
      have hs : 2 * p - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
      have h1 := h.apply_side k true _ hs
      rw [show (2 * p - 1 + 1) / 2 = p by ring, hpz] at h1
      rcases h.eq_or_of_apply_eq hzc (hside _ _) h1.symm with rfl | ⟨i, c, s, -, rfl, -⟩
      all_goals exact hz1.ne (norm_side _ _)
  rw [heq]
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image Q (h.continuousOn.mono ball_subset_closedBall)

/-- The interior off the middles of the bands is open. -/
theorem isOpen_interior_sdiff [T2Space X] [IsManifold (𝓡∂ 2) ∞ X] (h : IsBandedModel e Q S G) :
    IsOpen ((𝓡∂ 2).interior X \ ⋃ l, S l '' (Icc 0 1 ×ˢ {0})) :=
  ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).sdiff (isClosed_iUnion_of_finite fun l =>
    ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      ((h.contMDiffOn_strip l).continuousOn.mono fun p hp =>
        ⟨hp.1, by rw [mem_singleton_iff.1 hp.2]; norm_num⟩)).isClosed)

/-- Strips of half the width. -/
theorem isCrossStrips_half (h : IsCrossStrips S G) :
    IsCrossStrips (fun l p => S l (p.1, p.2 / 2)) fun l x => ((G l x).1, 2 * (G l x).2) := by
  have hm : ∀ p ∈ stripBox, ((p.1, p.2 / 2) : ℝ × ℝ) ∈ stripBox := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hsub : ∀ l, (fun p : ℝ × ℝ => S l (p.1, p.2 / 2)) '' stripBox ⊆ S l '' stripBox :=
    fun l => image_subset_iff.2 fun p hp => ⟨_, hm p hp, rfl⟩
  have hc : ∀ l, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => ((G l x).1, 2 * (G l x).2))
      (S l '' stripBox) := fun l =>
    (show ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 2 * p.2) by fun_prop).contMDiff.comp_contMDiffOn
      (h.contMDiffOn_inv l)
  refine ⟨fun l => (h.contMDiffOn_strip l).comp (show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
    (p.1, p.2 / 2) by fun_prop).contMDiff.contMDiffOn hm, fun l => ?_,
    fun l => (hc l).mono (hsub l), fun l p hp => ?_, fun l k hlk =>
    (h.disjoint_image hlk).mono (hsub l) (hsub k), fun l p hp =>
    h.strip_mem_boundary_iff l _ (hm p hp)⟩
  · convert (hc l).continuousOn.isOpen_inter_preimage (h.isOpen_image l)
      (isOpen_univ.prod (isOpen_Ioo (a := (-2 : ℝ)) (b := 2))) using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨_, hm p hp, rfl⟩, ?_⟩
      simp only [mem_preimage, h.inv_apply l _ (hm p hp)]
      exact ⟨mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      simp only [mem_preimage, h.inv_apply l _ hp] at hx
      exact ⟨(p.1, 2 * p.2), ⟨hp.1, hx.2⟩, by simp⟩
  · simp only [h.inv_apply l _ (hm p hp)]
    exact Prod.ext rfl (mul_div_cancel₀ _ two_ne_zero)

end Model

variable {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K]
  {i : EuclideanSpace ℝ (Fin 2) → K}

omit [T2Space K] [CompactSpace K] [IsManifold (𝓡∂ 2) ∞ K] in
/-- A ball lies in the interior. -/
theorem ball_mem_interior
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i)
    (v : EuclideanSpace ℝ (Fin 2)) : i v ∈ (𝓡∂ 2).interior K := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← mem_preimage,
    hi.preimage_boundary (by simp), ModelWithCorners.Boundaryless.boundary_eq_empty]
  exact notMem_empty v

/-- **Bands beside a disc.**  A compact connected oriented surface with boundary is cut into a disc
along the middles of bands off a given disc. -/
theorem exists_isBandedModel_ball [ConnectedSpace K] (o : Manifold.Orientation (𝓡∂ 2) K)
    (hb : ((𝓡∂ 2).boundary K).Nonempty)
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i) (hinj : Injective i) :
    ∃ (d : ℕ) (e : Fin d × Bool → Fin (2 * d)) (Q : ℂ → K) (S : Fin d → ℝ × ℝ → K)
      (G : Fin d → K → ℝ × ℝ), IsBandedModel e Q S G ∧
      (∀ l, Disjoint (S l '' (Icc 0 1 ×ˢ Icc (-1) 1)) (i '' closedBall 0 1)) ∧
      ∃ p ∈ (𝓡∂ 2).boundary K, ∀ l, p ∉ S l '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  obtain ⟨g, hg⟩ := exists_isOfType_of_orientation o
  obtain ⟨m, hm⟩ : ∃ m, Nat.card (ConnectedComponents ((𝓡∂ 2).boundary K)) = m + 1 := by
    refine ⟨_, (Nat.succ_pred fun h0 => ?_).symm⟩
    rw [h0] at hg
    obtain ⟨b, -, -, hcov⟩ := hg.exists_boundary_curves_cover
    obtain ⟨x, hx⟩ := hb
    rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin, ← hcov,
      mem_iUnion] at hx
    exact hx.choose.elim0
  rw [hm] at hg
  obtain ⟨X, _, _, _, _, _, _, oX, Q, S, G, hmod⟩ :=
    exists_bandedDisc (stdPairing g m) (injective_stdPairing g m)
  obtain ⟨Φ, -⟩ := Surface.exists_diffeomorph_of_isOfType_bordered oX o
    (isOfType_stdPairing oX hmod) hg
  have h := isBandedModel_comp hmod Φ
  set S' := fun l => Φ ∘ S l
  set D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1
  have hD : D ⊆ stripBox := fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hDc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  -- points beside the middles of the bands
  have hoff : ∀ A : Set K, A.Nonempty → ∀ s ∈ Icc (0 : ℝ) 1, (∀ k, S' k (s, 3 / 2) ∈ A) →
      ∃ x ∈ A, ∀ l, x ∉ S' l '' D := by
    intro A ⟨a, ha⟩ s hs hA
    rcases isEmpty_or_nonempty (Fin (2 * g + m)) with hd | ⟨⟨k⟩⟩
    · exact ⟨a, ha, fun l => hd.elim l⟩
    · refine ⟨_, hA k, fun l ⟨p, hp, hps⟩ => ?_⟩
      have hs' : ((s, 3 / 2) : ℝ × ℝ) ∈ stripBox := ⟨hs, by norm_num, by norm_num⟩
      rcases eq_or_ne l k with rfl | hlk
      · have e := (h.inv_apply l p (hD hp)).symm.trans
          ((congrArg _ hps).trans (h.inv_apply l _ hs'))
        rw [e] at hp
        exact absurd hp.2.2 (by norm_num)
      · exact disjoint_left.1 (h.disjoint_image hlk) ⟨p, hD hp, rfl⟩ ⟨_, hs', hps.symm⟩
  have hO : IsOpen (⋃ l, S' l '' D)ᶜ := (isClosed_iUnion_of_finite fun l =>
    (hDc.image_of_continuousOn
      ((h.contMDiffOn_strip l).continuousOn.mono hD)).isClosed).isOpen_compl
  obtain ⟨x, hx, hxl⟩ := hoff _ ⟨_, ball_mem_interior hi 0⟩ (1 / 2) (by norm_num) fun k => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, h.strip_mem_boundary_iff k _
      ⟨by norm_num, by norm_num⟩]
    norm_num
  have := Manifold.connectedSpace_interior (J := 𝓡∂ 2) (F := K)
  -- the disc moves off the bands
  obtain ⟨f, -, hf⟩ := exists_diffeomorph_ball_mem ((𝓡∂ 2).isOpen_interior (M := K) (n := ∞)
    (by simp)) (isPreconnected_iff_preconnectedSpace.2 inferInstance) (fun x hx => hx) hi hinj
    (ball_mem_interior hi) hO ⟨x, by simpa using hxl, hx⟩
  have hf' : ∀ y, f.symm y ∈ (𝓡∂ 2).boundary K ↔ y ∈ (𝓡∂ 2).boundary K := fun y => by
    rw [← mem_preimage, IsLocalDiffeomorph.preimage_boundary (by simp) f.symm.isLocalDiffeomorph]
  obtain ⟨y, hy, hyl⟩ := hoff _ hb 0 (by norm_num) fun k =>
    (h.strip_mem_boundary_iff k _ ⟨by norm_num, by norm_num⟩).2 (Or.inl rfl)
  refine ⟨_, _, _, _, _, isBandedModel_comp h f.symm, fun l => disjoint_left.2 ?_, f.symm y,
    (hf' y).2 hy, fun l ⟨p, hp, hpy⟩ => hyl l ⟨p, hp, f.symm.injective hpy⟩⟩
  rintro _ ⟨p, hp, rfl⟩ ⟨v, hv, hvp⟩
  refine hf v hv (mem_iUnion.2 ⟨l, p, hp, ?_⟩)
  rw [hvp]
  exact (f.apply_symm_apply _).symm

/-- **Strips beside a disc.**  A compact connected oriented surface with boundary has strips off a
given disc that cut it into one piece, as many as one less its Euler characteristic. -/
theorem exists_crossStrips_ball [ConnectedSpace K] (o : Manifold.Orientation (𝓡∂ 2) K)
    (hb : ((𝓡∂ 2).boundary K).Nonempty)
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i) (hinj : Injective i) :
    ∃ (k : ℕ) (S : Fin k → ℝ × ℝ → K) (G : Fin k → K → ℝ × ℝ), IsCrossStrips S G ∧
      eulerCharacteristic ((𝓡∂ 2).interior K) = 1 - k ∧
      (∀ l, Disjoint (S l '' stripBox) (i '' closedBall 0 1)) ∧
      IsPreconnected ((𝓡∂ 2).interior K \
        (i '' closedBall 0 1 ∪ ⋃ l, S l '' (Icc 0 1 ×ˢ {0}))) ∧
      ∃ p ∈ (𝓡∂ 2).boundary K, ∀ l, p ∉ S l '' (Icc 0 1 ×ˢ {0}) := by
  obtain ⟨d, e, Q, S, G, h, hdisj, p, hp, hpl⟩ := exists_isBandedModel_ball o hb hi hinj
  have hmid : ∀ l, S l '' (Icc 0 1 ×ˢ {0}) ⊆ S l '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun l =>
    image_mono fun p hp => ⟨hp.1, by rw [mem_singleton_iff.1 hp.2]; norm_num⟩
  refine ⟨d, _, _, isCrossStrips_half (isCrossStrips_of_isBandedModel h),
    h.eulerCharacteristic_interior, fun l =>
    (hdisj l).mono_left ?_, ?_, p, hp, fun l hl => hpl l ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨(q.1, q.2 / 2), ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩, rfl⟩
  · simp only [image_half_middle]
    rw [union_comm, ← Set.sdiff_sdiff]
    refine isPreconnected_sdiff_ball (isOpen_interior_sdiff h) (isPreconnected_interior_sdiff h)
      (IsOpenEmbedding.of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj hi.isOpenMap)
      (image_subset_iff.2 fun v hv => ⟨ball_mem_interior hi v, fun hl => ?_⟩)
    obtain ⟨l, hl⟩ := mem_iUnion.1 hl
    exact disjoint_left.1 (hdisj l) (hmid l hl) ⟨v, hv, rfl⟩
  · exact hmid l (image_half_middle (S l) ▸ hl)

end FurtherProofs.ContactClass

end
