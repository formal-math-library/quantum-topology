/-
Flat connections on tubes from which an odd torus is removed.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.HoledGauge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FlatEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledColumn
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledTube

/-!
# Flat connections on tubes with a hole

An odd torus is removed from a tube.  Flat connections with the same limit on one end are equivalent
up to a double-valued gauge transformation.  If they are trivial on the torus ends, then they are
equivalent, and they have the same limits on both ends.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.exists_isHoledProduct`: the coordinates.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.exists_isDoubleGauge`,
  `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.isGaugeEquivalent`: one common limit.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.isGaugeEquivalent_limits`: the limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- Neighbourhoods of the torus in the middle of a column. -/
theorem TorusColumn.exists_forall_mem {M E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
    [MulAction (Fin 2 → ℤˣ) M] [T2Space M] [CompactSpace M] (C : TorusColumn J M (Fin 2 → ℤˣ))
    {O : Set (ℝ × M)} (hO : IsOpen O) (h : ∀ y ∈ C.torus, (0, y) ∈ O) :
    ∃ δ > 0, ∀ t y, |t| ≤ δ → |y 0| ≤ δ → (t, C.coord y) ∈ O := by
  let V (n : ℕ) : Set (ℝ × M) :=
    Icc (-(1 / (n + 1 : ℝ))) (1 / (n + 1)) ×ˢ (C.coord '' {x | |x 0| ≤ 1 / (n + 1 : ℝ)})
  have hV (n) : IsCompact (V n) := isCompact_Icc.prod (C.isClosed_image _).isCompact
  have h0 {a : ℝ} (ha : ∀ n : ℕ, |a| ≤ 1 / (n + 1)) : a = 0 :=
    abs_nonpos_iff.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat ha)
  have h1 : Directed (· ⊇ ·) V := directed_of_isDirected_le fun m n hmn => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / (m + 1) := Nat.one_div_le_one_div hmn
    exact prod_mono (Icc_subset_Icc (neg_le_neg h1) h1) (image_mono fun x hx => hx.trans h1)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' h1 hV (fun n => (hV n).isClosed)
    fun p hp => hO.mem_nhds (by
      rw [mem_iInter] at hp
      obtain ⟨y, -, hy⟩ := (hp 0).2
      have h2 : y 0 = 0 := h0 fun n => by
        obtain ⟨z, hz, hzp⟩ := (hp n).2
        obtain ⟨k, l, rfl⟩ := C.exists_eq_add (hzp.trans hy.symm)
        simpa using hz
      rw [← Prod.mk.eta (p := p), h0 fun n => abs_le.2 (hp n).1]
      exact h _ ⟨y, h2, hy⟩)
  exact ⟨1 / (n + 1), by positivity, fun t y ht hy => hn ⟨abs_le.1 ht, y, hy, rfl⟩⟩

section Ends

variable {N M E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace M]
  [ChartedSpace H' M] {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {g : Fin 3 → (y : N) → TangentSpace J y} {f : Fin 3 → (y : M) → TangentSpace J y}
  {φ : ℤˣ → M → N} (hφ : ∀ s : ℤˣ, IsFrameEmbedding J J G
    (fun i y => -((s : ℤ) : ℝ) • f i y) g (φ s)) (hφs : ∀ z, ∃ s y, φ s y = z)
include hφ hφs

/-- The frame on the ends of a tube is twisted. -/
theorem isTwist_of_isFrameEmbedding (ht : IsTwist f q) : IsTwist g q := by
  have h1 (k : G) (s : ℤˣ) (y : M) : ContMDiffAt J J ∞ (fun z : N => k • z) (φ s y) :=
    contMDiffAt_of_comp_isLocalDiffeomorphAt ((hφ s).isLocalDiffeomorph y)
      ((((hφ s).isLocalDiffeomorph.contMDiff.comp (ht.contMDiff_smul k)) y).congr_of_eventuallyEq
        (.of_forall fun y => ((hφ s).map_smul k y).symm))
  refine ⟨fun k z => ?_, fun k z hz => ?_, fun k i z => ?_, ht.norm_eq_one, ht.mul⟩
  · obtain ⟨s, y, rfl⟩ := hφs z
    exact h1 k s y
  · obtain ⟨s, y, rfl⟩ := hφs z
    exact ht.eq_one_of_smul_eq k y ((hφ s).injective (((hφ s).map_smul k y).trans hz))
  · obtain ⟨s, y, rfl⟩ := hφs z
    have hd := (hφ s).isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)
    have h2 := (hd (k • y)).hasMFDerivAt.comp y
      ((ht.contMDiff_smul k).mdifferentiable (by simp) y).hasMFDerivAt
    have h3 := ((h1 k s y).mdifferentiableAt (by simp)).hasMFDerivAt.comp y (hd y).hasMFDerivAt
    rw [show (fun z : N => k • z) ∘ φ s = φ s ∘ fun y => k • y from
      funext fun y => ((hφ s).map_smul k y).symm] at h3
    refine (congrArg (mfderiv J J (fun z : N => k • z) (φ s y)) ((hφ s).mfderiv_eq i y).symm).trans
      ((DFunLike.congr_fun (hasMFDerivAt_unique h3 h2) (-((s : ℤ) : ℝ) • f i y)).trans ?_)
    exact (congrArg (mfderiv J J (φ s) (k • y)) ((map_smul _ _ _).trans
      (congrArg (-((s : ℤ) : ℝ) • ·) (ht.mfderiv_smul k i y)))).trans
        (((hφ s).mfderiv_eq i (k • y)).trans
          (congrArg (fun z => (g i z : E')) ((hφ s).map_smul k y)))

/-- Forms on the ends of a tube which correspond to connections are connections. -/
theorem isConnection_of_isFrameEmbedding {Y : Fin 3 → N → ℍ[ℝ]} {x : ℤˣ → Fin 3 → M → ℍ[ℝ]}
    (hx : ∀ s, IsConnection J q (x s))
    (hY : ∀ (s : ℤˣ) i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x s i y) :
    IsConnection J q Y := fun i => by
  refine ⟨fun z => ?_, fun z => ?_, fun k z => ?_⟩
  · obtain ⟨s, y, rfl⟩ := hφs z
    exact contMDiffAt_of_comp_isLocalDiffeomorphAt ((hφ s).isLocalDiffeomorph y)
      (((contDiff_const_smul (𝕜 := ℝ) (-((s : ℤ) : ℝ))).contMDiff.comp (hx s i).1 y
        ).congr_of_eventuallyEq (.of_forall (hY s i)))
  · obtain ⟨s, y, rfl⟩ := hφs z
    simp [hY, (hx s i).2.1]
  · obtain ⟨s, y, rfl⟩ := hφs z
    rw [← (hφ s).map_smul, hY, hY, (hx s i).2.2, mul_smul_comm, smul_mul_assoc]

end Ends

namespace TwistedHalf.IsHoledTube

variable {N M E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace M]
  [ChartedSpace H' M] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) M] [Nonempty N]
  {g : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {f : Fin 3 → (y : M) → TangentSpace J y} {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} {K : Set M} {ε : ℝ} {H : TwistedHalf g B b}
  {i : H.toPiece → R.toPiece} (h : IsHoledTube f A c φ τ j K ε H i)
include h

/-- **The coordinates** of a tube with a hole. -/
theorem exists_isHoledProduct : ∃ C : TorusColumn J M (Fin 2 → ℤˣ),
    IsHoledProduct C fun x => j.symm (i x) := by
  obtain ⟨C, hC⟩ := h.exists_column
  have h0 := h.isTube.isProductPart
  refine ⟨C, ⟨?_, fun k x => Prod.ext ?_ ?_, fun p => ?_⟩⟩
  · refine (j.symm.isOpenEmbedding ?_).comp h.isPart.isOpenEmbedding
    rw [j.symm_source, h0.target_eq]
    simp
  · rw [h.isPart.map_smul, h0.symm_fst (mem_univ _), h0.symm_fst (mem_univ _), h0.time_smul_line]
  · rw [h.isPart.map_smul, h.isTube.symm_smul]
  · refine Iff.trans (not_congr ⟨?_, ?_⟩) (hC p)
    · rintro ⟨x, rfl⟩
      exact ⟨x, (j.right_inv (h0.target_eq.superset (mem_univ _))).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, by simp only [hx, h0.symm_apply_line]⟩

/-- The neck in the coordinates of the tube. -/
theorem symm_neck (s : ℤˣ) {t : ℝ} (ht : 0 < t) (y : M) :
    j.symm (i (H.neck (t, φ s y))) = (-((s : ℤ) : ℝ) * (t + 4), y) := by
  obtain ⟨_, _, _, _, _, hH, _⟩ := h.exists_isHoled
  rw [hH.apply_neck t _ ht, later_neck, h.isTube.neck_eq s _ y (by simpa using by linarith),
    h.isTube.isProductPart.symm_apply_line, NNReal.coe_zero]
  congr 2
  ring

variable [MeasurableSpace H.toPiece] [BorelSpace H.toPiece] {D D' : Fin 4 → H.toPiece → ℍ[ℝ]}

/-- **Flat connections with trivial ends** have twisted frames near the torus. -/
theorem exists_isTwistedFrame [CompactSpace M] [T2Space M] {C : TorusColumn J M (Fin 2 → ℤˣ)}
    (hC : IsHoledProduct C fun x => j.symm (i x)) (hD : IsConnection (𝓡 4) pairTwist D)
    (hF : ∀ i k x, curvature H.toPiece.isLocalFrameOn D i k x = 0)
    (hT : HasTrivialEnds H.toPiece.frame pairTwist H.time D) :
    ∃ δ > 0, ∃ a, IsTwistedFrame (𝓡 4) H.toPiece.frame pairTwist D id
      (region C (fun x => j.symm (i x)) (Metric.ball 0 δ)) a := by
  obtain ⟨m, χ, ψ, hχ, -, hH, -⟩ := h.exists_isHoled
  have h0 := h.isTube.isProductPart
  have hj (x : R.toPiece) : j (j.symm x) = x := j.right_inv (h0.target_eq.superset (mem_univ _))
  obtain ⟨a, ha⟩ := hH.exists_isTwistedFrame hD hF hT
  obtain ⟨δ, hδ, h1⟩ := C.exists_forall_mem (O := j ⁻¹' range χ)
    (hχ.isOpenEmbedding.isOpen_range.preimage h0.continuous_line) fun y hy => by
      have h1 : j (0, y) ∉ range i := fun ⟨x, hx⟩ =>
        (hC.notMem_range_iff (0, y)).2 ⟨rfl, hy⟩ ⟨x, by simp only [hx, h0.symm_apply_line]⟩
      rw [hH.range_eq, notMem_compl_iff] at h1
      exact image_subset_range _ _ h1
  refine ⟨δ, hδ, a, ha.mono ?_⟩
  rintro x ⟨y, hy, hyx⟩
  refine hH.mem_range ?_
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hy
  have h2 := h1 _ y hy.1.le hy.2.le
  rwa [hyx, Prod.mk.eta, mem_preimage, hj] at h2

variable [J.Boundaryless] (hφ : ∀ s : ℤˣ,
  IsFrameEmbedding J J (Fin 2 → ℤˣ) (fun i y => -((s : ℤ) : ℝ) • f i y) g (φ s))
include hφ

omit [Nonempty N] [J.Boundaryless] [MeasurableSpace H.toPiece] [BorelSpace H.toPiece] h in
private theorem continuous_neck (s : ℤˣ) : Continuous fun y => H.neck (1, φ s y) :=
  continuous_iff_continuousAt.2 fun y => ContinuousAt.comp (f := fun y => ((1 : ℝ), φ s y))
    (H.isProductEnd.contMDiffAt (p := (1, φ s y)) one_pos).continuousAt
      (continuous_const.prodMk (hφ s).isLocalDiffeomorph.contMDiff.continuous).continuousAt

omit [Nonempty N] [J.Boundaryless] [MeasurableSpace H.toPiece] [BorelSpace H.toPiece] h in
private theorem neck_smul (s : ℤˣ) (k : Fin 2 → ℤˣ) (y : M) :
    H.neck (1, φ s (k • y)) = k • H.neck (1, φ s y) := by
  rw [(hφ s).map_smul, H.isProductEnd.smul k _ _ one_pos]

/-- **Pull-backs of slices**: flat connections with trivial ends do not depend on the time. -/
theorem exists_carriesFrames [CompactSpace M] [T2Space M] (hD : IsConnection (𝓡 4) pairTwist D)
    (hF : ∀ i k x, curvature H.toPiece.isLocalFrameOn D i k x = 0)
    (hT : HasTrivialEnds H.toPiece.frame pairTwist H.time D) (s : ℤˣ) :
    ∃ w, CarriesFrames pairTwist (IsFlatFrameAt (𝓡 4) H.toPiece.frame D id)
      (IsFlatFrameAt (𝓡 4) H.toPiece.frame D fun x => H.neck (1, φ s (j.symm (i x)).2)) univ w := by
  obtain ⟨C, hC⟩ := h.exists_isHoledProduct
  obtain ⟨δ, hδ, hA⟩ := h.exists_isTwistedFrame hC hD hF hT
  have hσ := h.symm_neck s one_pos
  have hσc : Continuous fun y => H.neck (1, φ s y) := continuous_neck hφ s
  have hσg := neck_smul (H := H) hφ s
  have hn : Continuous fun x => (j.symm (i x)).2 := hC.isOpenEmbedding.continuous.snd
  have hng (k : Fin 2 → ℤˣ) (x) : (j.symm (i (k • x))).2 = k • (j.symm (i x)).2 := by
    rw [h.isPart.map_smul, h.isTube.symm_smul]
  have : LocallyPathConnectedSpace H' := J.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace H' M
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) H.toPiece
  have : ContinuousConstSMul (Fin 2 → ℤˣ) H.toPiece :=
    ⟨fun g => (H.toPiece.isTwist.contMDiff_smul g).continuous⟩
  refine hC.exists_carriesFrames_univ (σ := fun y => H.neck (1, φ s y)) (v := 1) (f := id) ?_ hσ
    H.toPiece.isTwist ⟨hD, hF, continuous_id, fun _ _ => rfl⟩
      ⟨hD, hF, hσc.comp hn, fun k x => by rw [hng, hσg]⟩ ?_ hδ hA ?_
  · rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
  · simp only [hσ]
    exact carriesFrames_one_of_eqOn isOpen_univ (mapsTo_univ _ _) fun _ _ _ => rfl
  · obtain ⟨a, ha⟩ := C.hasTorusCover_range.exists_isTwistedFrame (he := H.toPiece.isLocalFrameOn)
      (Ψ := fun y => H.neck (1, φ s y)) hσc.continuousOn (fun k y _ => hσg k y) H.toPiece.isTwist hD
        fun y _ => .of_forall fun x i k => hF i k x
    exact ⟨_, ha.comp (k := fun x => (j.symm (i x)).2) (fun x _ => hn.continuousAt)
      (fun x ⟨y, _, hy⟩ => ⟨y, hy⟩) fun k x _ => hng k x⟩

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  {hg : IsLocalFrameOn J E' ∞ g univ} (ht : IsTwist f pairTwist)
  {x x' : ℤˣ → Fin 3 → M → ℍ[ℝ]} {Y Y' : Fin 3 → N → ℍ[ℝ]}
  (hD : IsConnection (𝓡 4) pairTwist D)
  (hF : ∀ i k x, curvature H.toPiece.isLocalFrameOn D i k x = 0)
  (hDY : IsAsymptotic pairTwist hg B H.neck D Y) (hx : ∀ s, IsConnection J pairTwist (x s))
  (hY : ∀ (s : ℤˣ) i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x s i y)
include ht hD hF hDY hx hY

omit [MeasurableSpace H.toPiece] [BorelSpace H.toPiece] in
/-- **The slices** of a flat connection are equivalent to its limits. -/
theorem exists_carriesFrames_neck (s : ℤˣ) :
    ∃ v, CarriesFrames pairTwist (IsFlatFrameAt (𝓡 4) H.toPiece.frame D fun y => H.neck (1, φ s y))
      (IsFlatFrameAt J f (x s) id) univ v := by
  have hφs := h.isTube.exists_eq
  have hs : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  obtain ⟨u, hu⟩ := H.isProductEnd.exists_carriesFrames_of_isAsymptotic H.toPiece.isLocalFrameOn hg
    H.toPiece.isTwist (isTwist_of_isFrameEmbedding hφ hφs ht) hD (fun x _ i k => hF i k x)
      (isConnection_of_isFrameEmbedding hφ hφs hx hY) hDY one_pos
  refine ⟨_, (hu.comp (k := φ s) (fun _ _ =>
    (hφ s).isLocalDiffeomorph.contMDiff.continuous.continuousAt) (mapsTo_univ _ _)
      fun k y _ => (hφ s).map_smul k y).trans
      (carriesFrames_one_of_pullback (φ := φ s) (f' := id) isOpen_univ
        (hφ s).isLocalDiffeomorph.contMDiff.contMDiffOn (mapsTo_univ _ _) fun y _ i =>
          ⟨Pi.single i (-((s : ℤ) : ℝ)), ?_, ?_⟩)⟩
  · have h1 : mfderiv J J (φ s) y (f i y) = -((s : ℤ) : ℝ) • g i (φ s y) := by
      rw [← (hφ s).mfderiv_eq i y, ← map_smul, smul_smul, neg_mul_neg, hs, one_smul]
    exact h1.trans (by simp [Pi.single_apply])
  · simp [Pi.single_apply, hY, smul_smul, hs]

variable [IsManifold J ∞ M] [CompactSpace M] [T2Space M] (hf : IsLocalFrameOn J E' ∞ f univ)
include hf

/-- **The limits** of a flat connection with trivial ends are equivalent. -/
theorem isGaugeEquivalent_limits (hT : HasTrivialEnds H.toPiece.frame pairTwist H.time D) :
    IsGaugeEquivalent f pairTwist (x (-1)) (x 1) := by
  have hv := h.exists_carriesFrames_neck hφ ht hD hF hDY hx hY
  choose v hv using hv
  obtain ⟨w, hw⟩ := h.exists_carriesFrames hφ hD hF hT 1
  have h1 := hw.comp (k := fun y => H.neck (1, φ (-1) y)) (R := univ)
    (fun _ _ => (continuous_neck hφ (-1)).continuousAt) (mapsTo_univ _ _)
      fun k y _ => neck_smul hφ (-1) k y
  simp only [Function.comp_def, h.symm_neck _ one_pos, id] at h1
  have h2 (y : M) : ∃ v, IsFlatFrameAt (𝓡 4) H.toPiece.frame D (fun y => H.neck (1, φ (-1) y))
      y v := IsFlatFrameAt.exists_of_flat hD (.of_forall fun x i k => hF i k x)
  refine (((hv (-1)).symm hf (fun i => (hx (-1) i).2.1) (fun _ _ => continuousAt_id)
    fun y _ => h2 y).trans (h1.trans (hv 1))).isGaugeEquivalent fun y => ?_
  obtain ⟨u, hu⟩ := h2 y
  exact ⟨_, (hv (-1)).frame_mul y trivial u hu⟩

variable (hD' : IsConnection (𝓡 4) pairTwist D')
  (hF' : ∀ i k x, curvature H.toPiece.isLocalFrameOn D' i k x = 0)
  (hDY' : IsAsymptotic pairTwist hg B H.neck D' Y') (hx' : ∀ s, IsConnection J pairTwist (x' s))
  (hY' : ∀ (s : ℤˣ) i y, Y' i (φ s y) = -((s : ℤ) : ℝ) • x' s i y) {s : ℤˣ} (hs : x s = x' s)
include hD' hF' hDY' hx' hY' hs

omit [MeasurableSpace H.toPiece] [BorelSpace H.toPiece] [CompactSpace M] [T2Space M] in
/-- Connections with the same limit have equivalent slices. -/
private theorem exists_carriesFrames_slices :
    ∃ v, CarriesFrames pairTwist (IsFlatFrameAt (𝓡 4) H.toPiece.frame D fun y => H.neck (1, φ s y))
      (IsFlatFrameAt (𝓡 4) H.toPiece.frame D' fun y => H.neck (1, φ s y)) univ v := by
  obtain ⟨v, hv⟩ := h.exists_carriesFrames_neck hφ ht hD hF hDY hx hY s
  obtain ⟨v', hv'⟩ := h.exists_carriesFrames_neck hφ ht hD' hF' hDY' hx' hY' s
  rw [← hs] at hv'
  exact ⟨_, hv.trans (hv'.symm hf (fun i => (hx s i).2.1) (fun _ _ => continuousAt_id) fun y _ =>
    IsFlatFrameAt.exists_of_flat hD' (.of_forall fun x i k => hF' i k x))⟩

omit [MeasurableSpace H.toPiece] [BorelSpace H.toPiece] [CompactSpace M] [T2Space M] in
/-- **Flat connections with one common limit** are equivalent up to a double-valued gauge
transformation. -/
theorem exists_isDoubleGauge : ∃ w, IsDoubleGauge H.toPiece.frame pairTwist w D D' := by
  obtain ⟨v, hv⟩ := h.exists_carriesFrames_slices hφ ht hD hF hDY hx hY hf hD' hF' hDY' hx' hY' hs
  obtain ⟨C, hC⟩ := h.exists_isHoledProduct
  have : LocallyPathConnectedSpace H' := J.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace H' M
  refine hC.exists_isDoubleGauge ?_ (h.symm_neck s one_pos) H.toPiece.isTwist
    ⟨hD, hF, continuous_id, fun _ _ => rfl⟩ ⟨hD', hF', continuous_id, fun _ _ => rfl⟩ hv
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

/-- **Flat connections with trivial ends and one common limit** are equivalent. -/
theorem isGaugeEquivalent (hT : HasTrivialEnds H.toPiece.frame pairTwist H.time D)
    (hT' : HasTrivialEnds H.toPiece.frame pairTwist H.time D') :
    IsGaugeEquivalent H.toPiece.frame pairTwist D D' := by
  obtain ⟨v, hv⟩ := h.exists_carriesFrames_slices hφ ht hD hF hDY hx hY hf hD' hF' hDY' hx' hY' hs
  obtain ⟨w, hw⟩ := h.exists_carriesFrames hφ hD hF hT s
  obtain ⟨w', hw'⟩ := h.exists_carriesFrames hφ hD' hF' hT' s
  obtain ⟨C, hC⟩ := h.exists_isHoledProduct
  have hn : Continuous fun x => (j.symm (i x)).2 := hC.isOpenEmbedding.continuous.snd
  exact (hw.trans ((hv.comp (k := fun x => (j.symm (i x)).2) (fun _ _ => hn.continuousAt)
    (mapsTo_univ _ _) fun k x _ => by rw [h.isPart.map_smul, h.isTube.symm_smul]).trans
      (hw'.symm H.toPiece.isLocalFrameOn (fun i => (hD' i).2.1) (fun x _ =>
        ((continuous_neck hφ s).comp hn).continuousAt) fun y _ => IsFlatFrameAt.exists_of_flat hD'
          (.of_forall fun x i k => hF' i k x)))).isGaugeEquivalent fun y =>
            IsFlatFrameAt.exists_of_flat hD (.of_forall fun x i k => hF i k x)

end TwistedHalf.IsHoledTube

end FurtherProofs.PropertyP
