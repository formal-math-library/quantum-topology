/-
Halves of genus two in the covering of the ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandHalf
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.OppositeFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.EuclideanNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.ReflectedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameSign

/-!
# Halves over a neck of genus two in the ring

## Main results

* `FurtherProofs.PropertyP.exists_isRingHalf_isFramedNeck`: each compact set in the inner part of
  the covering of the ring is in a half over a framed neck of genus two.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Function Bruschlinsky
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Sign

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
  [IsManifold (𝓡 3) ∞ V] {f : Fin 3 → (y : V) → TangentSpace (𝓡 3) y}

/-- If one field of the frame is reflected, the coordinates of a cylinder change the orientation. -/
private theorem exists_sign [PreconnectedSpace V] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w} {g : ℝ × V → W}
    (hg : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ g) (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :
    ∃ s : Fin 3 → ℝ, (s = 1 ∨ s = ![-1, 1, 1]) ∧ ∀ p, ∃ B : Matrix (Fin 4) (Fin 4) ℝ, 0 < B.det ∧
      ∀ i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I g p (cylinderFrame (fun i y => -s i • f i y) i p) =
        ∑ j, B i j • e j (g p) := by
  obtain ⟨B, hB, hB0, hB'⟩ := exists_frameMatrix hg (isLocalFrameOn_cylinderFrame hf) he
  have key (s : Fin 3 → ℝ) (p : ℝ × V) (i : Fin 4) :
      cylinderFrame (fun i y => -s i • f i y) i p =
        (Fin.cons 1 (-s) : Fin 4 → ℝ) i • cylinderFrame f i p := by
    refine Fin.cases (one_smul ℝ _).symm (fun i => ?_) i
    exact Prod.ext (smul_zero (-s i)).symm rfl
  have key' (s : Fin 3 → ℝ) (hs : ∀ p, 0 < (∏ i, (Fin.cons 1 (-s) : Fin 4 → ℝ) i) * (B p).det)
      (p : ℝ × V) : ∃ B : Matrix (Fin 4) (Fin 4) ℝ, 0 < B.det ∧
        ∀ i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I g p (cylinderFrame (fun i y => -s i • f i y) i p) =
          ∑ j, B i j • e j (g p) := by
    refine ⟨.of fun i j => (Fin.cons 1 (-s) : Fin 4 → ℝ) i * B p i j, ?_, fun i => ?_⟩
    · rw [Matrix.det_mul_column]
      exact hs p
    · rw [key, map_smul, hB', Finset.smul_sum]
      simp only [smul_smul, Matrix.of_apply]
  rcases forall_det_pos_or_neg hB hB0 with h | h
  · exact ⟨![-1, 1, 1], .inr rfl, key' _ fun p => by simpa [Fin.prod_univ_succ] using h p⟩
  · exact ⟨1, .inl rfl, key' _ fun p => by simpa [Fin.prod_univ_succ, pow_succ] using h p⟩

private theorem isLocalFrameOn_smul {s : Fin 3 → ℝ} (hs : s = 1 ∨ s = ![-1, 1, 1])
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => s i • f i y) univ := by
  have h1 : (fun i y => s i • f i y) = fun i y => ∑ j, Matrix.diagonal s i j • f j y := by
    funext i y
    simp [Matrix.diagonal_apply]
  rw [h1]
  refine isLocalFrameOn_matrix_smul hf ?_
  rw [Matrix.det_diagonal]
  rcases hs with rfl | rfl <;> simp [Fin.prod_univ_succ]

omit [IsManifold (𝓡 3) ∞ V] in
private theorem liftFrame_smul (b : RootData (Fin 2) V) (s : Fin 3 → ℝ) (i : Fin 3) (y : b.Cover) :
    b.liftFrame (fun i y => s i • f i y) i y = s i • b.liftFrame f i y := by
  rw [RootData.liftFrame, RootData.liftFrame, VectorField.mpullback_apply,
    VectorField.mpullback_apply, map_smul]

end Sign

section Degree

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {T : S × ℝ → ℝ × ℂ} {c ρ : ℝ}

/-- The degrees of the functions on the boundary of the region. -/
private theorem odd_degree (hT : IsStrandTube c ρ T) (hc : 0 < c) (hc' : c ≤ 1 / 16) (m : ℕ)
    {γ : C(Circle, S)} (hγ : ∀ z : Circle, T (γ z, 0) = (0, Complex.I + √c * z)) (x : S) :
    Odd (degree ⟨fun z => (z, x), by fun_prop⟩ (cls ((hT.rootData hc hc' m).direction 0)) *
        degree ⟨fun z => (1, γ z), by fun_prop⟩ (cls ((hT.rootData hc hc' m).direction 1)) -
      degree ⟨fun z => (z, x), by fun_prop⟩ (cls ((hT.rootData hc hc' m).direction 1)) *
        degree ⟨fun z => (1, γ z), by fun_prop⟩ (cls ((hT.rootData hc hc' m).direction 0))) := by
  have hc1 : √c < 2 := (Real.sqrt_lt' two_pos).2 (by linarith)
  have h0 (z : Circle) : 2 * Complex.I + √c * z ≠ 0 := fun h => by
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, Circle.norm_coe, Complex.norm_two,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c)] at h1
    linarith
  have h1 : degree ⟨fun z => (1, γ z), by fun_prop⟩ (cls ((hT.rootData hc hc' m).direction 1)) =
      0 := by
    rw [degree_cls, ← Circle.degree_const 1]
    exact congrArg _ (ContinuousMap.ext fun _ => Complex.circleArg_coe 1)
  have h2 : degree ⟨fun z => (z, x), by fun_prop⟩ (cls ((hT.rootData hc hc' m).direction 1)) =
      1 := by
    rw [degree_cls, ← Circle.degree_id]
    exact congrArg _ (ContinuousMap.ext fun z => Complex.circleArg_coe z)
  have h3 : degree ⟨fun z => (1, γ z), by fun_prop⟩ (cls ((hT.rootData hc hc' m).direction 0)) =
      1 := by
    let u : C(Circle, Circle) := ⟨fun z => Complex.circleArg (2 * Complex.I + √c * z),
      continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := Complex.circleArg)
        (f := fun z : Circle => 2 * Complex.I + √c * z) (Complex.continuousAt_circleArg (h0 z))
          (Continuous.continuousAt (by fun_prop))⟩
    have h4 : Circle.degree u = 0 := Circle.degree_eq_zero_of_lt_norm u (2 * Complex.I) √c
      (Real.sqrt_nonneg c) (by simpa using hc1) fun z => Complex.coe_circleArg (h0 z)
    have h5 : ((hT.rootData hc hc' m).direction 0).comp ⟨fun z => (1, γ z), by fun_prop⟩ =
        ContinuousMap.id Circle * u := ContinuousMap.ext fun z => by
      show Complex.circleArg ((1 : Circle) ^ m * ((T (γ z, 0)).2 ^ 2 + 1)) =
        z * Complex.circleArg (2 * Complex.I + √c * z)
      rw [hγ, ← Complex.circleArg_coe z, ← Complex.circleArg_mul (Circle.coe_ne_zero z) (by
        rw [Complex.circleArg_coe]
        exact h0 z), Complex.circleArg_coe,
        ← Complex.circleArg_ofReal_mul (Real.sqrt_pos.2 hc) (z * _)]
      congr 1
      rw [Circle.coe_one, one_pow, one_mul]
      linear_combination Complex.I_sq
    rw [degree_cls, h5, Circle.degree_mul, Circle.degree_id, h4, add_zero]
  rw [h1, h2, h3, mul_zero, one_mul, zero_sub]
  exact odd_neg_one

end Degree

/-- The half over a region has a framed neck of genus two. -/
theorem IsStrandMap.exists_isFramedNeck {F G : ℝ × ℂ → ℝ × ℂ} (h : IsStrandMap F G) {c ε : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1 / 16) (hε : 0 < ε) (m : ℕ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : MulAction (Fin 2 → ℤˣ) N) (o : Manifold.Orientation (𝓡 3) N) (f : OrientedFrame o)
      (d d' : Fin 3 → Fin 2 → ℤˣ) (up low : ℝ × ℂ → N) (A : N → Matrix (Fin 4) (Fin 4) ℝ)
      (R : TwistedHalf (fun i y => -f.toFun i y) A fun _ => unitI)
      (τ : R.toPiece → smoothRing.piece m),
      IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low ∧ (R.complexField = fun _ => unitI) ∧
        PreconnectedSpace R.toPiece ∧ R.IsRingHalf (smoothRing.base m) τ ∧ R.IsRingSymmetric τ ∧
        R.IsRingNeck τ ∧
        range τ = smoothRing.base m ⁻¹' h.region c (isOpen_Ioi (a := (0 : ℝ))) ∧
        ∀ x, ε ≤ strandHeight c (G (ballPoint (smoothRing.base m (τ x)))) → R.neckTime x = -1 := by
  obtain ⟨S, _, _, _, _, _, oS, T, ρ, γ, hS, hT, hγ⟩ := exists_isStrandTube hc hc'
  have hr : 0 < min ρ ε := lt_min hT.pos hε
  obtain ⟨V, _, _, _, δ, b, f, d, d', up, low, hb, hf, hN⟩ :=
    (hT.rootData hc hc' m).exists_isFramedNeck oS hS (odd_degree hT hc hc' m hγ (γ 1))
  have : ConnectedSpace b.Cover :=
    { toPreconnectedSpace := hN.preconnectedSpace, toNonempty := ⟨up 0⟩ }
  have : PreconnectedSpace V :=
    (RootData.surjective_proj (b := b)).denseRange.preconnectedSpace RootData.continuous_proj
  have : CompactSpace V := δ.toHomeomorph.symm.compactSpace
  have : T2Space V := δ.toHomeomorph.symm.t2Space
  have : CompactSpace b.Cover :=
    ⟨by simpa using RootData.isCompact_preimage_proj (a := b) isCompact_univ⟩
  obtain ⟨Φ, hΦ, h0, h2, h3⟩ := h.exists_isCylinderMap hT hr (min_le_left _ _) δ hb
  have h1 p : h.height hc hc' m (Φ p) = strandLevel (min ρ ε) p.1 := by
    rw [IsStrandMap.height, IsStrandMap.place, h0]
    exact strandHeight_strandEnd h hT hr (min_le_left _ _) (p.1, δ (b.proj p.2))
  obtain ⟨s, hs, hB⟩ := exists_sign (h.isLocalDiffeomorph_strandEnd_prod hT hr (min_le_left _ _) δ)
    isLocalFrameOn_ringFrame hf
  obtain ⟨up', low', hN'⟩ : ∃ up' low', IsFramedNeck (𝓡 3) (b.liftFrame fun i y => s i • f i y)
      pairTwist d d' up' low' := by
    rcases hs with rfl | rfl
    · exact ⟨up, low, by simpa using hN⟩
    · exact ⟨_, _, hN.reflect fun i y => liftFrame_smul b _ i y⟩
  obtain ⟨o, f₀, hf₀⟩ := exists_orientedFrame (RootData.isLocalFrameOn_liftFrame (a := b)
    (isLocalFrameOn_smul hs hf))
  have hneg : (fun i y => -f₀.toFun i y) = b.liftFrame fun i y => -s i • f i y := by
    funext i y
    rw [hf₀, liftFrame_smul, liftFrame_smul b fun i => -s i, neg_smul]
  obtain ⟨A, R, τ, hR1, hR2, hR3, hR4, hR0, hR5, hR6⟩ := h.exists_isRingHalf hΦ hr h1 h2
    (isLocalFrameOn_neg_fun f₀.isFrame) (hf₀.symm ▸ hN'.isTwist.neg) fun p => by
      obtain ⟨B, hB0, hB'⟩ := hB (p.1, b.proj p.2)
      have h4 := h3 hB0 hB'
      rwa [← hneg] at h4
  have hR7 t y (ht : 0 < t) : smoothRing.base m (τ (R.neck (t, y))) = pointOver
      ((δ (b.proj y)).1, F (T ((δ (b.proj y)).2, strandLevel (min ρ ε) (t + 6)))) :=
    (hR0 t y ht).trans (h0 (t + 6, y))
  refine ⟨b.Cover, _, _, inferInstance, inferInstance, inferInstance, inferInstance, o, f₀, d, d',
    up', low', A, R, τ, hf₀.symm ▸ hN', hR1, hR2, hR3, hR4, ⟨fun u y => ?_, fun y => ?_⟩, hR5,
    fun x hx => hR6 x ((min_le_right _ _).trans hx)⟩
  · obtain ⟨y', hy'⟩ := RootData.surjective_proj (b := b)
      (δ.symm (u * (δ (b.proj y)).1, (δ (b.proj y)).2))
    refine ⟨y', fun t ht => ?_⟩
    rw [hR7 t y' ht, hR7 t y ht, hy', δ.apply_symm_apply]
    refine Prod.ext ?_ rfl
    rw [pointOver, pointOver, Circle.coe_mul, mul_left_comm]
  · refine ⟨(δ (b.proj y)).1, fun t ht => ?_⟩
    rw [hR7 t y ht, norm_pointOver]
    rfl

/-- **Halves of genus two in the ring**: each compact set in the inner part of the covering of the
ring is in the core of a half whose neck is a framed neck of genus two.  The half is the part over a
region off two strands. -/
theorem exists_isRingHalf_isFramedNeck (m : ℕ) {K : Set (smoothRing.piece m)} (hK : IsCompact K)
    (hK' : ∀ x ∈ K, ringHeight (smoothRing.base m x) < 4) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : MulAction (Fin 2 → ℤˣ) N) (o : Manifold.Orientation (𝓡 3) N) (f : OrientedFrame o)
      (d d' : Fin 3 → Fin 2 → ℤˣ) (up low : ℝ × ℂ → N) (A : N → Matrix (Fin 4) (Fin 4) ℝ)
      (R : TwistedHalf (fun i y => -f.toFun i y) (fun y => -A y) fun _ => unitI)
      (τ : R.toPiece → smoothRing.piece m),
      IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low ∧ (R.complexField = fun _ => unitI) ∧
        PreconnectedSpace R.toPiece ∧ R.IsRingHalf (smoothRing.base m) τ ∧ R.IsRingSymmetric τ ∧
        R.IsRingNeck τ ∧ K ⊆ τ '' {x | R.neckTime x ≤ 0} ∧
        ∃ (F G : ℝ × ℂ → ℝ × ℂ) (h : IsStrandMap F G) (c : ℝ), 0 < c ∧ c ≤ 1 / 16 ∧
          range τ = smoothRing.base m ⁻¹' h.region c (isOpen_Ioi (a := (0 : ℝ))) := by
  obtain ⟨F, G, h⟩ := exists_isStrandMap
  have hp : ContinuousOn (fun x => G (ballPoint (smoothRing.base m x))) K :=
    h.contDiffOn_symm.continuousOn.comp (contDiffOn_ballPoint.continuousOn.comp
      RingHole.contMDiff_base.continuous.continuousOn fun x _ => (RingHole.base_mem x).1.1) hK'
  have hpI : ∀ p ∈ (fun x => G (ballPoint (smoothRing.base m x))) '' K, p.2 ≠ Complex.I ∧
      p.2 ≠ -Complex.I := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := h.exists_strandPoint_eq (RingHole.base_mem x).1.1 (hK' x hx)
    refine not_or.1 fun h1 => (RingHole.base_mem x).2 ?_
    rw [← hk]
    exact (smoothHole_strandPoint F _).trans (h.hole_eq_zero _ h1)
  obtain ⟨c, hc, hc', hcK⟩ := exists_strandHeight_pos (hK.image_of_continuousOn hp) hpI
  obtain ⟨ε, hε, hεK⟩ := (hK.image_of_continuousOn hp).exists_forall_le'
    (contDiff_strandHeight c).continuous.continuousOn hcK
  obtain ⟨N, _, _, _, _, _, _, o, f, d, d', up, low, A, R, τ, hN, hR1, hR2, hR3, hR4, hR0,
    hR5, hR6⟩ := h.exists_isFramedNeck hc hc' hε m
  refine ⟨N, _, _, inferInstance, inferInstance, inferInstance, inferInstance, o, f, d, d', up, low,
    fun y => -A y, ?_⟩
  rw [show (fun y => -(fun y => -A y) y) = A from funext fun y => neg_neg (A y)]
  refine ⟨R, τ, hN, hR1, hR2, hR3, hR4, hR0, fun x hx => ?_, F, G, h, c, hc, hc', hR5⟩
  have h4 := hεK _ (mem_image_of_mem _ hx)
  obtain ⟨k, hk⟩ := h.exists_strandPoint_eq (RingHole.base_mem x).1.1 (hK' x hx)
  have h5 : x ∈ smoothRing.base m ⁻¹' h.region c (isOpen_Ioi (a := (0 : ℝ))) :=
    ⟨(k, G (ballPoint (smoothRing.base m x))), hε.trans_le h4, hk⟩
  rw [← hR5] at h5
  obtain ⟨z, rfl⟩ := h5
  exact ⟨z, (hR6 z h4).trans_le (by norm_num), rfl⟩

end FurtherProofs.PropertyP
