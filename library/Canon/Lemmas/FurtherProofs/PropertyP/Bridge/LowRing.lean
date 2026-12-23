/-
The coverings of a cylinder with holes in a ring which are replaced.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ReplacedPart
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingRefill
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PartialLift

/-!
# Rings in cylinders

The covering of a ring is a part of the covering of the cylinder which contains the ring.  So if the
holes in the ring are changed and the coverings of the ring are related by another half, then the
coverings of the cylinder are, too.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.IsRing.exists_isLowPart`: the covering of the ring is a
  part.
* `FurtherProofs.PropertyP.HoledCylinder.IsRingFrame.isRefilled`: the holes in the ring are
  replaced.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The inner parts of the ring are compact. -/
theorem isCompact_ringHeight_le (r : ℝ) : IsCompact {q : ℂ × ℂ | q.1 ≠ 0 ∧ ringHeight q ≤ r} := by
  let a := Real.sqrt |r|
  have h1 : IsCompact ((Metric.closedBall (0 : ℂ) (Real.exp a) ×ˢ Metric.closedBall (0 : ℂ) a) ∩
      {q | Real.exp (-a) ≤ ‖q.1‖}) := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).inter_right (isClosed_le continuous_const continuous_fst.norm)
  have h2 := (contDiffOn_ringHeight.continuousOn.mono fun q hq => norm_pos_iff.1
    ((Real.exp_pos _).trans_le hq.2)).preimage_isClosed_of_isClosed h1.isClosed
      (isClosed_Iic (a := r))
  convert h1.of_isClosed_subset h2 inter_subset_left using 1
  ext q
  refine ⟨fun ⟨h3, h4⟩ => ?_, fun h3 => ⟨norm_pos_iff.1 ((Real.exp_pos _).trans_le h3.1.2), h3.2⟩⟩
  have h5 : 0 < ‖q.1‖ := norm_pos_iff.2 h3
  have h6 : Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ |r| := le_trans h4 (le_abs_self r)
  have h7 := abs_le.1 (Real.abs_le_sqrt (show Real.log ‖q.1‖ ^ 2 ≤ |r| by
    linarith [sq_nonneg ‖q.2‖]))
  refine ⟨⟨⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩, h4⟩
  · exact (Real.log_le_iff_le_exp h5).1 h7.2
  · exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (Real.log ‖q.1‖)])
  · exact (Real.le_log_iff_exp_le h5).1 h7.1

namespace HoledCylinder

variable {C : HoledCylinder}

variable {κ : ℂ × ℂ → ℝ × C} {E : Fin 4 → (p : ℝ × C) → TangentSpace (𝓘(ℝ).prod (𝓡 3)) p}
  {w : ℝ × C → ℍ[ℝ]}

/-- **The covering of the ring is a part of the covering of the cylinder.** -/
theorem IsRing.exists_isLowPart {f : RingHole} (h : C.IsRing κ f) (hE : C.IsRingFrame κ E w)
    {r : ℂ × ℂ → ℂ} {m : ℕ} (hr : ContinuousOn r (ring 3 ∩ {q | f q ≠ 0}))
    (hrm : ∀ q ∈ ring 3, f q ≠ 0 → C.left (κ q).2 * C.hole (κ q) = r q ^ 2 * (q.1 ^ m * f q)) :
    ∃ k : f.piece m → C.isLabelling.piece finrank_cylinder hE.isLocalFrameOn,
      Piece.IsLowPart (fun x => ringHeight (f.base m x))
        (fun x => w (C.isLabelling.base finrank_cylinder hE.isLocalFrameOn x)) k ∧
      (∀ x, C.isLabelling.base finrank_cylinder hE.isLocalFrameOn (k x) = κ (f.base m x)) ∧
      ∀ t < 7, k '' {x | ringHeight (f.base m x) ≤ t} =
        C.isLabelling.base finrank_cylinder hE.isLocalFrameOn ⁻¹'
          (κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ t}) := by
  obtain ⟨s, hs, hsκ⟩ := h.exists_right
  have hg : MapsTo κ f.part C.part := fun q hq =>
    ⟨h.mapsTo hq.1, (h.hole_eq_zero hq.1).not.2 hq.2⟩
  have hgs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) ∞ κ f.part :=
    h.contMDiffOn.mono fun q hq => hq.1
  let r' : Fin 2 → ℂ × ℂ → ℂ := ![r, s]
  have hr' : ∀ i, ∀ q ∈ f.part, C.label i (κ q) = r' i q ^ 2 * f.label m i q :=
    Fin.forall_fin_two.2 ⟨fun q hq => hrm q hq.1 hq.2, fun q hq => hsκ q hq.1⟩
  let k : f.piece m → C.isLabelling.piece finrank_cylinder hE.isLocalFrameOn :=
    IsLabelling.map (f.isLabelling m) RingHole.finrank_ring isLocalFrameOn_ringFrame
      C.isLabelling finrank_cylinder hE.isLocalFrameOn hg hr'
  have hk : Piece.IsPart k := IsLabelling.isPart_map hg hr' hgs
    (Fin.forall_fin_two.2 ⟨hr, hs.mono fun q hq => hq.1⟩) (h.injOn.mono fun q hq => hq.1)
    fun q hq => by
      obtain ⟨A, hA, hA'⟩ := h.exists_matrix hq.1
      obtain ⟨B, hB, hB'⟩ := hE.exists_matrix (κ q)
      refine ⟨A * B⁻¹, ?_, fun i => (hA' i).trans ?_⟩
      · rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
        exact mul_pos hA (inv_pos.2 hB)
      · simp_rw [hB', Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul_cancel_right _ _
          (isUnit_iff_ne_zero.2 hB.ne')]
  have hkr : range k = C.isLabelling.base finrank_cylinder hE.isLocalFrameOn ⁻¹' (κ '' f.part) :=
    IsLabelling.range_map hg hr'
  have hkκ (x : f.piece m) : C.isLabelling.base finrank_cylinder hE.isLocalFrameOn (k x) =
      κ (f.base m x) := IsLabelling.base_map hg hr' x
  have hkt (t : ℝ) (ht : t < 7) : k '' {x | ringHeight (f.base m x) ≤ t} =
      C.isLabelling.base finrank_cylinder hE.isLocalFrameOn ⁻¹'
        (κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ t}) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨(RingHole.base_mem x).1.1, hx⟩, (hkκ x).symm⟩
    · rintro ⟨q, ⟨hq, hqt⟩, hqy⟩
      have h1 : q ∈ ring 3 := ⟨hq, hqt.trans_lt (by linarith)⟩
      have h2 : q ∈ f.part := ⟨h1, (h.hole_eq_zero h1).not.1 (hqy ▸ (IsLabelling.base_mem y).2)⟩
      obtain ⟨x, rfl⟩ := hkr.superset ⟨q, h2, hqy⟩
      exact ⟨x, (congrArg ringHeight (h.injOn h1 (RingHole.base_mem x).1
        (hqy.trans (hkκ x)))).symm.trans_le hqt, rfl⟩
  refine ⟨k, ⟨hk, fun {x} i hx => ?_, fun {x} hx => ?_, fun {t} ht => ?_⟩, hkκ, hkt⟩
  · exact IsLabelling.mfderiv_frame_eq ((hk.contMDiff x).mdifferentiableAt (by simp))
      ((hgs.contMDiffAt (f.part.isOpen.mem_nhds (RingHole.base_mem x))).mdifferentiableAt
        (by simp)) (Filter.Eventually.of_forall hkκ)
          (hE.mfderiv_eq i (RingHole.base_mem x).1 hx)
  · exact (congrArg w (hkκ x)).trans (hE.apply_eq (RingHole.base_mem x).1 hx)
  · rw [hkt t ht]
    exact ((isCompact_ringHeight_le t).image_of_continuousOn (h.contMDiffOn.continuousOn.mono
      fun q hq => ⟨hq.1, hq.2.trans_lt (by linarith)⟩)).isClosed.preimage
        (IsLabelling.contMDiff_base (hA := C.isLabelling) (hE := finrank_cylinder)
          (he := hE.isLocalFrameOn)).continuous

/-- Holes which are equal to the same holes. -/
theorem IsEqualOff.of_isEqualOff {F G W : ℝ × C → ℂ}
    {hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region}
    {hW : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ W C.region} {K : Set (ℝ × C)}
    (h : (C.withHole F hF).IsEqualOff G K) (h' : (C.withHole F hF).IsEqualOff W K) :
    (C.withHole W hW).IsEqualOff G K where
  hole_eq_zero hp hpK := (h.hole_eq_zero hp hpK).trans (h'.hole_eq_zero hp hpK).symm
  exists_root := by
    obtain ⟨r, hr, hrG⟩ := h.exists_root
    obtain ⟨s, hs, hsW⟩ := h'.exists_root
    have h1 (p) (hp : (p ∈ C.region ∧ W p ≠ 0) ∧ p ∉ K) : F p ≠ 0 ∧ s p ≠ 0 := by
      have h2 : F p ≠ 0 := (h'.hole_eq_zero hp.1.1 hp.2).not.1 hp.1.2
      exact ⟨h2, fun h3 => hp.1.2 ((hsW p ⟨⟨hp.1.1, h2⟩, hp.2⟩).trans (by
        rw [h3, zero_pow two_ne_zero, zero_mul]))⟩
    refine ⟨fun p => r p / s p, (hr.mono fun p hp => ⟨⟨hp.1.1, (h1 p hp).1⟩, hp.2⟩).div (hs.mono
      fun p hp => ⟨⟨hp.1.1, (h1 p hp).1⟩, hp.2⟩) fun p hp => (h1 p hp).2, fun p hp => ?_⟩
    obtain ⟨h2, h3⟩ := h1 p hp
    show G p = (r p / s p) ^ 2 * W p
    rw [hrG p ⟨⟨hp.1.1, h2⟩, hp.2⟩, hsW p ⟨⟨hp.1.1, h2⟩, hp.2⟩]
    field_simp

section Refill

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N] [Nonempty N]
  {e : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {f g : RingHole} {m : ℕ} {R R' : TwistedHalf e A c} {τ : R.toPiece → g.piece m}
  {F G : ℝ × C → ℂ} {K : Set (ℝ × C)}
  {hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region}
  {hG : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ G C.region}

/-- **The holes in a ring are replaced.** -/
theorem IsRingFrame.isRefilled (hE : C.IsRingFrame κ E w) (h : (C.withHole F hF).IsRing κ f)
    (he : (C.withHole F hF).IsEqualOff G (κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 2})) {r : ℂ × ℂ → ℂ}
    (hr : ContinuousOn r (ring 3 ∩ {q | f q ≠ 0}))
    (hrm : ∀ q ∈ ring 3, f q ≠ 0 → C.left (κ q).2 * F (κ q) = r q ^ 2 * (q.1 ^ m * f q))
    (hc : IsPreconnected {q | q ∈ ring 3 ∧ 4 < ringHeight q ∧ f q ≠ 0})
    {k₀ : g.piece m → (C.withHole G hG).isLabelling.piece finrank_cylinder hE.isLocalFrameOn}
    (hk₀ : Piece.IsLowPart (fun x => ringHeight (g.base m x)) (fun x =>
      w ((C.withHole G hG).isLabelling.base finrank_cylinder hE.isLocalFrameOn x)) k₀)
    (hk₀κ : ∀ x, (C.withHole G hG).isLabelling.base finrank_cylinder hE.isLocalFrameOn (k₀ x) =
      κ (g.base m x))
    (H : IsRingRefill τ R' f) (hK : κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 4} ⊆ K) :
    Piece.IsRefilled ((C.withHole G hG).isLabelling.base finrank_cylinder hE.isLocalFrameOn)
      ((C.withHole F hF).isLabelling.base finrank_cylinder hE.isLocalFrameOn)
      (fun x => w ((C.withHole G hG).isLabelling.base finrank_cylinder hE.isLocalFrameOn x))
      (fun x => w ((C.withHole F hF).isLabelling.base finrank_cylinder hE.isLocalFrameOn x))
      K (k₀ ∘ τ) R' := by
  obtain ⟨V, v, τ', μ, l, H, H'⟩ := H
  let bF := (C.withHole F hF).isLabelling.base finrank_cylinder hE.isLocalFrameOn
  let bG := (C.withHole G hG).isLabelling.base finrank_cylinder hE.isLocalFrameOn
  obtain ⟨k, hk, hkκ, hkt⟩ := h.exists_isLowPart (hE := ⟨hE.1, hE.2, hE.3, hE.4, hE.5, hE.6⟩) hr hrm
  have hkt := hkt 4 (by norm_num)
  have hD : IsCompact (κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 4}) :=
    (isCompact_ringHeight_le 4).image_of_continuousOn (h.contMDiffOn.continuousOn.mono
      fun q hq => ⟨hq.1, hq.2.trans_lt (by norm_num)⟩)
  have hD2 : κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 2} ⊆ κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 4} :=
    image_mono fun q hq => ⟨hq.1, hq.2.trans (by norm_num)⟩
  set D := κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 4}
  obtain ⟨ρ, hρ, hρG⟩ := he.exists_root
  let U : Opens (ℝ × C) := ⟨{p | (p ∈ C.region ∧ F p ≠ 0) ∧ p ∉ D},
    (C.withHole F hF).part.isOpen.inter hD.isClosed.isOpen_compl⟩
  have hρU : ∀ i, ∀ p ∈ U, (C.withHole G hG).label i p =
      (![ρ, fun _ => 1] : Fin 2 → ℝ × C → ℂ) i p ^ 2 * (C.withHole F hF).label i p :=
    Fin.forall_fin_two.2 ⟨fun p hp => by
      have h1 : G p = ρ p ^ 2 * F p := hρG p ⟨hp.1, fun h => hp.2 (hD2 h)⟩
      show C.left p.2 * G p = ρ p ^ 2 * (C.left p.2 * F p)
      rw [h1]
      ring, fun p _ => show C.right p.2 = 1 ^ 2 * C.right p.2 by rw [one_pow, one_mul]⟩
  obtain ⟨ι, hι, hιb⟩ := IsLabelling.exists_isPartOn (hA := (C.withHole F hF).isLabelling)
    (hA' := (C.withHole G hG).isLabelling) (hE := finrank_cylinder) (he := hE.isLocalFrameOn)
    (V := U) (k₀ (τ (R.neck (1, Classical.arbitrary N)))) (fun p hp => hp.1) (fun p hp =>
      ⟨hp.1.1, (he.hole_eq_zero hp.1.1 fun h => hp.2 (hD2 h)).not.2 hp.1.2⟩)
    (Fin.forall_fin_two.2 ⟨hρ.mono fun p hp => ⟨hp.1, fun h => hp.2 (hD2 h)⟩, continuousOn_const⟩)
    hρU
  -- the shell
  let X : Opens (f.piece m) := ⟨{x | 4 < ringHeight (f.base m x)},
    isOpen_lt continuous_const RingHole.continuous_ringHeight_base⟩
  have hX : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ X, g • x ∈ X := fun g x hx =>
    hx.trans_eq (congrArg ringHeight (RingHole.base_smul g x)).symm
  have hXc : ((f.piece m).restrict X hX).IsConnected := IsLabelling.isConnected_restrict hc X hX
    (fun q hq => ⟨hq.1, hq.2.2⟩) fun x => ⟨fun hx => ⟨(RingHole.base_mem x).1, hx,
      (RingHole.base_mem x).2⟩, fun hx => hx.2.1⟩
  have hkU : ∀ y, y ∉ k '' {x | ringHeight (f.base m x) ≤ 4} ↔ bF y ∈ U := fun y => by
    rw [hkt]
    exact ⟨fun h => ⟨IsLabelling.base_mem y, h⟩, fun h => h.2⟩
  have hkX (x : f.piece m) (hx : 4 < ringHeight (f.base m x)) : bF (k x) ∈ U := by
    rw [← hkU, hk.isPart.injective.mem_set_image]
    exact not_le.2 hx
  have h1 : Piece.IsPart (X := (f.piece m).restrict X hX) fun x : X => ι (k x) :=
    Piece.isPartOn_iff_isPart_restrict.1 (hι.comp ((Piece.isPartOn_univ.2 hk.isPart).mono X.2 hX
      (subset_univ _)) fun x hx => hkX x hx)
  have h2 : Piece.IsPart (X := (f.piece m).restrict X hX) fun x : X => k₀ (μ (l x)) :=
    Piece.isPartOn_iff_isPart_restrict.1 (((Piece.isPartOn_univ.2 hk₀.isPart).comp H.isPartOn
      (mapsTo_univ _ _)).comp ((Piece.isPartOn_univ.2 H.isPart).mono X.2 hX (subset_univ _))
        fun x hx => H.notMem hx)
  obtain ⟨a, ha⟩ := IsLabelling.exists_smul_eq hXc h1 h2 fun x : X => (hιb _ (hkX x x.2)).1.trans
    ((hkκ x).trans ((congrArg κ (H' x x.2)).symm.trans (hk₀κ _).symm))
  -- the map off the ring
  have hkc : (k '' {x | ringHeight (f.base m x) ≤ 4})ᶜ = {y | bF y ∈ U} := Set.ext hkU
  have hsm := Piece.isEmbedding_smul
    ((C.withHole G hG).isLabelling.piece finrank_cylinder hE.isLocalFrameOn) a⁻¹
  have h3 : ∀ y, bF y ∈ U → bG (a⁻¹ • ι y) = bF y := fun y hy =>
    (IsLabelling.base_smul _ _).trans (hιb y hy).1
  have h4 : ∀ y ∉ k '' {x | ringHeight (f.base m x) ≤ 4}, ∀ i,
      mfderiv (𝓡 4) (𝓡 4) (fun y => a⁻¹ • ι y) y
        (((C.withHole F hF).isLabelling.piece finrank_cylinder hE.isLocalFrameOn).frame i y) =
          ((C.withHole G hG).isLabelling.piece finrank_cylinder hE.isLocalFrameOn).frame i
            (a⁻¹ • ι y) := fun y hy i => by
    have h5 := (hkU y).1 hy
    exact (mfderiv_comp_apply y ((hsm.contMDiff _).mdifferentiableAt (by simp))
      ((hι.contMDiffAt h5).mdifferentiableAt (by simp)) _).trans
        ((congrArg _ ((hιb y h5).2 i)).trans (hsm.mfderiv_frame i _))
  have h5 : MapsTo (fun y => a⁻¹ • ι y) (k '' {x | ringHeight (f.base m x) ≤ 4})ᶜ
      (k₀ '' {x | ringHeight (g.base m x) ≤ 4})ᶜ := fun y hy ⟨z, hz, hzy⟩ =>
    ((hkU y).1 hy).2 ⟨_, ⟨(RingHole.base_mem z).1.1, hz⟩, (hk₀κ z).symm.trans
      ((congrArg bG hzy).trans (h3 y ((hkU y).1 hy)))⟩
  have h6 : Piece.IsField fun x => w (bG x) := ⟨hE.contMDiff.comp IsLabelling.contMDiff_base,
    fun x => hE.mul_self _, fun g x => congrArg w (IsLabelling.base_smul g x)⟩
  obtain ⟨V', v', τ₁, μ', l', h7, h8, h9, h10, h11, h12⟩ := H.exists_part hk₀ hk
    (ι := fun y => a⁻¹ • ι y) (hkc ▸ (Piece.isPartOn_univ.2 hsm.isPart).comp hι (mapsTo_univ _ _))
    h4 (fun y hy => congrArg w (h3 y ((hkU y).1 hy))) h5
    (fun x hx => inv_smul_eq_iff.2 (ha (⟨x, hx⟩ : X))) h6
  refine ⟨V', v', τ₁, μ', l', h7, h8, h9, h10, fun y hy => ?_, fun y hy hyτ => ?_⟩
  · have h13 : bF y ∈ U := ⟨IsLabelling.base_mem y, fun h => hy (hK h)⟩
    obtain ⟨h14, h15⟩ := h11 y ((hkU y).2 h13)
    exact ⟨h14, (congrArg bG h15).trans (h3 y h13)⟩
  · by_cases h13 : y ∈ k '' {x | ringHeight (f.base m x) ≤ 4}
    · obtain ⟨x, hx, rfl⟩ := h13
      obtain ⟨z, hz, hzx⟩ := h12 x hx hyτ
      exact hK ⟨_, ⟨(RingHole.base_mem z).1.1, hz⟩, ((congrArg bG hzx).trans (hk₀κ z)).symm⟩
    · exact (congrArg (· ∈ K) ((congrArg bG (h11 y h13).2).trans (h3 y ((hkU y).1 h13)))).mpr hy

end Refill

end HoledCylinder

end FurtherProofs.PropertyP
