/-
A map from the filled ring to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LowRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartDescent
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RefilledRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingMirror
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingStretch
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitPush
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FilledPart

/-!
# A map from the filled ring to the circle

If the folded surfaces are put in the place of the joined ones, then the covering of the ring has a
map to the circle which goes once round the circle at the disc between the surfaces.  Near the
boundary of the ring the reflection of the ring changes this map to its conjugate.

## Main definitions

* `FurtherProofs.PropertyP.IsFoldPhase`: the properties of the map.

## Main results

* `FurtherProofs.PropertyP.IsRingMap.exists_isFoldPhase`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Module TopologicalSpace Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {m : ℕ}

/-- The part of the covering which keeps a distance from the boundary and from the holes is
compact. -/
theorem RingHole.isCompact_part (F : RingHole) {r ε : ℝ} (hr : r < 9) (hε : 0 < ε) :
    IsCompact {x : F.piece m | ringHeight (F.base m x) ≤ r ∧ ε ≤ ‖F (F.base m x)‖} := by
  have h1 := isCompact_ringHeight_le r
  have h2 : {q : ℂ × ℂ | q.1 ≠ 0 ∧ ringHeight q ≤ r} ⊆ ring 3 := fun q hq =>
    ⟨hq.1, hq.2.trans_lt (hr.trans_eq (by norm_num))⟩
  have h3 : IsCompact ({q : ℂ × ℂ | q.1 ≠ 0 ∧ ringHeight q ≤ r} ∩ {q | ε ≤ ‖F q‖}) :=
    h1.of_isClosed_subset ((F.contDiffOn.continuousOn.mono h2).norm.preimage_isClosed_of_isClosed
      h1.isClosed isClosed_Ici) inter_subset_left
  have h4 : IsCompact (F.base m ⁻¹' ({q : ℂ × ℂ | q.1 ≠ 0 ∧ ringHeight q ≤ r} ∩ {q | ε ≤ ‖F q‖})) :=
    IsLabelling.isCompact_preimage_base h3 fun q hq => ⟨h2 hq.1, norm_pos_iff.1 (hε.trans_le hq.2)⟩
  convert h4 using 1
  ext x
  exact ⟨fun h => ⟨⟨(F.base_mem x).1.1, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- The points of a compact set of the new piece which are in the old piece lie in a compact set
there, if the changed part does. -/
theorem IsFilledPart.exists_isCompact_map {P W : Piece (Fin 2 → ℤˣ) pairTwist} {n : ℕ}
    {s : P → ℍ[ℝ]} {w : W → ℍ[ℝ]} {O : Opens W} {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O}
    {μ : W → P} {t : W → ℝ} {Φ : Fin n → TorusEnd W.frame (Fin 2 → ℤˣ)} {K K' : Set P}
    (h : IsFilledPart s w O hO μ t Φ K) (hK : K ⊆ K') (hK' : IsCompact K') {V : Set P}
    (hV : IsOpen V) (hKV : K' ⊆ V) {C : Set W} (hC : IsCompact C) (hCV : ∀ x ∈ C, x ∈ O → μ x ∈ V) :
    ∃ M ⊆ V, IsCompact M ∧ ∀ x ∈ C, x ∈ O → μ x ∈ M := by
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) W
  refine hC.induction_on (p := fun D => ∃ M ⊆ V, IsCompact M ∧ ∀ x ∈ D, x ∈ O → μ x ∈ M)
    ⟨∅, empty_subset _, isCompact_empty, fun x hx => hx.elim⟩ ?_ ?_ fun x hx => ?_
  · rintro D D' hD ⟨M, hM, hMc, hMD⟩
    exact ⟨M, hM, hMc, fun x hx => hMD x (hD hx)⟩
  · rintro D D' ⟨M, hM, hMc, hMD⟩ ⟨M', hM', hMc', hMD'⟩
    exact ⟨M ∪ M', union_subset hM hM', hMc.union hMc', fun x hx hxO =>
      hx.imp (hMD x · hxO) (hMD' x · hxO)⟩
  · by_cases hxO : x ∈ O
    · obtain ⟨N, hN, hNV, hNc⟩ := local_compact_nhds ((h.isPartOn.contMDiffOn.continuousOn
        |>.isOpen_inter_preimage h.isPartOn.isOpen hV).mem_nhds ⟨hxO, hCV x hx hxO⟩)
      refine ⟨N, mem_nhdsWithin_of_mem_nhds hN, μ '' N, image_subset_iff.2 fun y hy => (hNV hy).2,
        hNc.image_of_continuousOn (h.isPartOn.contMDiffOn.continuousOn.mono fun y hy => (hNV hy).1),
          fun y hy _ => ⟨y, hy, rfl⟩⟩
    · exact ⟨_, mem_nhdsWithin_of_mem_nhds (h.eventually_mem x hxO), K', hKV, hK',
        fun y hy hyO => hK (hy hyO)⟩

/-! ### The sign near the boundary of the ring -/

/-- A function on the covering near the boundary of the ring, whose sign tells on which side of the
disc between the folded surfaces one is. -/
def shellSide (y : smoothRing.piece m) : ℝ :=
  (holeRoot y * conj ((smoothRing.base m y).2 + ringLog (smoothRing.base m y) * Complex.I)).re

theorem holeRoot_ringMirror (y : smoothRing.piece m) :
    holeRoot (ringMirror m y) = conj (holeRoot y) := by
  have h0 : smoothRing.root m 0 (ringMirror m y) =
      conj (smoothRing (smoothRing.base m y)) / ‖smoothRing (smoothRing.base m y)‖ *
        smoothRing.root m 0 y := IsLabelling.root_map mapsTo_mirrorPoint (label_mirrorPoint m) 0 y
  have h1 : smoothRing.root m 1 (ringMirror m y) = 1 * smoothRing.root m 1 y :=
    IsLabelling.root_map mapsTo_mirrorPoint (label_mirrorPoint m) 1 y
  have h2 : holeRoot y ≠ 0 := fun h2 => (RingHole.base_mem y).2 (by
    show smoothRing (smoothRing.base m y) = 0
    rw [← holeRoot_sq, h2, zero_pow two_ne_zero])
  have h3 : (‖holeRoot y‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h2))
  rw [holeRoot, h0, h1, one_mul, mul_assoc, ← holeRoot, ← holeRoot_sq, norm_pow, map_pow,
    Complex.ofReal_pow, div_mul_eq_mul_div, div_eq_iff h3, ← Complex.conj_mul']
  ring

theorem shellSide_ringMirror (y : smoothRing.piece m) :
    shellSide (ringMirror m y) = -shellSide y := by
  have h1 : ringLog (mirrorPoint (smoothRing.base m y)) = ringLog (smoothRing.base m y) := rfl
  rw [shellSide, holeRoot_ringMirror, base_ringMirror, h1, shellSide, ← Complex.neg_re,
    ← Complex.conj_re]
  congr 1
  simp [mirrorPoint]
  ring

variable {W : Piece (Fin 2 → ℤˣ) pairTwist} {w : W → ℍ[ℝ]} {O : Opens W}
  {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O} {μ : W → smoothRing.piece m}
  {l : foldRing.piece m → W}

namespace IsRingMap

variable (h : IsRingMap (smoothRing.base m) (foldRing.base m) w O hO μ l)
include h

/-- Near the boundary of the ring the new piece is the covering for the new holes. -/
theorem exists_eq_of_lt {x : W} (hx : x ∈ O) (hx' : 4 < ringHeight (smoothRing.base m (μ x))) :
    ∃ y, l y = x ∧ foldRing.base m y = smoothRing.base m (μ x) := by
  have h1 := RingHole.base_mem (μ x)
  obtain ⟨y, hy⟩ : smoothRing.base m (μ x) ∈ range (foldRing.base m) := by
    rw [RingHole.range_base]
    refine ⟨h1.1, fun h2 => h1.2 ?_⟩
    exact (ringHole_eq_zero_iff (.inr (.inl rfl)) (by linarith)).2
      ((ringHole_eq_zero_iff (.inr (.inr rfl)) (by linarith)).1 h2)
  have h2 : 4 < ringHeight (foldRing.base m y) := by rwa [hy]
  obtain ⟨g, hg⟩ := RingHole.base_eq_iff.1 ((h.apply_eq y h2).trans hy)
  refine ⟨g • y, ?_, (RingHole.base_smul g y).trans hy⟩
  rw [h.isPart.map_smul]
  refine h.isPartOn.injOn (hO g _ (h.mem y h2)) hx ?_
  rw [h.isPartOn.map_smul g (h.mem y h2), hg]

/-- The two sides of the disc are told apart by one sign. -/
theorem exists_sign_eq : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x, 4 < ringHeight (foldRing.base m x) →
    Real.sign (holeRoot x).re = ε * Real.sign (shellSide (μ (l x))) := by
  let v (q : ℂ × ℂ) : ℂ := q.2 + ringLog q * Complex.I
  let a (x : foldRing.piece m) : ℂ := holeRoot x * ‖v (foldRing.base m x)‖
  let c (x : foldRing.piece m) : ℂ := holeRoot (μ (l x)) * conj (v (foldRing.base m x))
  let D : Set (foldRing.piece m) := {x | 4 < ringHeight (foldRing.base m x)}
  have hD : IsOpen D := isOpen_lt continuous_const RingHole.continuous_ringHeight_base
  have hv0 {x} (hx : 4 < ringHeight (foldRing.base m x)) : v (foldRing.base m x) ≠ 0 := fun h0 =>
    (RingHole.base_mem x).2 ((ringHole_eq_zero_iff (.inr (.inr rfl)) (by linarith)).2 (by
      show _ + (ringLog (foldRing.base m x) : ℂ) ^ 2 = 0
      linear_combination ((foldRing.base m x).2 - ringLog (foldRing.base m x) * Complex.I) * h0 +
        (ringLog (foldRing.base m x) : ℂ) ^ 2 * Complex.I_sq))
  have hF {q : ℂ × ℂ} (hq : 4 < ringHeight q) : foldRing q * v q = smoothRing q * conj (v q) := by
    have h1 := ringBump_eq_zero (q := q) (by linarith)
    have h2 : conj (v q) = conj q.2 - ringLog q * Complex.I := by simp [v, sub_eq_add_neg]
    rw [smoothRing_of_le (by linarith), h2]
    show foldHole q * _ = _
    rw [foldHole, h1, Complex.re_eq_add_conj, ← Complex.conj_mul']
    show (conj q.2 * q.2 - (ringLog q : ℂ) ^ 2 - 2 * ringLog q * ((q.2 + conj q.2) / 2) *
      Complex.I + ((0 : ℝ) : ℂ) / 2) * (q.2 + ringLog q * Complex.I) = _
    rw [Complex.ofReal_zero]
    linear_combination -(ringLog q : ℂ) ^ 2 * (conj q.2 + q.2) * Complex.I_sq
  have hac {x} (hx : 4 < ringHeight (foldRing.base m x)) : a x ^ 2 = c x ^ 2 := by
    simp only [a, c, mul_pow, holeRoot_sq, h.apply_eq x hx, ← Complex.conj_mul']
    linear_combination conj (v (foldRing.base m x)) * hF hx
  have hc0 {x} (hx : 4 < ringHeight (foldRing.base m x)) : c x ≠ 0 :=
    mul_ne_zero (holeRoot_ne_zero _) ((map_ne_zero _).2 (hv0 hx))
  have hvc : Continuous fun x => v (foldRing.base m x) :=
    (continuous_snd.comp foldRing.contMDiff_base.continuous).add ((Complex.continuous_ofReal.comp
      foldRing.contMDiff_ringLog_base.continuous).mul continuous_const)
  have hca : ContinuousOn a D :=
    (continuous_holeRoot.mul (Complex.continuous_ofReal.comp hvc.norm)).continuousOn
  have hcc : ContinuousOn c D := (continuous_holeRoot.comp_continuousOn
    (h.isPartOn.contMDiffOn.continuousOn.comp h.isPart.contMDiff.continuous.continuousOn
      fun x hx => h.mem x hx)).mul (Complex.continuous_conj.comp hvc).continuousOn
  have key : (∀ x ∈ D, a x = c x) ∨ ∀ x ∈ D, a x = -c x := by
    by_contra! h0
    obtain ⟨⟨x₁, hx₁, h1⟩, x₂, hx₂, h2⟩ := h0
    -- the points of the ring over which one sign holds
    have hbo : IsOpenMap (foldRing.base m) := IsLocalDiffeomorph.isOpenMap
      IsLabelling.isLocalDiffeomorph_base
    have hU : IsOpen (foldRing.base m '' (D ∩ {x | a x - c x ≠ 0})) :=
      hbo _ ((hca.sub hcc).isOpen_inter_preimage hD isOpen_ne)
    have hV : IsOpen (foldRing.base m '' (D ∩ {x | a x + c x ≠ 0})) :=
      hbo _ ((hca.add hcc).isOpen_inter_preimage hD isOpen_ne)
    have hm {x} (hx : x ∈ D) : foldRing.base m x ∈
        {q | q ∈ ring 3 ∧ 4 < ringHeight q ∧ foldRing q ≠ 0} :=
      ⟨(RingHole.base_mem x).1, hx, (RingHole.base_mem x).2⟩
    obtain ⟨_, -, ⟨x, ⟨hx, hx'⟩, rfl⟩, y, ⟨hy, hy'⟩, hxy⟩ := isPreconnected_ringShell
      (F := foldRing) (.inr (.inr rfl)) (by norm_num : (2 : ℝ) ≤ 4) _ _ hU hV (fun q hq => by
        obtain ⟨x, rfl⟩ := RingHole.range_base (m := m).ge ⟨hq.1, hq.2.2⟩
        by_cases h3 : a x = c x
        · refine .inr ⟨x, ⟨hq.2.1, fun h4 => hc0 hq.2.1 ?_⟩, rfl⟩
          linear_combination (h4 - h3) / 2
        · exact .inl ⟨x, ⟨hq.2.1, sub_ne_zero.2 h3⟩, rfl⟩)
        ⟨_, hm hx₁, x₁, ⟨hx₁, sub_ne_zero.2 h1⟩, rfl⟩
        ⟨_, hm hx₂, x₂, ⟨hx₂, fun h => h2 (eq_neg_of_add_eq_zero_left h)⟩, rfl⟩
    obtain ⟨g, rfl⟩ := RingHole.base_eq_iff.1 hxy
    have h3 : a (g • y) = ((g 0 * g 1 ^ m : ℤˣ) : ℤ) * a y := by
      simp only [a, RingHole.base_smul, holeRoot_smul, mul_assoc]
    have h4 : c (g • y) = ((g 0 * g 1 ^ m : ℤˣ) : ℤ) * c y := by
      simp only [c, RingHole.base_smul, h.isPart.map_smul, h.isPartOn.map_smul g (h.mem y hy),
        holeRoot_smul, mul_assoc]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hac hy) with h5 | h5
    · exact hx' (by rw [h3, h4, h5, sub_self])
    · exact hy' (by rw [h5, neg_add_cancel])
  have hs {s t : ℝ} (ht : 0 < t) : Real.sign (s * t) = Real.sign s := by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [Real.sign_of_neg hs, Real.sign_of_neg (mul_neg_of_neg_of_pos hs ht)]
    · rw [zero_mul]
    · rw [Real.sign_of_pos hs, Real.sign_of_pos (mul_pos hs ht)]
  have h1 {x} (hx : 4 < ringHeight (foldRing.base m x)) :
      Real.sign (holeRoot x).re = Real.sign (a x).re ∧ shellSide (μ (l x)) = (c x).re := by
    constructor
    · rw [← hs (norm_pos_iff.2 (hv0 hx)), ← Complex.re_mul_ofReal]
    · rw [shellSide, h.apply_eq x hx]
  rcases key with key | key
  · refine ⟨1, .inl rfl, fun x hx => ?_⟩
    rw [(h1 hx).1, (h1 hx).2, key x hx, one_mul]
  · refine ⟨-1, .inr rfl, fun x hx => ?_⟩
    rw [(h1 hx).1, (h1 hx).2, key x hx, Complex.neg_re, Real.sign_neg, neg_one_mul]

/-- Points which are not near the boundary remain so. -/
theorem ringHeight_lt {y : foldRing.piece m} (hy : ringHeight (foldRing.base m y) < 4)
    (hyO : l y ∈ O) : ringHeight (smoothRing.base m (μ (l y))) < 4 := by
  set q := smoothRing.base m (μ (l y))
  by_contra! hq
  let U : Set (foldRing.piece m) := {z | ringHeight (foldRing.base m z) < 4 ∧ l z ∈ O}
  have hU : IsOpen U := (isOpen_lt RingHole.continuous_ringHeight_base continuous_const).inter
    (O.isOpen.preimage h.isPart.contMDiff.continuous)
  have hlU : IsOpen (l '' U) := h.isPart.isOpenEmbedding.isOpenMap _ hU
  have h1 := h.isPartOn.mono hlU (by
    rintro g _ ⟨z, hz, rfl⟩
    refine ⟨g • z, ⟨?_, ?_⟩, h.isPart.map_smul g z⟩
    · rw [RingHole.base_smul]
      exact hz.1
    · rw [h.isPart.map_smul]
      exact hO g _ hz.2) (by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2)
  have hA : IsOpen (smoothRing.base m '' (μ '' (l '' U))) :=
    IsLocalDiffeomorph.isOpenMap IsLabelling.isLocalDiffeomorph_base _ h1.isOpen_image
  have hA4 : ∀ p ∈ smoothRing.base m '' (μ '' (l '' U)), ringHeight p ≤ 4 := by
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    by_contra! h2
    obtain ⟨z', hz', h3⟩ := h.exists_eq_of_lt hz.2 h2
    rw [← h3, h.isPart.injective hz'] at h2
    exact hz.1.not_gt h2
  -- a point of the boundary is pushed outwards
  let γ (t : ℝ) : ℂ × ℂ := (Complex.exp (t * ringLog q) * q.1, (1 + t) * q.2)
  have hγ : Continuous γ := by fun_prop
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ smoothRing.base m '' (μ '' (l '' U)) :=
    hγ.continuousAt.eventually (hA.mem_nhds (by
      rw [show γ 0 = q by simp [γ]]
      exact ⟨_, ⟨_, ⟨y, ⟨hy, hyO⟩, rfl⟩, rfl⟩, rfl⟩))
  obtain ⟨t, ht, ht0⟩ := (h2.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h3 : ringHeight (γ t) = (1 + t) ^ 2 * ringHeight q := by
    have h3 : ‖(1 + t : ℂ)‖ ^ 2 = (1 + t) ^ 2 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h4 : Real.log ‖Complex.exp (t * ringLog q) * q.1‖ = (1 + t) * Real.log ‖q.1‖ := by
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))
        (norm_ne_zero_iff.2 (RingHole.base_mem _).1.1), Complex.norm_exp, Real.log_exp,
        ← Complex.ofReal_mul, Complex.ofReal_re, ringLog]
      ring
    rw [ringHeight, h4, norm_mul, mul_pow, mul_pow, h3, ringHeight, mul_add]
  have h4 : 0 < t := ht0
  have h5 := hA4 _ ht
  rw [h3] at h5
  nlinarith

variable {s : smoothRing.piece m → ℍ[ℝ]} {w' : W → ℍ[ℝ]} {t : W → ℝ} {n : ℕ}
  {Φ : Fin n → TorusEnd W.frame (Fin 2 → ℤˣ)} {K : Set (smoothRing.piece m)}

/-- The places where `foldAngle` is not `1` are in a compact set, except near the boundary. -/
theorem exists_isCompact_fold {r : ℝ} (hr : r < 9) : ∃ C ⊆ range l, IsCompact C ∧ ∀ y,
    |ringLog (foldRing.base m y)| ≤ 1 / 2 →
      (l y ∈ O → ringHeight (smoothRing.base m (μ (l y))) ≤ r) → l y ∈ C := by
  refine ⟨_, image_subset_range _ _, (foldRing.isCompact_part (m := m) (max_lt hr (by norm_num :
    (4 : ℝ) < 9)) (by norm_num : (0 : ℝ) < 1 / 4)).image h.isPart.contMDiff.continuous,
      fun y hy hy' => ⟨y, ⟨?_, (le_re_foldRing hy).trans ((le_abs_self _).trans
        (Complex.abs_re_le_norm _))⟩, rfl⟩⟩
  by_contra! h1
  obtain ⟨h2, h3⟩ := max_lt_iff.1 h1
  have h4 := hy' (h.mem y h3)
  rw [h.apply_eq y h3] at h4
  exact h2.not_ge h4

/-- **The map to the circle** on the new piece. -/
theorem exists_foldMap (hf : IsFilledPart s w' O hO μ t Φ K)
    (hK : ∀ x ∈ K, ringHeight (smoothRing.base m x) < 4) : ∃ v : W → ℂ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ v ∧ (∀ y, v (l y) = foldAngle y) ∧ ∀ x ∉ range l, v x = 1 := by
  classical
  obtain ⟨c₀, -⟩ := exists_foldPath m
  have : Nonempty (foldRing.piece m) := ⟨c₀ 0⟩
  have hl := Piece.isPartOn_univ.2 h.isPart
  obtain ⟨l', hl', hll⟩ := hl.exists_inverse
  let v (x : W) : ℂ := if x ∈ range l then foldAngle (l' x) else 1
  have hvl (y) : v (l y) = foldAngle y :=
    (if_pos (mem_range_self y)).trans (congrArg foldAngle (hll y trivial))
  have hv1 (x) (hx : x ∉ range l) : v x = 1 := if_neg hx
  refine ⟨v, fun x => ?_, hvl, hv1⟩
  by_cases hx : x ∈ range l
  · rw [image_univ] at hl'
    refine (contMDiff_foldAngle.contMDiffAt.comp x (hl'.contMDiffAt hx)).congr_of_eventuallyEq ?_
    filter_upwards [hl'.isOpen.mem_nhds hx] with y hy using if_pos hy
  · -- near such a point only the points of low height are in the new piece
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ O → ringHeight (smoothRing.base m (μ y)) < 5 := by
      by_cases hxO : x ∈ O
      · have h2 : ringHeight (smoothRing.base m (μ x)) < 5 := by
          by_contra! h2
          obtain ⟨y, hy, -⟩ := h.exists_eq_of_lt hxO (by linarith)
          exact hx ⟨y, hy⟩
        have h3 : ContinuousAt (fun y => ringHeight (smoothRing.base m (μ y))) x :=
          RingHole.continuous_ringHeight_base.continuousAt.comp
            (h.isPartOn.contMDiffAt hxO).continuousAt
        exact (h3.eventually (gt_mem_nhds h2)).mono fun y hy _ => hy
      · exact (hf.eventually_mem x hxO).mono fun y hy hyO => (hK _ (hy hyO)).trans (by norm_num)
    obtain ⟨C, hCl, hC, hC'⟩ := h.exists_isCompact_fold (by norm_num : (5 : ℝ) < 9)
    refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [h1, hC.isClosed.isOpen_compl.mem_nhds fun hxC => hx (hCl hxC)] with y hy hyC
    by_cases hyl : y ∈ range l
    · obtain ⟨z, rfl⟩ := hyl
      rw [hvl]
      exact foldAngle_of_le (le_of_not_ge fun hz => hyC (hC' z hz fun hO => (hy hO).le))
    · exact hv1 y hyl

end IsRingMap

/-- **A map of the new piece to the circle** which crosses the circle once between two connected
sets, before one leaves the set `K`.  Off this set the reflection of the old ring changes the map to
its conjugate. -/
structure IsFoldPhase (O : Set W) (μ : W → smoothRing.piece m) (t : W → ℝ)
    (K : Set (smoothRing.piece m)) (v : W → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ v
  norm_eq_one (x : W) : ‖v x‖ = 1
  map_smul (g : Fin 2 → ℤˣ) (x : W) : g 0 * g 1 ^ m = 1 ∧ v (g • x) = v x ∨
    g 0 * g 1 ^ m = -1 ∧ v (g • x) = conj (v x)
  exists_eq_one : ∃ r, ∀ x, r < t x → v x = 1
  map_mirror {x x' : W} : x ∈ O → x' ∈ O → μ x ∉ K → ringHeight (smoothRing.base m (μ x)) ≤ 4 →
    μ x' = ringMirror m (μ x) → v x' = conj (v x)
  exists_path : ∃ (S : Bool → Set W) (c : ℝ → W) (b : ℝ → ℝ), (∀ a, IsPreconnected (S a)) ∧
    (∀ a (g : Fin 2 → ℤˣ), ∀ x ∈ S a, g • x ∈ S a) ∧
    (∀ a, ∀ x ∈ S a, (x ∈ O → μ x ∈ K) ∧ ∀ᶠ y in 𝓝 x, v y = 1) ∧ ContMDiff 𝓘(ℝ) (𝓡 4) ∞ c ∧
    c 0 ∈ S false ∧ c 1 ∈ S true ∧ ContDiff ℝ ∞ b ∧ b 0 = 0 ∧ b 1 = 1 ∧
    ∀ s, (c s ∈ O → μ (c s) ∈ K) ∧ v (c s) = Complex.exp (2 * Real.pi * b s * Complex.I)

/-- **The new piece has such a map to the circle.** -/
theorem IsRingMap.exists_isFoldPhase
    (h : IsRingMap (smoothRing.base m) (foldRing.base m) w O hO μ l)
    {s : smoothRing.piece m → ℍ[ℝ]} {w' : W → ℍ[ℝ]} {t : W → ℝ} {n : ℕ}
    {Φ : Fin n → TorusEnd W.frame (Fin 2 → ℤˣ)} {K K' : Set (smoothRing.piece m)}
    (hf : IsFilledPart s w' O hO μ t Φ K) (hK : K ⊆ K') (hK' : IsCompact K')
    (hK4 : ∀ x ∈ K', ringHeight (smoothRing.base m x) < 4) :
    ∃ K₁ : Set (smoothRing.piece m), IsCompact K₁ ∧
      (∀ x ∈ K₁, ringHeight (smoothRing.base m x) < 4) ∧ ∃ v, IsFoldPhase O μ t K₁ v := by
  classical
  obtain ⟨v, hv, hvl, hv1⟩ := h.exists_foldMap hf fun x hx => hK4 x (hK hx)
  obtain ⟨c, b, y, hc, hb, hb0, hb1, hy0, hy1, hcs⟩ := exists_foldPath m
  have hh := smoothRing.continuous_ringHeight_base (m := m)
  have hhO : IsOpen {x | ringHeight (smoothRing.base m x) < 4} := isOpen_lt hh continuous_const
  have hFc : Continuous fun x => ‖smoothRing (smoothRing.base m x)‖ :=
    (smoothRing.contDiffOn.continuousOn.comp_continuous smoothRing.contMDiff_base.continuous
      fun x => (smoothRing.base_mem x).1).norm
  -- the places where the map is not `1`
  obtain ⟨C, hCl, hC, hC'⟩ := h.exists_isCompact_fold (by norm_num : (8 : ℝ) < 9)
  have hvC (x) (hx : v x ≠ 1) (hx' : x ∈ O → ringHeight (smoothRing.base m (μ x)) ≤ 8) :
      x ∈ C := by
    obtain ⟨z, rfl⟩ : x ∈ range l := by_contra fun h0 => hx (hv1 x h0)
    rw [hvl] at hx
    exact hC' z (le_of_not_ge fun h0 => hx (foldAngle_of_le h0)) hx'
  obtain ⟨M₃, -, hM₃, hCM⟩ := hf.exists_isCompact_map hK hK' isOpen_univ (subset_univ _) hC
    fun _ _ _ => trivial
  obtain ⟨ε, hε, hM₃ε⟩ := hM₃.exists_forall_le' hFc.continuousOn fun x _ =>
    norm_pos_iff.2 (smoothRing.base_mem x).2
  -- the tori and the path
  have hD := foldRing.isCompact_part (m := m) (by norm_num : (1 : ℝ) < 9)
    (by norm_num : (0 : ℝ) < 1 / 10)
  obtain ⟨M₂, hM₂4, hM₂, hDM⟩ := hf.exists_isCompact_map hK hK' hhO hK4
    (hD.image h.isPart.contMDiff.continuous) (by
      rintro _ ⟨z, hz, rfl⟩ hzO
      exact h.ringHeight_lt (hz.1.trans_lt (by norm_num)) hzO)
  obtain ⟨a, ha3, ha4, ha⟩ : ∃ a, 3 ≤ a ∧ a < 4 ∧ ∀ x ∈ K' ∪ M₂,
      ringHeight (smoothRing.base m x) < a := by
    obtain ⟨a, ha, ha'⟩ := (hK'.union hM₂).exists_forall_le'
      (continuous_const (y := (4 : ℝ)).sub hh).continuousOn fun x hx =>
        sub_pos.2 (hx.elim (hK4 x) fun hx => hM₂4 hx)
    refine ⟨max 3 (4 - a / 2), le_max_left _ _, max_lt (by norm_num) (by linarith), fun x hx =>
      lt_of_lt_of_le ?_ (le_max_right _ _)⟩
    have h1 : a ≤ 4 - ringHeight (smoothRing.base m x) := ha' x hx
    linarith
  obtain ⟨E, r, hE, hEg, hr, hr4, hEr⟩ := exists_ringStretch m ha3
    (by linarith : a < (a + 4) / 2)
  have hEh (x) : ringHeight (smoothRing.base m (E x)) =
      r (ringHeight (smoothRing.base m x)) ^ 2 * ringHeight (smoothRing.base m x) := by
    obtain ⟨-, h1, h2, -⟩ := hEr x _ rfl
    have h3 (q : ℂ × ℂ) : ringHeight q = ringLog q ^ 2 + ‖q.2‖ ^ 2 := rfl
    rw [h3 (smoothRing.base m (E x)), h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, ← mul_add, ← h3]
  -- the map of the new piece
  have : Nonempty W := ⟨l (c 0)⟩
  obtain ⟨μ', hμ', hμμ⟩ := h.isPartOn.exists_inverse
  let u (x : W) : ℂ := if x ∈ O then v (μ' (E (μ x))) else v x
  have huO {x} (hx : x ∈ O) : u x = v (μ' (E (μ x))) := if_pos hx
  have huv {x} (hx : x ∈ O → ringHeight (smoothRing.base m (μ x)) ≤ a) : u x = v x := by
    by_cases hxO : x ∈ O
    · rw [huO hxO, (hEr _ _ rfl).1 (hx hxO), hμμ x hxO]
    · exact if_neg hxO
  have huv' {x} (hx : x ∈ O → ringHeight (smoothRing.base m (μ x)) < a) : u =ᶠ[𝓝 x] v := by
    by_cases hxO : x ∈ O
    · have h1 : ContinuousAt (fun y => ringHeight (smoothRing.base m (μ y))) x :=
        hh.continuousAt.comp (h.isPartOn.contMDiffAt hxO).continuousAt
      exact (h1.eventually (gt_mem_nhds (hx hxO))).mono fun y hy => huv fun _ => hy.le
    · exact (hf.eventually_mem x hxO).mono fun y hy => huv fun hyO => (ha _ (.inl (hK (hy hyO)))).le
  have hEO {x} (hx : x ∈ O) : E (μ x) ∈ μ '' O := by
    rcases le_or_gt (ringHeight (smoothRing.base m (μ x))) a with h1 | h1
    · exact ⟨x, hx, ((hEr _ _ rfl).1 h1).symm⟩
    · by_contra h2
      have h3 := ha _ (.inl (hK (interior_subset (hf.compl_subset h2))))
      rw [hEh] at h3
      have h4 := one_le_pow₀ (n := 2) (hr (ringHeight (smoothRing.base m (μ x)))).1
      nlinarith
  have hμO {x} (hx : x ∈ O) : μ' (E (μ x)) ∈ O ∧ μ (μ' (E (μ x))) = E (μ x) := by
    obtain ⟨z, hz, hzx⟩ := hEO hx
    rw [← hzx, hμμ z hz]
    exact ⟨hz, rfl⟩
  refine ⟨K' ∪ M₂ ∪ {x | ringHeight (smoothRing.base m x) ≤ (a + 4) / 2 ∧
    ε / 2 ≤ ‖smoothRing (smoothRing.base m x)‖}, (hK'.union hM₂).union
      (smoothRing.isCompact_part (by linarith) (half_pos hε)), ?_, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact (ha x hx).trans ha4
    · exact hx.1.trans_lt (by linarith)
  · -- smoothness
    intro x
    by_cases hx : x ∈ O
    · refine (hv.contMDiffAt.comp x ((hμ'.contMDiffAt (hEO hx)).comp x (hE.contMDiffAt.comp x
        (h.isPartOn.contMDiffAt hx)))).congr_of_eventuallyEq ?_
      filter_upwards [O.isOpen.mem_nhds hx] with y hy using huO hy
    · exact hv.contMDiffAt.congr_of_eventuallyEq (huv' fun hxO => (hx hxO).elim)
  · -- the norm
    have h1 (x) : ‖v x‖ = 1 := by
      by_cases hx : x ∈ range l
      · obtain ⟨z, rfl⟩ := hx
        rw [hvl, norm_foldAngle]
      · rw [hv1 x hx, norm_one]
    intro x
    by_cases hx : x ∈ O
    · rw [huO hx, h1]
    · rw [huv fun hxO => (hx hxO).elim, h1]
  · -- the group
    have h1 (g : Fin 2 → ℤˣ) (x) : g 0 * g 1 ^ m = 1 ∧ v (g • x) = v x ∨
        g 0 * g 1 ^ m = -1 ∧ v (g • x) = conj (v x) := by
      by_cases hx : x ∈ range l
      · obtain ⟨z, rfl⟩ := hx
        rw [← h.isPart.map_smul, hvl, hvl]
        exact foldAngle_smul g z
      · have hgx : g • x ∉ range l := fun ⟨z, hz⟩ => hx ⟨g⁻¹ • z, by
          rw [h.isPart.map_smul, hz, inv_smul_smul]⟩
        rw [hv1 x hx, hv1 _ hgx, map_one]
        exact (Int.units_eq_one_or _).imp (fun h => ⟨h, rfl⟩) fun h => ⟨h, rfl⟩
    intro g x
    by_cases hx : x ∈ O
    · rw [huO hx, huO (hO g x hx), h.isPartOn.map_smul g hx, hEg, hμ'.map_smul g (hEO hx)]
      exact h1 g _
    · rw [huv fun hxO => (hx hxO).elim, huv fun hxO => (hx (by simpa using hO g⁻¹ _ hxO)).elim]
      exact h1 g x
  · -- the end
    obtain ⟨r₀, hr₀⟩ := hC.bddAbove_image hf.isTorusTime.contMDiff.continuous.continuousOn
    refine ⟨max 0 r₀, fun x hx => ?_⟩
    obtain ⟨h0, h1⟩ := max_lt_iff.1 hx
    have h2 (hxO : x ∈ O) := ha _ (.inl (hK (hf.mem_of_pos x hxO h0)))
    rw [huv fun hxO => (h2 hxO).le]
    by_contra h3
    exact h1.not_ge (hr₀ ⟨x, hvC x h3 fun hxO => by linarith [h2 hxO], rfl⟩)
  · -- the reflection
    intro x x' hx hx' hxK hx4 hxx
    have h1 : ringHeight (smoothRing.base m (μ x')) = ringHeight (smoothRing.base m (μ x)) := by
      rw [hxx, base_ringMirror, ringHeight_mirrorPoint]
    rw [huO hx, huO hx']
    rcases le_or_gt (ringHeight (smoothRing.base m (μ x))) ((a + 4) / 2) with h2 | h2
    · have h3 : ‖smoothRing (smoothRing.base m (μ x))‖ < ε / 2 := by
        by_contra! h3
        exact hxK (.inr ⟨h2, h3⟩)
      have key {z} (hz : z ∈ O) (hz4 : ringHeight (smoothRing.base m (μ z)) ≤ 4)
          (hz' : ‖smoothRing (smoothRing.base m (μ z))‖ < ε / 2) : v (μ' (E (μ z))) = 1 := by
        have h4 := hr (ringHeight (smoothRing.base m (μ z)))
        obtain ⟨h5, h6⟩ := hμO hz
        by_contra h7
        have h8 := hM₃ε _ (hCM _ (hvC _ h7 fun _ => by rw [h6, hEh]; nlinarith) h5)
        rw [h6, ← holeRoot_sq, (hEr (μ z) _ rfl).2.2.2, mul_pow, holeRoot_sq, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, sq_abs] at h8
        nlinarith [norm_nonneg (smoothRing (smoothRing.base m (μ z)))]
      rw [key hx hx4 h3, key hx' (h1.trans_le hx4) ?_, map_one]
      rw [hxx, base_ringMirror]
      exact (congrArg norm (smoothHole_mirrorPoint _)).trans_lt ((RCLike.norm_conj _).trans_lt h3)
    · obtain ⟨ε₀, -, hε₀⟩ := h.exists_sign_eq
      have key {z} (hz : z ∈ O) (hz4 : ringHeight (smoothRing.base m (μ z)) =
          ringHeight (smoothRing.base m (μ x))) : v (μ' (E (μ z))) =
            Complex.exp (2 * Real.pi * (ε₀ * Real.sign (shellSide (E (μ z))) *
              Real.smoothTransition (ringLog (smoothRing.base m (E (μ z))) + 1 / 2) : ℝ) *
                Complex.I) := by
        obtain ⟨h3, h4⟩ := hμO hz
        have h5 : 4 < ringHeight (smoothRing.base m (μ (μ' (E (μ z))))) := by
          rw [h4, hEh, hz4, hr4 _ h2.le hx4]
          linarith
        obtain ⟨y, hy, hy'⟩ := h.exists_eq_of_lt h3 h5
        rw [← hy, hvl, foldAngle, hε₀ y (by rwa [hy']), hy', hy, h4]
      have h3 : shellSide (E (μ x')) = -shellSide (E (μ x)) := by
        have h3 (z) : shellSide (E z) = r (ringHeight (smoothRing.base m z)) ^ 2 * shellSide z := by
          obtain ⟨-, h3, h4, h5⟩ := hEr z _ rfl
          rw [shellSide, h3, h4, h5, shellSide, ← Complex.re_ofReal_mul]
          congr 1
          simp only [map_add, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
          ring
        rw [h3, h3, h1, hxx, shellSide_ringMirror, mul_neg]
      have h4 : ringLog (smoothRing.base m (E (μ x'))) = ringLog (smoothRing.base m (E (μ x))) := by
        rw [(hEr _ _ rfl).2.1, (hEr _ _ rfl).2.1, h1, hxx, base_ringMirror]
        rfl
      rw [key hx rfl, key hx' h1, h3, h4, Real.sign_neg, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofNat]
  · -- the tori and the path
    have h1 {z} (hz : ringHeight (foldRing.base m z) ≤ 1 ∧
        1 / 10 ≤ ‖foldRing (foldRing.base m z)‖) (hzO : l z ∈ O) : μ (l z) ∈ M₂ :=
      hDM _ ⟨z, hz, rfl⟩ hzO
    have h2 {z} (hz : ringHeight (foldRing.base m z) ≤ 1 ∧
        1 / 10 ≤ ‖foldRing (foldRing.base m z)‖) : u =ᶠ[𝓝 (l z)] v :=
      huv' fun hzO => ha _ (.inr (h1 hz hzO))
    have h3 (e : Bool) : ∃ S : Set W, IsPreconnected S ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ S, g • x ∈ S) ∧
        (∀ x ∈ S, (x ∈ O → μ x ∈ M₂) ∧ ∀ᶠ y in 𝓝 x, u y = 1) ∧
          ∀ z, foldRing.base m z = (Complex.exp (cond e 1 (-1) * (3 / 5) : ℝ), 0) → l z ∈ S := by
      obtain ⟨S, hS, hSg, hS1, hS0⟩ := exists_foldTorus m (ε := cond e 1 (-1)) (by cases e <;> simp)
      refine ⟨l '' S, hS.image l h.isPart.contMDiff.continuous.continuousOn, ?_, ?_,
        fun z hz => ⟨z, hS0 z hz, rfl⟩⟩
      · rintro g _ ⟨z, hz, rfl⟩
        exact ⟨g • z, hSg g z hz, h.isPart.map_smul g z⟩
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨h4, h5, h6⟩ := hS1 z hz
        refine ⟨h1 ⟨h5.le, h6⟩, ?_⟩
        have h7 : 1 / 2 < |ringLog (foldRing.base m z)| := by
          refine h4.trans_le ((le_abs_self _).trans ?_)
          rw [abs_mul]
          cases e <;> simp
        filter_upwards [h2 ⟨h5.le, h6⟩, h.isPart.isOpenEmbedding.isOpenMap.image_mem_nhds
          (foldRing.contMDiff_ringLog_base.continuous.abs.continuousAt.eventually
            (lt_mem_nhds h7))]
        rintro _ hz' ⟨z', h8, rfl⟩
        rw [hz', hvl]
        exact foldAngle_of_le (le_of_lt h8)
    choose S hS hSg hS1 hS0 using h3
    refine ⟨S, l ∘ c, b, hS, hSg, fun a x hx => ⟨fun hxO => .inl (.inr ((hS1 a x hx).1 hxO)),
      (hS1 a x hx).2⟩, h.isPart.contMDiff.comp hc, hS0 _ _ ?_, hS0 _ _ ?_, hb, hb0, hb1,
        fun s => ?_⟩
    · rw [(hcs 0).1, hy0]
      simp
    · rw [(hcs 1).1, hy1]
      simp
    · obtain ⟨-, h4, h5, h6⟩ := hcs s
      refine ⟨fun hO => .inl (.inr (h1 ⟨h4.le, h5⟩ hO)), ?_⟩
      rw [Function.comp_apply, (h2 ⟨h4.le, h5⟩).eq_of_nhds, hvl, h6]

end FurtherProofs.PropertyP
