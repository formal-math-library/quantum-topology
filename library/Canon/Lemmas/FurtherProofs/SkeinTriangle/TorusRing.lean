/-
The bundle of the slice near one of the four fibres.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.OfFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Parts
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSliceForms
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusTube

/-!
# The bundle near the fourth fibre

The equation of the four fibres and the coordinate of the circle are two complex functions.  They
describe the quotient of the three-torus by the half turn as an orbifold, and near the fourth fibre
its bundle is that of the two functions.

## Main definition

* `FurtherProofs.SkeinTriangle.lastQuarter`: the part near the fourth fibre.

## Main results

* `FurtherProofs.SkeinTriangle.isHopfSpace_torusSlice`: the orbifold.
* `FurtherProofs.SkeinTriangle.exists_isHopfBy_torusSlice`: the bundle.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonKnot Orbifold OrbifoldSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) torusSlice.Slice :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3)) CircleSphere)

instance : IsManifold (𝓡 3) ∞ torusSlice.Slice :=
  inferInstanceAs (IsManifold (𝓡 3) ∞ CircleSphere)

/-- The part of the slice near the fourth fibre. -/
def lastQuarter : Opens torusSlice.Slice where
  carrier := {y : CircleSphere | y.2.1 0 < 0 ∧ y.2.1 1 < 0}
  is_open' := by
    have h (i : Fin 3) : Continuous fun y : CircleSphere => y.2.1 i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp contMDiff_coe_snd.continuous
    exact (isOpen_lt (h 0) continuous_const).inter (isOpen_lt (h 1) continuous_const)

/-- Smooth coordinates near the points of the torus. -/
private theorem exists_coordinates (y : EuclideanSpace ℝ (Fin 3)) :
    ∃ (W : Set (FlatTorus 3)) (s : FlatTorus 3 → EuclideanSpace ℝ (Fin 3)), IsOpen W ∧
      FlatTorus.proj y ∈ W ∧ s (FlatTorus.proj y) = y ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ s W ∧
      (∀ z ∈ W, FlatTorus.proj (s z) = z) ∧
        ∀ z ∈ W, ∀ᶠ x in 𝓝 (s z), s (FlatTorus.proj x) = x := by
  obtain ⟨Φ, hy, h⟩ := FlatTorus.isLocalDiffeomorph_proj ∞ y
  have h1 {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Φ.source) : Φ.symm (FlatTorus.proj x) = x := by
    rw [h hx]
    exact Φ.toPartialEquiv.left_inv hx
  exact ⟨Φ.target, Φ.symm, Φ.open_target, h hy ▸ Φ.toPartialEquiv.map_source hy, h1 hy,
    Φ.contMDiffOn_invFun, fun z hz => (h (Φ.toPartialEquiv.map_target hz)).trans
      (Φ.toPartialEquiv.right_inv hz), fun z hz => eventually_of_mem (Φ.open_source.mem_nhds
        (Φ.toPartialEquiv.map_target hz)) fun x => h1⟩

/-- The lifts of the points near the fourth fibre. -/
private def strip : Set (EuclideanSpace ℝ (Fin 3)) := {y | y 1 ∈ Ioo 0 1 ∧ y 2 ∈ Ioo 0 1}

private theorem isOpen_strip : IsOpen strip := by
  have h (i : Fin 3) : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y i := by fun_prop
  exact (isOpen_Ioo.preimage (h 1)).inter (isOpen_Ioo.preimage (h 2))

private theorem exists_mem_strip {z : FlatTorus 3} (hz : torusFold z ∈ lastQuarter) :
    ∃ y ∈ strip, FlatTorus.proj y = z := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective z
  have h (i : Fin 3) (h : y i - ⌊y i⌋ = 0) : FlatTorus.toPiCircle (FlatTorus.proj y) i = 1 :=
    (congrFun (FlatTorus.toPiCircle_proj y) i).trans (by
      rw [sub_eq_zero.1 h, mul_comm, Circle.exp_int_mul_two_pi])
  have h1 (a b : Circle) (i : Fin 3) : (pillow a b : EuclideanSpace ℝ (Fin 3)) i < 0 ↔
      pillowVector a b i < 0 := by
    rw [pillow, coe_direction (pillowVector_ne_zero a b)]
    exact smul_neg_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 (pillowVector_ne_zero a b)))
  have h2 := (h1 _ _ _).1 hz.1
  have h3 := (h1 _ _ _).1 hz.2
  refine ⟨!₂[y 0, y 1 - ⌊y 1⌋, y 2 - ⌊y 2⌋], ⟨⟨(Int.fract_nonneg (y 1)).lt_of_ne' fun h4 => ?_,
    Int.fract_lt_one (y 1)⟩, (Int.fract_nonneg (y 2)).lt_of_ne' fun h4 => ?_,
    Int.fract_lt_one (y 2)⟩, FlatTorus.proj_eq_proj_iff.2 ?_⟩
  · rw [h 1 h4] at h2
    exact absurd h2 (by simp [pillowVector])
  · rw [h 2 h4] at h3
    exact absurd h3 (by simp [pillowVector])
  · intro i
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨⌊y 1⌋, by simp⟩
    · exact ⟨⌊y 2⌋, by simp⟩

/-- Two points of the strip over one point. -/
private theorem exists_int {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ strip) (hy : y ∈ strip)
    (h : torusFold (FlatTorus.proj x) = torusFold (FlatTorus.proj y)) : ∃ n : ℤ,
      x = !₂[y 0 + n, y 1, y 2] ∨ x = !₂[y 0 + n, 1 - y 1, 1 - y 2] := by
  have h0 {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) {n : ℤ} (h : a - b = n) : a = b := by
    have h1 : n = 0 := by
      have h1 : (-1 : ℤ) < n := by exact_mod_cast (by linarith [ha.1, hb.2] : (-1 : ℝ) < n)
      have h2 : n < 1 := by exact_mod_cast (by linarith [ha.2, hb.1] : (n : ℝ) < 1)
      omega
    rw [h1, Int.cast_zero] at h
    linarith
  have h1 {a : ℝ} (ha : a ∈ Ioo 0 1) : 1 - a ∈ Ioo 0 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  rcases torusFold_eq_iff.1 h.symm with h | h
  · choose n hn using FlatTorus.proj_eq_proj_iff.1 h
    refine ⟨n 0, .inl ?_⟩
    ext i
    fin_cases i
    · exact sub_eq_iff_eq_add'.1 (hn 0)
    · exact h0 hx.1 hy.1 (hn 1)
    · exact h0 hx.2 hy.2 (hn 2)
  · rw [torusTurn_proj] at h
    choose n hn using FlatTorus.proj_eq_proj_iff.1 h.symm
    have h2 : y 0 - x 0 = n 0 := hn 0
    have h3 : y 1 - -x 1 = n 1 := hn 1
    have h4 : y 2 - -x 2 = n 2 := hn 2
    refine ⟨-n 0, .inr ?_⟩
    ext i
    fin_cases i
    · show x 0 = y 0 + (-n 0 : ℤ)
      push_cast
      linarith
    · exact h0 hx.1 (h1 hy.1) (n := n 1 - 1) (by push_cast; linarith)
    · exact h0 hx.2 (h1 hy.2) (n := n 2 - 1) (by push_cast; linarith)

/-- An automorphism of the quaternions which exchanges the two signs. -/
private theorem exists_exchange : ∃ K : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ p q, K (p * q) = K p * K q) ∧
    ∀ a b p, K (signTurn a b p) = signTurn b a (K p) := by
  let l := lineTurn (Circle.exp (Real.pi / 2))
  let K := (l.trans (axisTurn (Circle.exp (Real.pi / 2)))).trans l
  have h1 (p : ℍ[ℝ]) : K p = ofPair ⟨p.re, p.imJ⟩ ⟨p.imI, -p.imK⟩ := by
    show lineTurn _ (axisTurn _ (lineTurn _ p)) = _
    rw [lineTurn_apply, axisTurn_apply, lineTurn_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ext <;> simp
  refine ⟨K, fun p q => ?_, fun a b p => ?_⟩
  · simp [K, l, axisTurn_mul, lineTurn_mul]
  · rw [h1, h1, signTurn_apply, signTurn_apply]
    ext <;> simp [-mul_eq_mul_right_iff]
    ring

variable {K : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Parallel frames of the bundle near the fourth fibre. -/
private def ringFrame (K : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (y : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  K.trans (torusHolonomy y).symm

private theorem ringFrame_apply (y : EuclideanSpace ℝ (Fin 3)) (p : ℍ[ℝ]) :
    ringFrame K y p = (torusHolonomy y).symm (K p) := rfl

private theorem ringFrame_add (hK : ∀ a b p, K (signTurn a b p) = signTurn b a (K p))
    (y : EuclideanSpace ℝ (Fin 3)) (n : ℤ) (p : ℍ[ℝ]) :
    ringFrame K !₂[y 0 + n, y 1, y 2] p = ringFrame K y (signTurn 1 n.negOnePow p) := by
  rw [ringFrame_apply, ringFrame_apply]
  have h1 : !₂[y 0 + n, y 1, y 2] =
      y + WithLp.toLp 2 fun i => ((![n, 0, 0] : Fin 3 → ℤ) i : ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [LinearIsometryEquiv.symm_apply_eq, h1, torusHolonomy_add,
    LinearIsometryEquiv.apply_symm_apply, hK, signTurn_signTurn]
  obtain h | h := Int.units_eq_one_or n.negOnePow <;> simp [h, signTurn_one]

private theorem ringFrame_reflect (hK : ∀ a b p, K (signTurn a b p) = signTurn b a (K p))
    (y : EuclideanSpace ℝ (Fin 3)) (p : ℍ[ℝ]) : ringFrame K !₂[y 0, 1 - y 1, 1 - y 2] p =
      signTurn (-1) 1 (ringFrame K y (signTurn (-1) 1 p)) := by
  rw [ringFrame_apply, ringFrame_apply]
  have h1 : !₂[y 0, 1 - y 1, 1 - y 2] =
      !₂[y 0, -y 1, -y 2] + WithLp.toLp 2 fun i => ((![0, 1, 1] : Fin 3 → ℤ) i : ℝ) := by
    ext i
    fin_cases i <;> simp [sub_eq_neg_add]
  rw [LinearIsometryEquiv.symm_apply_eq, h1, torusHolonomy_add, torusHolonomy_turn,
    LinearIsometryEquiv.apply_symm_apply, hK, signTurn_signTurn, signTurn_signTurn]
  simp [signTurn_one]

/-- The square root of the coordinate of the circle. -/
private def circleRoot (y : EuclideanSpace ℝ (Fin 3)) : ℂ := Complex.exp (Real.pi * y 0 * Complex.I)

private theorem rootSign_circleRoot_add (y : EuclideanSpace ℝ (Fin 3)) (n : ℤ) (a b : ℝ) :
    rootSign (circleRoot !₂[y 0 + n, a, b]) = n.negOnePow * rootSign (circleRoot y) := by
  rw [circleRoot, circleRoot, ← rootSign_mul (.inr (Complex.exp_ne_zero _))]
  congr 1
  show Complex.exp (Real.pi * ((y 0 + n : ℝ) : ℂ) * Complex.I) = _
  rw [Complex.ofReal_add, mul_add, add_mul, Complex.exp_add, mul_comm]
  congr 1
  rw [Complex.ofReal_intCast, mul_right_comm, mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I,
    Int.cast_negOnePow]

/-- The frames with the signs of the two roots. -/
private def ringTurn (K : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (y : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (signTurn (rootSign (torusRoot (FlatTorus.proj y))) (rootSign (circleRoot y))).trans
    ((ringFrame K y).trans (signTurn (baseSign (FlatTorus.proj y)) 1))

private theorem ringTurn_add (hK : ∀ a b p, K (signTurn a b p) = signTurn b a (K p))
    (y : EuclideanSpace ℝ (Fin 3)) (n : ℤ) :
    ringTurn K !₂[y 0 + n, y 1, y 2] = ringTurn K y := by
  have h1 : FlatTorus.proj !₂[y 0 + n, y 1, y 2] = FlatTorus.proj y :=
    FlatTorus.proj_eq_proj_iff.2 fun i => by
      fin_cases i
      · exact ⟨-n, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
  refine LinearIsometryEquiv.ext fun p => ?_
  show signTurn _ 1 (ringFrame K _ (signTurn _ _ p)) = signTurn _ 1 (ringFrame K y (signTurn _ _ p))
  rw [ringFrame_add hK, h1, rootSign_circleRoot_add, signTurn_signTurn, one_mul, ← mul_assoc,
    Int.units_mul_self, one_mul]

private theorem ringTurn_reflect (hK : ∀ a b p, K (signTurn a b p) = signTurn b a (K p))
    {y : EuclideanSpace ℝ (Fin 3)} (hy : torusTurn (FlatTorus.proj y) ≠ FlatTorus.proj y) :
    ringTurn K !₂[y 0, 1 - y 1, 1 - y 2] = ringTurn K y := by
  have h1 : FlatTorus.proj !₂[y 0, 1 - y 1, 1 - y 2] = torusTurn (FlatTorus.proj y) := by
    rw [torusTurn_proj]
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp; ring⟩
    · exact ⟨-1, by simp; ring⟩
  have h2 : torusRoot (FlatTorus.proj y) ≠ 0 := fun h => hy
    ((torusEquation_torusFold_eq_zero_iff _).1 (by rw [← torusRoot_sq, h, zero_pow two_ne_zero]))
  have h3 : rootSign (-torusRoot (FlatTorus.proj y)) =
      -rootSign (torusRoot (FlatTorus.proj y)) := by
    simpa using rootSign_mul (a := -1) (.inr h2)
  have h4 : circleRoot !₂[y 0, 1 - y 1, 1 - y 2] = circleRoot y := rfl
  refine LinearIsometryEquiv.ext fun p => ?_
  show signTurn _ 1 (ringFrame K _ (signTurn _ _ p)) = signTurn _ 1 (ringFrame K y (signTurn _ _ p))
  rw [ringFrame_reflect hK, h1, h4, baseSign_torusTurn hy, torusRoot_torusTurn, h3,
    signTurn_signTurn, signTurn_signTurn]
  simp

/-- The frames are the same at all points over one point. -/
private theorem ringTurn_eq (hK : ∀ a b p, K (signTurn a b p) = signTurn b a (K p))
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ strip) (hy : y ∈ strip)
    (h : torusFold (FlatTorus.proj x) = torusFold (FlatTorus.proj y))
    (h0 : torusEquation (torusFold (FlatTorus.proj y)) ≠ 0) : ringTurn K x = ringTurn K y := by
  obtain ⟨n, rfl | rfl⟩ := exists_int hx hy h
  · exact ringTurn_add hK y n
  · exact (ringTurn_add hK !₂[y 0, 1 - y 1, 1 - y 2] n).trans
      (ringTurn_reflect hK fun h1 => h0 ((torusEquation_torusFold_eq_zero_iff _).2 h1))

private theorem contDiff_circleRoot : ContDiff ℝ ∞ circleRoot :=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).mul contDiff_const).cexp

private theorem circleRoot_sq (y : EuclideanSpace ℝ (Fin 3)) :
    circleRoot y ^ 2 = ((torusFold (FlatTorus.proj y)).1 : ℂ) := by
  have h1 : (torusFold (FlatTorus.proj y)).1 = Circle.exp (2 * Real.pi * y 0) :=
    congrFun (FlatTorus.toPiCircle_proj y) 0
  rw [h1, Circle.coe_exp, circleRoot, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The square roots of the two functions. -/
private theorem isRoot_torusSlice {W : Set (FlatTorus 3)}
    {s : FlatTorus 3 → EuclideanSpace ℝ (Fin 3)} (hW : IsOpen W)
    (hs : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ s W)
    (h : ∀ z ∈ W, FlatTorus.proj (s z) = z) :
    IsRoot (𝓡 3) (X := torusSlice.Slice) (fun y : CircleSphere => (torusEquation y, (y.1 : ℂ))) W
      fun z => (torusRoot z, circleRoot (s z)) where
  isOpen := hW
  contMDiffOn := contMDiff_torusRoot.contMDiffOn.prodMk_space
    (contDiff_circleRoot.contMDiff.comp_contMDiffOn hs)
  sq_eq {z} hz := Prod.ext (torusRoot_sq z) ((circleRoot_sq (s z)).trans (by rw [h z hz]; rfl))

/-- **The orbifold** is that of the equation of the four fibres and the coordinate of the circle. -/
theorem isHopfSpace_torusSlice : IsHopfSpace (𝓡 3) (X := torusSlice.Slice)
    fun y : CircleSphere => (torusEquation y, (y.1 : ℂ)) where
  contMDiff_proj := contMDiff_torusFold
  mem_regular_iff {z} := by
    have h1 : z ∈ (regular : Set (Cover (𝓡 3) torusSlice.Slice)) ↔ torusTurn z ≠ z :=
      ⟨fun h h1 => absurd (h (-1 : ℤˣ) ((if_neg (by decide)).trans h1)) (by decide), fun h g hg =>
        (Int.units_eq_one_or g).resolve_right fun h1 => h (by subst h1; exact hg)⟩
    exact h1.trans (((torusEquation_torusFold_eq_zero_iff z).not.symm).trans
      (and_iff_left (Circle.coe_ne_zero _)).symm)
  exists_isRoot z := by
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective z
    obtain ⟨W, s, hW, hy, -, hs, h, -⟩ := exists_coordinates y
    have hr := isRoot_torusSlice hW hs h
    refine ⟨W, _, hy, hr, fun z hz => (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
    have h1 := (hr.contMDiffOn.contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp)
    have h2 := mfderiv_prodMk (contMDiff_torusFold.mdifferentiable (by simp) z) h1
    have h3 := mfderiv_comp z (ContinuousLinearMap.fst ℝ ℂ ℂ).mdifferentiableAt h1
    have h4 := (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℂ × ℂ =>
      L v) h2).symm.trans hv
    refine (isRootAt_torusFold z).eq_zero v (congrArg Prod.fst h4) ?_
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => L v) h3).trans ?_
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (ContinuousLinearMap.fst ℝ ℂ ℂ) _)
      (congrArg Prod.snd h4)).trans (map_zero _)

/-- The frames are smooth. -/
private theorem isSmoothAt_ringFrame {W : Set (FlatTorus 3)}
    {s : FlatTorus 3 → EuclideanSpace ℝ (Fin 3)} (h : ∀ z ∈ W, FlatTorus.proj (s z) = z)
    (h' : ∀ z ∈ W, ∀ᶠ x in 𝓝 (s z), s (FlatTorus.proj x) = x) (p : ℍ[ℝ]) {z : FlatTorus 3}
    (hz : z ∈ W) : torusSlice.bundle.cover.IsSmoothAt
      (fun z => (ringFrame K (s z)).trans (signTurn (baseSign z) 1) p) z := by
  refine isSmoothAt_torusSlice.2 ?_
  have h1 (z : FlatTorus 3) : signTurn (baseSign z) 1 ((ringFrame K (s z)).trans
      (signTurn (baseSign z) 1) p) = ringFrame K (s z) p := by
    rw [LinearIsometryEquiv.trans_apply, signTurn_signTurn, Int.units_mul_self, one_mul,
      signTurn_one]
    rfl
  simp only [h1]
  rw [← h z hz]
  refine isHolonomy_torusHolonomy.isSmoothAt_iff.2 ((contDiffAt_const
    (c := K p)).congr_of_eventuallyEq ((h' z hz).mono fun x hx => ?_))
  simp only [hx]
  exact (torusHolonomy x).apply_symm_apply _

/-- **The bundle near the fourth fibre** is that of the two functions. -/
theorem exists_isHopfBy_torusSlice : ∃ U, (torusSlice.bundle.onPart lastQuarter).IsHopfBy
    (fun y : lastQuarter => (torusEquation y.1, ((y.1 : CircleSphere).1 : ℂ))) U := by
  obtain ⟨K, hKm, hK⟩ := exists_exchange
  have h (x : lastQuarter) : ∃ y ∈ strip, torusFold (FlatTorus.proj y) = x.1 := by
    obtain ⟨z, hz⟩ := surjective_torusFold x.1
    obtain ⟨y, hy, rfl⟩ := exists_mem_strip (z := z) (hz ▸ x.2)
    exact ⟨y, hy, hz⟩
  choose l hl hlx using h
  have hS := isHopfSpace_torusSlice.onPart lastQuarter
  refine QuaternionBundle.exists_isHopfBy (D := {x : lastQuarter | torusEquation x.1 ≠ 0})
    (U₀ := fun x => ringTurn K (l x)) (dense_regular.mono fun z hz => (hS.mem_regular_iff.1 hz).1)
    (fun z hz => hS.mem_regular_iff.1 hz) (fun x _ p q => ?_) fun x => ?_
  · have h1 (y : EuclideanSpace ℝ (Fin 3)) (p q : ℍ[ℝ]) : (torusHolonomy y).symm (p * q) =
        (torusHolonomy y).symm p * (torusHolonomy y).symm q :=
      (torusHolonomy y).injective (by simp [isHolonomy_torusHolonomy.map_mul])
    simp [ringTurn, ringFrame, signTurn_map_mul, hKm, h1]
  · obtain ⟨y, hy, hyx⟩ := exists_mem_strip (z := (lift (I := 𝓡 3) x).1) (lift (I := 𝓡 3) x).2
    obtain ⟨W, s, hW, hyW, hsy, hs, hs1, hs2⟩ := exists_coordinates y
    have hWo := hs.continuousOn.isOpen_inter_preimage hW isOpen_strip
    have hr := isRoot_torusSlice hWo (hs.mono inter_subset_left) fun z hz => hs1 z hz.1
    refine ⟨Subtype.val ⁻¹' (W ∩ s ⁻¹' strip), fun z => (torusRoot z.1, circleRoot (s z.1)),
      fun z => (ringFrame K (s z.1)).trans (signTurn (baseSign z.1) 1), ?_,
      ⟨hWo.preimage continuous_subtype_val, hr.contMDiffOn.comp
        contMDiff_subtype_val.contMDiffOn fun _ hz => hz, fun hz => hr.sq_eq hz⟩,
      fun p z hz => ?_, fun z hz hz0 => ?_⟩
    · show (lift (I := 𝓡 3) x).1 ∈ W ∩ s ⁻¹' strip
      rw [← hyx]
      exact ⟨hyW, (congrArg (· ∈ strip) hsy).mpr hy⟩
    · exact ((torusSlice.bundle.cover.isIdentification_pull
        (Manifold.isLocalDiffeomorph_subtype_val _)
        (e := (coverOver (𝓡 3) lastQuarter).openPartialHomeomorphSubtypeCoe ⟨z⟩) fun _ _ =>
          rfl).isSmoothAt_comp_iff trivial).2 (isSmoothAt_ringFrame hs1 hs2 p hz.1)
    · have h1 : torusFold z.1 = torusFold (FlatTorus.proj (l (proj z))) := (hlx (proj z)).symm
      have h2 := ringTurn_eq hK hz.2 (hl (proj z)) (by rwa [hs1 _ hz.1])
        ((congrArg torusEquation h1).symm.trans_ne hz0)
      rw [← h2, ringTurn, hs1 _ hz.1]
      refine LinearIsometryEquiv.ext fun p => ?_
      simp only [LinearIsometryEquiv.trans_apply, signTurn_signTurn, Int.units_mul_self]
      rw [signTurn_one]
      rfl

end FurtherProofs.SkeinTriangle
