/-
The square about the origin as coordinates of the flat torus.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Bordism.StereographicSphere
import Canon.Lemmas.FurtherTheory.SMoveTorus.Chart

/-!
# The square coordinates of the torus

The closed square of side one about the origin covers the torus, so a map of the torus is
continuous when it is so in these coordinates.  The straightening fixes the points outside a
smaller square and the quarter turn is a multiplication by `i` outside a disc, so both descend to
homeomorphisms of the torus.

## Main definitions and results

* `BordismPresentation.ModularFunctor.straightenHomeo`, `quarterHomeo`: the homeomorphisms.
* `BordismPresentation.ModularFunctor.continuous_of_square`.
* `BordismPresentation.ModularFunctor.preservesOrientationAt_torusPoint`.
-/

open Set Function Metric
open Manifold.FlatTorus
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.ModularFunctor

theorem torusPoint_eq_iff {y y' : ℂ} : torusPoint y = torusPoint y' ↔
    (∃ m : ℤ, y'.re - y.re = m) ∧ ∃ n : ℤ, y'.im - y.im = n := by
  rw [torusPoint, torusPoint, proj_eq_proj_iff, Fin.forall_fin_two]
  simp only [pt_apply_zero, pt_apply_one]

theorem torusPoint_eq_proj (y : ℂ) :
    torusPoint y = proj (Surface.CircleDomain.planeEquiv y) := by
  refine proj_eq_proj_iff.2 fun i => ⟨0, ?_⟩
  fin_cases i <;> simp [Surface.CircleDomain.planeEquiv, Complex.orthonormalBasisOneI_repr_apply,
    pt_apply_zero, pt_apply_one]

theorem continuous_torusPoint : Continuous torusPoint := by
  rw [show torusPoint = proj ∘ Surface.CircleDomain.planeEquiv from funext torusPoint_eq_proj]
  exact continuous_proj.comp (ContinuousLinearEquiv.continuous _)

/-- The coordinates preserve orientation. -/
theorem preservesOrientationAt_torusPoint (y : ℂ) :
    Surface.PreservesOrientationAt (Manifold.FlatTorus.orientation 2) torusPoint y := by
  rw [show torusPoint = proj ∘ Surface.CircleDomain.planeEquiv from funext torusPoint_eq_proj]
  exact Surface.preservesOrientationAt_of_preservesAt continuous_proj
    ((contMDiff_proj 1 _).mdifferentiableAt one_ne_zero) (preserves_proj 2 _)

@[simp]
theorem torusPoint_centredLift (q : Manifold.FlatTorus 2) : torusPoint (centredLift q) = q := by
  conv_rhs => rw [← proj_lift q]
  refine proj_eq_proj_iff.2 fun i => ?_
  fin_cases i
  · refine ⟨⌊lift q 0 + 1 / 2⌋, ?_⟩
    simp only [Fin.zero_eta, pt_apply_zero, centredLift, Int.fract]
    ring
  · refine ⟨⌊lift q 1 + 1 / 2⌋, ?_⟩
    simp only [Fin.mk_one, pt_apply_one, centredLift, Int.fract]
    ring

theorem surjective_torusPoint : Surjective torusPoint :=
  fun q => ⟨_, torusPoint_centredLift q⟩

/-- The square whose points represent the torus once. -/
def centredSquare : Set ℂ :=
  {y | y.re ∈ Ico (-(1 / 2) : ℝ) (1 / 2) ∧ y.im ∈ Ico (-(1 / 2) : ℝ) (1 / 2)}

theorem centredLift_mem (q : Manifold.FlatTorus 2) : centredLift q ∈ centredSquare := by
  have h := fun a : ℝ => And.intro (Int.fract_nonneg a) (Int.fract_lt_one a)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [centredLift] <;>
    linarith [h (lift q 0 + 1 / 2), h (lift q 1 + 1 / 2)]

theorem injOn_torusPoint : InjOn torusPoint centredSquare := by
  intro y hy y' hy' h
  obtain ⟨⟨m, hm⟩, n, hn⟩ := torusPoint_eq_iff.1 h
  have key : ∀ (k : ℤ) (a b : ℝ), a ∈ Ico (-(1 / 2) : ℝ) (1 / 2) →
      b ∈ Ico (-(1 / 2) : ℝ) (1 / 2) → b - a = k → b = a := fun k a b ha hb hk => by
    have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast (by linarith [ha.2, hb.1] : (-1 : ℝ) < k),
      by exact_mod_cast (by linarith [ha.1, hb.2] : (k : ℝ) < 1)⟩
    obtain rfl : k = 0 := by omega
    simpa [sub_eq_zero] using hk
  exact Complex.ext (key m _ _ hy.1 hy'.1 hm).symm (key n _ _ hy.2 hy'.2 hn).symm

theorem centredLift_torusPoint {y : ℂ} (hy : y ∈ centredSquare) :
    centredLift (torusPoint y) = y :=
  injOn_torusPoint (centredLift_mem _) hy (torusPoint_centredLift _)

/-- A point of the coordinates which lies in the interior of the square is its own centred
coordinate, and another one has its centred coordinate outside the interior. -/
theorem centredLift_eq_or {y : ℂ} (h : |y.re| ≤ 1 / 2 ∧ |y.im| ≤ 1 / 2) :
    centredLift (torusPoint y) = y ∨
      ((|y.re| = 1 / 2 ∨ |y.im| = 1 / 2) ∧
        (|(centredLift (torusPoint y)).re| = 1 / 2 ∨ |(centredLift (torusPoint y)).im| = 1 / 2)) :=
  by
  by_cases hr : y.re = 1 / 2
  · refine Or.inr ⟨Or.inl (by rw [hr]; norm_num), Or.inl ?_⟩
    obtain ⟨⟨m, hm⟩, -⟩ := torusPoint_eq_iff.1 (torusPoint_centredLift (torusPoint y))
    obtain ⟨h1, h2⟩ := (centredLift_mem (torusPoint y)).1
    rw [hr] at hm
    have : 0 < m ∧ m ≤ 1 := ⟨by exact_mod_cast (by linarith : (0 : ℝ) < m),
      by exact_mod_cast (by linarith : (m : ℝ) ≤ 1)⟩
    obtain rfl : m = 1 := by omega
    push_cast at hm
    rw [show (centredLift (torusPoint y)).re = -(1 / 2) by linarith]
    norm_num
  by_cases hi : y.im = 1 / 2
  · refine Or.inr ⟨Or.inr (by rw [hi]; norm_num), Or.inr ?_⟩
    obtain ⟨-, n, hn⟩ := torusPoint_eq_iff.1 (torusPoint_centredLift (torusPoint y))
    obtain ⟨h1, h2⟩ := (centredLift_mem (torusPoint y)).2
    rw [hi] at hn
    have : 0 < n ∧ n ≤ 1 := ⟨by exact_mod_cast (by linarith : (0 : ℝ) < n),
      by exact_mod_cast (by linarith : (n : ℝ) ≤ 1)⟩
    obtain rfl : n = 1 := by omega
    push_cast at hn
    rw [show (centredLift (torusPoint y)).im = -(1 / 2) by linarith]
    norm_num
  exact Or.inl (centredLift_torusPoint ⟨⟨(abs_le.1 h.1).1, lt_of_le_of_ne (abs_le.1 h.1).2 hr⟩,
    (abs_le.1 h.2).1, lt_of_le_of_ne (abs_le.1 h.2).2 hi⟩)

/-- A map of the torus is continuous when it is so on the closed square. -/
theorem continuous_of_square {X : Type*} [TopologicalSpace X] {g : Manifold.FlatTorus 2 → X}
    {f : ℂ → X} (hf : Continuous f)
    (hg : ∀ y : ℂ, |y.re| ≤ 1 / 2 → |y.im| ≤ 1 / 2 → g (torusPoint y) = f y) : Continuous g := by
  have hK : IsCompact {y : ℂ | |y.re| ≤ 1 / 2 ∧ |y.im| ≤ 1 / 2} := by
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le
      (f := fun y : ℂ => |y.re|) (by fun_prop) continuous_const).inter (isClosed_le
      (f := fun y : ℂ => |y.im|) (by fun_prop) continuous_const))
      ((isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun y hy =>
        mem_closedBall_zero_iff.2 ?_)
    exact (Complex.norm_le_abs_re_add_abs_im y).trans (by linarith [hy.1, hy.2])
  have : CompactSpace {y : ℂ | |y.re| ≤ 1 / 2 ∧ |y.im| ≤ 1 / 2} :=
    isCompact_iff_compactSpace.1 hK
  have hq : Topology.IsQuotientMap
      fun y : {y : ℂ | |y.re| ≤ 1 / 2 ∧ |y.im| ≤ 1 / 2} => torusPoint y := by
    refine (continuous_torusPoint.comp continuous_subtype_val).isClosedMap.isQuotientMap
      (continuous_torusPoint.comp continuous_subtype_val) fun q => ⟨⟨centredLift q, ?_⟩,
        torusPoint_centredLift q⟩
    obtain ⟨⟨a, b⟩, c, d⟩ := centredLift_mem q
    exact ⟨abs_le.2 ⟨a, b.le⟩, abs_le.2 ⟨c, d.le⟩⟩
  rw [hq.continuous_iff, show g ∘ (fun y : {y : ℂ | |y.re| ≤ 1 / 2 ∧ |y.im| ≤ 1 / 2} =>
    torusPoint y) = fun y => f y.1 from funext fun y => hg y y.2.1 y.2.2]
  exact hf.comp continuous_subtype_val

theorem isSupportedFamily_holeMotion : Manifold.IsSupportedFamily holeSquare holeMotion :=
  exists_holeMotion.choose_spec.1

theorem mem_centredSquare_of_mem_holeSquare {y : ℂ} (hy : y ∈ holeSquare) : y ∈ centredSquare := by
  obtain ⟨h1, h2⟩ := hy
  rw [abs_lt] at h1 h2
  exact ⟨⟨h1.1.le, h1.2⟩, by linarith, by linarith⟩

/-- The straightening in coordinates. -/
theorem straightenTorus_torusPoint {f : ℂ → ℂ} (hf : ∀ y ∉ holeSquare, f y = y) {y : ℂ}
    (h₁ : |y.re| ≤ 1 / 2) (h₂ : |y.im| ≤ 1 / 2) :
    torusPoint (f (centredLift (torusPoint y))) = torusPoint (f y) := by
  rcases centredLift_eq_or ⟨h₁, h₂⟩ with h | ⟨hy, hy'⟩
  · rw [h]
  · have out : ∀ z : ℂ, (|z.re| = 1 / 2 ∨ |z.im| = 1 / 2) → z ∉ holeSquare := fun z hz k => by
      rcases hz with hz | hz <;> [linarith [k.1]; linarith [k.2]]
    rw [hf _ (out _ hy), hf _ (out _ hy'), torusPoint_centredLift]

/-- The straightening of the torus is a homeomorphism. -/
theorem exists_straightenHomeo :
    ∃ e : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2, ⇑e = straightenTorus := by
  have hc : Continuous straightenTorus := continuous_of_square
    (continuous_torusPoint.comp (isSupportedFamily_holeMotion.contDiff 1).continuous)
    fun y h₁ h₂ => straightenTorus_torusPoint
      (fun z hz => isSupportedFamily_holeMotion.eq_of_notMem 1 hz) h₁ h₂
  have hmem : ∀ y ∈ centredSquare, holeMotion 1 y ∈ centredSquare := fun y hy => by
    by_cases h : y ∈ holeSquare
    · exact mem_centredSquare_of_mem_holeSquare (isSupportedFamily_holeMotion.mapsTo 1 h)
    · rwa [isSupportedFamily_holeMotion.eq_of_notMem 1 h]
  refine ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨fun q q' h => ?_, fun q => ?_⟩),
    rfl⟩
  · have := (isSupportedFamily_holeMotion.bijective 1).1 (injOn_torusPoint
      (hmem _ (centredLift_mem q)) (hmem _ (centredLift_mem q')) h)
    rw [← torusPoint_centredLift q, this, torusPoint_centredLift]
  · obtain ⟨y, hy⟩ := (isSupportedFamily_holeMotion.bijective 1).2 (centredLift q)
    have hy' : y ∈ centredSquare := by
      by_cases h : y ∈ holeSquare
      · exact mem_centredSquare_of_mem_holeSquare h
      · rw [isSupportedFamily_holeMotion.eq_of_notMem 1 h] at hy
        exact hy ▸ centredLift_mem q
    refine ⟨torusPoint y, ?_⟩
    show straightenTorus (torusPoint y) = q
    rw [straightenTorus, centredLift_torusPoint hy', hy, torusPoint_centredLift]

/-- The straightening of the torus as a homeomorphism. -/
def straightenHomeo : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  exists_straightenHomeo.choose

theorem straightenHomeo_apply (q : Manifold.FlatTorus 2) :
    straightenHomeo q = straightenTorus q :=
  congrFun exists_straightenHomeo.choose_spec q

/-- The straightening fixes the points whose coordinates avoid the square. -/
theorem straightenTorus_of_notMem {q : Manifold.FlatTorus 2} (h : centredLift q ∉ holeSquare) :
    straightenTorus q = q := by
  rw [straightenTorus, isSupportedFamily_holeMotion.eq_of_notMem 1 h, torusPoint_centredLift]

theorem torusPoint_I_mul_congr {u u' : ℂ} (h : torusPoint u = torusPoint u') :
    torusPoint (Complex.I * u) = torusPoint (Complex.I * u') := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := torusPoint_eq_iff.1 h
  exact torusPoint_eq_iff.2 ⟨⟨-n, by simp; linarith⟩, m, by simpa using hm⟩

/-- A turn inside the disc of radius `1 / 5` keeps the square. -/
theorem turn_mem_centredSquare (θ : ℝ) {y : ℂ} (hy : y ∈ centredSquare) :
    smoothTurn θ y ∈ centredSquare := by
  rcases le_or_gt (1 / 5) ‖y‖ with h | h
  · rwa [smoothTurn_of_ge _ h]
  · have h1 := abs_le.1 (Complex.abs_re_le_norm (smoothTurn θ y))
    have h2 := abs_le.1 (Complex.abs_im_le_norm (smoothTurn θ y))
    rw [norm_smoothTurn] at h1 h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩

theorem torusPoint_neg_I_mul_congr {u u' : ℂ} (h : torusPoint u = torusPoint u') :
    torusPoint (-(Complex.I * u)) = torusPoint (-(Complex.I * u')) := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := torusPoint_eq_iff.1 h
  exact torusPoint_eq_iff.2 ⟨⟨n, by simp; linarith⟩, -m, by simp; linarith⟩

/-- The quarter turn in coordinates. -/
theorem quarterTorus_torusPoint {y : ℂ} (h₁ : |y.re| ≤ 1 / 2) (h₂ : |y.im| ≤ 1 / 2) :
    quarterTorus (torusPoint y) = torusPoint (quarterPlane y) := by
  rw [quarterTorus]
  rcases centredLift_eq_or ⟨h₁, h₂⟩ with h | ⟨hy, hy'⟩
  · rw [h]
  · have out : ∀ z : ℂ, (|z.re| = 1 / 2 ∨ |z.im| = 1 / 2) →
        quarterPlane z = -(Complex.I * z) := fun z hz => by
      rw [quarterPlane, smoothTurn_of_ge]
      rcases hz with hz | hz
      · linarith [Complex.abs_re_le_norm z]
      · linarith [Complex.abs_im_le_norm z]
    rw [out _ hy, out _ hy']
    exact torusPoint_neg_I_mul_congr (torusPoint_centredLift _)

/-- The quarter turn of the torus is a homeomorphism. -/
theorem exists_quarterHomeo :
    ∃ e : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2, ⇑e = quarterTorus := by
  have hc : Continuous quarterTorus := continuous_of_square
    (continuous_torusPoint.comp
      (continuous_const.mul (continuous_smoothTurn _)).neg)
    fun y h₁ h₂ => quarterTorus_torusPoint h₁ h₂
  refine ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨fun q q' h => ?_, fun q => ?_⟩),
    rfl⟩
  · have h1 := torusPoint_I_mul_congr h
    have h2 : ∀ u : ℂ, torusPoint (Complex.I * quarterPlane u) =
        torusPoint (smoothTurn (Real.pi / 2) u) := fun u => by
      rw [quarterPlane, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
    rw [h2, h2] at h1
    have h3 := injOn_torusPoint (turn_mem_centredSquare _ (centredLift_mem q))
      (turn_mem_centredSquare _ (centredLift_mem q')) h1
    have h4 := congrArg (smoothTurn (-(Real.pi / 2))) h3
    rw [smoothTurn_neg, smoothTurn_neg] at h4
    rw [← torusPoint_centredLift q, h4, torusPoint_centredLift]
  · obtain ⟨u, hu, e⟩ : ∃ u ∈ centredSquare, torusPoint (-(Complex.I * u)) = q :=
      ⟨_, centredLift_mem (torusPoint (Complex.I * centredLift q)), by
        rw [torusPoint_neg_I_mul_congr (torusPoint_centredLift _), ← mul_assoc, Complex.I_mul_I,
          neg_one_mul, neg_neg, torusPoint_centredLift]⟩
    refine ⟨torusPoint (smoothTurn (-(Real.pi / 2)) u), ?_⟩
    show quarterTorus _ = q
    have hu' : smoothTurn (Real.pi / 2)
        (smoothTurn (-(Real.pi / 2)) u) = u := by
      simpa using smoothTurn_neg (-(Real.pi / 2)) u
    rw [quarterTorus, centredLift_torusPoint (turn_mem_centredSquare _ hu), quarterPlane, hu', e]

/-- The quarter turn of the torus as a homeomorphism. -/
def quarterHomeo : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  exists_quarterHomeo.choose

theorem quarterHomeo_apply (q : Manifold.FlatTorus 2) : quarterHomeo q = quarterTorus q :=
  congrFun exists_quarterHomeo.choose_spec q

end BordismPresentation.ModularFunctor

end
