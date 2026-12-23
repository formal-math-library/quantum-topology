/-
The slices of the ends of the product of the plane without two points and a double torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Layer
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SheetMap
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SurfaceCover
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.TorusLabels
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.DoubleTorusFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Space
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverMap

/-!
# The slices of the ends as necks

Let `R` be a double torus.  The product of the plane without two points and `R` has three ends,
whose slices are coverings of the product of the circle and `R`.  Each of them is a neck of genus
two with a frame and a twist, and the coordinates of the upper sheets lie over the same coordinates
of the product.

## Main definitions

* `FurtherProofs.PropertyP.circleProductRoots α l`: the functions on the slices of the end `l`.
* `FurtherProofs.PropertyP.circleProductFrame n u`: the frame of the product.
* `FurtherProofs.PropertyP.IsFramedDoubleTorus`: a double torus with maps to the circle and a
  stable frame.

## Main results

* `FurtherProofs.PropertyP.IsFramedDoubleTorus.exists_isFramedNeck`: the slices are framed necks.
-/

open scoped ContDiff Manifold Topology
open Set Function Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- The lift of a local diffeomorphism to coverings by square roots is a local diffeomorphism. -/
theorem RootData.isLocalDiffeomorph_coverMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {ι W W' : Type*} [Finite ι] [TopologicalSpace W]
    [TopologicalSpace W'] [ChartedSpace H W] [IsManifold I ∞ W] [ChartedSpace H' W']
    [IsManifold I' ∞ W'] {a : RootData ι W} {b : RootData ι W'} {f : W → W'} {r : ι → W → ℂ}
    (h : ∀ i w, b.toFun i (f w) = r i w ^ 2 * a.toFun i w) (hf : IsLocalDiffeomorph I I' ∞ f)
    (hr : ∀ i, Continuous (r i)) : IsLocalDiffeomorph I I' ∞ (coverMap h) := fun p =>
  isLocalDiffeomorphAt_of_proj (continuous_coverMap h hf.contMDiff.continuous hr).continuousAt
    ((isLocalDiffeomorph_proj I ∞ p).comp I' W' (hf _))

variable {R : Type*} [TopologicalSpace R]

/-- The functions on the slices of the end `l`. -/
def circleProductRoots (α : Fin 2 → C(R, Circle)) (l : Fin 3) :
    RootData (Fin 2) (CircleProduct R) where
  toFun i y := (y.1 ^ endDegree l i * α i y.2 : Circle)
  continuous_toFun i := continuous_subtype_val.comp
    (((continuous_fst (X := Circle) (Y := R)).zpow _).mul ((α i).continuous.comp continuous_snd))
  ne_zero _ _ := Circle.coe_ne_zero _

/-- Powers of maps to the circle. -/
theorem contMDiff_zpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → Circle} (hf : ContMDiff I (𝓡 1) ∞ f) (n : ℤ) :
    ContMDiff I (𝓡 1) ∞ fun x => f x ^ n := by
  cases n with
  | ofNat n => exact ((contMDiff_pow n).comp hf).congr fun x => zpow_natCast _ _
  | negSucc n => exact ((contMDiff_pow (n + 1)).comp hf).inv.congr fun x => zpow_negSucc _ _

/-- For each end there are a twist `t` of the lower torus, a rotation of the circles with the
windings `s` and a map to the circle with the windings `r` which bring the functions to the normal
form with the exponents `k`. -/
theorem exists_exponents (l : Fin 3) : ∃ t s r k : Fin 2 → ℤ, (∀ i, |t i| ≤ 1) ∧
    (∀ m n : ℤ, r 0 * (m - t 1 * (t 0 * m + t 1 * n)) + r 1 * (n + t 0 * (t 0 * m + t 1 * n)) = n) ∧
    (∀ i j, endDegree l i * s j + (if i = j then 1 else 0) = k i * r j) ∧
    (∀ i, endDegree l i = -1 → k i = 0) ∧
    IsNeckTwist pairTwist ![fun i => (-1 : ℤˣ) ^ endDegree l i, 1, 1]
      ![fun i => (-1 : ℤˣ) ^ endDegree l i, 1, fun i => (-1 : ℤˣ) ^ k i] := by
  have h0 : pairTwist 1 = 1 := by simp [pairTwist]
  fin_cases l
  · refine ⟨![0, 0], ![1, 0], ![0, 1], ![0, 1], ?_, fun m n => by simp, ?_, ?_, ⟨Or.inl h0,
      Or.inl h0, Or.inl h0, ?_⟩⟩
    · decide
    · decide
    · decide
    · simp [pairTwist, endDegree, unitJ_mul_unitI]
  · refine ⟨![1, 1], ![0, 1], ![-1, 0], ![-1, 0], ?_, fun m n => by simp, ?_, ?_, ⟨Or.inl h0,
      Or.inl h0, Or.inl h0, ?_⟩⟩
    · decide
    · decide
    · decide
    · simp [pairTwist, endDegree, unitJ_mul_unitI]
  · refine ⟨![1, 0], ![-1, 0], ![-1, 1], ![0, 1], ?_, fun m n => by simp, ?_, ?_, ⟨Or.inl h0,
      Or.inl h0, Or.inl h0, ?_⟩⟩
    · decide
    · decide
    · decide
    · simp [pairTwist, endDegree, ← mul_assoc, unitJ_mul_unitI]

section Sheets

variable [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] {up low : ℂ → R} {α : Fin 2 → C(R, Circle)}

/-- **The sheets of the slices.** -/
theorem IsDoubleTorus.exists_isGenusTwoNeck_circleProduct (h : IsDoubleTorus 𝓘(ℝ, ℂ) up low)
    (hα : IsTorusLabel 𝓘(ℝ, ℂ) up low fun i => α i) (l : Fin 3) :
    ∃ (d d' : Fin 3 → Fin 2 → ℤˣ) (p q : ℝ × ℂ → (circleProductRoots α l).Cover),
      IsGenusTwoNeck (𝓡 3) d d' p q ∧ IsNeckTwist pairTwist d d' ∧ (∀ x : ℝ × ℂ, x.2 ∈ widePlane →
        (circleProductRoots α l).proj (p x) = (Circle.exp (2 * π * x.1), up x.2)) ∧
      (∀ i, endDegree l i = -1 → ∀ m, ∀ x ∈ sheet, (circleProductRoots α l).toFun i
        ((circleProductRoots α l).proj (![p, q] m x)) = Circle.exp (-(2 * π * x.1))) ∧
      ∀ z ∈ holedPlane, ∀ t : ℝ, ((circleProductRoots α l).proj (q (t, z))).2 =
        ((circleProductRoots α l).proj (q (0, z))).2 := by
  obtain ⟨t, s, r, k, ht, hr, hk, hk0, hq⟩ := exists_exponents l
  obtain ⟨Φ, hΦ, hΦ'⟩ := h.exists_lowerTwist (ht 0) (ht 1)
  set T := planeTwist (t 0) (t 1) 1 with hT
  let χ : (Fin 2 → ℤ) → R → Circle := fun m x => α 0 x ^ m 0 * α 1 x ^ m 1
  have hχ : ∀ m, ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ (χ m) := fun m =>
    (contMDiff_zpow (hα.contMDiff 0) _).mul (contMDiff_zpow (hα.contMDiff 1) _)
  have hχ1 : ∀ m, ∀ z ∈ widePlane, χ m (Φ (up z)) = 1 := fun m z hz => by
    show α 0 (Φ (up z)) ^ m 0 * α 1 (Φ (up z)) ^ m 1 = 1
    rw [hΦ z hz, hα.apply_up 0 z hz, hα.apply_up 1 z hz, one_zpow, one_zpow, mul_one]
  have hTc := contDiff_planeTwist (t 0) (t 1) 1
  let γ : ℂ → ℝ := fun z => r 0 * turns (T z).re + r 1 * turns (T z).im
  have hγ : ContDiff ℝ ∞ γ :=
    (contDiff_const.mul (contDiff_turns.comp (Complex.reCLM.contDiff.comp hTc))).add
      (contDiff_const.mul (contDiff_turns.comp (Complex.imCLM.contDiff.comp hTc)))
  have hγ1 : ∀ z (m n : ℤ), γ (z + ⟨m, n⟩) = γ z + n := fun z m n => by
    have h1 := congrArg (Int.cast : ℤ → ℝ) (hr m n)
    push_cast at h1
    simp only [γ, hT, planeTwist_add, Complex.add_re, Complex.add_im, turns_add_int, one_mul]
    push_cast
    linarith
  have hγ0 : ∀ w ∈ gluingRing, 1 / 5 < max |w.re| |w.im| → γ (ringInversion w) = 0 :=
    fun w hw hw' => by
      have h1 : turns (ringInversion w).re = 0 := turns_ringInversion hw hw' 0
      have h2 : turns (ringInversion w).im = 0 := turns_ringInversion hw hw' 1
      simp only [γ, hT, planeTwist_eq_self (ht 0) (ht 1) 1 (abs_add_abs_ringInversion_le hw'), h1,
        h2, mul_zero, add_zero]
  have hc : ∀ z ∈ holedPlane, χ r (Φ (low z)) = Circle.exp (2 * π * γ z) := fun z hz => by
    have h1 := planeTwist_mem (ht 0) (ht 1) 1 hz
    show α 0 (Φ (low z)) ^ r 0 * α 1 (Φ (low z)) ^ r 1 = _
    rw [hΦ' z hz, hα.apply_low 0 _ h1, hα.apply_low 1 _ h1, ← Circle.exp_zsmul, ← Circle.exp_zsmul,
      ← Circle.exp_add]
    refine congrArg _ ?_
    simp only [zsmul_eq_mul, γ, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  obtain ⟨β, hβ⟩ := (h.comp_diffeomorph Φ).exists_isTorusAngle hγ hc (hχ1 r) hγ1 hγ0
  let a : RootData (Fin 2) (Circle × R) := circleProductRoots α l
  have ha : ∀ i ζ x, a.toFun i (ζ * χ s x, x) =
      (ζ ^ endDegree l i * χ r x ^ k i : Circle) * (1 : ℂ) ^ 2 := fun i ζ x => by
    rw [one_pow, mul_one]
    refine congrArg Subtype.val ?_
    show (ζ * (α 0 x ^ s 0 * α 1 x ^ s 1)) ^ endDegree l i * α i x =
      ζ ^ endDegree l i * (α 0 x ^ r 0 * α 1 x ^ r 1) ^ k i
    have h1 : α i x =
        α 0 x ^ (if i = 0 then 1 else 0 : ℤ) * α 1 x ^ (if i = 1 then 1 else 0 : ℤ) := by
      fin_cases i <;> simp
    rw [mul_zpow, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      mul_comm (r 0), mul_comm (r 1), ← hk, ← hk, zpow_add, zpow_add, mul_comm (s 0),
      mul_comm (s 1)]
    conv_lhs => rw [h1]
    rw [mul_assoc, mul_mul_mul_comm]
  obtain ⟨p, q, hpq, hp, hp'⟩ := (h.comp_diffeomorph Φ).exists_isGenusTwoNeck (hχ s)
    (S := fun _ _ => 1) (fun _ => continuous_const) ha hβ
  have hf : ∀ i w, (circleProductRoots α l).toFun i ((CircleProduct.toProd R).symm w) =
      (fun _ _ => 1 : Fin 2 → Circle × R → ℂ) i w ^ 2 * a.toFun i w := fun i w => by
    rw [one_pow, one_mul]
    rfl
  refine ⟨_, _, _, _, hpq.comp (RootData.isLocalDiffeomorph_coverMap hf
    (CircleProduct.toProd R).symm.isLocalDiffeomorph fun _ => continuous_const)
    ⟨RootData.injective_coverMap hf (CircleProduct.toProd R).symm.injective, ?_⟩
    (RootData.coverMap_smul hf), hq, fun x hx => ?_, fun i hi => Fin.forall_fin_two.2
      ⟨fun x hx => (congrArg (a.toFun i) (hp x hx)).trans ?_,
        fun x hx => (congrArg (a.toFun i) (hp' x hx)).trans ?_⟩, fun z hz t =>
          (congrArg Prod.snd (hp' (t, z) hz)).trans (congrArg Prod.snd (hp' (0, z) hz)).symm⟩
  · exact range_eq_univ.1 ((RootData.range_coverMap hf).trans (congrArg _
      (CircleProduct.toProd R).symm.surjective.range_eq))
  · refine (hp x (widePlane_subset hx)).trans (Prod.ext ?_ (hΦ _ hx))
    exact (congrArg (_ * ·) (hχ1 s _ hx)).trans (mul_one _)
  all_goals
    refine (ha i _ _).trans ?_
    rw [hi, hk0 i hi, zpow_zero, mul_one, one_pow, mul_one, zpow_neg_one, Circle.exp_neg]

end Sheets

section Frame

/-- The velocity of the rotation of the circle. -/
theorem hasMFDerivAt_exp_two_pi (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * t)) t
      (ContinuousLinearMap.toSpanSingleton ℝ
        (turnField (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 1))) := by
  have h1 : HasFDerivAt (fun t : ℝ => 2 * π * t) ((2 * π) • ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id t).const_mul (2 * π)
  have h2 := ((contMDiff_circleExp (m := ∞) (2 * π * t)).mdifferentiableAt (by simp)).hasMFDerivAt
  refine (h2.comp t h1.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * π * t)) (2 * π) (1 : ℝ)).trans ?_
  refine (congrArg ((2 * π) • ·) ((Surface.circleTangent_exp _).trans (one_smul ℝ _)).symm).trans ?_
  exact (one_smul ℝ _).symm

variable [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- The frame of the product of the circle and a surface with a stable frame. -/
def circleProductFrame (n : Fin 3 → R → ℝ) (u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r)
    (i : Fin 3) (y : CircleProduct R) : TangentSpace (𝓡 3) y :=
  VectorField.mpullback (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (CircleProduct.toProd R)
    (circleSliceFrame n u i) y

theorem isLocalFrameOn_circleProductFrame (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (circleProductFrame n u) univ :=
  isLocalFrameOn_mpullback (CircleProduct.toProd R).isLocalDiffeomorph
    (isLocalFrameOn_circleSliceFrame hn)

/-- The frame in the coordinates of a sheet. -/
theorem mfderiv_eq_liftFrame_circleProductFrame {ι : Type*} [Finite ι]
    {a : RootData ι (CircleProduct R)} {up : ℂ → R} {p : ℝ × ℂ → a.Cover} {x : ℝ × ℂ}
    (hp : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) p x)
    (hpx : ∀ᶠ y in 𝓝 x, a.proj (p y) = (Circle.exp (2 * π * y.1), up y.2))
    (hup : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) up x.2) {v : ℝ × ℂ} {i : Fin 3}
    (hn : n i (up x.2) = v.1) (hu : u i (up x.2) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) up x.2 v.2) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) p x v = a.liftFrame (circleProductFrame n u) i (p x) := by
  have h1 := (CircleProduct.toProd R).isLocalDiffeomorph
  have h2 := (h1 (a.proj (p x))).mdifferentiableAt (by simp)
  have h3 := ((RootData.contMDiff_proj (a := a) (I := 𝓡 3) (n := ∞)) (p x)).mdifferentiableAt
    (by simp)
  have h4 := h2.hasMFDerivAt.comp x (h3.hasMFDerivAt.comp x hp.hasMFDerivAt)
  have h5 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (fun y : ℝ × ℂ => (Circle.exp (2 * π * y.1), up y.2)) x _ :=
    ((hasMFDerivAt_exp_two_pi x.1).comp x (f := Prod.fst) hasFDerivAt_fst.hasMFDerivAt).prodMk
      (hup.hasMFDerivAt.comp x (f := Prod.snd) hasFDerivAt_snd.hasMFDerivAt)
  have h6 := (h5.congr_of_eventuallyEq hpx).mfderiv
  have h7 := congrArg (fun T : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ => T v)
    (h4.mfderiv.symm.trans h6)
  have h8 : ∀ w w' : TangentSpace (𝓡 3) (p x), mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (CircleProduct.toProd R) (a.proj (p x)) (mfderiv (𝓡 3) (𝓡 3) a.proj (p x) w) =
        mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (CircleProduct.toProd R) (a.proj (p x))
          (mfderiv (𝓡 3) (𝓡 3) a.proj (p x) w') → w = w' := fun w w' h =>
    (RootData.isInvertible_mfderiv_proj (I := 𝓡 3) (p x)).injective
      (((h1 (a.proj (p x))).mfderivToContinuousLinearEquiv (by simp)).injective h)
  refine h8 _ _ (h7.trans (Eq.trans ?_ ((congrArg (mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ))
    (CircleProduct.toProd R) (a.proj (p x))) (RootData.mfderiv_proj_liftFrame i (p x))).trans
      (mfderiv_mpullback h1 _ _)).symm))
  refine Eq.trans ?_ (congrArg (fun y : Circle × R =>
    (circleSliceFrame n u i y : EuclideanSpace ℝ (Fin 1) × ℂ)) hpx.self_of_nhds).symm
  exact Prod.ext (congrArg (fun r : ℝ =>
    r • (turnField (Circle.exp (2 * π * x.1)) : EuclideanSpace ℝ (Fin 1))) hn.symm) hu.symm

end Frame

section Neck

variable [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]

/-- The double torus `R` has maps `α` to the circle which wind round the lower torus, and a stable
frame which is standard on the upper one. -/
structure IsFramedDoubleTorus (up low : ℂ → R) (α : Fin 2 → C(R, Circle)) (n : Fin 3 → R → ℝ)
    (u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r) : Prop where
  isDoubleTorus : IsDoubleTorus 𝓘(ℝ, ℂ) up low
  isTorusLabel : IsTorusLabel 𝓘(ℝ, ℂ) up low fun i => α i
  isStableFrame : IsStableFrame 𝓘(ℝ, ℂ) n u
  normal_up (i : Fin 3) (z : ℂ) : z ∈ widePlane → n i (up z) = (sheetBasis i).1
  tangent_up (i : Fin 3) (z : ℂ) : z ∈ widePlane →
    u i (up z) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) up z (sheetBasis i).2

variable {up low : ℂ → R} {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- Labels and frames exist. -/
theorem IsDoubleTorus.exists_isFramedDoubleTorus (h : IsDoubleTorus 𝓘(ℝ, ℂ) up low) :
    ∃ α n u, IsFramedDoubleTorus up low α n u := by
  obtain ⟨α, hα⟩ := h.exists_isTorusLabel
  obtain ⟨n, u, hn, hu⟩ := h.exists_isStableFrame
  exact ⟨fun i => ⟨α i, (hα.contMDiff i).continuous⟩, n, u, h, hα, hn, fun i z hz => (hu z hz i).1,
    fun i z hz => (hu z hz i).2⟩

/-- **The slices of the ends are framed necks**, with the same coordinates of the upper sheets. -/
theorem IsFramedDoubleTorus.exists_isFramedNeck (h : IsFramedDoubleTorus up low α n u) (l : Fin 3) :
    ∃ (d d' : Fin 3 → Fin 2 → ℤˣ) (p q : ℝ × ℂ → (circleProductRoots α l).Cover),
      IsFramedNeck (𝓡 3) ((circleProductRoots α l).liftFrame (circleProductFrame n u)) pairTwist
        d d' p q ∧ (∀ x : ℝ × ℂ, x.2 ∈ widePlane →
          (circleProductRoots α l).proj (p x) = (Circle.exp (2 * π * x.1), up x.2)) ∧
      (∀ i, endDegree l i = -1 → ∀ m, ∀ x ∈ sheet, (circleProductRoots α l).toFun i
        ((circleProductRoots α l).proj (![p, q] m x)) = Circle.exp (-(2 * π * x.1))) ∧
      ∀ z ∈ holedPlane, ∀ t : ℝ, ((circleProductRoots α l).proj (q (t, z))).2 =
        ((circleProductRoots α l).proj (q (0, z))).2 := by
  obtain ⟨d, d', p, q, hN, hq, hp, hp'⟩ :=
    h.isDoubleTorus.exists_isGenusTwoNeck_circleProduct h.isTorusLabel l
  refine ⟨d, d', p, q, ⟨hN, hq, RootData.isTwist _ _, fun i x hx => ?_⟩, hp, hp'⟩
  exact mfderiv_eq_liftFrame_circleProductFrame
    ((hN.isSheet_up.isLocalDiffeomorphAt x (widePlane_subset hx)).mdifferentiableAt (by simp))
    (((isOpen_widePlane.preimage continuous_snd).eventually_mem hx).mono hp)
    ((h.isDoubleTorus.isHoledTorus_up.isLocalDiffeomorphAt x.2
      (widePlane_subset hx)).mdifferentiableAt (by simp)) (h.normal_up i x.2 hx)
    (h.tangent_up i x.2 hx)

end Neck

end FurtherProofs.PropertyP
