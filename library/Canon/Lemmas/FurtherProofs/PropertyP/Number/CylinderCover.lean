/-
The covering of the cylinder over a slice of an end by the plane times the covering of a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductPart
import Canon.Lemmas.FurtherProofs.PropertyP.Number.StripCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.NeckSheets

/-!
# The covering of a cylinder

A slice of the ends over a surface `R` is the covering of the product of the circle and `R` which is
given by the square roots of two functions.  If these functions are `a i` up to the squares of
functions on `R` and powers of the coordinate of the circle, then the product of the line and the
covering of `R` given by the `a i` covers the slice, and the product of the plane and the covering
of `R` covers the cylinder over the slice.

## Main definition

* `FurtherProofs.PropertyP.cylinderCover`: the covering.

## Main results

* `FurtherProofs.PropertyP.mfderiv_cylinderCover`: it carries the frame to the frame.
* `FurtherProofs.PropertyP.isStripCover_cylinderCover`: a strip of width one covers the cylinder.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Function Real
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A stable frame lifts to a covering. -/
theorem IsStableFrame.liftFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {R : Type*}
    [TopologicalSpace R] [ChartedSpace H R] [IsManifold J ∞ R] {ι : Type*} [Finite ι]
    {n : Fin 3 → R → ℝ} {u : Fin 3 → (x : R) → TangentSpace J x} (hn : IsStableFrame J n u)
    (a : RootData ι R) : IsStableFrame J (fun i p => n i (a.proj p)) (a.liftFrame u) := by
  have h1 : ∀ (p : a.Cover) (c : Fin 3 → ℝ), mfderiv J J a.proj p (∑ i, c i • a.liftFrame u i p) =
      ∑ i, c i • u i (a.proj p) := fun p c => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, RootData.mfderiv_proj_liftFrame]
  have h2 : ∀ p : a.Cover, Injective (mfderiv J J a.proj p) := fun p =>
    (RootData.isInvertible_mfderiv_proj p).injective
  exact
    { contMDiff_normal := fun i => (hn.contMDiff_normal i).comp RootData.contMDiff_proj
      contMDiff_tangent := fun i => ContMDiff.mpullback_vectorField (hn.contMDiff_tangent i)
        (RootData.contMDiff_proj (n := ∞)) RootData.isInvertible_mfderiv_proj le_rfl
      sum_mul_self := fun p => hn.sum_mul_self _
      sum_smul := fun p => h2 p ((h1 p fun i => n i (a.proj p)).trans
        ((hn.sum_smul _).trans (map_zero _).symm))
      eq_zero := fun p c hc hc' => hn.eq_zero _ c hc ((h1 p c).symm.trans
        ((congrArg _ hc').trans (map_zero _)))
      exists_eq := fun p v => (hn.exists_eq _ (mfderiv J J a.proj p v)).imp fun c hc =>
        h2 p ((h1 p c).trans hc) }

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {e : Fin 4 → (x : M) → TangentSpace I x}
  {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

theorem IsProductPart.isLocalDiffeomorph {T : N → Matrix (Fin 4) (Fin 4) ℝ}
    (h : IsProductPart G f e univ τ T j) : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ j := fun _ =>
  ⟨{ toPartialEquiv := j.toPartialEquiv
     open_source := j.open_source
     open_target := j.open_target
     contMDiffOn_toFun := h.contMDiffOn
     contMDiffOn_invFun := h.contMDiffOn_symm }, h.mem_source (mem_univ _), fun _ _ => rfl⟩

theorem IsProductPart.mfderiv_eq_of_one (h : IsProductPart G f e univ τ (fun _ => 1) j)
    (p : ℝ × N) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod J) I j p (cylinderFrame f i p) = e i (j p) :=
  (h.mfderiv_eq p i (mem_univ _)).trans (by simp [Matrix.one_apply])

end Product

variable {R : Type*} [TopologicalSpace R] {a : RootData (Fin 2) R} {α : Fin 2 → C(R, Circle)}
  {r : Fin 2 → R → ℂ} (h : ∀ i x, (α i x : ℂ) = r i x ^ 2 * a.toFun i x) (l : Fin 3)

include h in
theorem circleProductRoots_eq (i : Fin 2) (t : ℝ) (x : R) :
    (circleProductRoots α l).toFun i (Circle.exp (2 * π * t), x) =
      (Circle.exp (endDegree l i * π * t) * r i x) ^ 2 * a.toFun i x := by
  have h1 : Circle.exp (2 * π * t) ^ endDegree l i = Circle.exp (endDegree l i * π * t) ^ 2 := by
    rw [← Circle.exp_zsmul, ← Circle.exp_nsmul]
    congr 1
    simp only [zsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  show ((Circle.exp (2 * π * t) ^ endDegree l i * α i x : Circle) : ℂ) = _
  rw [Circle.coe_mul, h1, h, Circle.coe_pow, mul_pow]
  ring

/-- The slices of the end `l` are covered by the product of the line and the covering of `R`. -/
def sliceCover (z : ℝ × a.Cover) : (circleProductRoots α l).Cover :=
  ⟨((Circle.exp (2 * π * z.1), a.proj z.2), fun i =>
    Circle.exp (endDegree l i * π * z.1) * r i (a.proj z.2) * a.root i z.2), fun i => by
    rw [circleProductRoots_eq h, mul_pow, a.root_sq]⟩

theorem proj_sliceCover (z : ℝ × a.Cover) :
    (circleProductRoots α l).proj (sliceCover h l z) = (Circle.exp (2 * π * z.1), a.proj z.2) := rfl

theorem root_sliceCover (i : Fin 2) (z : ℝ × a.Cover) :
    (circleProductRoots α l).root i (sliceCover h l z) =
      Circle.exp (endDegree l i * π * z.1) * r i (a.proj z.2) * a.root i z.2 := rfl

theorem sliceCover_smul (g : Fin 2 → ℤˣ) (t : ℝ) (p : a.Cover) :
    sliceCover h l (t, g • p) = g • sliceCover h l (t, p) :=
  RootData.Cover.ext rfl fun i => by
    simp only [root_sliceCover, RootData.root_smul, RootData.proj_smul]
    ring

/-- The change of the signs of the roots along the circle. -/
def endSign (l : Fin 3) (i : Fin 2) : ℤˣ := (-1) ^ endDegree l i

theorem sliceCover_add_one (t : ℝ) (p : a.Cover) :
    sliceCover h l (t + 1, endSign l • p) = sliceCover h l (t, p) := by
  refine RootData.Cover.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨1, ?_⟩) rfl) fun i => ?_
  · push_cast
    ring
  · have h1 : Circle.exp (endDegree l i * π * (t + 1)) =
        Circle.exp π ^ endDegree l i * Circle.exp (endDegree l i * π * t) := by
      rw [← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul]
      ring_nf
    have h2 : ((endSign l i : ℤˣ) : ℂ) * (Circle.exp π ^ endDegree l i : Circle) = 1 := by
      rw [Circle.coe_zpow, Circle.coe_exp, Complex.exp_pi_mul_I, endSign]
      fin_cases l <;> fin_cases i <;> simp [endDegree]
    simp only [root_sliceCover, RootData.root_smul, RootData.proj_smul, h1, Circle.coe_mul]
    linear_combination (Circle.exp (endDegree l i * π * t) * r i (a.proj p) * a.root i p : ℂ) * h2

/-- The product of the plane and the covering of `R` covers the cylinder. -/
def cylinderCover (z : ℂ × a.Cover) : ℝ × (circleProductRoots α l).Cover :=
  (z.1.re, sliceCover h l (z.1.im, z.2))

include h in
theorem factor_ne_zero (i : Fin 2) (x : R) : r i x ≠ 0 := fun h0 => by
  have h1 := h i x
  rw [h0, zero_pow two_ne_zero, zero_mul] at h1
  exact Circle.coe_ne_zero _ h1

/-- The covering is injective on strips of width one. -/
theorem eq_of_cylinderCover_eq {z z' : ℂ × a.Cover}
    (hz : cylinderCover h l z = cylinderCover h l z') (hz' : |z.1.im - z'.1.im| < 1) : z = z' := by
  have h1 : z.1.re = z'.1.re := congrArg Prod.fst hz
  have h2 : sliceCover h l (z.1.im, z.2) = sliceCover h l (z'.1.im, z'.2) := congrArg Prod.snd hz
  have h3 : ((Circle.exp (2 * π * z.1.im), a.proj z.2) : Circle × R) =
      (Circle.exp (2 * π * z'.1.im), a.proj z'.2) := congrArg (circleProductRoots α l).proj h2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h3)
  have h4 : z.1.im - z'.1.im = m := by
    have h5 : 2 * π * (z.1.im - z'.1.im - m) = 0 := by linear_combination hm
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left two_pi_pos.ne')
  rw [h4, ← Int.cast_abs] at hz'
  have h5 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hz')
  have h6 : z.1.im = z'.1.im := by rw [← sub_eq_zero, h4, h5, Int.cast_zero]
  refine Prod.ext (Complex.ext h1 h6) (RootData.Cover.ext (congrArg Prod.snd h3) fun i => ?_)
  have h7 := congrArg ((circleProductRoots α l).root i) h2
  rw [root_sliceCover, root_sliceCover] at h7
  dsimp only at h7
  rw [h6, show a.proj z.2 = a.proj z'.2 from congrArg Prod.snd h3] at h7
  exact mul_left_cancel₀ (mul_ne_zero (Circle.coe_ne_zero _) (factor_ne_zero h i _)) h7

/-- A strip of width one covers the cylinder. -/
theorem exists_cylinderCover_eq (y : ℝ × (circleProductRoots α l).Cover) :
    ∃ z : ℂ × a.Cover, z.1.im ∈ Ioc (-1 / 2 : ℝ) (1 / 2) ∧ cylinderCover h l z = y := by
  obtain ⟨t, p⟩ := y
  set ζ : Circle := ((circleProductRoots α l).proj p).1
  set x : R := ((circleProductRoots α l).proj p).2
  set θ : ℝ := Complex.arg ζ / (2 * π)
  have h0 : 2 * π * θ = Complex.arg ζ := mul_div_cancel₀ _ two_pi_pos.ne'
  have h1 : (circleProductRoots α l).proj p = (Circle.exp (2 * π * θ), x) :=
    Prod.ext (by rw [h0, Circle.exp_arg]) rfl
  have h2 : ∀ i, (Circle.exp (endDegree l i * π * θ) : ℂ) * r i x ≠ 0 := fun i =>
    mul_ne_zero (Circle.coe_ne_zero _) (factor_ne_zero h i x)
  refine ⟨(⟨t, θ⟩, ⟨(x, fun i => (circleProductRoots α l).root i p /
    (Circle.exp (endDegree l i * π * θ) * r i x)), fun i => ?_⟩), ?_, Prod.ext rfl
      (RootData.Cover.ext h1.symm fun i => mul_div_cancel₀ _ (h2 i))⟩
  · rw [div_pow, RootData.root_sq, h1, circleProductRoots_eq h,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 (h2 i))]
  · have h3 := Complex.neg_pi_lt_arg (ζ : ℂ)
    have h4 := Complex.arg_le_pi (ζ : ℂ)
    rw [← h0] at h3 h4
    constructor
    · show -1 / 2 < θ
      nlinarith [pi_pos]
    · show θ ≤ 1 / 2
      nlinarith [pi_pos]

section Smooth

variable [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] (hr : ∀ i, Continuous (r i))

include hr

theorem isLocalDiffeomorph_sliceCover :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (sliceCover h l) := fun z => by
  refine RootData.isLocalDiffeomorphAt_of_proj (Continuous.continuousAt ?_) ?_
  · refine RootData.isClosedEmbedding_val.isInducing.continuous_iff.2 (Continuous.prodMk
      (Continuous.prodMk (by fun_prop) (RootData.continuous_proj.comp continuous_snd))
      (continuous_pi fun i => Continuous.mul (Continuous.mul (by fun_prop) ?_)
        ((RootData.continuous_root i).comp continuous_snd)))
    exact (hr i).comp (RootData.continuous_proj.comp continuous_snd)
  · exact (((Manifold.isLocalDiffeomorph_circleExp_mul two_pi_pos.ne').prodMap
      (RootData.isLocalDiffeomorph_proj 𝓘(ℝ, ℂ) ∞)) z).comp _ _
        ((CircleProduct.toProd R).symm.isLocalDiffeomorph _)

/-- The fields of the frame of the product, in the coordinates of the covering. -/
theorem mfderiv_sliceCover {n : Fin 3 → R → ℝ} {u : Fin 3 → (x : R) → TangentSpace 𝓘(ℝ, ℂ) x}
    (k : Fin 3) (z : ℝ × a.Cover) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (sliceCover h l) z
        ((n k (a.proj z.2), a.liftFrame u k z.2) : ℝ × ℂ) =
      (circleProductRoots α l).liftFrame (circleProductFrame n u) k (sliceCover h l z) := by
  have h1 := (CircleProduct.toProd R).isLocalDiffeomorph
  have h2 := (h1 ((circleProductRoots α l).proj (sliceCover h l z))).mdifferentiableAt (by simp)
  have h3 := ((RootData.contMDiff_proj (a := circleProductRoots α l) (I := 𝓡 3) (n := ∞))
    (sliceCover h l z)).mdifferentiableAt (by simp)
  have h0 := (isLocalDiffeomorph_sliceCover h l hr z).mdifferentiableAt (by simp)
  have h4 := h2.hasMFDerivAt.comp z (h3.hasMFDerivAt.comp z h0.hasMFDerivAt)
  have h5 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (fun y : ℝ × a.Cover => (Circle.exp (2 * π * y.1), a.proj y.2)) z _ :=
    ((hasMFDerivAt_exp_two_pi z.1).comp z (f := Prod.fst) (hasMFDerivAt_fst z)).prodMk
      (((RootData.contMDiff_proj (n := ∞) z.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
        (f := Prod.snd) (hasMFDerivAt_snd z))
  have h7 := fun v : ℝ × ℂ => congrArg (fun T : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ => T v)
    (h4.mfderiv.symm.trans h5.mfderiv)
  have h8 : ∀ w w' : TangentSpace (𝓡 3) (sliceCover h l z), mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (CircleProduct.toProd R) ((circleProductRoots α l).proj (sliceCover h l z))
        (mfderiv (𝓡 3) (𝓡 3) (circleProductRoots α l).proj (sliceCover h l z) w) =
        mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (CircleProduct.toProd R)
          ((circleProductRoots α l).proj (sliceCover h l z)) (mfderiv (𝓡 3) (𝓡 3)
            (circleProductRoots α l).proj (sliceCover h l z) w') → w = w' := fun w w' h =>
    (RootData.isInvertible_mfderiv_proj (I := 𝓡 3) _).injective
      (((h1 _).mfderivToContinuousLinearEquiv (by simp)).injective h)
  refine h8 _ _ ((h7 _).trans (Eq.trans ?_ ((congrArg (mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ))
    (CircleProduct.toProd R) ((circleProductRoots α l).proj (sliceCover h l z)))
      (RootData.mfderiv_proj_liftFrame k (sliceCover h l z))).trans
        (mfderiv_mpullback h1 _ _)).symm))
  exact Prod.ext rfl (RootData.mfderiv_proj_liftFrame k z.2)

variable {n : Fin 3 → R → ℝ} {u : Fin 3 → (x : R) → TangentSpace 𝓘(ℝ, ℂ) x}

theorem contMDiff_cylinderCover : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
    (cylinderCover h l) :=
  (Complex.reCLM.contDiff.comp_contMDiff contMDiff_fst).prodMk
    ((isLocalDiffeomorph_sliceCover h l hr).contMDiff.comp
      ((Complex.imCLM.contDiff.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd))

/-- **The frame of the cylinder**, in the coordinates of the covering. -/
theorem mfderiv_cylinderCover (z : ℂ × a.Cover) (k : Fin 4) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (cylinderCover h l) z
        (stableFrame planeFrame (fun i p => n i (a.proj p)) (a.liftFrame u) k z) =
      cylinderFrame ((circleProductRoots α l).liftFrame (circleProductFrame n u)) k
        (cylinderCover h l z) := by
  have h1 : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (fun z : ℂ × a.Cover => (z.1.im, z.2)) z _ :=
    ((Complex.imCLM.hasFDerivAt (x := z.1)).hasMFDerivAt.comp z (f := Prod.fst)
      (hasMFDerivAt_fst z)).prodMk (hasMFDerivAt_snd z)
  have h2 := ((Complex.reCLM.hasFDerivAt (x := z.1)).hasMFDerivAt.comp z (f := Prod.fst)
    (hasMFDerivAt_fst z)).prodMk (((isLocalDiffeomorph_sliceCover h l hr
      (z.1.im, z.2)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z h1)
  have h3 := fun v : ℂ × ℂ => congrArg (fun T : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => T v)
    h2.mfderiv
  refine (h3 _).trans ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · refine Prod.ext Complex.one_re ?_
    exact (congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (sliceCover h l) (z.1.im, z.2))
      (Prod.ext Complex.one_im rfl : (((1 : ℂ).im, (0 : ℂ)) : ℝ × ℂ) = 0)).trans (map_zero _)
  · refine Prod.ext ?_ ?_
    · show (n k (a.proj z.2) • Complex.I).re = 0
      simp
    · have h4 : (n k (a.proj z.2) • Complex.I).im = n k (a.proj z.2) := by simp
      exact (congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (sliceCover h l) (z.1.im, z.2))
        (Prod.ext h4 rfl : (((n k (a.proj z.2) • Complex.I).im, (a.liftFrame u k z.2 : ℂ)) :
          ℝ × ℂ) = (n k (a.proj z.2), a.liftFrame u k z.2))).trans
            (mfderiv_sliceCover (n := n) h l hr k (z.1.im, z.2))

theorem isLocalDiffeomorph_cylinderCover :
    IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (cylinderCover h l) := by
  let Φ : (ℂ × a.Cover) ≃ₘ^∞⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))⟯
      (ℝ × ℝ × a.Cover) :=
    { toFun := fun z => (z.1.re, z.1.im, z.2)
      invFun := fun w => (Complex.equivRealProdCLM.symm (w.1, w.2.1), w.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := (Complex.reCLM.contDiff.comp_contMDiff contMDiff_fst).prodMk
        ((Complex.imCLM.contDiff.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd)
      contMDiff_invFun := (Complex.equivRealProdCLM.symm.contDiff.comp_contMDiff
        (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))).prodMk
          (contMDiff_snd.comp contMDiff_snd) }
  exact fun z => (Φ.isLocalDiffeomorph z).comp _ _
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_sliceCover h l hr) _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {j : OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) M}

/-- **The covering of a cylinder** over a slice. -/
theorem isStripCover_cylinderCover (hj : IsProductPart (Fin 2 → ℤˣ)
    ((circleProductRoots α l).liftFrame (circleProductFrame n u)) e univ τ (fun _ => 1) j) :
    IsStripCover (endSign l) (stableFrame planeFrame (fun i p => n i (a.proj p)) (a.liftFrame u))
      e τ fun z => j (cylinderCover h l z) where
  isLocalDiffeomorph z :=
    (isLocalDiffeomorph_cylinderCover h l hr z).comp _ _ (hj.isLocalDiffeomorph _)
  mfderiv_eq z i := by
    refine (mfderiv_comp_apply z ((hj.contMDiffAt (mem_univ _)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_cylinderCover h l hr z).mdifferentiableAt (by simp)) _).trans ?_
    exact (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I j (cylinderCover h l z))
      (mfderiv_cylinderCover h l hr z i)).trans (hj.mfderiv_eq_of_one _ i)
  height z := hj.height _ (mem_univ _)
  smul g w p := by
    have h1 : cylinderCover h l (w, g • p) = (w.re, g • sliceCover h l (w.im, p)) :=
      Prod.ext rfl (sliceCover_smul h l g w.im p)
    rw [h1]
    exact hj.smul g _ _ (mem_univ _)
  add_I w p := by
    have h1 : cylinderCover h l (w + Complex.I, endSign l • p) = cylinderCover h l (w, p) :=
      Prod.ext (by simp [cylinderCover]) (by
        simpa [cylinderCover] using sliceCover_add_one h l w.im p)
    rw [h1]
  exists_eq x := by
    obtain ⟨z, hz, hz'⟩ := exists_cylinderCover_eq h l (j.symm x)
    refine ⟨z, abs_le.2 ⟨by linarith [hz.1], hz.2⟩, ?_⟩
    rw [hz', j.right_inv (hj.target_eq.superset (mem_univ _))]
  eq_of_lt hz := eq_of_cylinderCover_eq h l (j.injOn (hj.mem_source (mem_univ _))
    (hj.mem_source (mem_univ _)) hz)

end Smooth

end FurtherProofs.PropertyP
