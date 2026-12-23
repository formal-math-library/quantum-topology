/-
Integer matrices of determinant -1 acting on the thickened torus with the heights reversed.
-/
import Canon.Lemmas.Skein.LensSpace.Gluing

/-!
# Torus automorphisms of determinant `-1` with the heights reversed

An integer matrix `(a b; c d)` of determinant `-1` reverses the orientation of the torus.  Together
with the reversal of heights it gives an orientation-preserving diffeomorphism of the thickened
torus, `((l, m), t) ↦ ((l ^ a m ^ b, l ^ c m ^ d), -t)`.  Two solid tori are glued to a lens space
along such a map.

The map turns stacks of framed links upside down, so the induced map of the skein algebra of the
torus reverses products; it sends `(m, n)_T` to `(a m + b n, c m + d n)_T`.

## Main definitions and results

* `FurtherNotions.torusFlip a b c d`: the map.
* `FurtherNotions.torusFlip_torusFlip`: the inverse is the map of the inverse matrix `(-d b; c -a)`.
* `FurtherNotions.isLocalDiffeomorph_torusFlip`, `FurtherNotions.preserves_torusFlip`.
* `FurtherNotions.map_torusFlip_mul`, `FurtherNotions.map_torusFlip_torusThreaded`: the induced map of the
  skein algebra of the torus.
-/

open Set Function Polynomial Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-- The map `((l, m), t) ↦ ((l ^ a m ^ b, l ^ c m ^ d), -t)` of the thickened torus: the torus
endomorphism of the integer matrix `(a b; c d)`, with the heights reversed. -/
def torusFlip (a b c d : ℤ) (x : (Circle × Circle) × ℝ) : (Circle × Circle) × ℝ :=
  (Torus.linMap a b c d x.1, -x.2)

variable {a b c d : ℤ}

/-- The map of the inverse matrix is a left inverse. -/
theorem torusFlip_torusFlip (h : a * d - c * b = -1) (x : (Circle × Circle) × ℝ) :
    torusFlip (-d) b c (-a) (torusFlip a b c d x) = x := by
  have e1 : -d * a + b * c = 1 := by linarith
  have e2 : -d * b + b * d = 0 := by ring
  have e3 : c * a + -a * c = 0 := by ring
  have e4 : c * b + -a * d = 1 := by linarith
  rw [torusFlip, torusFlip, Torus.linMap_comp, e1, e2, e3, e4, Torus.linMap_one, neg_neg]
  rfl

/-- The inverse matrix has determinant `-1`. -/
theorem det_inverse (h : a * d - c * b = -1) : -d * -a - c * b = -1 := by linarith

/-- The map of the inverse matrix is a right inverse. -/
theorem torusFlip_torusFlip' (h : a * d - c * b = -1) (x : (Circle × Circle) × ℝ) :
    torusFlip a b c d (torusFlip (-d) b c (-a) x) = x := by
  have := torusFlip_torusFlip (det_inverse h) x
  rwa [neg_neg, neg_neg] at this

/-- The map is injective. -/
theorem injective_torusFlip (h : a * d - c * b = -1) : Injective (torusFlip a b c d) :=
  LeftInverse.injective (torusFlip_torusFlip h)

/-- The map is smooth. -/
theorem contMDiff_torusFlip (a b c d : ℤ) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (torusFlip a b c d) :=
  ((Torus.contMDiff_linMap a b c d).comp contMDiff_fst).prodMk contMDiff_snd.neg

/-- The map as a diffeomorphism of the thickened torus. -/
def torusFlipDiffeomorph (h : a * d - c * b = -1) :
    Diffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      ((Circle × Circle) × ℝ) ((Circle × Circle) × ℝ) ∞ where
  toFun := torusFlip a b c d
  invFun := torusFlip (-d) b c (-a)
  left_inv := torusFlip_torusFlip h
  right_inv := torusFlip_torusFlip' h
  contMDiff_toFun := contMDiff_torusFlip a b c d
  contMDiff_invFun := contMDiff_torusFlip (-d) b c (-a)

/-- The map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_torusFlip (h : a * d - c * b = -1) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (torusFlip a b c d) :=
  (torusFlipDiffeomorph h).isLocalDiffeomorph

/-- The map preserves the orientation of the thickened torus: it reverses the torus and the
heights. -/
theorem preserves_torusFlip (h : a * d - c * b = -1) :
    (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation Surface.torusOrientation) (torusFlip a b c d) := by
  have h1 : Manifold3.realLine.Preserves (-Manifold3.realLine) (Neg.neg : ℝ → ℝ) := fun t =>
    Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg t)
      (by norm_num) _
  have h0 : Surface.torusOrientation.Preserves (-Surface.torusOrientation)
      (Torus.linMap a b c d) := Surface.reverses_torusOrientation_linMap (by linarith)
  have h2 := Manifold.Orientation.Preserves.prodMap h0 h1
    ((Torus.contMDiff_linMap a b c d).mdifferentiable (by simp)) differentiable_neg.mdifferentiable
  rw [Manifold.Orientation.neg_prod_neg] at h2
  exact h2

/-- The map turns a stack upside down. -/
theorem map_torusFlip_stack (h : a * d - c * b = -1)
    (L₁ L₂ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) :
    ((L₁.stack L₂).map (torusFlip a b c d) :
        FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) =
      (L₂.map (torusFlip a b c d)).stack (L₁.map (torusFlip a b c d)) := by
  have hc := contMDiff_torusFlip a b c d
  have hi := injective_torusFlip h
  have hs := preserves_torusFlip h
  refine FramedLink.ext ?_
  rw [FramedLink.coe_map hc hi hs, FramedLink.coe_stack, FramedLink.coe_stack,
    FramedLink.coe_map hc hi hs, FramedLink.coe_map hc hi hs, image_union, image_image,
    image_image, image_image, image_image, union_comm]
  congr 1 <;> exact image_congr fun x _ => by simp [torusFlip, Height.up, Height.down]

section Algebra

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The linear map of the skein algebra of the torus induced by the map of a matrix. -/
abbrev skeinFlip (a b c d : ℤ) : SkeinAlgebra Surface.torusOrientation R A →ₗ[R]
    SkeinAlgebra Surface.torusOrientation R A :=
  SkeinModule.map (thickenedOrientation Surface.torusOrientation)
    (thickenedOrientation Surface.torusOrientation) R A (torusFlip a b c d)

set_option maxSynthPendingDepth 3 in
/-- The induced map reverses products. -/
theorem map_torusFlip_mul (h : a * d - c * b = -1)
    (x y : SkeinAlgebra Surface.torusOrientation R A) :
    skeinFlip R A a b c d (x * y) = skeinFlip R A a b c d y * skeinFlip R A a b c d x := by
  have hc := contMDiff_torusFlip a b c d
  have hi := injective_torusFlip h
  have hs := preserves_torusFlip h
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ =>
      rw [SkeinAlgebra.mk_mul_mk, SkeinModule.map_mk hc hi hs, SkeinModule.map_mk hc hi hs,
        SkeinModule.map_mk hc hi hs, SkeinAlgebra.mk_mul_mk, map_torusFlip_stack h]
    | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, add_mul]
    | hsmul r y h => rw [mul_smul_comm, map_smul, h, map_smul, smul_mul_assoc]
  | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, mul_add]
  | hsmul r x h => rw [smul_mul_assoc, map_smul, h, map_smul, mul_smul_comm]

/-- The induced map of the inverse matrix is the inverse map. -/
theorem map_torusFlip_map_torusFlip (h : a * d - c * b = -1)
    (x : SkeinAlgebra Surface.torusOrientation R A) :
    skeinFlip R A (-d) b c (-a) (skeinFlip R A a b c d x) = x :=
  LinearMap.congr_fun (SkeinModule.map_comp_map_of_leftInverse (contMDiff_torusFlip (-d) b c (-a))
    (injective_torusFlip (det_inverse h)) (preserves_torusFlip (det_inverse h))
    (contMDiff_torusFlip a b c d) (injective_torusFlip h) (preserves_torusFlip h)
    (torusFlip_torusFlip h)) x

/-- The induced map fixes the scalars. -/
theorem map_torusFlip_algebraMap (h : a * d - c * b = -1) (r : R) :
    skeinFlip R A a b c d (algebraMap R (SkeinAlgebra Surface.torusOrientation R A) r) =
      algebraMap R (SkeinAlgebra Surface.torusOrientation R A) r := by
  rw [SkeinAlgebra.algebraMap_apply, map_smul,
    SkeinModule.map_mk (contMDiff_torusFlip a b c d) (injective_torusFlip h)
      (preserves_torusFlip h), FramedLink.map_empty]

/-- The induced map fixes the unit. -/
theorem map_torusFlip_one (h : a * d - c * b = -1) : skeinFlip R A a b c d 1 = 1 := by
  have h1 := map_torusFlip_algebraMap R A h 1
  rwa [map_one] at h1

/-- The induced map commutes with powers. -/
theorem map_torusFlip_pow (h : a * d - c * b = -1)
    (x : SkeinAlgebra Surface.torusOrientation R A) (k : ℕ) :
    skeinFlip R A a b c d (x ^ k) = skeinFlip R A a b c d x ^ k := by
  induction k with
  | zero => exact map_torusFlip_one R A h
  | succ k ih => rw [pow_succ, map_torusFlip_mul R A h, ih, pow_succ']

/-- The induced map commutes with the evaluation of polynomials. -/
theorem map_torusFlip_aeval (h : a * d - c * b = -1)
    (x : SkeinAlgebra Surface.torusOrientation R A) (P : R[X]) :
    skeinFlip R A a b c d (aeval x P) = aeval (skeinFlip R A a b c d x) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | monomial k r =>
    rw [aeval_monomial, aeval_monomial, map_torusFlip_mul R A h, map_torusFlip_algebraMap R A h,
      map_torusFlip_pow R A h, Algebra.commutes]

/-- The matrix keeps coprime pairs coprime. -/
theorem isCoprime_of_det (h : a * d - c * b = -1) {m n : ℤ} (hmn : IsCoprime m n) :
    IsCoprime (a * m + b * n) (c * m + d * n) := by
  obtain ⟨u, v, huv⟩ := hmn
  exact ⟨-u * d + v * c, u * b - v * a, by linear_combination huv - (u * m + v * n) * h⟩

/-- The induced map sends the curve of a coprime slope `(m, n)` to the curve of slope
`(a m + b n, c m + d n)`. -/
theorem map_torusFlip_curveClass (h : a * d - c * b = -1) {m n : ℤ} (hmn : IsCoprime m n) :
    skeinFlip R A a b c d (curveClass Surface.torusOrientation R A (torusCurve m n)) =
      curveClass Surface.torusOrientation R A (torusCurve (a * m + b * n) (c * m + d * n)) := by
  rw [curveClass_of_boundaryless, curveClass_of_boundaryless]
  refine SkeinModule.map_mk_of_coe_eq (contMDiff_torusFlip a b c d) (injective_torusFlip h)
    (preserves_torusFlip h) ?_
  rw [coe_ofSet_torusCurve_prod_Icc (isCoprime_of_det h hmn) (by norm_num),
    coe_ofSet_torusCurve_prod_Icc hmn (by norm_num),
    show torusFlip a b c d = Prod.map (Torus.linMap a b c d) Neg.neg from rfl, prodMap_image_prod,
    image_neg_Icc, neg_neg]
  exact congrArg (· ×ˢ Icc (-1 : ℝ) 1) (Torus.linMap_image_range_slopeMap a b c d m n).symm

/-- **The gluing map on the skein algebra of the torus.**  It sends `(m, n)_T` to
`(a m + b n, c m + d n)_T`, for all integers `m`, `n`. -/
theorem map_torusFlip_torusThreaded (h : a * d - c * b = -1) (m n : ℤ) :
    skeinFlip R A a b c d (torusThreaded R A (m, n)) =
      torusThreaded R A (a * m + b * n, c * m + d * n) := by
  obtain ⟨k, u, hu, huv⟩ := TorusProductToSum.exists_eq_smul_primitive (m, n)
  have hm : m = k * u.1 := congrArg Prod.fst huv
  have hn : n = k * u.2 := congrArg Prod.snd huv
  have e : ((a * m + b * n, c * m + d * n) : ℤ × ℤ) =
      (k : ℤ) • ((a * u.1 + b * u.2, c * u.1 + d * u.2) : ℤ × ℤ) := by
    rw [hm, hn]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.smul_snd, smul_eq_mul]
      ring
  rw [huv, e, torusThreaded_zsmul R A hu,
    torusThreaded_zsmul R A (u := (_, _)) (isCoprime_of_det h hu), map_torusFlip_aeval R A h,
    map_torusFlip_curveClass R A h hu]

end Algebra

end FurtherNotions
