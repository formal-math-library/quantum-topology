/-
Bimodules on which functions act by multiplication.
-/
import Canon.ConformalNet.Sector
import Canon.Lemmas.ConformalNet.SubsetNet
import Canon.Lemmas.VonNeumann.EllTwoSplit
import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Bimodules of functions on sets

Normal characters of an algebra, indexed by a set `W`, give an action on `ℓ²(W)` by multiplication.
When the characters identify the algebra with the bounded functions on their index set, this action
is the standard form. Over such an algebra the relative tensor product of `ℓ²(W)` and `ℓ²(W')` is
`ℓ²` of the fibre product of `W` and `W'`.

## Main definitions

* `FurtherNotions.ConformalNets.multiply`: the action by multiplication.
* `FurtherNotions.ConformalNets.IsCoordinates`: characters that identify an algebra with functions.
* `FurtherNotions.ConformalNets.IsCoordinates.standard`: the standard form of functions.
* `FurtherNotions.ConformalNets.fibreProduct`: the relative tensor product.
-/

open VonNeumannAlgebra VonNeumannAlgebra.EllTwo GroupVonNeumann Filter Topology
open ConformalNet
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- A character of an algebra does not increase the norm. -/
theorem norm_character_le {M : VonNeumannAlgCat.{0}} (χ : M.Elements →⋆ₐ[ℂ] ℂ) (x : M.Elements) :
    ‖χ x‖ ≤ ‖(x.1 : M.space →L[ℂ] M.space)‖ := by
  have := M.alg.isClosed_toStarSubalgebra
  exact NonUnitalStarAlgHom.norm_apply_le χ x

variable {M N : VonNeumannAlgCat.{0}} {W X : Type}

/-- Multiplication by the values of an element at characters, as an operator. -/
def multiplyOp (χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)) (x : M.Elements) : GroupL2 W →L[ℂ] GroupL2 W :=
  lp.mapCLM 2 (fun w => χ w x • ContinuousLinearMap.id ℂ ℂ) (norm_nonneg x.1) fun w =>
    (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ContinuousLinearMap.norm_id_le).trans (norm_character_le (χ w) x))

/-- Its coordinates. -/
theorem multiplyOp_apply (χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)) (x : M.Elements) (v : GroupL2 W) (w : W) :
    multiplyOp χ x v w = χ w x * v w := by
  simp [multiplyOp]

/-- Multiplication by the values of characters, on `ℓ²` of the index set. -/
def multiply (χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)) :
    M.Elements →⋆ₐ[ℂ] (GroupL2 W →L[ℂ] GroupL2 W) where
  toFun := multiplyOp χ
  map_one' := ContinuousLinearMap.ext fun v => lp.ext (funext fun w => by
    rw [multiplyOp_apply, map_one, one_mul]; rfl)
  map_mul' x y := ContinuousLinearMap.ext fun v => lp.ext (funext fun w => by
    show _ = multiplyOp χ x (multiplyOp χ y v) w
    rw [multiplyOp_apply, multiplyOp_apply, multiplyOp_apply, map_mul, mul_assoc])
  map_zero' := ContinuousLinearMap.ext fun v => lp.ext (funext fun w => by
    rw [multiplyOp_apply, map_zero, zero_mul]; rfl)
  map_add' x y := ContinuousLinearMap.ext fun v => lp.ext (funext fun w => by
    show _ = multiplyOp χ x v w + multiplyOp χ y v w
    rw [multiplyOp_apply, multiplyOp_apply, multiplyOp_apply, map_add, add_mul])
  commutes' c := ContinuousLinearMap.ext fun v => lp.ext (funext fun w => by
    rw [multiplyOp_apply, AlgHomClass.commutes]
    exact (congrArg (fun T : GroupL2 W →L[ℂ] GroupL2 W => T v w)
      (Algebra.algebraMap_eq_smul_one c)).symm)
  map_star' x := by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun w => ?_
    rw [multiplyOp_apply, multiplyOp_apply, map_star, RCLike.inner_apply, RCLike.inner_apply,
      map_mul]
    show starRingEnd ℂ (χ w x) * v w * _ = _
    ring

/-- The coordinates of the product of a vector with an element. -/
theorem multiply_apply (χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)) (x : M.Elements) (v : GroupL2 W) (w : W) :
    multiply χ x v w = χ w x * v w :=
  multiplyOp_apply χ x v w

/-- Basis vectors are eigenvectors. -/
theorem multiply_delta (χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)) (x : M.Elements) (w : W) :
    multiply χ x (delta w) = χ w x • delta w := lp.ext (funext fun u => by
  rw [multiply_apply]
  show _ = χ w x * delta w u
  by_cases h : u = w
  · rw [h]
  · rw [delta_apply_ne h, mul_zero, mul_zero])

/-- Multiplications commute. -/
theorem multiply_comm (χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)) (ψ : W → (N.Elements →⋆ₐ[ℂ] ℂ))
    (x : M.Elements) (y : N.Elements) : multiply χ x * multiply ψ y = multiply ψ y * multiply χ x :=
  ContinuousLinearMap.ext fun v => lp.ext (funext fun w => by
    show multiply χ x (multiply ψ y v) w = multiply ψ y (multiply χ x v) w
    rw [multiply_apply, multiply_apply, multiply_apply, multiply_apply, mul_left_comm])

/-- A character is normal when it is continuous on the unit ball for the weak operator topology. -/
def IsNormalCharacter (χ : M.Elements →⋆ₐ[ℂ] ℂ) : Prop :=
  ∀ x : M.Elements, Tendsto χ
    (comap toWOT (𝓝 (toWOT x)) ⊓ 𝓟 {y : M.Elements | ‖(y.1 : M.space →L[ℂ] M.space)‖ ≤ 1})
    (𝓝 (χ x))

/-- Multiplication by normal characters is normal. -/
theorem isNormalMap_multiply {χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)} (hχ : ∀ w, IsNormalCharacter (χ w)) :
    IsNormalMap (M := M.alg) fun x => multiply χ x := by
  refine isNormalMap_of_dense _ (norm_starAlgHom_le (multiply χ)) dense_span_delta fun x _ => ?_
  rintro _ ⟨w, rfl⟩ _ ⟨u, rfl⟩
  have h : ∀ y : M.Elements, ⟪delta u, multiply χ y (delta w)⟫_ℂ = χ w y * ⟪delta u, delta w⟫_ℂ :=
    fun y => by rw [multiply_delta, inner_smul_right]
  simp only [h]
  exact (hχ w x).mul_const _

/-- Multiplication as an action from the right. -/
def multiplyRight (χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)) :
    M.Elements →⋆ₐ[ℂ] (GroupL2 W →L[ℂ] GroupL2 W)ᵐᵒᵖ where
  toFun x := MulOpposite.op (multiply χ x)
  map_one' := congrArg MulOpposite.op (map_one (multiply χ))
  map_mul' x y := congrArg MulOpposite.op
    ((map_mul (multiply χ) x y).trans (multiply_comm χ χ x y))
  map_zero' := congrArg MulOpposite.op (map_zero (multiply χ))
  map_add' x y := congrArg MulOpposite.op (map_add (multiply χ) x y)
  commutes' c := congrArg MulOpposite.op (AlgHomClass.commutes (multiply χ) c)
  map_star' x := congrArg MulOpposite.op (map_star (multiply χ) x)

/-- The characters `χ` identify an algebra with the bounded functions on their index set. -/
structure IsCoordinates (χ : X → (M.Elements →⋆ₐ[ℂ] ℂ)) : Prop where
  /-- They are normal. -/
  normal : ∀ k, IsNormalCharacter (χ k)
  /-- They separate elements. -/
  ext : ∀ {x y : M.Elements}, (∀ k, χ k x = χ k y) → x = y
  /-- Bounded families are families of values. -/
  exists_eq : ∀ (c : X → ℂ) (C : ℝ), (∀ k, ‖c k‖ ≤ C) → ∃ x, ∀ k, χ k x = c k

namespace IsCoordinates

variable {χ : X → (M.Elements →⋆ₐ[ℂ] ℂ)} (h : IsCoordinates χ)

include h

/-- There is an element that is one at a point and zero at the others. -/
theorem exists_point (k : X) : ∃ x, ∀ v : GroupL2 X, multiply χ x v = v k • delta k := by
  obtain ⟨x, hx⟩ := h.exists_eq (fun j => delta k j) 1 fun j =>
    (lp.norm_apply_le_norm two_ne_zero (delta k) j).trans (norm_delta k).le
  refine ⟨x, fun v => lp.ext (funext fun j => ?_)⟩
  rw [multiply_apply, hx]
  show _ = v k * delta k j
  by_cases hj : j = k
  · rw [hj, mul_comm]
  · rw [delta_apply_ne hj, zero_mul, mul_zero]

/-- The functions are their own commutant on `ℓ²`. -/
theorem exists_multiply_eq (z : GroupL2 X →L[ℂ] GroupL2 X)
    (hz : ∀ x, multiply χ x * z = z * multiply χ x) : ∃ y, multiply χ y = z := by
  have hd : ∀ k, z (delta k) = z (delta k) k • delta k := fun k => by
    obtain ⟨x, hx⟩ := h.exists_point k
    have h1 := congrArg (fun T : GroupL2 X →L[ℂ] GroupL2 X => T (delta k)) (hz x)
    change multiply χ x (z (delta k)) = z (multiply χ x (delta k)) at h1
    rw [hx, hx, delta_apply_self, one_smul] at h1
    exact h1.symm
  obtain ⟨y, hy⟩ := h.exists_eq (fun k => z (delta k) k) ‖z‖ fun k =>
    (lp.norm_apply_le_norm two_ne_zero _ k).trans
      ((z.le_opNorm _).trans_eq (by rw [norm_delta, mul_one]))
  exact ⟨y, ext_delta fun k => by rw [multiply_delta, hy, ← hd]⟩

/-- The algebra is commutative. -/
theorem comm (x y : M.Elements) : x * y = y * x :=
  h.ext fun k => by rw [map_mul, map_mul, mul_comm]

/-- **The standard form of the functions on `X`** is `ℓ²(X)`. -/
def standard : StandardForm M.alg where
  space := GroupL2 X
  rep := multiply χ
  rep_injective x y hxy := h.ext fun k => by
    have h1 := congrArg (fun T : GroupL2 X →L[ℂ] GroupL2 X => T (delta k) k) hxy
    change multiply χ x (delta k) k = multiply χ y (delta k) k at h1
    rwa [multiply_apply, multiply_apply, delta_apply_self, mul_one, mul_one] at h1
  rep_normal := isNormalMap_multiply h.normal
  mem_range_rep z hz := h.exists_multiply_eq z fun x => hz _ fun g hg => by
    obtain ⟨y, rfl⟩ := hg
    exact multiply_comm χ χ y x
  J := conj X
  J_J := conj_conj
  cone := {v | ∀ k, 0 ≤ v k}
  cone_eq := by
    refine Set.ext fun v => ⟨fun hv w hw => ?_, fun hv k => ?_⟩
    · rw [lp.inner_eq_tsum]
      refine tsum_nonneg fun k => ?_
      rw [RCLike.inner_apply']
      exact mul_nonneg (star_nonneg_iff.2 (hv k)) (hw k)
    · have h1 := hv (delta k) fun j => by
        by_cases hj : j = k
        · rw [hj, delta_apply_self]
          exact zero_le_one
        · rw [delta_apply_ne hj]
      rw [← inner_conj_symm, inner_delta_left] at h1
      exact star_nonneg_iff.1 h1
  right := multiplyRight χ
  right_apply y v := lp.ext (funext fun k => by
    show multiply χ y v k = _
    rw [conj_apply, multiply_apply, multiply_apply, conj_apply, map_star, map_mul]
    simp)
  right_normal := isNormalMap_multiply h.normal
  mem_commutant z := by
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := h.exists_multiply_eq z fun x => hz _ ⟨x, rfl⟩
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩ _ ⟨x, rfl⟩
      exact multiply_comm χ χ x y
  right_of_mem_center _ _ := rfl
  J_of_mem_cone v hv := lp.ext (funext fun k => by
    rw [conj_apply, Complex.conj_eq_iff_im]
    exact (Complex.nonneg_iff.1 (hv k)).2.symm)
  mul_right_mem_cone a v hv k := by
    show 0 ≤ multiply χ a (multiply χ (star a) v) k
    rw [multiply_apply, multiply_apply, map_star, ← mul_assoc]
    exact mul_nonneg (mul_star_self_nonneg _) (hv k)

end IsCoordinates

/-- The bimodule `ℓ²(W)` on which two algebras act by multiplication with characters. -/
def diagonalBimodule (χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)) (ψ : W → (N.Elements →⋆ₐ[ℂ] ℂ))
    (hχ : ∀ w, IsNormalCharacter (χ w)) (hψ : ∀ w, IsNormalCharacter (ψ w)) :
    Bimodule M.alg N.alg where
  space := GroupL2 W
  left := multiply χ
  right := multiplyRight ψ
  left_normal := isNormalMap_multiply hχ
  right_normal := isNormalMap_multiply hψ
  left_right_comm := multiply_comm χ ψ

/-- Coordinates in which both actions of a bimodule are multiplications. -/
structure BimoduleCoordinates (B : Bimodule M.alg N.alg) (W : Type) where
  /-- The coordinates. -/
  unitary : B.space ≃ₗᵢ[ℂ] GroupL2 W
  /-- The characters of the left action. -/
  left : W → (M.Elements →⋆ₐ[ℂ] ℂ)
  /-- The characters of the right action. -/
  right : W → (N.Elements →⋆ₐ[ℂ] ℂ)
  /-- The characters of the left action are normal. -/
  left_normal : ∀ w, IsNormalCharacter (left w)
  /-- The characters of the right action are normal. -/
  right_normal : ∀ w, IsNormalCharacter (right w)
  /-- The left action is by multiplication. -/
  left_apply : ∀ x v, unitary (B.left x v) = multiply left x (unitary v)
  /-- The right action is by multiplication. -/
  right_apply : ∀ y v, unitary ((B.right y).unop v) = multiply right y (unitary v)

/-- `R` is the fibre product of `W` and `W'` over `Y`. -/
structure IsFibreProduct {W W' Y R : Type} (j : W → Y) (j' : W' → Y) (p : R → W) (q : R → W') :
    Prop where
  /-- The square commutes. -/
  comm : ∀ r, j (p r) = j' (q r)
  /-- A compatible pair comes from exactly one element. -/
  existsUnique : ∀ w w', j w = j' w' → ∃! r, p r = w ∧ q r = w'

/-- The compatible pairs form the fibre product. -/
theorem isFibreProduct_subtype {W W' Y : Type} (j : W → Y) (j' : W' → Y) :
    IsFibreProduct j j' (fun r : {r : W × W' // j r.1 = j' r.2} => r.1.1) fun r => r.1.2 where
  comm r := r.2
  existsUnique w w' h := ⟨⟨(w, w'), h⟩, ⟨rfl, rfl⟩, fun _ hr => Subtype.ext (Prod.ext hr.1 hr.2)⟩

namespace IsFibreProduct

variable {W W' Y R : Type} {j : W → Y} {j' : W' → Y} {p : R → W} {q : R → W'}

/-- An element of a fibre product is determined by its components. -/
theorem ext (h : IsFibreProduct j j' p q) (r s : R) (hp : p r = p s) (hq : q r = q s) : r = s := by
  obtain ⟨t, -, ht⟩ := h.existsUnique (p s) (q s) (h.comm s)
  exact (ht r ⟨hp, hq⟩).trans (ht s ⟨rfl, rfl⟩).symm

/-- The fibre product is the sum of the fibres. -/
def equivSigma (h : IsFibreProduct j j' p q) : R ≃ Σ w' : W', {w : W // j w = j' w'} :=
  Equiv.ofBijective (fun r => ⟨q r, p r, h.comm r⟩) <| by
    refine ⟨fun r s hrs => ?_, fun ⟨w', w, hw⟩ => ?_⟩
    · exact h.ext r s (congrArg (fun z : Σ w' : W', {w : W // j w = j' w'} => z.2.1) hrs)
        (congrArg Sigma.fst hrs)
    · obtain ⟨r, ⟨rfl, rfl⟩, -⟩ := h.existsUnique w w' hw
      exact ⟨r, rfl⟩

/-- The first component of an element of a fibre. -/
theorem fst_equivSigma_symm (h : IsFibreProduct j j' p q) (w' : W') (w : {w : W // j w = j' w'}) :
    p (h.equivSigma.symm ⟨w', w⟩) = w :=
  congrArg (fun z : Σ w' : W', {w : W // j w = j' w'} => z.2.1)
    (h.equivSigma.apply_symm_apply ⟨w', w⟩)

/-- The second component of an element of a fibre. -/
theorem snd_equivSigma_symm (h : IsFibreProduct j j' p q) (w' : W') (w : {w : W // j w = j' w'}) :
    q (h.equivSigma.symm ⟨w', w⟩) = w' :=
  congrArg Sigma.fst (h.equivSigma.apply_symm_apply ⟨w', w⟩)

end IsFibreProduct

section Product

variable {P : VonNeumannAlgCat.{0}} {W' Y R : Type} {χ : Y → (N.Elements →⋆ₐ[ℂ] ℂ)}
  (h : IsCoordinates χ) {X₁ : Bimodule M.alg N.alg} {X₂ : Bimodule N.alg P.alg}
  (c₁ : BimoduleCoordinates X₁ W) (c₂ : BimoduleCoordinates X₂ W') {j : W → Y} {j' : W' → Y}
  {p : R → W} {q : R → W'}

/-- The coefficient of a bounded vector at a point. -/
def coefficient (j : W → Y) (ξ : h.standard.boundedVectors X₁) (w : W) : ℂ :=
  c₁.unitary (ξ.1 (delta (j w) : GroupL2 Y)) w

/-- A bounded vector maps a point into its fibre. -/
theorem unitary_apply_delta (hj : ∀ w, c₁.right w = χ (j w)) (ξ : h.standard.boundedVectors X₁)
    {y : Y} {w : W} (hw : j w ≠ y) : c₁.unitary (ξ.1 (delta y : GroupL2 Y)) w = 0 := by
  obtain ⟨n, hn⟩ := h.exists_eq (fun k => delta y k) 1 fun k =>
    (lp.norm_apply_le_norm two_ne_zero (delta y) k).trans (norm_delta y).le
  have h1 : multiply χ n (delta y) = delta y := by
    rw [multiply_delta, hn, delta_apply_self, one_smul]
  have h2 : ξ.1 (delta y : GroupL2 Y) = (X₁.right n).unop (ξ.1 (delta y : GroupL2 Y)) :=
    (congrArg ξ.1 h1).symm.trans (congrArg (fun T : GroupL2 Y →L[ℂ] X₁.space => T (delta y))
      (ξ.2 n))
  rw [h2, c₁.right_apply, multiply_apply, hj, hn, delta_apply_ne hw, zero_mul]

/-- The coefficients over a point are square summable. -/
theorem hasSum_norm_coefficient (hj : ∀ w, c₁.right w = χ (j w))
    (ξ : h.standard.boundedVectors X₁) (y : Y) :
    HasSum (fun w : {w // j w = y} => ‖coefficient h c₁ j ξ w‖ ^ (2 : ENNReal).toReal)
      (‖ξ.1 (delta y : GroupL2 Y)‖ ^ (2 : ENNReal).toReal) := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (c₁.unitary (ξ.1 (delta y : GroupL2 Y)))
  rw [LinearIsometryEquiv.norm_map, ← hasSum_subtype_iff_of_support_subset (s := {w | j w = y})
    fun w hw => by
      by_contra hne
      refine hw ?_
      show ‖c₁.unitary (ξ.1 (delta y : GroupL2 Y)) w‖ ^ _ = (0 : ℝ)
      rw [unitary_apply_delta h c₁ hj ξ hne, norm_zero, Real.zero_rpow (by norm_num)]] at h1
  exact h1.congr_fun fun ⟨w, hw⟩ => by
    subst hw
    rfl

/-- The coefficients over a point have the inner product of the images of the point. -/
theorem hasSum_inner_coefficient (hj : ∀ w, c₁.right w = χ (j w))
    (ξ ξ' : h.standard.boundedVectors X₁) (y : Y) :
    HasSum (fun w : {w // j w = y} =>
        ⟪coefficient h c₁ j ξ w, coefficient h c₁ j ξ' w⟫_ℂ)
      ⟪ξ.1 (delta y : GroupL2 Y), ξ'.1 (delta y : GroupL2 Y)⟫_ℂ := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (c₁.unitary (ξ.1 (delta y : GroupL2 Y)))
    (c₁.unitary (ξ'.1 (delta y : GroupL2 Y)))
  rw [LinearIsometryEquiv.inner_map_map, ← hasSum_subtype_iff_of_support_subset
    (s := {w | j w = y}) fun w hw => by
      by_contra hne
      refine hw ?_
      show ⟪c₁.unitary (ξ.1 (delta y : GroupL2 Y)) w, _⟫_ℂ = 0
      rw [unitary_apply_delta h c₁ hj ξ hne, inner_zero_left]] at h1
  exact h1.congr_fun fun ⟨w, hw⟩ => by
    subst hw
    rfl

/-- The product of a bounded vector and a vector is square summable on the fibre product. -/
theorem memℓp_product (hj : ∀ w, c₁.right w = χ (j w)) (hR : IsFibreProduct j j' p q)
    (ξ : h.standard.boundedVectors X₁) (v : GroupL2 W') :
    Memℓp (fun r => coefficient h c₁ j ξ (p r) * v (q r)) 2 := by
  refine memℓp_gen ((hR.equivSigma.symm.summable_iff).1 ?_)
  have hf : ∀ w', HasSum (fun w : {w // j w = j' w'} =>
      ‖coefficient h c₁ j ξ (p (hR.equivSigma.symm ⟨w', w⟩)) *
        v (q (hR.equivSigma.symm ⟨w', w⟩))‖ ^ (2 : ENNReal).toReal)
      (‖ξ.1 (delta (j' w') : GroupL2 Y)‖ ^ (2 : ENNReal).toReal * ‖v w'‖ ^ (2 : ENNReal).toReal) :=
    fun w' => ((hasSum_norm_coefficient h c₁ hj ξ (j' w')).mul_right _).congr_fun fun w => by
      rw [hR.fst_equivSigma_symm, hR.snd_equivSigma_symm, norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  refine (summable_sigma_of_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _).2
    ⟨fun w' => (hf w').summable, ?_⟩
  refine Summable.of_nonneg_of_le
    (fun w' => tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (fun w' => ((hf w').tsum_eq).le.trans ?_)
    (((lp.memℓp v).summable (by norm_num)).mul_left (‖ξ.1‖ ^ (2 : ENNReal).toReal))
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
    (Real.rpow_nonneg (norm_nonneg _) _)
  exact (ξ.1.le_opNorm _).trans_eq
    ((congrArg (‖ξ.1‖ * ·) (norm_delta (j' w'))).trans (mul_one _))

/-- The product of a bounded vector and a vector, on the fibre product. -/
def productVector (hj : ∀ w, c₁.right w = χ (j w)) (hR : IsFibreProduct j j' p q)
    (ξ : h.standard.boundedVectors X₁) (v : GroupL2 W') : GroupL2 R :=
  ⟨_, memℓp_product h c₁ hj hR ξ v⟩

/-- The inner product of two bounded vectors, at a point. -/
theorem character_innerN (ξ ξ' : h.standard.boundedVectors X₁) (y : Y) :
    χ y (StandardForm.innerN ξ ξ') =
      ⟪ξ.1 (delta y : GroupL2 Y), ξ'.1 (delta y : GroupL2 Y)⟫_ℂ := by
  have h1 : ⟪delta y, multiply χ (StandardForm.innerN ξ ξ') (delta y)⟫_ℂ =
      χ y (StandardForm.innerN ξ ξ') := by
    rw [inner_delta_left, multiply_apply, delta_apply_self, mul_one]
  refine h1.symm.trans ?_
  refine (congrArg (fun T : GroupL2 Y →L[ℂ] GroupL2 Y => ⟪delta y, T (delta y)⟫_ℂ)
    (StandardForm.rep_innerN ξ ξ')).trans ?_
  exact ContinuousLinearMap.adjoint_inner_right ξ.1 _ _

/-- The inner product of two products. -/
theorem inner_productVector (hj : ∀ w, c₁.right w = χ (j w)) (hR : IsFibreProduct j j' p q)
    (ξ ξ' : h.standard.boundedVectors X₁) (v v' : GroupL2 W') :
    ⟪productVector h c₁ hj hR ξ v, productVector h c₁ hj hR ξ' v'⟫_ℂ =
      ⟪v, multiply (fun w' => χ (j' w')) (StandardForm.innerN ξ ξ') v'⟫_ℂ := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (productVector h c₁ hj hR ξ v)
    (productVector h c₁ hj hR ξ' v')
  have h2 := lp.hasSum_inner (𝕜 := ℂ) v
    (multiply (fun w' => χ (j' w')) (StandardForm.innerN ξ ξ') v')
  have hf : ∀ w', HasSum (fun w : {w // j w = j' w'} =>
      ⟪productVector h c₁ hj hR ξ v (hR.equivSigma.symm ⟨w', w⟩),
        productVector h c₁ hj hR ξ' v' (hR.equivSigma.symm ⟨w', w⟩)⟫_ℂ)
      ⟪v w', multiply (fun w' => χ (j' w')) (StandardForm.innerN ξ ξ') v' w'⟫_ℂ := fun w' => by
    have h3 : ⟪v w', multiply (fun w' => χ (j' w')) (StandardForm.innerN ξ ξ') v' w'⟫_ℂ =
        ⟪ξ.1 (delta (j' w') : GroupL2 Y), ξ'.1 (delta (j' w') : GroupL2 Y)⟫_ℂ *
          ⟪v w', v' w'⟫_ℂ := by
      rw [multiply_apply, character_innerN, RCLike.inner_apply, RCLike.inner_apply]
      ring
    rw [h3]
    refine ((hasSum_inner_coefficient h c₁ hj ξ ξ' (j' w')).mul_right _).congr_fun fun w => ?_
    show ⟪coefficient h c₁ j ξ (p _) * v (q _), coefficient h c₁ j ξ' (p _) * v' (q _)⟫_ℂ = _
    rw [hR.fst_equivSigma_symm, hR.snd_equivSigma_symm, RCLike.inner_apply, RCLike.inner_apply,
      RCLike.inner_apply, map_mul]
    ring
  exact ((HasSum.sigma_of_hasSum h2 hf (hR.equivSigma.symm.summable_iff.2 h1.summable)).unique
    (hR.equivSigma.symm.hasSum_iff.2 h1)).symm

/-- The bounded vector that maps a point to a point of its fibre. -/
def pointVector (hj : ∀ w, c₁.right w = χ (j w)) (w : W) : h.standard.boundedVectors X₁ :=
  ⟨(c₁.unitary.symm.toContinuousLinearEquiv : GroupL2 W →L[ℂ] X₁.space) ∘L
    (InnerProductSpace.rankOne ℂ (delta w) (delta (j w) : GroupL2 Y)), fun n =>
    ContinuousLinearMap.ext fun v : GroupL2 Y => c₁.unitary.injective <| by
      show c₁.unitary (c₁.unitary.symm (⟪delta (j w), multiply χ n v⟫_ℂ • delta w)) =
        c₁.unitary ((X₁.right n).unop (c₁.unitary.symm (⟪delta (j w), v⟫_ℂ • delta w)))
      rw [c₁.right_apply, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply, map_smul, multiply_delta, hj, inner_delta_left,
        inner_delta_left, multiply_apply, smul_smul, mul_comm]⟩

/-- The coefficients of the bounded vector of a point. -/
theorem coefficient_pointVector (hj : ∀ w, c₁.right w = χ (j w)) (w u : W) :
    coefficient h c₁ j (pointVector h c₁ hj w) u = delta w u := by
  show c₁.unitary (c₁.unitary.symm (⟪delta (j w), delta (j u)⟫_ℂ • delta w)) u = _
  rw [LinearIsometryEquiv.apply_symm_apply, inner_delta_left]
  show delta (j u) (j w) * delta w u = _
  by_cases hu : u = w
  · rw [hu, delta_apply_self, delta_apply_self, mul_one]
  · rw [delta_apply_ne hu, mul_zero]

/-- **The relative tensor product over the functions on `Y`** is `ℓ²` of the fibre product. -/
def fibreProduct (hj : ∀ w, c₁.right w = χ (j w)) (hj' : ∀ w, c₂.left w = χ (j' w))
    (hR : IsFibreProduct j j' p q) : RelativeTensorProduct h.standard X₁ X₂ where
  toBimodule := diagonalBimodule (fun r => c₁.left (p r)) (fun r => c₂.right (q r))
    (fun _ => c₁.left_normal _) fun _ => c₂.right_normal _
  tmul ξ η := productVector h c₁ hj hR ξ (c₂.unitary η)
  inner_tmul ξ ξ' η η' := by
    refine (inner_productVector h c₁ hj hR ξ ξ' _ _).trans ?_
    rw [← c₂.unitary.inner_map_map, c₂.left_apply, show c₂.left = fun w => χ (j' w) from funext hj']
  dense_span := by
    refine Dense.mono (Submodule.span_mono (R := ℂ) (s := Set.range (delta : R → GroupL2 R)) ?_)
      dense_span_delta
    rintro _ ⟨r, rfl⟩
    refine ⟨(pointVector h c₁ hj (p r), c₂.unitary.symm (delta (q r))), lp.ext (funext fun s => ?_)⟩
    show coefficient h c₁ j (pointVector h c₁ hj (p r)) (p s) *
      c₂.unitary (c₂.unitary.symm (delta (q r))) (q s) = delta r s
    rw [coefficient_pointVector, LinearIsometryEquiv.apply_symm_apply]
    by_cases hs : s = r
    · rw [hs, delta_apply_self, delta_apply_self, delta_apply_self, mul_one]
    · rw [delta_apply_ne hs]
      by_cases hp : p s = p r
      · have hq : q s ≠ q r := fun hq => hs (hR.ext s r hp hq)
        rw [delta_apply_ne hq, mul_zero]
      · rw [delta_apply_ne hp, zero_mul]
  left_tmul x ξ ξ' η hξ := lp.ext (funext fun r => by
    show multiply _ x (productVector h c₁ hj hR ξ (c₂.unitary η)) r =
      c₁.unitary (ξ'.1 (delta (j (p r)) : GroupL2 Y)) (p r) * c₂.unitary η (q r)
    rw [multiply_apply, hξ]
    show _ * (coefficient h c₁ j ξ (p r) * _) = c₁.unitary (X₁.left x (ξ.1 _)) (p r) * _
    rw [c₁.left_apply, multiply_apply, mul_assoc]
    rfl)
  tmul_right z ξ η := lp.ext (funext fun r => by
    show multiply _ z (productVector h c₁ hj hR ξ (c₂.unitary η)) r =
      coefficient h c₁ j ξ (p r) * c₂.unitary ((X₂.right z).unop η) (q r)
    rw [multiply_apply, c₂.right_apply, multiply_apply, mul_left_comm]
    rfl)

end Product

end FurtherNotions.ConformalNets
