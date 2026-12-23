/-
Kuperberg's orientation-reversal move: the contraction of a framed code does not change when a
circle is run in the opposite direction.
-/
import Canon.Lemmas.Kuperberg.AntipodeIntegrals
import Canon.Lemmas.Kuperberg.TiltRotation

/-!
# The orientation-reversal move for the contraction of a framed code

In the proof that his invariant does not depend on the framed Heegaard diagram (Theorem 4.1),
Kuperberg treats the reversal of the orientation of a circle. For a lower circle with the total
rotation `θ` the tensor `e_θ Δ` is replaced by `e_{-θ} Δ^op` with a power of the antipode on
every leg, and the two are equal by Lemma 3.8.

In the numbers of a code: the circle with the twisted co-integral of index `m` (so
`θ = m - 1/2`) and the list `c` of crossings becomes the circle with the index `1 - m` and the
list `c.reverse`, and the exponent `n x` of the antipode at every crossing `x` of the circle
becomes `n x + (1 - 2 m) = n x - 2 θ`. The same holds for an upper circle with the twisted
integral of index `m`. This file proves that `Kuperberg.framedContraction` does not change.

The algebra: an odd power of the antipode reverses coproducts and products, the powers of the
tilt commute with it, and `S ^ (2 m - 1)` sends the twisted co-integral of index `m` to the one
of index `1 - m` and pulls the twisted integral of index `m` back to the one of index `1 - m`
(`Canon.Lemmas.Kuperberg.AntipodeIntegrals`).

## Main results

* `Kuperberg.antipodeEquiv_zpow_twistedCointegral`,
  `Kuperberg.twistedIntegral_antipodeEquiv_zpow`: Lemma 3.8 for the odd power `S ^ (2 m - 1)`.
* `Kuperberg.contraction_reverse_lower`, `Kuperberg.contraction_reverse_upper`: an
  anti-coalgebra endomorphism on the crossings of a lower circle, or an anti-algebra endomorphism
  on the crossings of an upper circle, can be moved to the circle, whose list is reversed.
* `Kuperberg.framedContraction_reverse_lower`, `Kuperberg.framedContraction_reverse_upper`: the
  orientation-reversal move on a lower and on an upper circle.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

namespace Kuperberg

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-! ### Even and odd powers of the antipode -/

/-- A vector which the square of the antipode multiplies by `q ≠ 0` is multiplied by `q ^ j` by
the power `S ^ (2 j)`, for every integer `j`. -/
theorem antipodeEquiv_zpow_two_mul_apply {v : H} {q : k} (hq : q ≠ 0)
    (hv : antipode k (antipode k v) = q • v) (j : ℤ) :
    (antipodeEquiv k H ^ (2 * j)) v = q ^ j • v := by
  have hinv : (antipodeEquiv k H)⁻¹ ((antipodeEquiv k H)⁻¹ v) = q⁻¹ • v := by
    have h1 : v = q⁻¹ • antipode k (antipode k v) := by
      rw [hv, smul_smul, inv_mul_cancel₀ hq, one_smul]
    conv_lhs => rw [h1]
    rw [map_smul, map_smul]
    simp
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show 2 * ((i : ℤ) + 1) = 2 * i + 1 + 1 by ring, zpow_add_one, zpow_add_one,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply, antipodeEquiv_apply, antipodeEquiv_apply, hv,
      map_smul, ih, smul_smul, zpow_add_one₀ hq, mul_comm]
  | pred i ih =>
    rw [show 2 * (-(i : ℤ) - 1) = 2 * (-i) - 1 - 1 by ring, zpow_sub_one, zpow_sub_one,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply, hinv, map_smul, ih, smul_smul,
      zpow_sub_one₀ hq, mul_comm]

/-- A linear form which the square of the antipode multiplies by `q ≠ 0` is multiplied by
`q ^ j` by the power `S ^ (2 j)`, for every integer `j`. -/
theorem apply_antipodeEquiv_zpow_two_mul {f : H →ₗ[k] k} {q : k} (hq : q ≠ 0)
    (hf : f ∘ₗ antipode k ∘ₗ antipode k = q • f) (j : ℤ) (x : H) :
    f ((antipodeEquiv k H ^ (2 * j)) x) = q ^ j * f x := by
  have hf' : ∀ y, f (antipode k (antipode k y)) = q * f y := fun y => LinearMap.congr_fun hf y
  have hinv : ∀ y, f ((antipodeEquiv k H)⁻¹ ((antipodeEquiv k H)⁻¹ y)) = q⁻¹ * f y := fun y => by
    have h := hf' ((antipodeEquiv k H)⁻¹ ((antipodeEquiv k H)⁻¹ y))
    rw [antipode_antipodeEquiv_inv_apply, antipode_antipodeEquiv_inv_apply] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  induction j using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    rw [show 2 * ((i : ℤ) + 1) = 2 * i + 1 + 1 by ring, zpow_add_one, zpow_add_one,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply, antipodeEquiv_apply, antipodeEquiv_apply, ih,
      hf', zpow_add_one₀ hq, mul_assoc]
  | pred i ih =>
    rw [show 2 * (-(i : ℤ) - 1) = 2 * (-i) - 1 - 1 by ring, zpow_sub_one, zpow_sub_one,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih, hinv, zpow_sub_one₀ hq, mul_assoc]

/-- Kuperberg's Lemma 3.8 in the form used for reversing a lower circle: the odd power
`S ^ (2 m - 1)` of the antipode sends the twisted co-integral of index `m` to the twisted
co-integral of index `1 - m`; in the source's indices, `S ^ (2 θ)` sends `e_θ` to `e_{-θ}`. -/
theorem antipodeEquiv_zpow_twistedCointegral (P : IntegralPair k H) (m : ℤ) :
    (antipodeEquiv k H ^ (2 * m - 1)) (twistedCointegral P m) = twistedCointegral P (1 - m) := by
  rw [show 2 * m - 1 = 2 * (m - 1) + 1 by ring, zpow_add_one, LinearEquiv.mul_apply,
    antipodeEquiv_apply, antipode_twistedCointegral, map_smul,
    antipodeEquiv_zpow_two_mul_apply (dualPhase_phaseElement_ne_zero P)
      (antipode_antipode_twistedCointegral P (1 - m)), smul_smul,
    ← zpow_add₀ (dualPhase_phaseElement_ne_zero P)]
  simp

/-- Kuperberg's Lemma 3.8 in the form used for reversing an upper circle: the twisted integral
of index `m` after the odd power `S ^ (2 m - 1)` of the antipode is the twisted integral of
index `1 - m`. -/
theorem twistedIntegral_antipodeEquiv_zpow (P : IntegralPair k H) (m : ℤ) (x : H) :
    twistedIntegral P m ((antipodeEquiv k H ^ (2 * m - 1)) x) = twistedIntegral P (1 - m) x := by
  rw [show 2 * m - 1 = 2 * (m - 1) + 1 by ring, zpow_add_one, LinearEquiv.mul_apply,
    antipodeEquiv_apply,
    apply_antipodeEquiv_zpow_two_mul (dualPhase_phaseElement_ne_zero P)
      (twistedIntegral_comp_antipode_antipode P m),
    show twistedIntegral P m (antipode k x) = (twistedIntegral P m ∘ₗ antipode k) x from rfl,
    twistedIntegral_comp_antipode, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
    ← zpow_add₀ (dualPhase_phaseElement_ne_zero P)]
  simp

/-- The counit is invariant under every integer power of the antipode. -/
theorem counit_antipodeEquiv_zpow (j : ℤ) (x : H) :
    counit (R := k) ((antipodeEquiv k H ^ j) x) = counit (R := k) x := by
  have hinv : ∀ y : H, counit (R := k) ((antipodeEquiv k H)⁻¹ y) = counit (R := k) y := fun y => by
    rw [← counit_antipode (R := k) ((antipodeEquiv k H)⁻¹ y), antipode_antipodeEquiv_inv_apply]
  induction j using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, LinearEquiv.mul_apply, ih, antipodeEquiv_apply, counit_antipode]
  | pred i ih => rw [zpow_sub_one, LinearEquiv.mul_apply, ih, hinv]

/-- The even powers of the antipode respect the convolution of linear forms. -/
theorem convMul_comp_antipodeEquiv_zpow_two_mul (j : ℤ) (f g : H →ₗ[k] k) :
    (toConv f * toConv g).ofConv ∘ₗ (antipodeEquiv k H ^ (2 * j)).toLinearMap =
      (toConv (f ∘ₗ (antipodeEquiv k H ^ (2 * j)).toLinearMap) *
        toConv (g ∘ₗ (antipodeEquiv k H ^ (2 * j)).toLinearMap)).ofConv := by
  induction j using Int.induction_on generalizing f g with
  | zero =>
    rw [mul_zero, zpow_zero]
    rfl
  | succ i ih =>
    have h : (antipodeEquiv k H ^ (2 * ((i : ℤ) + 1))).toLinearMap =
        (antipodeEquiv k H ^ (2 * (i : ℤ))).toLinearMap ∘ₗ (antipode k ∘ₗ antipode k) := by
      rw [show 2 * ((i : ℤ) + 1) = 2 * i + 1 + 1 by ring, zpow_add_one, zpow_add_one]
      rfl
    rw [h, ← LinearMap.comp_assoc, ih, convMul_comp_antipode_antipode]
    rfl
  | pred i ih =>
    have h : (antipodeEquiv k H ^ (2 * (-(i : ℤ) - 1))).toLinearMap =
        (antipodeEquiv k H ^ (2 * (-(i : ℤ)))).toLinearMap ∘ₗ
          ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap := by
      rw [show 2 * (-(i : ℤ) - 1) = 2 * (-i) - 1 - 1 by ring, zpow_sub_one, zpow_sub_one]
      rfl
    rw [h, ← LinearMap.comp_assoc, ih, convMul_comp_antipodeEquiv_inv_sq]
    rfl

/-- The odd powers of the antipode reverse the convolution of linear forms. -/
theorem convMul_comp_antipodeEquiv_zpow_odd (j : ℤ) (f g : H →ₗ[k] k) :
    (toConv f * toConv g).ofConv ∘ₗ (antipodeEquiv k H ^ (2 * j + 1)).toLinearMap =
      (toConv (g ∘ₗ (antipodeEquiv k H ^ (2 * j + 1)).toLinearMap) *
        toConv (f ∘ₗ (antipodeEquiv k H ^ (2 * j + 1)).toLinearMap)).ofConv := by
  have h : (antipodeEquiv k H ^ (2 * j + 1)).toLinearMap =
      (antipodeEquiv k H ^ (2 * j)).toLinearMap ∘ₗ antipode k := by
    rw [zpow_add_one]
    rfl
  rw [h, ← LinearMap.comp_assoc, convMul_comp_antipodeEquiv_zpow_two_mul, convMul_comp_antipode]
  rfl

/-- The even powers of the antipode are multiplicative. -/
theorem antipodeEquiv_zpow_two_mul_mul (j : ℤ) (x y : H) :
    (antipodeEquiv k H ^ (2 * j)) (x * y) =
      (antipodeEquiv k H ^ (2 * j)) x * (antipodeEquiv k H ^ (2 * j)) y := by
  induction j using Int.induction_on generalizing x y with
  | zero => simp
  | succ i ih =>
    rw [show 2 * ((i : ℤ) + 1) = 2 * i + 1 + 1 by ring, zpow_add_one, zpow_add_one]
    simp only [LinearEquiv.mul_apply, antipodeEquiv_apply]
    rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, ih]
  | pred i ih =>
    rw [show 2 * (-(i : ℤ) - 1) = 2 * (-i) - 1 - 1 by ring, zpow_sub_one, zpow_sub_one]
    have h := antipodeEquiv_inv_sq_mul (k := k) x y
    simp only [LinearEquiv.mul_apply] at h ⊢
    rw [h, ih]

/-- The odd powers of the antipode reverse products. -/
theorem antipodeEquiv_zpow_odd_mul (j : ℤ) (x y : H) :
    (antipodeEquiv k H ^ (2 * j + 1)) (x * y) =
      (antipodeEquiv k H ^ (2 * j + 1)) y * (antipodeEquiv k H ^ (2 * j + 1)) x := by
  rw [zpow_add_one]
  simp only [LinearEquiv.mul_apply, antipodeEquiv_apply]
  rw [HopfAlgebra.antipode_mul_antidistrib, antipodeEquiv_zpow_two_mul_mul]

/-- Every integer power of the antipode fixes `1`. -/
theorem antipodeEquiv_zpow_one (j : ℤ) : (antipodeEquiv k H ^ j) (1 : H) = 1 := by
  have hinv : (antipodeEquiv k H)⁻¹ (1 : H) = 1 := by
    apply (Hopf.antipode_bijective k H).1
    rw [antipode_antipodeEquiv_inv_apply, HopfAlgebra.antipode_one]
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, LinearEquiv.mul_apply, antipodeEquiv_apply, HopfAlgebra.antipode_one, ih]
  | pred i ih => rw [zpow_sub_one, LinearEquiv.mul_apply, hinv, ih]

/-- Raising the exponent of the antipode at a crossing by `j` composes the map of the crossing
with `S ^ j` on the right: the powers of the tilt commute with the antipode. -/
theorem crossingMap_add_left (P : IntegralPair k H) (n t j : ℤ) :
    crossingMap P (n + j) t = crossingMap P n t ∘ₗ (antipodeEquiv k H ^ j).toLinearMap := by
  ext x
  rw [crossingMap, zpow_add]
  show (antipodeEquiv k H ^ n) ((antipodeEquiv k H ^ j) (tiltPow P t x)) =
    (antipodeEquiv k H ^ n) (tiltPow P t ((antipodeEquiv k H ^ j) x))
  rw [apply_antipodeEquiv_zpow (tiltPow_antipode P t)]

/-- Raising the exponent of the antipode at a crossing by `j` composes the map of the crossing
with `S ^ j` on the left. -/
theorem crossingMap_add_left' (P : IntegralPair k H) (n t j : ℤ) :
    crossingMap P (n + j) t = (antipodeEquiv k H ^ j).toLinearMap ∘ₗ crossingMap P n t := by
  ext x
  rw [crossingMap, add_comm, zpow_add]
  rfl

section Contraction

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] [Module.Finite k H] in
/-- A linear endomorphism `σ` which reverses the convolution of linear forms and respects the
counit reverses ordered convolution products: `∏ (φ x ∘ σ) = (∏ φ x, in the opposite order) ∘ σ`. -/
theorem prod_map_toConv_comp_reverse {σ : H →ₗ[k] H}
    (hmul : ∀ f g : H →ₗ[k] k,
      (toConv f * toConv g).ofConv ∘ₗ σ = (toConv (g ∘ₗ σ) * toConv (f ∘ₗ σ)).ofConv)
    (hone : (counit : H →ₗ[k] k) ∘ₗ σ = counit) (φ : X → H →ₗ[k] k) (l : List X) :
    (l.map fun x => toConv (φ x ∘ₗ σ)).prod =
      toConv ((l.reverse.map fun x => toConv (φ x)).prod.ofConv ∘ₗ σ) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.reverse_nil, List.map_nil, List.prod_nil]
    show (1 : WithConv (H →ₗ[k] k)) = toConv ((Algebra.linearMap k k ∘ₗ counit) ∘ₗ σ)
    rw [LinearMap.comp_assoc, hone]
    rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ih,
      ← toConv_ofConv (l.reverse.map fun x => toConv (φ x)).prod, hmul, toConv_ofConv,
      toConv_ofConv]

omit [Fintype X] [DecidableEq X] [Module.Finite k H] in
/-- A linear endomorphism which reverses products and fixes `1` reverses ordered products. -/
theorem prod_map_apply_of_mul_reverse {σ : H →ₗ[k] H} (hmul : ∀ x y : H, σ (x * y) = σ y * σ x)
    (hone : σ 1 = 1) (h : X → H) (l : List X) :
    (l.map fun x => σ (h x)).prod = σ (l.reverse.map h).prod := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, List.reverse_nil, List.map_nil, List.prod_nil, hone]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ih, hmul]

omit [Module.Finite k H] in
/-- An anti-coalgebra endomorphism on the crossings of one lower circle can be moved to the
vector of that circle, whose list of crossings is then reversed: if `σ` reverses the convolution
of linear forms and respects the counit, then composing the maps of the crossings of the lower
circle `(v, c)` with `σ` gives the contraction with the lower circle `(σ v, c.reverse)`. -/
theorem contraction_reverse_lower (b : Module.Basis ι k H) (l₁ l₂ : List (H × List X)) (v : H)
    (c : List X) (upper : List ((H →ₗ[k] k) × List X)) (f : X → H →ₗ[k] H)
    (hl : ∀ x, ((l₁ ++ (v, c) :: l₂).map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) {σ : H →ₗ[k] H}
    (hmul : ∀ f g : H →ₗ[k] k,
      (toConv f * toConv g).ofConv ∘ₗ σ = (toConv (g ∘ₗ σ) * toConv (f ∘ₗ σ)).ofConv)
    (hone : (counit : H →ₗ[k] k) ∘ₗ σ = counit) :
    contraction b (l₁ ++ (v, c) :: l₂) upper (fun x => if x ∈ c then f x ∘ₗ σ else f x) =
      contraction b (l₁ ++ (σ v, c.reverse) :: l₂) upper f := by
  classical
  have hl' : ∀ x, ((l₁ ++ (σ v, c.reverse) :: l₂).map Prod.snd).flatten.count x = 1 := fun x => by
    have h := hl x
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.count_append, List.count_reverse] at h ⊢
    exact h
  have hdis : ∀ d ∈ l₁ ++ l₂, ∀ x ∈ d.2, x ∉ c := fun d hd x hx hxc => by
    have h := hl x
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.count_append] at h
    have h1 : 0 < c.count x := List.count_pos_iff.mpr hxc
    rcases List.mem_append.mp hd with hd | hd
    · have h2 : 0 < (l₁.map Prod.snd).flatten.count x :=
        List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨d.2, List.mem_map.mpr ⟨d, hd, rfl⟩, hx⟩)
      omega
    · have h2 : 0 < (l₂.map Prod.snd).flatten.count x :=
        List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨d.2, List.mem_map.mpr ⟨d, hd, rfl⟩, hx⟩)
      omega
  rw [contraction_eq_basisContraction b _ upper _ hl hu,
    contraction_eq_basisContraction b _ upper f hl' hu]
  set τx : X → H →ₗ[k] H := fun x => if x ∈ c then σ else LinearMap.id with hτx
  have hU : ⇑(upperForm upper hu fun x => if x ∈ c then f x ∘ₗ σ else f x) =
      fun h => upperForm upper hu f fun x => τx x (h x) := by
    funext h
    simp only [upperForm, circleForm_apply]
    congr 1
    refine List.map_congr_left fun d _ => ?_
    congr 2
    refine List.map_congr_left fun x _ => ?_
    simp only [hτx]
    split_ifs <;> rfl
  rw [hU, ← basisContraction_comp b (lowerForm _ hl) (upperForm upper hu f) τx]
  congr 1
  funext φ
  have hside : ∀ d ∈ l₁ ++ l₂,
      (d.2.map fun x => toConv (φ x ∘ₗ τx x)) = d.2.map fun x => toConv (φ x) := fun d hd =>
    List.map_congr_left fun y hy => by simp only [hτx, if_neg (hdis d hd y hy), LinearMap.comp_id]
  have hmid : (c.map fun x => toConv (φ x ∘ₗ τx x)) = c.map fun x => toConv (φ x ∘ₗ σ) :=
    List.map_congr_left fun y hy => by simp only [hτx, if_pos hy]
  simp only [lowerForm, circleForm_apply, List.map_append, List.map_cons, List.prod_append,
    List.prod_cons, LinearEquiv.coe_coe, WithConv.symm_linearEquiv_apply]
  congr 1
  · congr 1
    refine List.map_congr_left fun d hd => ?_
    rw [hside d (List.mem_append_left _ hd)]
  · congr 1
    · rw [hmid, prod_map_toConv_comp_reverse hmul hone]
      rfl
    · congr 1
      refine List.map_congr_left fun d hd => ?_
      rw [hside d (List.mem_append_right _ hd)]

omit [Module.Finite k H] in
/-- An anti-algebra endomorphism on the crossings of one upper circle can be moved to the
linear form of that circle, whose list of crossings is then reversed: if `σ` reverses products
and fixes `1`, then following the maps of the crossings of the upper circle `(φ, c)` by `σ`
gives the contraction with the upper circle `(φ ∘ σ, c.reverse)`. -/
theorem contraction_reverse_upper (b : Module.Basis ι k H) (lower : List (H × List X))
    (u₁ u₂ : List ((H →ₗ[k] k) × List X)) (φ : H →ₗ[k] k) (c : List X) (f : X → H →ₗ[k] H)
    (hu : ∀ x, ((u₁ ++ (φ, c) :: u₂).map Prod.snd).flatten.count x = 1) {σ : H →ₗ[k] H}
    (hmul : ∀ x y : H, σ (x * y) = σ y * σ x) (hone : σ 1 = 1) :
    contraction b lower (u₁ ++ (φ, c) :: u₂) (fun x => if x ∈ c then σ ∘ₗ f x else f x) =
      contraction b lower (u₁ ++ (φ ∘ₗ σ, c.reverse) :: u₂) f := by
  have hdis : ∀ d ∈ u₁ ++ u₂, ∀ x ∈ d.2, x ∉ c := fun d hd x hx hxc => by
    have h := hu x
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.count_append] at h
    have h1 : 0 < c.count x := List.count_pos_iff.mpr hxc
    rcases List.mem_append.mp hd with hd | hd
    · have h2 : 0 < (u₁.map Prod.snd).flatten.count x :=
        List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨d.2, List.mem_map.mpr ⟨d, hd, rfl⟩, hx⟩)
      omega
    · have h2 : 0 < (u₂.map Prod.snd).flatten.count x :=
        List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨d.2, List.mem_map.mpr ⟨d, hd, rfl⟩, hx⟩)
      omega
  unfold contraction
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have hside : ∀ d ∈ u₁ ++ u₂,
      (d.2.map fun x => (if x ∈ c then σ ∘ₗ f x else f x) (b (a x))) =
        d.2.map fun x => f x (b (a x)) := fun d hd =>
    List.map_congr_left fun y hy => by rw [if_neg (hdis d hd y hy)]
  have hmid : (c.map fun x => (if x ∈ c then σ ∘ₗ f x else f x) (b (a x))) =
      c.map fun x => σ (f x (b (a x))) :=
    List.map_congr_left fun y hy => by rw [if_pos hy]; rfl
  simp only [circleWeight, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  congr 1
  · congr 1
    refine List.map_congr_left fun d hd => ?_
    rw [hside d (List.mem_append_left _ hd)]
  · congr 1
    · rw [hmid, prod_map_apply_of_mul_reverse hmul hone]
      rfl
    · congr 1
      refine List.map_congr_left fun d hd => ?_
      rw [hside d (List.mem_append_right _ hd)]

/-- Kuperberg's orientation-reversal move on a lower circle (proof of Theorem 4.1): running a
lower circle with the twisted co-integral of index `m`, the source's `e_θ` with `θ = m - 1/2`,
in the opposite direction reverses the list of its crossings, replaces its co-integral by the
one of index `1 - m`, the source's `e_{-θ}`, and lowers the exponent of the antipode at each of
its crossings by `2 θ = 2 m - 1`. The contraction does not change, by Kuperberg's Lemma 3.8.
Every crossing is to occur exactly once on the lower and once on the upper circles. -/
theorem framedContraction_reverse_lower (b : Module.Basis ι k H) (P : IntegralPair k H)
    (l₁ l₂ : List (ℤ × List X)) (m : ℤ) (c : List X) (upper : List (ℤ × List X)) (n t : X → ℤ)
    (hl : ∀ x, ((l₁ ++ (m, c) :: l₂).map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) :
    framedContraction b P (l₁ ++ (1 - m, c.reverse) :: l₂) upper
        (fun x => if x ∈ c then n x + (1 - 2 * m) else n x) t =
      framedContraction b P (l₁ ++ (m, c) :: l₂) upper n t := by
  have he : 1 - 2 * m = 2 * (-m) + 1 := by ring
  rw [he]
  unfold framedContraction
  simp only [List.map_append, List.map_cons]
  have hσ : (antipodeEquiv k H ^ (2 * (-m) + 1)).toLinearMap (twistedCointegral P (1 - m)) =
      twistedCointegral P m := by
    have h := antipodeEquiv_zpow_twistedCointegral P (1 - m)
    rw [show 2 * (1 - m) - 1 = 2 * (-m) + 1 by ring, sub_sub_cancel] at h
    exact h
  have hf : (fun p => crossingMap P (if p ∈ c then n p + (2 * (-m) + 1) else n p) (t p)) =
      fun x => if x ∈ c.reverse then
        crossingMap P (n x) (t x) ∘ₗ (antipodeEquiv k H ^ (2 * (-m) + 1)).toLinearMap
      else crossingMap P (n x) (t x) := by
    funext x
    by_cases hx : x ∈ c
    · rw [if_pos hx, if_pos (List.mem_reverse.mpr hx)]
      exact crossingMap_add_left P _ _ _
    · rw [if_neg hx, if_neg (fun h => hx (List.mem_reverse.mp h))]
  have hl' : ∀ x, ((l₁.map (fun c => (twistedCointegral P c.1, c.2)) ++
      (twistedCointegral P (1 - m), c.reverse) ::
        l₂.map fun c => (twistedCointegral P c.1, c.2)).map Prod.snd).flatten.count x =
      1 := fun x => by
    have h := hl x
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.count_append, List.count_reverse, count_flatten_map_snd_map] at h ⊢
    exact h
  have hu' : ∀ x, ((upper.map fun c => (twistedIntegral P c.1, c.2)).map
      Prod.snd).flatten.count x = 1 := fun x => by
    rw [List.map_map]
    exact hu x
  rw [hf, contraction_reverse_lower b _ _ _ c.reverse _ (fun x => crossingMap P (n x) (t x)) hl' hu'
    (convMul_comp_antipodeEquiv_zpow_odd (-m))
    (LinearMap.ext fun x => counit_antipodeEquiv_zpow _ x), List.reverse_reverse, hσ]

/-- Kuperberg's orientation-reversal move on an upper circle (proof of Theorem 4.1): running an
upper circle with the twisted integral of index `m` in the opposite direction reverses the list
of its crossings, replaces its integral by the one of index `1 - m`, and lowers the exponent of
the antipode at each of its crossings by `2 m - 1`. The contraction does not change, by
Kuperberg's Lemma 3.8. Every crossing is to occur exactly once on the upper circles. -/
theorem framedContraction_reverse_upper (b : Module.Basis ι k H) (P : IntegralPair k H)
    (lower u₁ u₂ : List (ℤ × List X)) (m : ℤ) (c : List X) (n t : X → ℤ)
    (hu : ∀ x, ((u₁ ++ (m, c) :: u₂).map Prod.snd).flatten.count x = 1) :
    framedContraction b P lower (u₁ ++ (1 - m, c.reverse) :: u₂)
        (fun x => if x ∈ c then n x + (1 - 2 * m) else n x) t =
      framedContraction b P lower (u₁ ++ (m, c) :: u₂) n t := by
  have he : 1 - 2 * m = 2 * (-m) + 1 := by ring
  rw [he]
  unfold framedContraction
  simp only [List.map_append, List.map_cons]
  have hφ : twistedIntegral P (1 - m) ∘ₗ (antipodeEquiv k H ^ (2 * (-m) + 1)).toLinearMap =
      twistedIntegral P m := by
    ext x
    have h := twistedIntegral_antipodeEquiv_zpow P (1 - m) x
    rw [show 2 * (1 - m) - 1 = 2 * (-m) + 1 by ring, sub_sub_cancel] at h
    exact h
  have hf : (fun p => crossingMap P (if p ∈ c then n p + (2 * (-m) + 1) else n p) (t p)) =
      fun x => if x ∈ c.reverse then
        (antipodeEquiv k H ^ (2 * (-m) + 1)).toLinearMap ∘ₗ crossingMap P (n x) (t x)
      else crossingMap P (n x) (t x) := by
    funext x
    by_cases hx : x ∈ c
    · rw [if_pos hx, if_pos (List.mem_reverse.mpr hx)]
      exact crossingMap_add_left' P _ _ _
    · rw [if_neg hx, if_neg (fun h => hx (List.mem_reverse.mp h))]
  have hu' : ∀ x, ((u₁.map (fun c => (twistedIntegral P c.1, c.2)) ++
      (twistedIntegral P (1 - m), c.reverse) ::
        u₂.map fun c => (twistedIntegral P c.1, c.2)).map Prod.snd).flatten.count x = 1 :=
    fun x => by
      have h := hu x
      simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        List.count_append, List.count_reverse, List.map_map] at h ⊢
      exact h
  rw [hf, contraction_reverse_upper b _ _ _ (twistedIntegral P (1 - m)) c.reverse
    (fun x => crossingMap P (n x) (t x)) hu' (antipodeEquiv_zpow_odd_mul (-m))
    (antipodeEquiv_zpow_one _), List.reverse_reverse, hφ]

end Contraction

end Kuperberg
