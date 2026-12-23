/-
The parallels of the tubes of the trefoil in the 3-sphere are not null-homotopic in the complement
of the knot.
-/
import Canon.Lemmas.Knot.TorusKnotGroup
import Canon.Lemmas.Knot.TorusKnotWinding
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The longitude of the trefoil is not null-homotopic

For the trefoil `T(2, 3)` in the 3-sphere and its tubes `Knot.TorusKnotTube.tube 2 3 h k`, which
twist `k` times relative to the Clifford torus, the parallel of the tube is never null-homotopic
in the complement of the knot.  For `k = -6` the parallel is the preferred longitude of the
trefoil: it is null-homologous in the complement (`Canon.Lemmas.Knot.TorusKnotFraming`), but not
null-homotopic.

The proof is a computation in the group of the trefoil.

* By `Canon.Lemmas.Knot.TorusKnotGroupModel` the fundamental group of the complement is
  `⟨x, y | x² = y³⟩`, where `x` and `y` generate the fundamental groups of the two pieces of the
  complement.  Carried to the base point of the tubes along a path inside the Clifford torus, the
  isomorphism reads a loop of the first piece as `x ^ j` and a loop of the second piece as
  `y ^ j`, with `j` the number of turns of the direction of the second, respectively the first,
  complex coordinate (`Knot.TorusKnotTube.exists_mulEquiv_presentedGroup_two_three`).  The
  parallel of the untwisted tube is a curve on the Clifford torus next to the knot, along which
  the second coordinate turns twice: its class is `x²`.
* The matrices `X = (0, -1; 1, 0)` and `Y = (0, -1; 1, 1)` of `SL₂(𝔽₃)` satisfy `X² = Y³ = -1`,
  so the group of the trefoil maps to `SL₂(𝔽₃)` with `x² ↦ -1`.  The group `SL₂(𝔽₃)` has a
  homomorphism `χ` onto `ℤ/3` with `χ Y ≠ 0`, and `χ g = 0` whenever `g⁶ = -1`.
* The class of the parallel of the tube with `k` twists is `ℓ μᵏ`, with `ℓ` the class of the
  untwisted parallel and `μ` the class of the meridian.  If it were trivial, then `k = -6` by the
  winding number, so `μ⁶ = ℓ` would go to `-1` in `SL₂(𝔽₃)` and `χ` would vanish on the image of
  `μ`.  But `μ` generates the first homology of the complement
  (`Knot.Tube.zpowers_abelianization_meridian`), so `χ` would vanish on the whole image of the
  group, which contains `Y`.

## Main results

* `Knot.TorusKnotTube.complementHomeomorph`: the complement of the image of a torus knot, in
  complex coordinates.
* `Knot.TorusKnotTube.exists_mulEquiv_presentedGroup_two_three`: an isomorphism of the group of
  the trefoil, at the base point of the tubes, with `⟨x, y | x² = y³⟩` that sends the loops of the
  two pieces of the complement to the powers of `x` and of `y` given by their winding numbers.
* `Knot.TorusKnotTube.exists_mulEquiv_presentedGroup_parallel_two_three`: the untwisted parallel
  goes to `x²`.
* `Knot.TrefoilLongitude.map_transport_eq_zpow`: reading the loops of a piece of a union through
  an isomorphism of its fundamental group with the integers.
* `Knot.TrefoilLongitude.cubicChar`: the homomorphism of `SL₂(𝔽₃)` onto `ℤ/3`.
* `Knot.TrefoilLongitude.mul_zpow_ne_one`: the algebraic core of the argument.
* `Knot.TorusKnotTube.fromPath_parallel_two_three_ne_one`,
  `Knot.TorusKnotTube.not_homotopic_parallel_two_three`: no parallel of a tube
  `Knot.TorusKnotTube.tube 2 3 h k` of the trefoil is null-homotopic in the complement of the
  knot.
-/

open scoped Manifold ContDiff
open Metric Real unitInterval

noncomputable section

/-- The winding number along a map to the circle is unchanged when a class is carried to another
base point along a path. -/
theorem FundamentalGroup.windingHom_fundamentalGroupMulEquivOfPath {X : Type*}
    [TopologicalSpace X] (d : C(X, Circle)) {x y : X} (p : Path x y)
    (g : FundamentalGroup X x) :
    windingHom d y (fundamentalGroupMulEquivOfPath p g) = windingHom d x g := by
  show Circle.fundamentalGroupEquiv (d y) (map d y (fundamentalGroupMulEquivOfPath p g)) =
    Circle.fundamentalGroupEquiv (d x) (map d x g)
  rw [map_fundamentalGroupMulEquivOfPath, Circle.fundamentalGroupEquiv_transport]

namespace Knot.TrefoilLongitude

open Matrix

/-- The value at the matrix `(a, b; c, d)` of the homomorphism of `SL₂(𝔽₃)` onto `ℤ/3`:
`(1 - c²) b d + c (a + d)`. -/
def cubicCharFun (a b c d : ZMod 3) : ZMod 3 := (1 - c ^ 2) * b * d + c * (a + d)

/-- The function `cubicCharFun` is additive on products of matrices of determinant one. -/
theorem cubicCharFun_mul : ∀ a b c d a' b' c' d' : ZMod 3, a * d - b * c = 1 →
    a' * d' - b' * c' = 1 →
    cubicCharFun (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') =
      cubicCharFun a b c d + cubicCharFun a' b' c' d' := by
  -- the matrices of determinant one, and the check for two of them in the natural numbers
  let r := List.range 3
  let L := (r ×ˢ r ×ˢ r ×ˢ r).filter fun x => (x.1 * x.2.2.2 + 2 * x.2.1 * x.2.2.1) % 3 == 1
  have h : (L.all fun x => L.all fun y =>
      ((1 + 2 * (x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1) ^ 2) * (x.1 * y.2.1 + x.2.1 * y.2.2.2) *
        (x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2) + (x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1) *
          (x.1 * y.1 + x.2.1 * y.2.2.1 + (x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2))) % 3 ==
        ((1 + 2 * x.2.2.1 ^ 2) * x.2.1 * x.2.2.2 + x.2.2.1 * (x.1 + x.2.2.2) +
          ((1 + 2 * y.2.2.1 ^ 2) * y.2.1 * y.2.2.2 + y.2.2.1 * (y.1 + y.2.2.2))) % 3) = true := by
    decide +kernel
  have h0 : (3 : ZMod 3) = 0 := rfl
  have hL {a b c d : ZMod 3} (h1 : a * d - b * c = 1) : (a.val, b.val, c.val, d.val) ∈ L := by
    refine List.mem_filter.2 ⟨by simp [r, ZMod.val_lt], beq_iff_eq.2 ?_⟩
    refine (ZMod.natCast_eq_natCast_iff' _ 1 3).1 ?_
    push_cast [ZMod.natCast_zmod_val]
    linear_combination h1 + b * c * h0
  intro a b c d a' b' c' d' h1 h2
  have h3 := (ZMod.natCast_eq_natCast_iff' _ _ 3).2
    (eq_of_beq (List.all_eq_true.1 (List.all_eq_true.1 h _ (hL h1)) _ (hL h2)))
  push_cast [ZMod.natCast_zmod_val] at h3
  rw [cubicCharFun, cubicCharFun, cubicCharFun]
  have h4 (x : ZMod 3) : 1 - x = 1 + 2 * x := by linear_combination -x * h0
  rw [h4, h4, h4]
  exact h3

/-- The function `cubicCharFun` vanishes on the matrices of determinant one whose sixth power is
`-1`. -/
theorem cubicCharFun_eq_zero_of_pow_six : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    !![a, b; c, d] ^ 6 = -1 → cubicCharFun a b c d = 0 := by
  decide +kernel

/-- The homomorphism of `SL₂(𝔽₃)` onto `ℤ/3`, whose kernel is the quaternion subgroup:
`(a, b; c, d) ↦ (1 - c²) b d + c (a + d)`. -/
def cubicChar : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) →* Multiplicative (ZMod 3) where
  toFun g := Multiplicative.ofAdd (cubicCharFun (g 0 0) (g 0 1) (g 1 0) (g 1 1))
  map_one' := by decide +kernel
  map_mul' g h := by
    have hg := g.det_coe
    have hh := h.det_coe
    rw [Matrix.det_fin_two] at hg hh
    rw [← ofAdd_add, ← cubicCharFun_mul _ _ _ _ _ _ _ _ hg hh]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix `(0, -1; 1, 0)` of `SL₂(𝔽₃)`, of order four. -/
def genX : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨!![0, -1; 1, 0], by decide +kernel⟩

/-- The matrix `(0, -1; 1, 1)` of `SL₂(𝔽₃)`, of order six. -/
def genY : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨!![0, -1; 1, 1], by decide +kernel⟩

/-- The square of the matrix `(0, -1; 1, 0)` is `-1`. -/
theorem genX_sq : genX ^ 2 = -1 := by decide +kernel

/-- The homomorphism onto `ℤ/3` does not vanish at the matrix `(0, -1; 1, 1)`. -/
theorem cubicChar_genY : cubicChar genY ≠ 1 := by decide +kernel

/-- The homomorphism onto `ℤ/3` vanishes at every element of `SL₂(𝔽₃)` whose sixth power is
`-1`: such an element has order four and lies in the quaternion subgroup. -/
theorem cubicChar_eq_one_of_pow_six (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))
    (h : g ^ 6 = -1) : cubicChar g = 1 := by
  have hg := g.det_coe
  rw [Matrix.det_fin_two] at hg
  have h' : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 6 = -1 := by
    have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) =>
      (x : Matrix (Fin 2) (Fin 2) (ZMod 3))) h
    simpa using this
  rw [Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) (ZMod 3))] at h'
  have := cubicCharFun_eq_zero_of_pow_six _ _ _ _ hg h'
  show Multiplicative.ofAdd _ = 1
  rw [this]
  rfl

/-- The homomorphism of the group `⟨x, y | x² = y³⟩` to `SL₂(𝔽₃)` that sends `x` to
`(0, -1; 1, 0)` and `y` to `(0, -1; 1, 1)`. -/
def toSL : PresentedGroup {FreeGroup.zpowRelator 2 3} →*
    Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  PresentedGroup.toGroup (f := ![genX, genY]) (by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    rw [FreeGroup.zpowRelator, map_mul, map_inv, map_zpow, map_zpow, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    decide +kernel)

/-- The homomorphism to `SL₂(𝔽₃)` sends the generator `x` to `(0, -1; 1, 0)`. -/
theorem toSL_of_zero : toSL (PresentedGroup.of 0) = genX := by
  simp [toSL]

/-- The homomorphism to `SL₂(𝔽₃)` sends the generator `y` to `(0, -1; 1, 1)`. -/
theorem toSL_of_one : toSL (PresentedGroup.of 1) = genY := by
  simp [toSL]

/-- **The algebraic core.**  Let `G` be a group isomorphic to `⟨x, y | x² = y³⟩`, let `L` be the
element that corresponds to `x²`, and let `M` be an element whose class generates the
abelianisation of `G`.  If a homomorphism of `G` to the integers sends `L` to `6` and `M` to `1`,
then no product `L * M ^ k` is trivial.  (For the group of the trefoil, `L` is the parallel of
the tube along the Clifford torus and `M` is the meridian.) -/
theorem mul_zpow_ne_one {G : Type*} [Group G]
    (Θ : G ≃* PresentedGroup {FreeGroup.zpowRelator 2 3}) {L M : G}
    (hL : Θ L = PresentedGroup.of 0 ^ 2)
    (hM : Subgroup.zpowers (Abelianization.of M) = ⊤)
    (φ : G →* Multiplicative ℤ) (hφL : φ L = Multiplicative.ofAdd 6)
    (hφM : φ M = Multiplicative.ofAdd 1) (k : ℤ) : L * M ^ k ≠ 1 := by
  intro h
  have hk : k = -6 := by
    have h1 := congrArg (fun g => Multiplicative.toAdd (φ g)) h
    simp only [map_mul, map_zpow, hφL, hφM, toAdd_mul, toAdd_zpow, toAdd_ofAdd, map_one,
      toAdd_one, smul_eq_mul, mul_one] at h1
    omega
  subst hk
  have hLM : L = M ^ 6 := by
    rw [zpow_neg, mul_inv_eq_one] at h
    exact_mod_cast h
  have hΨL : toSL (Θ L) = -1 := by
    rw [hL, map_pow, toSL_of_zero, genX_sq]
  have hΨM : toSL (Θ M) ^ 6 = -1 := by rw [← map_pow, ← map_pow, ← hLM, hΨL]
  have h1 : (cubicChar.comp (toSL.comp Θ.toMonoidHom)) M = 1 :=
    cubicChar_eq_one_of_pow_six _ hΨM
  have h2 : cubicChar.comp (toSL.comp Θ.toMonoidHom) ≠ 1 := by
    intro h3
    have h4 := DFunLike.congr_fun h3 (Θ.symm (PresentedGroup.of 1))
    have h5 : cubicChar (toSL (Θ (Θ.symm (PresentedGroup.of 1)))) = 1 := h4
    rw [MulEquiv.apply_symm_apply, toSL_of_one] at h5
    exact cubicChar_genY h5
  exact Abelianization.map_ne_one_of_zpowers_eq_top hM _ h2 h1

/-- If an isomorphism `E` of a group with the integers sends `a` to `j`, then a homomorphism `f`
followed by an isomorphism `Φ` sends `a` to the `j`-th power of the image of the generator
`E⁻¹ 1`. -/
theorem map_map_eq_zpow {G H K : Type*} [Group G] [Group H] [Group K]
    (E : G ≃* Multiplicative ℤ) (f : G →* H) (Φ : H ≃* K) {a : G} {c : K} {j : ℤ}
    (hE : E a = Multiplicative.ofAdd j)
    (hΦ : Φ (f (E.symm (Multiplicative.ofAdd 1))) = c) : Φ (f a) = c ^ j := by
  have ha : a = E.symm (Multiplicative.ofAdd 1) ^ j := by
    rw [← map_zpow, MulEquiv.eq_symm_apply, hE, ← ofAdd_zsmul]
    simp
  rw [ha, map_zpow, map_zpow, hΦ]

/-- **Reading the loops of a piece.**  Let `A` be a subset of `W` whose fundamental group at
`w₀` is identified with the integers by the winding number along a map `d` to the circle, and let
`Φ` be an isomorphism from the fundamental group of `W` at `w₀` that sends the generator of the
group of `A` to `k₀`.  Then, for a loop `c` of `W` that stays in `A` and is based at a point `y`
joined to `w₀` by a path `δ` in `A`, the isomorphism `Φ` sends the class of `c`, carried to `w₀`
along `δ`, to `k₀ ^ j`, where `j` is the winding number of `c` along `d`, read from a continuous
angle `Γ`. -/
theorem map_transport_eq_zpow {P : Type*} [TopologicalSpace P] {A W : Set P} (hAW : A ⊆ W)
    {K : Type*} [Group K] {y w₀ : ↥W} (hw₀ : (w₀ : P) ∈ A)
    (δ : Path y w₀) (hδ : ∀ r, (δ r : P) ∈ A) (d : C(↥A, Circle))
    (E : FundamentalGroup ↥A ⟨w₀, hw₀⟩ ≃* Multiplicative ℤ)
    (hE : ∀ g, E g = FundamentalGroup.windingHom d ⟨w₀, hw₀⟩ g)
    (Φ : FundamentalGroup ↥W w₀ ≃* K) {k₀ : K}
    (hΦ : Φ (FundamentalGroup.map (ContinuousMap.inclusion hAW) ⟨w₀, hw₀⟩
      (E.symm (Multiplicative.ofAdd 1))) = k₀)
    (c : Path y y) (hc : ∀ s, (c s : P) ∈ A) (Γ : C(I, ℝ)) (j : ℤ)
    (hΓ : ∀ s, Circle.exp (Γ s) = d ⟨c s, hc s⟩) (hj : Γ 1 = Γ 0 + j * (2 * π)) :
    Φ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))) = k₀ ^ j := by
  have hy : (y : P) ∈ A := by
    have := hδ 0
    rwa [δ.source] at this
  let cA : Path (⟨y, hy⟩ : ↥A) ⟨y, hy⟩ :=
    { toFun := fun s => ⟨c s, hc s⟩
      continuous_toFun := (continuous_subtype_val.comp c.continuous).subtype_mk _
      source' := Subtype.ext (show ((c 0 : ↥W) : P) = (y : P) by rw [c.source])
      target' := Subtype.ext (show ((c 1 : ↥W) : P) = (y : P) by rw [c.target]) }
  let δA : Path (⟨y, hy⟩ : ↥A) ⟨w₀, hw₀⟩ :=
    { toFun := fun r => ⟨δ r, hδ r⟩
      continuous_toFun := (continuous_subtype_val.comp δ.continuous).subtype_mk _
      source' := Subtype.ext (show ((δ 0 : ↥W) : P) = (y : P) by rw [δ.source])
      target' := Subtype.ext (show ((δ 1 : ↥W) : P) = (w₀ : P) by rw [δ.target]) }
  have h1 : FundamentalGroup.map (ContinuousMap.inclusion hAW) ⟨w₀, hw₀⟩
      (FundamentalGroup.fundamentalGroupMulEquivOfPath δA
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cA))) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) := by
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    rfl
  have h2 : E (FundamentalGroup.fundamentalGroupMulEquivOfPath δA
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cA))) = Multiplicative.ofAdd j := by
    rw [hE, FundamentalGroup.windingHom_fundamentalGroupMulEquivOfPath,
      FundamentalGroup.windingHom_mk_eq d cA Γ hΓ j hj]
  rw [← h1]
  exact map_map_eq_zpow E _ Φ h2 hΦ

open TorusComplement TorusKnotTube

/-- The angles of the curves that slide the parallel of the untwisted tube of the trefoil, inside
the Clifford torus, to the curve half-way around the knot: at the time `r` the curve is
`s ↦ (e^{i(6πs - 2c)}, e^{i(4πs + 3c)}) / √2` with `13 c = 13 (1 - r) c₀ + r π`, where
`c₀ = ε / √2` is the displacement of the parallel of the tube. -/
def slideAngle (r s : ℝ) : ℝ × ℝ :=
  (3 * (2 * π * s) - 2 * ((1 - r) * (eps 2 3 / √2)) + r * π,
    2 * (2 * π * s) + 3 * ((1 - r) * (eps 2 3 / √2)) + r * π)

/-- The sliding curves stay off the trefoil: their points lie in both pieces of the complement. -/
theorem slide_mem (r : I) (s : ℝ) :
    pt (√2)⁻¹ (√2)⁻¹ (slideAngle r s).1 (slideAngle r s).2 ∈ pieceU 2 3 ∩ pieceV 2 3 := by
  have h2 : (0 : ℝ) < (√2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 two_pos)
  have hs2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hc0 : 0 < eps 2 3 / √2 := div_pos (eps_pos 2 3) (by positivity)
  have hc1 : eps 2 3 / √2 ≤ 1 / 28 := by
    have : eps 2 3 = 1 / 28 := by unfold eps; norm_num
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  refine pt_mem_inter h2 h2 ?_ ?_
  · rw [inv_pow, Real.sq_sqrt two_pos.le]
    norm_num
  · rw [Ne, Circle.exp_eq_exp]
    rintro ⟨k, hk⟩
    unfold slideAngle at hk
    simp only [Int.cast_ofNat] at hk
    have hr0 := r.2.1
    have hr1 := r.2.2
    have hpi := Real.two_le_pi
    have key : (k : ℝ) * (2 * π) = -(13 * ((1 - (r : ℝ)) * (eps 2 3 / √2)) + r * π) := by
      linarith
    have hpos : 0 < 13 * ((1 - (r : ℝ)) * (eps 2 3 / √2)) + r * π := by
      rcases eq_or_lt_of_le hr0 with h0 | h0
      · rw [← h0]
        nlinarith
      · have : 0 ≤ 13 * ((1 - (r : ℝ)) * (eps 2 3 / √2)) := by
          have := mul_nonneg (sub_nonneg.2 hr1) hc0.le
          linarith
        nlinarith
    have hlt : 13 * ((1 - (r : ℝ)) * (eps 2 3 / √2)) + r * π < 2 * π := by
      have h1 : (1 - (r : ℝ)) * (eps 2 3 / √2) ≤ 1 * (1 / 28) :=
        mul_le_mul (by linarith) hc1 hc0.le (by norm_num)
      nlinarith
    have hk1 : (-1 : ℝ) < k := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hk2 : (k : ℝ) < 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hk1' : (-1 : ℤ) < k := by exact_mod_cast hk1
    have hk2' : k < 0 := by exact_mod_cast hk2
    omega

/-- The family of closed curves of the complement of the trefoil, in complex coordinates, that
slides the parallel of the untwisted tube inside the Clifford torus to the curve half-way around
the knot. -/
def slide : C(I × I, ↥(pieceU 2 3 ∪ pieceV 2 3)) where
  toFun x := ⟨pt (√2)⁻¹ (√2)⁻¹ (slideAngle x.1 x.2).1 (slideAngle x.1 x.2).2,
    Or.inl (slide_mem x.1 x.2).1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pt.comp (continuous_const.prodMk (continuous_const.prodMk (by
      fun_prop)))

end Knot.TrefoilLongitude

namespace Knot

open TorusComplement

/-- The complex coordinates of the point `(r₁ e^{iθ}, r₂ e^{iψ})` of `ℝ⁴ = ℂ²`. -/
theorem complexCoordinates_torusPoint (r₁ r₂ θ ψ : ℝ) :
    complexCoordinates (torusPoint r₁ r₂ θ ψ) = pt r₁ r₂ θ ψ := by
  unfold complexCoordinates pt
  refine Prod.ext ?_ ?_
  · apply Complex.ext
    · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  · apply Complex.ext
    · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

namespace TorusKnotTube

open TrefoilLongitude

/-- The complement of the image of the torus knot `T(p, q)` in the 3-sphere is homeomorphic,
through the complex coordinates, to the union of the two pieces of
`Canon.Lemmas.Knot.TorusKnotGroupModel`. -/
def complementHomeomorph (p q : ℤ) (h : Int.gcd p q = 1) :
    ↥(Set.range (torusKnot p q h 0))ᶜ ≃ₜ ↥(pieceU p q ∪ pieceV p q) :=
  (Homeomorph.setCongr (by
    ext x
    show x ∉ Set.range (torusKnot p q h 0) ↔ x ∈ (torusKnot p q h).complement
    rw [Link.mem_complement]
    constructor
    · intro hx i t ht
      exact hx ⟨t, by rw [← ht, Subsingleton.elim i 0]⟩
    · rintro hx ⟨t, ht⟩
      exact hx 0 t ht)).trans (torusKnotComplementHomeomorph p q h)

/-- The homeomorphism of the complement of a torus knot onto the union of the two pieces sends a
point to its complex coordinates. -/
theorem coe_complementHomeomorph (p q : ℤ) (h : Int.gcd p q = 1)
    (x : ↥(Set.range (torusKnot p q h 0))ᶜ) :
    ((complementHomeomorph p q h x : ↥(pieceU p q ∪ pieceV p q)) : ℂ × ℂ) =
      complexCoordinates ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) := rfl

/-- The complex coordinates of the points of the parallel of the untwisted tube of the trefoil:
the first of the sliding curves. -/
theorem complexCoordinates_tubeFun_zero_one (t : ℝ) :
    complexCoordinates (tubeFun 2 3 0 (2 * π * t, 1)) =
      pt (√2)⁻¹ (√2)⁻¹ (slideAngle 0 t).1 (slideAngle 0 t).2 := by
  rw [tubeFun, bend_zero_one, complexCoordinates_torusPoint]
  have h3 : cos (π / 4) = (√2)⁻¹ := by
    rw [Real.cos_pi_div_four, inv_eq_one_div, div_eq_div_iff (by norm_num) (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h4 : sin (π / 4) = (√2)⁻¹ := by
    rw [Real.sin_pi_div_four, inv_eq_one_div, div_eq_div_iff (by norm_num) (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  simp only [Complex.ofReal_im, Complex.ofReal_re, sub_zero, h3, h4, slideAngle]
  congr 1 <;> push_cast <;> ring

/-- **The group of the trefoil, with its generators.**  Let `x` be the base point `T (0, 1)` of
the tubes of the trefoil `T(2, 3)` in the 3-sphere, a point of the Clifford torus off the knot.
The fundamental group of the complement of the trefoil at `x` is isomorphic to
`⟨x, y | x² = y³⟩` by an isomorphism that reads the loops of the two pieces of
`Canon.Lemmas.Knot.TorusKnotGroupModel` by their winding numbers: a loop `c` at `x` that stays in
the first piece `|a|² < 1/2 or dir a ^ 2 ≠ dir c ^ 3` goes to `x ^ j`, where `j` is the number of
turns of the direction of the second complex coordinate along `c`, and a loop that stays in the
second piece goes to `y ^ j`, where `j` is the number of turns of the direction of the first
complex coordinate.  The numbers of turns are read from a continuous angle `Γ`. -/
theorem exists_mulEquiv_presentedGroup_two_three (h : Int.gcd 2 3 = 1)
    {x : ↥(Set.range (torusKnot 2 3 h 0))ᶜ}
    (hx : ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (0, 1)) :
    ∃ Θ : FundamentalGroup ↥(Set.range (torusKnot 2 3 h 0))ᶜ x ≃*
        PresentedGroup {FreeGroup.zpowRelator 2 3},
      (∀ (c : Path x x) (Γ : C(I, ℝ)) (j : ℤ),
        (∀ s, complexCoordinates ((c s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) ∈ pieceU 2 3) →
        (∀ s, dir (complexCoordinates ((c s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4))).2 = (Circle.exp (Γ s) : ℂ)) →
        Γ 1 = Γ 0 + j * (2 * π) →
        Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) =
          PresentedGroup.of 0 ^ j) ∧
      (∀ (c : Path x x) (Γ : C(I, ℝ)) (j : ℤ),
        (∀ s, complexCoordinates ((c s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) ∈ pieceV 2 3) →
        (∀ s, dir (complexCoordinates ((c s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4))).1 = (Circle.exp (Γ s) : ℂ)) →
        Γ 1 = Γ 0 + j * (2 * π) →
        Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) =
          PresentedGroup.of 1 ^ j) := by
  have huw : (-1 : ℤ) * 2 + 1 * 3 = 1 := by norm_num
  obtain ⟨Φ, hΦ0, hΦ1⟩ := exists_mulEquiv_presentedGroup_of_eq_one huw
  set e := complementHomeomorph 2 3 h with he
  -- the path from the base point to the base point of the model, inside the Clifford torus
  have hs0 : slide (0, 0) = e x := by
    apply Subtype.ext
    rw [he, coe_complementHomeomorph, hx]
    have h0 := complexCoordinates_tubeFun_zero_one 0
    rw [mul_zero] at h0
    rw [h0]
    rfl
  have hs1 : slide (1, 0) = (⟨loopFun 2 3 (-1) 1 0, Or.inl (loopFun_mem huw 0).1⟩ :
      ↥(pieceU 2 3 ∪ pieceV 2 3)) := by
    apply Subtype.ext
    show pt _ _ (slideAngle ((1 : I) : ℝ) ((0 : I) : ℝ)).1
      (slideAngle ((1 : I) : ℝ) ((0 : I) : ℝ)).2 = loopFun 2 3 (-1) 1 0
    unfold loopFun pt slideAngle
    have e1 : Circle.exp (3 * (2 * π * ((0 : I) : ℝ)) -
        2 * ((1 - ((1 : I) : ℝ)) * (eps 2 3 / √2)) + ((1 : I) : ℝ) * π) =
        Circle.exp (π * ((-1 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) * (2 * π * 0)) :=
      Circle.exp_eq_exp.2 ⟨1, by simp; ring⟩
    have e2 : Circle.exp (2 * (2 * π * ((0 : I) : ℝ)) +
        3 * ((1 - ((1 : I) : ℝ)) * (eps 2 3 / √2)) + ((1 : I) : ℝ) * π) =
        Circle.exp (-(π * ((1 : ℤ) : ℝ)) + ((2 : ℤ) : ℝ) * (2 * π * 0)) :=
      Circle.exp_eq_exp.2 ⟨1, by simp; ring⟩
    rw [e1, e2]
  let δ : Path (e x) (⟨loopFun 2 3 (-1) 1 0, Or.inl (loopFun_mem huw 0).1⟩ :
      ↥(pieceU 2 3 ∪ pieceV 2 3)) :=
    { toFun := fun r => slide (r, 0)
      continuous_toFun := slide.continuous.comp (by fun_prop)
      source' := hs0
      target' := hs1 }
  refine ⟨(MulEquiv.ofBijective (FundamentalGroup.map (e : C(_, _)) x)
    (FundamentalGroup.map_homeomorph_bijective e x)).trans
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).trans Φ), ?_, ?_⟩
  · intro c Γ j hc hΓ hj
    exact map_transport_eq_zpow Set.subset_union_left (loopFun_mem huw 0).1 δ
      (fun r => (slide_mem r _).1) (dirSnd 2 3) (equivU 2 3 _) (equivU_apply 2 3 _) Φ hΦ0
      (c.map e.continuous) hc Γ j (fun s => Circle.ext (hΓ s).symm) hj
  · intro c Γ j hc hΓ hj
    exact map_transport_eq_zpow Set.subset_union_right (loopFun_mem huw 0).2 δ
      (fun r => (slide_mem r _).2) (dirFst 2 3) (equivV 2 3 _) (equivV_apply 2 3 _) Φ hΦ1
      (c.map e.continuous) hc Γ j (fun s => Circle.ext (hΓ s).symm) hj

/-- **The group of the trefoil and the parallel of the Clifford torus.**  The fundamental group
of the complement of the trefoil `T(2, 3)` in the 3-sphere, based at a point of the parallel of
the untwisted tube, is isomorphic to `⟨x, y | x² = y³⟩` by an isomorphism that sends the class of
that parallel, a loop `γ` with `γ s = T (2πs, 1)`, to the central element `x²`. -/
theorem exists_mulEquiv_presentedGroup_parallel_two_three (h : Int.gcd 2 3 = 1)
    {x : ↥(Set.range (torusKnot 2 3 h 0))ᶜ} (γ : Path x x)
    (hγ : ∀ s : I, (((γ s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (2 * π * s, 1)) :
    ∃ Θ : FundamentalGroup ↥(Set.range (torusKnot 2 3 h 0))ᶜ x ≃*
        PresentedGroup {FreeGroup.zpowRelator 2 3},
      Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = PresentedGroup.of 0 ^ 2 := by
  have hx : ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (0, 1) := by
    have h0 := hγ 0
    rwa [γ.source, Set.Icc.coe_zero, mul_zero] at h0
  obtain ⟨Θ, hΘ, -⟩ := exists_mulEquiv_presentedGroup_two_three h hx
  have h2 : (0 : ℝ) < (√2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 two_pos)
  refine ⟨Θ, ?_⟩
  have key := hΘ γ ⟨fun s : I => (slideAngle 0 s).2, by unfold slideAngle; fun_prop⟩ 2
    (fun s => by
      rw [hγ s, complexCoordinates_tubeFun_zero_one]
      exact (slide_mem 0 s).1)
    (fun s => by
      rw [hγ s, complexCoordinates_tubeFun_zero_one, dir_pt_snd h2]
      rfl)
    (by
      show (slideAngle 0 ((1 : I) : ℝ)).2 = (slideAngle 0 ((0 : I) : ℝ)).2 + ((2 : ℤ) : ℝ) * (2 * π)
      unfold slideAngle
      simp
      ring)
  rw [key]
  rfl

/-- **The parallels of the tubes of the trefoil are not null-homotopic.**  For the tube of the
trefoil `T(2, 3)` in the 3-sphere that twists `k` times relative to the Clifford torus, the class
of the parallel, a loop `γ` with `γ s = T (2πs, 1)`, in the fundamental group of the complement of
the knot is not trivial.  For `k = -6` the parallel is null-homologous: it is the preferred
longitude of the trefoil. -/
theorem fromPath_parallel_two_three_ne_one (h : Int.gcd 2 3 = 1) (k : ℤ)
    {x : ↥(Set.range (torusKnot 2 3 h 0))ᶜ} (γ : Path x x)
    (hγ : ∀ s : I, (((γ s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 k (2 * π * s, 1)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ≠ 1 := by
  have hx : torusPlane 2 3 h (0, 0) = x := by
    apply Subtype.ext
    apply Subtype.ext
    have h1 := hγ 0
    rw [γ.source] at h1
    rw [h1, coe_torusPlane, tubeFun_eq_tubeFun_zero 2 3 k]
    simp
  have hγ' : γ = FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 1 k := by
    refine Path.ext (funext fun s => ?_)
    rw [FundamentalGroup.gridLoop_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [hγ s, coe_torusPlane, tubeFun_eq_tubeFun_zero 2 3 k]
    congr 2
    · simp
    · simp only [zero_add, mul_one]
      congr 1
      push_cast
      ring
  rw [hγ', FundamentalGroup.gridLoop_eq_zpow_mul_zpow, zpow_one]
  have hL : ∀ s : I, (((FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 1 0 s :
        ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (2 * π * s, 1) := fun s => by
    rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
    simp
  obtain ⟨Θ, hΘ⟩ := exists_mulEquiv_presentedGroup_parallel_two_three h _ hL
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  refine mul_zpow_ne_one Θ hΘ ?_ (windingHom 2 3 h x) ?_ ?_ k
  · refine (tube 2 3 h 0).zpowers_abelianization_meridian 0 _ fun s => ?_
    apply Subtype.ext
    rw [FundamentalGroup.gridLoop_apply, coe_tube, coe_torusPlane]
    simp
  · exact windingHom_parallel_zero 2 3 h _ hL
  · exact windingHom_meridian 2 3 h 0 _ (fun s => by
      rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
      simp)

/-- The parallel of the tube of the trefoil `T(2, 3)` that twists `k` times relative to the
Clifford torus, a loop `γ` with `γ s = T (2πs, 1)`, is not homotopic to the constant loop in the
complement of the knot. -/
theorem not_homotopic_parallel_two_three (h : Int.gcd 2 3 = 1) (k : ℤ)
    {x : ↥(Set.range (torusKnot 2 3 h 0))ᶜ} (γ : Path x x)
    (hγ : ∀ s : I, (((γ s : ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 k (2 * π * s, 1)) :
    ¬ γ.Homotopic (Path.refl x) := fun hh =>
  fromPath_parallel_two_three_ne_one h k γ hγ
    (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hh))

end TorusKnotTube

end Knot
