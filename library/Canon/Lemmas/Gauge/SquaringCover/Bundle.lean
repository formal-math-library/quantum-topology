/-
The double cover of an open set of three-space by the squaring map, as a flat principal bundle.
-/
import Canon.Gauge.FlatConnectionSpace
import Canon.Lemmas.Gauge.SquaringCover.Rotation
import Canon.Lemmas.Goldman.LieGroup.FlipGroup
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# The flat line bundle of a squaring cover

Let `V` be an open set of `ℝ³` off the third axis.  Its preimage under `(z, c) ↦ (z², c)`, with
`z = x₀ + i x₁`, is a double cover of `V`, and the product with `ℝ` is a principal bundle for the
group of the isometries of the line, whose flat connection has the holonomy `-1` on the Lie
algebra around the axis.

* `Gauge.SquaringCover.bundle`: the bundle.
* `Gauge.SquaringCover.isSmooth_bundle`: it is smooth.
* `Gauge.SquaringCover.coverForm_mem_flatConnections`: the differential of the coordinate of the
  line is a flat connection.
* `Gauge.SquaringCover.punctured`, `Gauge.SquaringCover.twicePunctured`: the complements of one and
  of two axes, over both of which the cover is defined.
-/

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace Gauge.SquaringCover
open scoped Manifold
open MulOpposite Goldman.FlipGroup

/-! ### The squaring map -/

/-- The set of the points off the axis. -/
def offAxis : Set R3 := {x | x 0 ≠ 0 ∨ x 1 ≠ 0}

/-- The map that squares the complex number `x₀ + i x₁` and keeps `x₂`. -/
def squareMap (x : R3) : R3 := !₂[x 0 ^ 2 - x 1 ^ 2, 2 * (x 0 * x 1), x 2]

theorem squareMap_coord (x : R3) :
    squareMap x 0 = x 0 ^ 2 - x 1 ^ 2 ∧ squareMap x 1 = 2 * (x 0 * x 1) ∧ squareMap x 2 = x 2 :=
  ⟨rfl, rfl, rfl⟩

theorem contDiff_squareMap : ContDiff ℝ ∞ squareMap := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact ((coord 0).contDiff.pow 2).sub ((coord 1).contDiff.pow 2)
  · exact contDiff_const.mul ((coord 0).contDiff.mul (coord 1).contDiff)
  · exact (coord 2).contDiff

/-- The differential of the squaring map. -/
def squareDeriv (x : R3) : R3 →L[ℝ] R3 :=
  (2 * x 0) • planeProj + (2 * x 1) • quarterTurn + axisProj

theorem squareDeriv_coord (x v : R3) :
    squareDeriv x v 0 = 2 * (x 0 * v 0 - x 1 * v 1) ∧
      squareDeriv x v 1 = 2 * (x 1 * v 0 + x 0 * v 1) ∧ squareDeriv x v 2 = v 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [squareDeriv, planeProj, quarterTurn, axisProj] <;> ring

theorem hasFDerivAt_squareMap (x : R3) : HasFDerivAt squareMap (squareDeriv x) x := by
  refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i =>
    HasFDerivAt.hasFDerivWithinAt ?_)
  have h0 := (coord 0).hasFDerivAt (x := x)
  have h1 := (coord 1).hasFDerivAt (x := x)
  fin_cases i
  · exact ((h0.pow 2).sub (h1.pow 2)).congr_fderiv (by
      ext v; simp [squareDeriv, planeProj, quarterTurn, axisProj]; ring)
  · exact ((h0.mul h1).const_mul 2).congr_fderiv (by
      ext v; simp [squareDeriv, planeProj, quarterTurn, axisProj]; ring)
  · exact (coord 2).hasFDerivAt.congr_fderiv (by
      ext v; simp [squareDeriv, planeProj, quarterTurn, axisProj])

theorem fderiv_squareMap (x : R3) : fderiv ℝ squareMap x = squareDeriv x :=
  (hasFDerivAt_squareMap x).fderiv

theorem squareDeriv_injective {x : R3} (hx : x ∈ offAxis) : Function.Injective (squareDeriv x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨e0, e1, e2⟩ := squareDeriv_coord x v
  rw [hv] at e0 e1 e2
  simp only [PiLp.zero_apply] at e0 e1 e2
  have hn : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases hx with h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 1)]
  have h0 : v 0 * (x 0 ^ 2 + x 1 ^ 2) = 0 := by linear_combination -x 0 / 2 * e0 - x 1 / 2 * e1
  have h1 : v 1 * (x 0 ^ 2 + x 1 ^ 2) = 0 := by linear_combination x 1 / 2 * e0 - x 0 / 2 * e1
  ext i
  fin_cases i
  · simpa [hn.ne'] using h0
  · simpa [hn.ne'] using h1
  · simpa using e2.symm

/-- The differential of the squaring map off the axis, as an equivalence. -/
def squareEquiv {x : R3} (hx : x ∈ offAxis) : R3 ≃L[ℝ] R3 :=
  (LinearEquiv.ofInjectiveEndo (squareDeriv x : R3 →ₗ[ℝ] R3) (squareDeriv_injective hx)
    ).toContinuousLinearEquiv

theorem coe_squareEquiv {x : R3} (hx : x ∈ offAxis) :
    (squareEquiv hx : R3 →L[ℝ] R3) = squareDeriv x := rfl

/-- The half turn, the deck transformation of the squaring map. -/
def halfTurn : R3 →L[ℝ] R3 := turn 1

theorem halfTurn_coord (x : R3) :
    halfTurn x 0 = -x 0 ∧ halfTurn x 1 = -x 1 ∧ halfTurn x 2 = x 2 := by
  obtain ⟨a, b, c⟩ := turn_apply_coord 1 x
  exact ⟨a.trans (by simp), b.trans (by simp), c⟩

theorem halfTurn_halfTurn (x : R3) : halfTurn (halfTurn x) = x := by
  ext i
  obtain ⟨a, b, c⟩ := halfTurn_coord x
  obtain ⟨a', b', c'⟩ := halfTurn_coord (halfTurn x)
  fin_cases i <;> simp_all

theorem squareMap_halfTurn (x : R3) : squareMap (halfTurn x) = squareMap x := by
  ext i
  obtain ⟨a, b, c⟩ := halfTurn_coord x
  fin_cases i <;> simp [squareMap, a, b, c]

theorem halfTurn_ne {x : R3} (hx : x ∈ offAxis) : halfTurn x ≠ x := fun h => by
  obtain ⟨a, b, -⟩ := halfTurn_coord x
  rw [h] at a b
  rcases hx with h0 | h0
  · exact h0 (by linarith)
  · exact h0 (by linarith)

theorem eq_or_eq_halfTurn {x y : R3} (h : squareMap x = squareMap y) :
    x = y ∨ x = halfTurn y := by
  obtain ⟨a, b, c⟩ := squareMap_coord x
  rw [h] at a b c
  obtain ⟨a', b', c'⟩ := squareMap_coord y
  rw [a'] at a
  rw [b'] at b
  rw [c'] at c
  let z : ℂ := ⟨x 0, x 1⟩
  let w : ℂ := ⟨y 0, y 1⟩
  have hz : (z - w) * (z + w) = 0 := by
    apply Complex.ext <;> simp [z, w] <;> nlinarith
  obtain ⟨p, q, r⟩ := halfTurn_coord y
  rcases mul_eq_zero.1 hz with hz | hz
  · left
    rw [sub_eq_zero] at hz
    ext i
    fin_cases i
    · exact congrArg Complex.re hz
    · exact congrArg Complex.im hz
    · exact c.symm
  · right
    rw [add_eq_zero_iff_eq_neg] at hz
    ext i
    fin_cases i
    · exact (congrArg Complex.re hz).trans p.symm
    · exact (congrArg Complex.im hz).trans q.symm
    · exact c.symm.trans r.symm

/-! ### The cover and its bundle -/

variable (V : TopologicalSpace.Opens R3)

/-- The double cover of `V`. -/
def cover : TopologicalSpace.Opens R3 :=
  ⟨squareMap ⁻¹' V ∩ offAxis, (V.isOpen.preimage contDiff_squareMap.continuous).inter
    ((isOpen_ne_fun (coord 0).continuous continuous_const).union
      (isOpen_ne_fun (coord 1).continuous continuous_const))⟩

theorem halfTurn_mem_cover {x : R3} (hx : x ∈ cover V) : halfTurn x ∈ cover V := by
  refine ⟨?_, ?_⟩
  · show squareMap (halfTurn x) ∈ V
    rw [squareMap_halfTurn]
    exact hx.1
  · obtain ⟨a, b, -⟩ := halfTurn_coord x
    rcases hx.2 with h | h
    · exact Or.inl (by rw [a]; exact neg_ne_zero.2 h)
    · exact Or.inr (by rw [b]; exact neg_ne_zero.2 h)

/-- The deck transformation that belongs to a sign. -/
def deck (e : ℤˣ) (x : cover V) : cover V :=
  if e = 1 then x else ⟨halfTurn x, halfTurn_mem_cover V x.2⟩

theorem deck_one (x : cover V) : deck V 1 x = x := by simp [deck]

theorem coe_deck_neg_one (x : cover V) : (deck V (-1) x : R3) = halfTurn x := by
  simp [deck]

theorem deck_mul (a b : ℤˣ) (x : cover V) : deck V (a * b) x = deck V b (deck V a x) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    refine Subtype.ext ?_ <;> simp [deck, halfTurn_halfTurn]

theorem squareMap_deck (e : ℤˣ) (x : cover V) : squareMap (deck V e x) = squareMap x := by
  unfold deck
  split_ifs
  · rfl
  · exact squareMap_halfTurn _

theorem continuous_deck (e : ℤˣ) : Continuous (deck V e) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simpa [show deck V 1 = id from funext (deck_one V)] using continuous_id
  · refine Continuous.subtype_mk ?_ (fun x => (deck V (-1) x).2) |>.congr fun x => Subtype.ext rfl
    exact ((halfTurn.continuous.comp continuous_subtype_val).congr fun x =>
      (coe_deck_neg_one V x).symm)

/-- The sign of a group element, as a real number. -/
def signOf (e : ℤˣ) : ℝ := ((e : ℤ) : ℝ)

theorem signOf_mul (a b : ℤˣ) : signOf (a * b) = signOf a * signOf b := by simp [signOf]

theorem signOf_mul_self (a : ℤˣ) : signOf a * signOf a = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp [signOf]

/-- The total space. -/
def Total : Type := cover V × ℝ

instance : TopologicalSpace (Total V) := inferInstanceAs (TopologicalSpace (cover V × ℝ))

instance : ChartedSpace (ModelProd R3 ℝ) (Total V) :=
  inferInstanceAs (ChartedSpace (ModelProd R3 ℝ) (cover V × ℝ))

instance : IsManifold ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ (Total V) :=
  inferInstanceAs (IsManifold ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ (cover V × ℝ))

/-- The right action of the isometries of the line on the total space. -/
def act (g : Flip) (p : Total V) : Total V :=
  (deck V g.2 p.1, signOf g.2 * (p.2 + g.1))

instance : MulAction Flipᵐᵒᵖ (Total V) where
  smul g p := act V g.unop p
  one_smul p := Prod.ext (deck_one V p.1)
    (show signOf 1 * (p.2 + 0) = p.2 by simp [signOf])
  mul_smul a b p := by
    refine Prod.ext (deck_mul V b.unop.2 a.unop.2 p.1) ?_
    show signOf (b.unop.2 * a.unop.2) * (p.2 + (b.unop.1 + signOf b.unop.2 * a.unop.1)) =
      signOf a.unop.2 * (signOf b.unop.2 * (p.2 + b.unop.1) + a.unop.1)
    rw [signOf_mul]
    linear_combination signOf a.unop.2 * a.unop.1 * signOf_mul_self b.unop.2

instance : ContinuousSMul Flipᵐᵒᵖ (Total V) := by
  refine ⟨continuous_iff_continuousAt.2 fun q => ?_⟩
  have hc : Continuous fun r : Flipᵐᵒᵖ × Total V => r.1.unop.2 :=
    (continuous_snd (X := ℝ) (Y := ℤˣ)).comp (continuous_unop.comp continuous_fst)
  have hev : ∀ᶠ r in 𝓝 q, r.1.unop.2 = q.1.unop.2 :=
    hc.continuousAt.preimage_mem_nhds (isOpen_discrete {q.1.unop.2} |>.mem_nhds rfl)
  refine ContinuousAt.congr ?_ (hev.mono fun r hr => (congrArg
    (fun e => ((deck V e r.2.1, signOf e * (r.2.2 + r.1.unop.1)) : cover V × ℝ)) hr).symm)
  exact (((continuous_deck V _).comp (continuous_fst.comp continuous_snd)).prodMk
    (continuous_const.mul ((continuous_snd.comp continuous_snd).add
      ((continuous_fst (X := ℝ) (Y := ℤˣ)).comp (continuous_unop.comp continuous_fst))))
    ).continuousAt

/-- The projection to the base. -/
def proj (p : Total V) : V := ⟨squareMap p.1, p.1.2.1⟩

theorem exists_branch_at {x₀ : R3} (hx₀ : x₀ ∈ cover V) :
    ∃ e : OpenPartialHomeomorph R3 R3, x₀ ∈ e.source ∧ e.target ⊆ V ∧ e.source ⊆ cover V ∧
      ⇑e = squareMap ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hd : HasFDerivAt squareMap (squareEquiv hx₀.2 : R3 →L[ℝ] R3) x₀ :=
    coe_squareEquiv hx₀.2 ▸ hasFDerivAt_squareMap x₀
  set e₀ := ContDiffAt.toOpenPartialHomeomorph squareMap contDiff_squareMap.contDiffAt hd
    (by simp) with he₀
  refine ⟨e₀.restrOpen (cover V) (cover V).isOpen, ?_, ?_, ?_, rfl, ?_⟩
  · exact ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source contDiff_squareMap.contDiffAt hd (by simp),
      hx₀⟩
  · intro w hw
    have h := (e₀.restrOpen _ _).map_target hw
    rw [← (e₀.restrOpen _ _).right_inv hw]
    exact h.2.1
  · exact fun x hx => hx.2
  · intro w hw
    have hx := (e₀.restrOpen (cover V) (cover V).isOpen).map_target hw
    exact (OpenPartialHomeomorph.contDiffAt_symm _ hw
      (f₀' := squareEquiv hx.2.2) (coe_squareEquiv hx.2.2 ▸ hasFDerivAt_squareMap _)
      contDiff_squareMap.contDiffAt).contDiffWithinAt

theorem exists_branch {b : R3} (hb : b ∈ V) (hV : (V : Set R3) ⊆ squareMap '' offAxis) :
    ∃ e : OpenPartialHomeomorph R3 R3, b ∈ e.target ∧ e.target ⊆ V ∧ e.source ⊆ cover V ∧
      ⇑e = squareMap ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨x₀, hx₀, rfl⟩ := hV hb
  obtain ⟨e, h, h'⟩ := exists_branch_at V (x₀ := x₀) ⟨hb, hx₀⟩
  refine ⟨e, ?_, h'⟩
  rw [← h'.2.2.1]
  exact e.map_source h

/-- The sign of a point of the cover, relative to a branch `σ`. -/
def sheetSign (σ : R3 → R3) (x : cover V) : ℤˣ :=
  open scoped Classical in if (x : R3) = σ (squareMap x) then 1 else -1

variable {V}

theorem contMDiffWithinAt_opens_of_coe {U : TopologicalSpace.Opens R3} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type} [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} {N : Type} [TopologicalSpace N] [ChartedSpace K N] {f : N → U}
    {s : Set N} {x : N} (h : ContMDiffWithinAt J (𝓡 3) ∞ (fun y => (f y : R3)) s x) :
    ContMDiffWithinAt J (𝓡 3) ∞ f s x := by
  rw [contMDiffWithinAt_iff_target] at h ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 h.1, h.2⟩

section Branch

variable (e : OpenPartialHomeomorph R3 R3) (hcov : e.source ⊆ cover V)
  (he : ⇑e = squareMap)

include he hcov in
theorem deck_sheetSign {x : cover V} (hx : squareMap x ∈ e.target) :
    (deck V (sheetSign V e.symm x) x : R3) = e.symm (squareMap x) := by
  have h : squareMap (x : R3) = squareMap (e.symm (squareMap x)) :=
    ((congrFun he (e.symm (squareMap x))).symm.trans (e.right_inv hx)).symm
  rcases eq_or_eq_halfTurn h with h1 | h1
  · rw [sheetSign, if_pos h1, deck_one]
    exact h1
  · have h2 : (x : R3) ≠ e.symm (squareMap x) := fun h2 =>
      halfTurn_ne (hcov (e.map_target hx)).2 (h1.symm.trans h2)
    rw [sheetSign, if_neg h2, coe_deck_neg_one]
    conv_lhs => rw [h1]
    exact halfTurn_halfTurn _

include he hcov in
theorem sheetSign_deck (a : ℤˣ) {x : cover V} (hx : squareMap x ∈ e.target) :
    sheetSign V e.symm (deck V a x) = sheetSign V e.symm x * a := by
  have hs := (hcov (e.map_target hx)).2
  have h := deck_sheetSign e hcov he hx
  rcases Int.units_eq_one_or a with rfl | rfl
  · rw [deck_one, mul_one]
  · unfold sheetSign at h ⊢
    rw [squareMap_deck, coe_deck_neg_one]
    split_ifs at h ⊢ with h1 h2
    · exact absurd (h1.trans h2.symm) (halfTurn_ne x.2.2)
    · simp
    · simp
    · rw [coe_deck_neg_one] at h
      exact absurd h h1

include he hcov in
theorem sheetSign_eventuallyEq {x : cover V} (hx : squareMap x ∈ e.target) :
    ∀ᶠ y in 𝓝 x, sheetSign V e.symm y = sheetSign V e.symm x := by
  set a := sheetSign V e.symm x with ha
  have hw : ContinuousAt (fun y : cover V => squareMap y) x :=
    (contDiff_squareMap.continuous.comp continuous_subtype_val).continuousAt
  have h0 : (deck V a x : R3) ∈ e.source := by
    rw [deck_sheetSign e hcov he hx]
    exact e.map_target hx
  have h1 : ∀ᶠ y in 𝓝 x, (deck V a y : R3) ∈ e.source :=
    (continuous_subtype_val.comp (continuous_deck V a)).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds h0)
  filter_upwards [h1, hw.preimage_mem_nhds (e.open_target.mem_nhds hx)] with y hy hy'
  have e1 : e.symm (squareMap y) = (deck V a y : R3) := by
    have := e.left_inv hy
    rwa [he, squareMap_deck] at this
  have e2 : sheetSign V e.symm (deck V a y) = 1 := by
    rw [sheetSign, squareMap_deck, if_pos e1.symm]
  rw [sheetSign_deck e hcov he a hy'] at e2
  calc sheetSign V e.symm y = sheetSign V e.symm y * (a * a) := by
        rw [Int.units_mul_self, mul_one]
    _ = a := by rw [← mul_assoc, e2, one_mul]

/-- The branch, as a map into the cover. -/
def branchPoint (p₀ : cover V) (w : V) : cover V :=
  open scoped Classical in if hw : (w : R3) ∈ e.target then ⟨e.symm w, hcov (e.map_target hw)⟩
    else p₀

theorem coe_branchPoint (p₀ : cover V) {w : V} (hw : (w : R3) ∈ e.target) :
    (branchPoint e hcov p₀ w : R3) = e.symm w := by
  rw [branchPoint, dif_pos hw]

include he in
theorem squareMap_branchPoint (p₀ : cover V) {w : V} (hw : (w : R3) ∈ e.target) :
    squareMap (branchPoint e hcov p₀ w) = w := by
  rw [coe_branchPoint e hcov p₀ hw, ← he]
  exact e.right_inv hw

include he in
theorem sheetSign_branchPoint (p₀ : cover V) {w : V} (hw : (w : R3) ∈ e.target) :
    sheetSign V e.symm (branchPoint e hcov p₀ w) = 1 := by
  rw [sheetSign, squareMap_branchPoint e hcov he p₀ hw,
    if_pos (coe_branchPoint e hcov p₀ hw)]

include he in
theorem deck_sheetSign_branchPoint (p₀ : cover V) {x : cover V} (hx : squareMap x ∈ e.target) :
    deck V (sheetSign V e.symm x) (branchPoint e hcov p₀ ⟨squareMap x, x.2.1⟩) = x := by
  have h : branchPoint e hcov p₀ ⟨squareMap x, x.2.1⟩ = deck V (sheetSign V e.symm x) x :=
    Subtype.ext ((coe_branchPoint e hcov p₀ hx).trans (deck_sheetSign e hcov he hx).symm)
  rw [h, ← deck_mul, Int.units_mul_self, deck_one]

theorem contMDiffOn_branchPoint (hs : ContDiffOn ℝ ∞ e.symm e.target) (p₀ : cover V) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (branchPoint e hcov p₀) {w : V | (w : R3) ∈ e.target} := by
  have h1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun w : V => e.symm w) {w : V | (w : R3) ∈ e.target} :=
    hs.contMDiffOn.comp contMDiff_subtype_val.contMDiffOn fun w hw => hw
  intro w hw
  refine contMDiffWithinAt_opens_of_coe ?_
  exact (h1 w hw).congr (fun y hy => coe_branchPoint e hcov p₀ hy) (coe_branchPoint e hcov p₀ hw)

end Branch

theorem contMDiff_deck (a : ℤˣ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (deck V a) := by
  intro x
  refine contMDiffWithinAt_opens_of_coe ?_
  rcases Int.units_eq_one_or a with rfl | rfl
  · exact ((contMDiff_subtype_val (I := 𝓡 3)) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [deck_one])
  · exact ((halfTurn.contDiff.contMDiff.comp contMDiff_subtype_val) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => coe_deck_neg_one V y)

theorem contMDiff_proj : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (proj V) := by
  intro p
  refine contMDiffWithinAt_opens_of_coe ?_
  exact ((contDiff_squareMap.contMDiff.comp contMDiff_subtype_val).comp contMDiff_fst) p

variable (V)

/-- An equivariant trivialisation over the target of a branch. -/
def branchTrivialization (e : OpenPartialHomeomorph R3 R3) (hcov : e.source ⊆ cover V)
    (he : ⇑e = squareMap) (p₀ : cover V) (hs : ContDiffOn ℝ ∞ e.symm e.target) :
    Bundle.Trivialization Flip (proj V) where
  toFun p := (proj V p, ((signOf (sheetSign V e.symm p.1) * p.2, sheetSign V e.symm p.1) : ℝ × ℤˣ))
  invFun q := (deck V (q.2 : ℝ × ℤˣ).2 (branchPoint e hcov p₀ q.1),
    signOf (q.2 : ℝ × ℤˣ).2 * (q.2 : ℝ × ℤˣ).1)
  source := proj V ⁻¹' {w : V | (w : R3) ∈ e.target}
  target := {w : V | (w : R3) ∈ e.target} ×ˢ univ
  map_source' p hp := ⟨hp, trivial⟩
  map_target' q hq := by
    show squareMap (deck V _ (branchPoint e hcov p₀ q.1)) ∈ e.target
    rw [squareMap_deck, squareMap_branchPoint e hcov he p₀ hq.1]
    exact hq.1
  left_inv' p hp := by
    refine Prod.ext (deck_sheetSign_branchPoint e hcov he p₀ hp) ?_
    show signOf _ * (signOf _ * p.2) = p.2
    rw [← mul_assoc, signOf_mul_self, one_mul]
  right_inv' q hq := by
    obtain ⟨w, g⟩ := q
    have hw : (w : R3) ∈ e.target := hq.1
    have h1 := squareMap_branchPoint e hcov he p₀ hw
    have h2 : sheetSign V e.symm (deck V (g : ℝ × ℤˣ).2 (branchPoint e hcov p₀ w)) =
        (g : ℝ × ℤˣ).2 := by
      rw [sheetSign_deck e hcov he _ (h1.symm ▸ hw), sheetSign_branchPoint e hcov he p₀ hw,
        one_mul]
    refine Prod.ext (Subtype.ext ((squareMap_deck V _ _).trans h1)) (Prod.ext ?_ h2)
    show signOf _ * (signOf _ * (g : ℝ × ℤˣ).1) = (g : ℝ × ℤˣ).1
    rw [h2, ← mul_assoc, signOf_mul_self, one_mul]
  open_source := (e.open_target.preimage continuous_subtype_val).preimage contMDiff_proj.continuous
  open_target := (e.open_target.preimage continuous_subtype_val).prod isOpen_univ
  continuousOn_toFun := by
    intro p hp
    refine (ContinuousAt.prodMk contMDiff_proj.continuous.continuousAt ?_).continuousWithinAt
    have hev := continuousAt_fst.eventually (sheetSign_eventuallyEq e hcov he hp)
    refine ContinuousAt.congr ?_ (hev.mono fun r hr => (congrArg
      (fun a => ((signOf a * r.2, a) : ℝ × ℤˣ)) hr).symm)
    exact ((continuous_const.mul continuous_snd).prodMk continuous_const).continuousAt
  continuousOn_invFun := by
    intro q hq
    have h1 : ContinuousWithinAt (fun r : V × Flip => branchPoint e hcov p₀ r.1)
        ({w : V | (w : R3) ∈ e.target} ×ˢ univ) q :=
      ((contMDiffOn_branchPoint e hcov hs p₀).continuousOn q.1 hq.1).comp
        continuousWithinAt_fst fun r hr => hr.1
    have hc : Continuous fun r : V × Flip => (r.2 : ℝ × ℤˣ).2 :=
      (continuous_snd (X := ℝ) (Y := ℤˣ)).comp continuous_snd
    have hev : ∀ᶠ r in 𝓝 q, (r.2 : ℝ × ℤˣ).2 = (q.2 : ℝ × ℤˣ).2 :=
      hc.continuousAt.preimage_mem_nhds (isOpen_discrete {(q.2 : ℝ × ℤˣ).2} |>.mem_nhds rfl)
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_
      (nhdsWithin_le_nhds (hev.mono fun r hr => congrArg (fun a =>
        ((deck V a (branchPoint e hcov p₀ r.1), signOf a * (r.2 : ℝ × ℤˣ).1) : cover V × ℝ)) hr)) rfl
    exact ((continuous_deck V _).continuousAt.comp_continuousWithinAt h1).prodMk
      (continuous_const.mul ((continuous_fst (X := ℝ) (Y := ℤˣ)).comp continuous_snd)
        ).continuousWithinAt
  baseSet := {w : V | (w : R3) ∈ e.target}
  open_baseSet := e.open_target.preimage continuous_subtype_val
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem branchTrivialization_smul {e : OpenPartialHomeomorph R3 R3} (hcov : e.source ⊆ cover V)
    (he : ⇑e = squareMap) (p₀ : cover V) (hs : ContDiffOn ℝ ∞ e.symm e.target)
    (p : Total V) (hp : p ∈ (branchTrivialization V e hcov he p₀ hs).source) (g : Flip) :
    (branchTrivialization V e hcov he p₀ hs (op g • p)).2 =
      (branchTrivialization V e hcov he p₀ hs p).2 * g := by
  have h := sheetSign_deck e hcov he (g : ℝ × ℤˣ).2 (x := p.1) hp
  refine Prod.ext ?_ h
  show signOf (sheetSign V e.symm (deck V (g : ℝ × ℤˣ).2 p.1)) *
    (signOf (g : ℝ × ℤˣ).2 * (p.2 + (g : ℝ × ℤˣ).1)) =
      signOf (sheetSign V e.symm p.1) * p.2 + signOf (sheetSign V e.symm p.1) * (g : ℝ × ℤˣ).1
  rw [h, signOf_mul]
  linear_combination (signOf (sheetSign V e.symm p.1) * (p.2 + (g : ℝ × ℤˣ).1)) *
    signOf_mul_self (g : ℝ × ℤˣ).2

/-- The bundle: the double cover of `V`, extended to the isometries of the line. -/
def bundle (hV : (V : Set R3) ⊆ squareMap '' offAxis) : PrincipalBundle.{0} Flip V where
  E := Total V
  proj := proj V
  proj_smul g p := Subtype.ext (squareMap_deck V g.unop.2 p.1)
  exists_trivialization b := by
    obtain ⟨e, hb, -, hcov, he, hs⟩ := exists_branch V b.2 hV
    exact ⟨branchTrivialization V e hcov he ⟨e.symm b, hcov (e.map_target hb)⟩ hs, hb,
      branchTrivialization_smul V hcov he _ hs⟩

instance (hV : (V : Set R3) ⊆ squareMap '' offAxis) :
    ChartedSpace (ModelProd R3 ℝ) (bundle V hV).E :=
  inferInstanceAs (ChartedSpace (ModelProd R3 ℝ) (Total V))

instance (hV : (V : Set R3) ⊆ squareMap '' offAxis) :
    IsManifold ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ (bundle V hV).E :=
  inferInstanceAs (IsManifold ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ (Total V))


/-! ### Smoothness -/

local instance : Unique E₀ := uniqueModel

local instance : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology

local instance : IsManifold 𝓘(ℝ, E₀) ∞ ℤˣ := IsManifold.of_discreteTopology _

/-- The model of the isometries of the line. -/
abbrev flipModel : ModelWithCorners ℝ (ℝ × E₀) (ModelProd ℝ E₀) := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)

/-- The model of the total space. -/
abbrev totalModel : ModelWithCorners ℝ (R3 × ℝ) (ModelProd R3 ℝ) := (𝓡 3).prod 𝓘(ℝ, ℝ)

theorem contMDiff_flip_mk (a : ℤˣ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type}
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type} [TopologicalSpace N]
    [ChartedSpace K N] {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff J flipModel ∞ (fun x => (((f x, a) : ℝ × ℤˣ) : Flip)) :=
  hf.prodMk contMDiff_const

theorem contMDiff_flip_fst : ContMDiff flipModel 𝓘(ℝ, ℝ) ∞ (fun g : Flip => (g : ℝ × ℤˣ).1) :=
  contMDiff_fst

theorem contMDiff_total_fst : ContMDiff totalModel (𝓡 3) ∞ (fun p : Total V => p.1) := contMDiff_fst

theorem contMDiff_total_snd : ContMDiff totalModel 𝓘(ℝ, ℝ) ∞ (fun p : Total V => p.2) :=
  contMDiff_snd

theorem eventually_flip_snd_eq (g : Flip) :
    ∀ᶠ h in 𝓝 g, (h : ℝ × ℤˣ).2 = (g : ℝ × ℤˣ).2 :=
  (continuous_snd (X := ℝ) (Y := ℤˣ)).continuousAt.preimage_mem_nhds
    ((isOpen_discrete {(g : ℝ × ℤˣ).2}).mem_nhds rfl)

theorem isSmooth_bundle (hV : (V : Set R3) ⊆ squareMap '' offAxis) :
    (bundle V hV).IsSmooth (𝓡 3) flipModel totalModel where
  contMDiff_proj := contMDiff_proj
  exists_trivialization b := by
    obtain ⟨e, hb, -, hcov, he, hs⟩ := exists_branch V b.2 hV
    set p₀ : cover V := ⟨e.symm b, hcov (e.map_target hb)⟩
    refine ⟨branchTrivialization V e hcov he p₀ hs, hb, branchTrivialization_smul V hcov he _ hs,
      fun p hp => ?_, fun q hq => ?_⟩
    · refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk contMDiff_proj.contMDiffAt ?_)
      have hev := continuousAt_fst.eventually (sheetSign_eventuallyEq (x := p.1) e hcov he hp)
      refine (contMDiff_flip_mk (sheetSign V e.symm p.1)
        (((contDiff_const (c := signOf (sheetSign V e.symm p.1))).mul contDiff_id).contMDiff.comp
          (contMDiff_total_snd V))).contMDiffAt.congr_of_eventuallyEq ?_
      exact hev.mono fun r hr => congrArg (fun a => ((signOf a * r.2, a) : ℝ × ℤˣ)) hr
    · have h1 : ContMDiffWithinAt ((𝓡 3).prod flipModel) (𝓡 3) ∞
          (fun r : V × Flip => branchPoint e hcov p₀ r.1) ({w : V | (w : R3) ∈ e.target} ×ˢ univ) q :=
        (contMDiffOn_branchPoint e hcov hs p₀ q.1 hq.1).comp q contMDiffWithinAt_fst
          fun r hr => hr.1
      have hev : ∀ᶠ r in 𝓝 q, (r.2 : ℝ × ℤˣ).2 = (q.2 : ℝ × ℤˣ).2 :=
        continuousAt_snd.eventually (eventually_flip_snd_eq q.2)
      refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ (nhdsWithin_le_nhds (hev.mono fun r hr =>
        congrArg (fun a => ((deck V a (branchPoint e hcov p₀ r.1),
          signOf a * (r.2 : ℝ × ℤˣ).1) : cover V × ℝ)) hr)) rfl
      exact ((contMDiff_deck _).contMDiffAt.comp_contMDiffWithinAt q h1).prodMk
        (((contDiff_const.mul contDiff_id).contMDiff.comp
          (contMDiff_flip_fst.comp contMDiff_snd)) q).contMDiffWithinAt
  contMDiff_smul := by
    intro x
    have hev : ∀ᶠ r in 𝓝 x, (r.2 : ℝ × ℤˣ).2 = (x.2 : ℝ × ℤˣ).2 :=
      continuousAt_snd.eventually (eventually_flip_snd_eq x.2)
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (hev.mono fun r hr => congrArg (fun a =>
      ((deck V a (r.1 : Total V).1,
        signOf a * ((r.1 : Total V).2 + (r.2 : ℝ × ℤˣ).1)) : cover V × ℝ)) hr)
    exact (((contMDiff_deck _).comp ((contMDiff_total_fst V).comp contMDiff_fst)).prodMk
      ((contDiff_const.mul contDiff_id).contMDiff.comp
        (((contMDiff_total_snd V).comp contMDiff_fst).add
          (contMDiff_flip_fst.comp contMDiff_snd)))).contMDiffAt

/-! ### The connection -/

theorem mfderiv_eq_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type}
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type} [TopologicalSpace N]
    [ChartedSpace K N] {f g : N → ℝ} {x : N} {g' : F →L[ℝ] ℝ}
    (hg : HasMFDerivAt J 𝓘(ℝ, ℝ) g x g') {c d : ℝ} (h : ∀ᶠ y in 𝓝 x, f y = c * g y + d) :
    HasMFDerivAt J 𝓘(ℝ, ℝ) f x (c • g') :=
  (((hg.const_smul c).add (hasMFDerivAt_const d x)).congr_of_eventuallyEq
    h).congr_mfderiv (by exact add_zero _)

/-- The last coordinate as a form with values in the Lie algebra of the isometries of the line. -/
def coverForm (hV : (V : Set R3) ⊆ squareMap '' offAxis) (p : (bundle V hV).E) :
    TangentSpace totalModel p →L[ℝ] GroupLieAlgebra flipModel Flip :=
  ((ContinuousLinearMap.inl ℝ ℝ E₀).comp (ContinuousLinearMap.snd ℝ R3 ℝ) :
    R3 × ℝ →L[ℝ] ℝ × E₀)

theorem hasMFDerivAt_total_snd (p : Total V) :
    HasMFDerivAt totalModel 𝓘(ℝ, ℝ) (fun q : Total V => q.2) p
      (ContinuousLinearMap.snd ℝ R3 ℝ) :=
  hasMFDerivAt_snd (M := cover V) (M' := ℝ) p

theorem hasMFDerivAt_flip_fst (g : Flip) :
    HasMFDerivAt flipModel 𝓘(ℝ, ℝ) (fun h : Flip => (h : ℝ × ℤˣ).1) g
      (ContinuousLinearMap.fst ℝ ℝ E₀) :=
  hasMFDerivAt_fst (M := ℝ) (M' := ℤˣ) g

theorem adjoint_eq (g : Flip) (ξ : GroupLieAlgebra flipModel Flip) :
    @id (ℝ × E₀) (LieGroup.adjoint flipModel Flip g ξ) =
      (signOf (g : ℝ × ℤˣ).2 * (@id (ℝ × E₀) ξ).1, 0) := by
  refine Prod.ext ?_ (Subsingleton.elim (α := E₀) _ _)
  have hm : MDifferentiableAt flipModel flipModel (fun a : Flip => g * a * g⁻¹) 1 :=
    ((contMDiff_mul_right (n := ∞)).comp contMDiff_mul_left).mdifferentiable (by simp) 1
  have h1 := (hasMFDerivAt_flip_fst (g * 1 * g⁻¹)).comp (1 : Flip) hm.hasMFDerivAt
  have hev : ∀ᶠ a in 𝓝 (1 : Flip), (g * a * g⁻¹ : Flip).1 =
      signOf (g : ℝ × ℤˣ).2 * (a : ℝ × ℤˣ).1 + 0 := by
    filter_upwards [eventually_flip_snd_eq (1 : Flip)] with a ha
    show (g : ℝ × ℤˣ).1 + signOf (g : ℝ × ℤˣ).2 * (a : ℝ × ℤˣ).1 +
      signOf ((g : ℝ × ℤˣ).2 * (a : ℝ × ℤˣ).2) *
        -(signOf (g : ℝ × ℤˣ).2 * (g : ℝ × ℤˣ).1) = _
    rw [ha, show (((1 : Flip) : ℝ × ℤˣ)).2 = 1 from rfl, mul_one]
    linear_combination -(g : ℝ × ℤˣ).1 * signOf_mul_self (g : ℝ × ℤˣ).2
  exact congrArg (fun L : ℝ × E₀ →L[ℝ] ℝ => L (@id (ℝ × E₀) ξ))
    (h1.mfderiv.symm.trans (mfderiv_eq_smul (hasMFDerivAt_flip_fst 1) hev).mfderiv)

theorem coverForm_mem_flatConnections (hV : (V : Set R3) ⊆ squareMap '' offAxis) :
    coverForm V hV ∈ (bundle V hV).flatConnections flipModel totalModel (isSmooth_bundle V hV) := by
  have hop : ∀ (g : Flip) (p : (bundle V hV).E),
      MDifferentiableAt totalModel totalModel (fun q : (bundle V hV).E => op g • q) p :=
    fun g p => ((isSmooth_bundle V hV).contMDiff_smul.comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) p
  refine ⟨⟨?_, fun g p v => ?_, fun p ξ => ?_⟩, fun p v w => ?_⟩
  · have h := contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) |>.comp
      ((contMDiff_total_snd V).contMDiff_tangentMap (m := ∞) (by simp))
    refine ((ContinuousLinearMap.inl ℝ ℝ E₀).contDiff.contMDiff.comp h).congr fun v => ?_
    exact (congrArg (fun L : R3 × ℝ →L[ℝ] ℝ => (ContinuousLinearMap.inl ℝ ℝ E₀) (L v.2))
      (hasMFDerivAt_total_snd V v.1).mfderiv).symm
  · have h1 := (hasMFDerivAt_total_snd V (op g • p)).comp p (hop g p).hasMFDerivAt
    have h2 : HasMFDerivAt totalModel 𝓘(ℝ, ℝ) (fun q : Total V => (act V g q).2) p
        (signOf (g : ℝ × ℤˣ).2 • ContinuousLinearMap.snd ℝ R3 ℝ) :=
      mfderiv_eq_smul (hasMFDerivAt_total_snd V p)
        (d := signOf (g : ℝ × ℤˣ).2 * (g : ℝ × ℤˣ).1)
        (Filter.Eventually.of_forall fun q => mul_add _ _ _)
    have h3 := congrArg (fun L : R3 × ℝ →L[ℝ] ℝ => L v) (h1.mfderiv.symm.trans h2.mfderiv)
    refine Eq.trans ?_ (adjoint_eq g⁻¹ (coverForm V hV p v)).symm
    exact Prod.ext h3 rfl
  · have hmd : MDifferentiableAt flipModel totalModel (fun a : Flip => op a • p) 1 :=
      ((isSmooth_bundle V hV).contMDiff_smul.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) 1
    have h1 := (hasMFDerivAt_total_snd V (op (1 : Flip) • p)).comp (1 : Flip) hmd.hasMFDerivAt
    have hev : ∀ᶠ a in 𝓝 (1 : Flip),
        (act V a p).2 = 1 * (a : ℝ × ℤˣ).1 + (p : Total V).2 := by
      filter_upwards [eventually_flip_snd_eq (1 : Flip)] with a ha
      show signOf (a : ℝ × ℤˣ).2 * ((p : Total V).2 + (a : ℝ × ℤˣ).1) = _
      rw [ha, show (((1 : Flip) : ℝ × ℤˣ)).2 = 1 from rfl]
      simp [signOf, add_comm]
    have h3 := congrArg (fun L : ℝ × E₀ →L[ℝ] ℝ => L (@id (ℝ × E₀) ξ))
      (h1.mfderiv.symm.trans (mfderiv_eq_smul (hasMFDerivAt_flip_fst 1) hev).mfderiv)
    refine Prod.ext (h3.trans ?_) (Subsingleton.elim (α := E₀) _ _)
    exact one_mul _
  · set C : (R3 × ℝ) [⋀^Fin 1]→L[ℝ] (ℝ × E₀) := .ofSubsingleton ℝ (R3 × ℝ) (ℝ × E₀) 0
      ((ContinuousLinearMap.inl ℝ ℝ E₀).comp (ContinuousLinearMap.snd ℝ R3 ℝ))
    have hev : LieGroup.formInChart flipModel totalModel (coverForm V hV) p
        =ᶠ[𝓝[range totalModel] (extChartAt totalModel p p)] fun _ => C := by
      filter_upwards [extChartAt_target_mem_nhdsWithin p] with y hy
      have h1 := (hasMFDerivAt_total_snd V ((extChartAt totalModel p).symm y)).comp_hasMFDerivWithinAt
        y (mdifferentiableWithinAt_extChartAt_symm hy).hasMFDerivWithinAt
      have h2 : HasMFDerivWithinAt 𝓘(ℝ, R3 × ℝ) 𝓘(ℝ, ℝ) Prod.snd (range totalModel) y
          (ContinuousLinearMap.snd ℝ R3 ℝ) :=
        ((ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt
      have h3 := h1.congr_of_eventuallyEq (f₁ := Prod.snd) ?_ ?_
      · have hu : UniqueMDiffWithinAt 𝓘(ℝ, R3 × ℝ) (range totalModel) y :=
          uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (totalModel.uniqueDiffOn y
            (extChartAt_target_subset_range p hy))
        exact (show LieGroup.formInChart flipModel totalModel (coverForm V hV) p y =
            ContinuousAlternatingMap.ofSubsingleton ℝ (R3 × ℝ) (ℝ × E₀) (0 : Fin 1)
              ((ContinuousLinearMap.inl ℝ ℝ E₀).comp ((ContinuousLinearMap.snd ℝ R3 ℝ).comp
                (mfderivWithin 𝓘(ℝ, R3 × ℝ) totalModel (extChartAt totalModel p).symm
                  (range totalModel) y : R3 × ℝ →L[ℝ] R3 × ℝ))) from rfl).trans
          (congrArg (fun L : R3 × ℝ →L[ℝ] ℝ => ContinuousAlternatingMap.ofSubsingleton ℝ
            (R3 × ℝ) (ℝ × E₀) (0 : Fin 1) ((ContinuousLinearMap.inl ℝ ℝ E₀).comp L)) (hu.eq h3 h2))
      · filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy] with z hz
        exact (congrArg Prod.snd ((extChartAt totalModel p).right_inv hz)).symm
      · exact (congrArg Prod.snd ((extChartAt totalModel p).right_inv hy)).symm
    have h0 : ∀ u : Fin 2 → R3 × ℝ, extDerivWithin (fun _ : R3 × ℝ => C) (range totalModel)
        (extChartAt totalModel p p) u = 0 := fun u => by
      simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    unfold LieGroup.curvatureForm
    rw [lie_eq_zero, add_zero,
      hev.extDerivWithin_eq (hev.self_of_nhdsWithin (mem_range_self _))]
    exact h0 _

/-- The connection. -/
def connection (hV : (V : Set R3) ⊆ squareMap '' offAxis) : (bundle V hV).flatConnections flipModel totalModel (isSmooth_bundle V hV) :=
  ⟨coverForm V hV, coverForm_mem_flatConnections V hV⟩

/-! ### The punctured and the twice punctured plane -/

/-- `x₀ + i x₁`. -/
def planeCoord : R3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (coord 0) + Complex.I • Complex.ofRealCLM.comp (coord 1)

theorem planeCoord_apply (x : R3) : planeCoord x = (x 0 : ℂ) + Complex.I * (x 1 : ℂ) := by
  simp [planeCoord]

theorem planeCoord_halfTurn (x : R3) : planeCoord (halfTurn x) = -planeCoord x := by
  obtain ⟨a, b, -⟩ := halfTurn_coord x
  rw [planeCoord_apply, planeCoord_apply, a, b]
  push_cast
  ring

theorem planeCoord_ne_zero_iff (x : R3) : planeCoord x ≠ 0 ↔ x ∈ offAxis := by
  rw [planeCoord_apply, ne_eq, Complex.ext_iff, offAxis, Set.mem_ofPred_eq, not_and_or]
  simp

theorem sq_planeCoord (x : R3) : planeCoord x ^ 2 = planeCoord (squareMap x) := by
  obtain ⟨a, b, -⟩ := squareMap_coord x
  rw [planeCoord_apply, planeCoord_apply, a, b]
  push_cast
  linear_combination (x 1 : ℂ) ^ 2 * Complex.I_sq

theorem squareMap_surjOn_offAxis : offAxis ⊆ squareMap '' offAxis := by
  intro w hw
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (planeCoord w) (n := 2) two_pos
  have hz0 : z ≠ 0 := fun h => (planeCoord_ne_zero_iff w).2 hw (by rw [← hz, h]; simp)
  refine ⟨!₂[z.re, z.im, w 2], ?_, ?_⟩
  · by_contra h
    simp [offAxis] at h
    exact hz0 (Complex.ext (by simpa using h.1) (by simpa using h.2))
  · have h0 := congrArg Complex.re hz
    have h1 := congrArg Complex.im hz
    simp [planeCoord_apply, sq] at h0 h1
    ext i
    fin_cases i <;> simp [squareMap] <;> linarith

/-- The complement of the axis. -/
def punctured : TopologicalSpace.Opens R3 :=
  ⟨offAxis, (isOpen_ne_fun (coord 0).continuous continuous_const).union
    (isOpen_ne_fun (coord 1).continuous continuous_const)⟩

/-- The complement of the axis and of its translate by the first coordinate vector. -/
def twicePunctured : TopologicalSpace.Opens R3 :=
  ⟨{x | planeCoord x ≠ 0} ∩ {x | planeCoord x ≠ 1},
    (isOpen_ne_fun planeCoord.continuous continuous_const).inter
      (isOpen_ne_fun planeCoord.continuous continuous_const)⟩

theorem punctured_subset : (punctured : Set R3) ⊆ squareMap '' offAxis := squareMap_surjOn_offAxis

theorem twicePunctured_subset : (twicePunctured : Set R3) ⊆ squareMap '' offAxis := fun x hx =>
  squareMap_surjOn_offAxis ((planeCoord_ne_zero_iff x).1 hx.1)

end Gauge.SquaringCover
