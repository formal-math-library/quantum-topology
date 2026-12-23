import Canon.Lemmas.SharedLemmasB.GenericTangle
import Canon.Other.Proofs.Knot.Tangle.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Tangles in a slab and tangles in a box

A tangle `Canon.Tangle n m` lies in the slab `ℝ² × [0, 1]`, ends at the points with the coordinates
`1, 2, …` on two lines and is vertical near its ends.  A tangle `Tangle X` lies in a box of any
size and ends at any points of two lines; its skeleton `X` lists the components and their ends.
Every tangle in the slab becomes one in a box when the slab is squeezed into the box.  Conversely a
tangle in a box of height one with the same ends, vertical near them, is a tangle in the slab.

## Main definitions

* `Published.Links.SqueezedTangle.toBox`: the tangle in the slab, squeezed into a box.
* `Published.Links.SqueezedTangle.ofBox`: a tangle in a box, with the same curves in the slab.
* `Published.Links.SqueezedTangle.pointEquiv`: the points of the two tangles correspond.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Published.Links.SqueezedTangle

/-- The slab `ℝ² × [0, 1]` squeezed into the box `(0, π) × (-1, 1) × [0, 1]`. -/
def squeeze (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[arctan (p 0) + π / 2, arctan (p 1) / (π / 2), p 2]

/-- The first coordinate of a squeezed point. -/
@[simp] theorem squeeze_zero (p : EuclideanSpace ℝ (Fin 3)) :
    squeeze p 0 = arctan (p 0) + π / 2 := rfl

/-- The second coordinate of a squeezed point. -/
@[simp] theorem squeeze_one (p : EuclideanSpace ℝ (Fin 3)) :
    squeeze p 1 = arctan (p 1) / (π / 2) := rfl

/-- The height of a squeezed point. -/
@[simp] theorem squeeze_two (p : EuclideanSpace ℝ (Fin 3)) : squeeze p 2 = p 2 := rfl

/-- Squeezing is injective. -/
theorem squeeze_injective : Function.Injective squeeze := fun p q h => by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp only [squeeze_zero, squeeze_one, squeeze_two] at h0 h1 h2
  ext i
  fin_cases i
  · exact arctan_injective (add_right_cancel h0)
  · exact arctan_injective ((div_left_inj' (by positivity)).1 h1)
  · exact h2

/-- Squeezing is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze := by
  have h : ∀ i, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    contDiff_euclidean.1 contDiff_id
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_arctan.comp (h 0)).add contDiff_const
  · exact (contDiff_arctan.comp (h 1)).div_const _
  · exact h 2

/-- The open slab goes into the open box. -/
theorem squeeze_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 ∈ Ioo 0 1) :
    squeeze p ∈ tangleBoxInterior π 1 := by
  have h0 := arctan_mem_Ioo (p 0)
  have h1 := arctan_mem_Ioo (p 1)
  have hπ : 0 < π / 2 := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hp⟩
  · rw [squeeze_zero]; linarith [h0.1]
  · rw [squeeze_zero]; linarith [h0.2]
  · rw [squeeze_one, lt_div_iff₀ hπ]; linarith [h1.1]
  · rw [squeeze_one, div_lt_iff₀ hπ]; linarith [h1.2]

/-- The velocity of a squeezed curve. -/
theorem hasDerivAt_squeeze {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => squeeze (γ s))
      !₂[1 / (1 + γ t 0 ^ 2) * v 0, 1 / (1 + γ t 1 ^ 2) * v 1 / (π / 2), v 2] t := by
  have hi : ∀ i : Fin 3, HasDerivAt (fun s => γ s i) (v i) t := fun i =>
    (PiLp.hasFDerivAt_apply 2 (𝕜 := ℝ) (γ t) i).comp_hasDerivAt t h
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (f := fun s => ![arctan (γ s 0) + π / 2, arctan (γ s 1) / (π / 2), γ s 2])
    (f' := ![1 / (1 + γ t 0 ^ 2) * v 0, 1 / (1 + γ t 1 ^ 2) * v 1 / (π / 2), v 2])
    (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact (hi 0).arctan.add_const _
  · exact (hi 1).arctan.div_const _
  · exact hi 2

/-- Squeezing keeps immersed curves immersed. -/
theorem deriv_squeeze_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) {t : ℝ}
    (h : deriv γ t ≠ 0) :
    deriv (fun s => squeeze (γ s)) t ≠ 0 := fun h0 => h (by
  rw [(hasDerivAt_squeeze ((hγ.differentiable (by simp)) t).hasDerivAt).deriv] at h0
  have hi := fun i : Fin 3 => congrArg (· i) h0
  have hd : ∀ x : ℝ, 1 / (1 + x ^ 2) ≠ 0 := fun x => by positivity
  ext i
  fin_cases i
  · exact (mul_eq_zero.1 (hi 0)).resolve_left (hd _)
  · exact (mul_eq_zero.1 ((div_eq_zero_iff.1 (hi 1)).resolve_right (by positivity))).resolve_left
      (hd _)
  · exact hi 2)

variable {n m : ℕ} (T : Canon.Tangle n m)

/-- The skeleton of a tangle in the slab: its circles and arcs, and the ends of the arcs. -/
@[simps]
def skeleton : TangleSkeleton where
  circles := T.numCircles
  arcs := T.numArcs
  top := m
  bottom := n
  ends := ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans (T.endpoint.trans (Equiv.sumComm _ _))

/-- The parameter in `[0, 1)` of a point of a circle. -/
def circleParam (z : Circle) : ℝ := Int.fract (Complex.arg (z : ℂ) / (2 * π))

/-- The parameter lies in `[0, 1)`. -/
theorem circleParam_mem (z : Circle) : circleParam z ∈ Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- A point of the circle is determined by its parameter. -/
theorem circleParam_injective : Function.Injective circleParam := fun z z' h => by
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h
  have e : Circle.exp (Complex.arg (z : ℂ)) = Circle.exp (Complex.arg (z' : ℂ)) := by
    refine Circle.exp_eq_exp.2 ⟨k, ?_⟩
    field_simp at hk
    linarith
  rwa [Circle.exp_arg, Circle.exp_arg] at e

/-- A circle of a tangle at the parameter of the point with a given angle. -/
theorem circle_circleParam_exp (i : Fin T.numCircles) (t : ℝ) :
    T.circle i (circleParam (Circle.exp t)) = T.circle i (t / (2 * π)) := by
  have hf : ∀ u : ℝ, T.circle i (Int.fract u) = T.circle i u := fun u => by
    have := ((T.periodic_circle i).int_mul ⌊u⌋).sub_eq u
    rwa [mul_one] at this
  rw [circleParam, hf, TangleB.periodic_apply_arg_exp (T.periodic_circle i)]

/-- The tangle `Canon.Tangle` in the slab, squeezed into the box `(0, π) × (-1, 1) × (0, 1)`, as a
`Tangle`. -/
def toBox : _root_.Tangle (skeleton T) where
  width := π
  height := 1
  width_pos := pi_pos
  height_pos := one_pos
  circ i z := squeeze (T.circle i (circleParam z))
  arc i t := squeeze (T.arc i t)
  circ_contDiff i := by
    rw [funext fun t => congrArg squeeze (circle_circleParam_exp T i t)]
    exact contDiff_squeeze.comp ((T.contDiff_circle i).comp (contDiff_id.div_const _))
  arc_contDiff i := contDiff_squeeze.comp (T.contDiff_arc i)
  circ_deriv_ne_zero i t := by
    rw [funext fun t => congrArg squeeze (circle_circleParam_exp T i t)]
    refine deriv_squeeze_ne_zero ((T.contDiff_circle i).comp (contDiff_id.div_const _)) ?_
    simp only [Function.comp_def, id, div_eq_inv_mul]
    rw [deriv_comp_mul_left]
    exact smul_ne_zero (by positivity) (T.deriv_circle_ne_zero i _)
  arc_deriv_ne_zero i t ht := deriv_squeeze_ne_zero (T.contDiff_arc i) (T.deriv_arc_ne_zero i t ht)
  injective := by
    have key := fun (c c' : Fin T.numArcs ⊕ Fin T.numCircles) (t t' : ℝ) h h' e =>
      Prod.ext_iff.1 (T.injOn (x₁ := (c, t)) (x₂ := (c', t')) h h' (squeeze_injective e))
    rintro (⟨i, z⟩ | ⟨i, t⟩) (⟨i', z'⟩ | ⟨i', t'⟩) h
    · obtain ⟨h1, h2⟩ := key (.inr i) (.inr i') _ _ (circleParam_mem z) (circleParam_mem z') h
      rw [Sum.inr_injective h1, circleParam_injective h2]
    · exact absurd (key (.inr i) (.inl i') _ _ (circleParam_mem z) t'.2 h).1 Sum.inr_ne_inl
    · exact absurd (key (.inl i) (.inr i') _ _ t.2 (circleParam_mem z') h).1 Sum.inl_ne_inr
    · obtain ⟨h1, h2⟩ := key (.inl i) (.inl i') _ _ t.2 t'.2 h
      rw [Sum.inl_injective h1, Subtype.ext h2]
  topX k := arctan ((k : ℝ) + 1) + π / 2
  bottomX k := arctan ((k : ℝ) + 1) + π / 2
  topX_strictMono k l h := by
    have : (k : ℝ) < l := by exact_mod_cast h
    simpa using arctan_strictMono (by linarith : (k : ℝ) + 1 < l + 1)
  bottomX_strictMono k l h := by
    have : (k : ℝ) < l := by exact_mod_cast h
    simpa using arctan_strictMono (by linarith : (k : ℝ) + 1 < l + 1)
  topX_mem k := by
    have := arctan_mem_Ioo ((k : ℝ) + 1)
    constructor <;> linarith [this.1, this.2]
  bottomX_mem k := by
    have := arctan_mem_Ioo ((k : ℝ) + 1)
    constructor <;> linarith [this.1, this.2]
  arc_end i b := by
    have h := T.arc_endpoint i (finTwoEquiv.symm b)
    have hb : (((finTwoEquiv.symm b : Fin 2) : ℕ) : ℝ) = if b then 1 else 0 := by
      cases b <;> simp [finTwoEquiv]
    rw [hb] at h
    show squeeze (T.arc i _) = Sum.elim _ _ (T.endpoint (i, finTwoEquiv.symm b)).swap
    rw [h]
    rcases T.endpoint (i, finTwoEquiv.symm b) with k | k <;>
    · simp only [Canon.tangleBoundaryPoint, squeeze, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl,
        Sum.swap_inr, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        arctan_zero, zero_div]
      rfl
  circ_mem i z := squeeze_mem (T.circle_mem_slab i _)
  arc_mem i t ht := squeeze_mem (T.arc_mem_slab i t ht)

/-- The points of a tangle in the slab, each with the component and the parameter. -/
abbrev Param : Type := {p : T.Component × ℝ // p.2 ∈ T.domain p.1}

/-- The parameter of the point with a given angle in the first turn. -/
theorem circleParam_exp {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    circleParam (Circle.exp (2 * π * t)) = t := by
  rw [circleParam, TangleB.periodic_apply_arg_exp (f := Int.fract) fun u => Int.fract_add_one u,
    mul_div_cancel_left₀ _ two_pi_pos.ne', Int.fract_eq_self.2 ht]

/-- A point of the circle has the angle given by its parameter. -/
theorem exp_circleParam (z : Circle) : Circle.exp (2 * π * circleParam z) = z :=
  circleParam_injective (circleParam_exp (circleParam_mem z))

/-- The points of the skeleton correspond to the points of the tangle in the slab. -/
def pointEquiv : (skeleton T).Point ≃ Param T where
  toFun := Sum.elim (fun p => ⟨(.inr p.1, circleParam p.2), circleParam_mem p.2⟩)
    fun p => ⟨(.inl p.1, p.2), p.2.2⟩
  invFun p := match p with
    | ⟨(.inl i, t), ht⟩ => .inr (i, ⟨t, ht⟩)
    | ⟨(.inr i, t), _⟩ => .inl (i, Circle.exp (2 * π * t))
  left_inv p := by
    rcases p with ⟨i, z⟩ | ⟨i, t⟩
    · exact congrArg (fun z => Sum.inl (i, z)) (exp_circleParam z)
    · rfl
  right_inv p := by
    rcases p with ⟨⟨i | i, t⟩, ht⟩
    · rfl
    · exact Subtype.ext (Prod.ext rfl (circleParam_exp ht))

/-- The points of the tangle in the box are the squeezed points of the tangle in the slab. -/
theorem toFun_toBox (p : (skeleton T).Point) :
    (toBox T).toFun p = squeeze (T.curve (pointEquiv T p).1.1 (pointEquiv T p).1.2) := by
  rcases p with ⟨i, z⟩ | ⟨i, t⟩ <;> rfl

/-- The ratio of the velocities of the two parametrisations of a component. -/
def speed : (skeleton T).Point → ℝ := Sum.elim (fun _ => (2 * π)⁻¹) fun _ => 1

/-- The ratio of the velocities is not zero. -/
theorem speed_ne_zero (p : (skeleton T).Point) : speed T p ≠ 0 := by
  rcases p with p | p
  · exact inv_ne_zero two_pi_pos.ne'
  · exact one_ne_zero

/-- The velocity of the tangle in the box is that of the squeezed tangle in the slab, up to the
change of parameter. -/
theorem velocity_toBox (p : (skeleton T).Point) :
    (toBox T).velocity p = speed T p • deriv (fun t => squeeze (T.curve (pointEquiv T p).1.1 t))
      (pointEquiv T p).1.2 := by
  rcases p with ⟨i, z⟩ | ⟨i, t⟩
  · obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) 1, Circle.exp (2 * π * t) = z :=
      ⟨circleParam z, circleParam_mem z, exp_circleParam z⟩
    refine (SharedLemmasB.GenericTangle.velocity_exp (toBox T) i (2 * π * t)).trans ?_
    change deriv (fun s => squeeze (T.circle i (circleParam (Circle.exp s)))) (2 * π * t) =
      (2 * π)⁻¹ • deriv (fun s => squeeze (T.circle i s)) (circleParam (Circle.exp (2 * π * t)))
    rw [funext fun t => congrArg squeeze (circle_circleParam_exp T i t), circleParam_exp ht]
    simp only [div_eq_inv_mul]
    rw [deriv_comp_mul_left (2 * π)⁻¹ fun s => squeeze (T.circle i s),
      inv_mul_cancel_left₀ two_pi_pos.ne']
  · exact (one_smul ℝ _).symm

section OfBox

variable {X : TangleSkeleton} (S : _root_.Tangle X)

/-- A tangle in a box that is a tangle in the slab: the box has height one, the end points are those
with the coordinates `1, 2, …` and the arcs are vertical near them. -/
structure IsStandard : Prop where
  /-- The box has height one. -/
  height : S.height = 1
  /-- The upper ends. -/
  topX : ∀ k, S.topX k = (k : ℝ) + 1
  /-- The lower ends. -/
  bottomX : ∀ k, S.bottomX k = (k : ℝ) + 1
  /-- The arcs are vertical near their ends. -/
  vertical : S.VerticalNearEnds

variable {S}

/-- A coordinate of a curve whose velocity has no component in its direction is constant. -/
theorem eq_of_vertical {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) {i : Fin 3}
    {a b : ℝ} (h : ∀ s ∈ Icc a b, deriv γ s i = 0) {t : ℝ} (ht : t ∈ Icc a b) :
    γ t i = γ a i := by
  have hd : ∀ s, HasDerivAt (fun u => γ u i) (deriv γ s i) s := fun s =>
    (PiLp.hasFDerivAt_apply 2 (𝕜 := ℝ) (γ s) i).comp_hasDerivAt s
      ((hγ.differentiable (by simp)) s).hasDerivAt
  exact constant_of_has_deriv_right_zero (f := fun u => γ u i)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s hs => by simpa [h s (Ico_subset_Icc_self hs)] using (hd s).hasDerivWithinAt) t ht

/-- A tangle `Tangle` in a box of height one, with the ends of tangles in the slab and vertical near
them, as a tangle `Canon.Tangle` in the slab.  The curves are the same. -/
def ofBox (h : IsStandard S) : Canon.Tangle X.bottom X.top where
  numArcs := X.arcs
  numCircles := X.circles
  arc := S.arc
  circle i t := S.circ i (Circle.exp (2 * π * t))
  contDiff_arc := S.arc_contDiff
  contDiff_circle i := (S.circ_contDiff i).comp (contDiff_const.mul contDiff_id)
  periodic_circle i t := by
    have : Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t) := by
      rw [mul_add, mul_one]
      exact Circle.periodic_exp _
    simp only [this]
  deriv_arc_ne_zero := S.arc_deriv_ne_zero
  deriv_circle_ne_zero i t := by
    rw [deriv_comp_mul_left (2 * π) fun s => S.circ i (Circle.exp s)]
    exact smul_ne_zero two_pi_pos.ne' (S.circ_deriv_ne_zero i _)
  injOn := by
    rintro ⟨i | i, t⟩ ht ⟨j | j, u⟩ hu e
    · have := S.injective (a₁ := .inr (i, ⟨t, ht⟩)) (a₂ := .inr (j, ⟨u, hu⟩)) e
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 (Sum.inr_injective this)
      exact Prod.ext rfl (congrArg Subtype.val h)
    · exact absurd (S.injective (a₁ := .inr (i, ⟨t, ht⟩)) (a₂ := .inl (j, _)) e) Sum.inr_ne_inl
    · exact absurd (S.injective (a₁ := .inl (i, _)) (a₂ := .inr (j, ⟨u, hu⟩)) e) Sum.inl_ne_inr
    · have := S.injective (a₁ := .inl (i, _)) (a₂ := .inl (j, _)) e
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 (Sum.inl_injective this)
      exact Prod.ext rfl ((circleParam_exp ht).symm.trans
        ((congrArg circleParam h).trans (circleParam_exp hu)))
  arc_mem_slab i t ht := h.height ▸ (S.arc_mem i t ht).2.2
  circle_mem_slab i t := h.height ▸ (S.circ_mem i _).2.2
  endpoint := ((Equiv.refl _).prodCongr finTwoEquiv).trans (X.ends.trans (Equiv.sumComm _ _))
  arc_endpoint i b := by
    have hb : ((b : ℕ) : ℝ) = if finTwoEquiv b then 1 else 0 := by
      fin_cases b <;> simp [finTwoEquiv]
    rw [hb, S.arc_end i (finTwoEquiv b)]
    show _ = Canon.tangleBoundaryPoint (X.ends (i, finTwoEquiv b)).swap
    rcases X.ends (i, finTwoEquiv b) with k | k
    · simp only [Sum.elim_inl, h.topX, h.height]
      rfl
    · simp only [Sum.elim_inr, h.bottomX]
      rfl
  vertical_near_endpoint i b := by
    obtain ⟨ε, hε, hv⟩ := h.vertical
    refine ⟨ε, hε, fun t ht hd => ?_⟩
    fin_cases b
    · have ht' : t ∈ Icc 0 ε := ⟨ht.1, by simpa [abs_of_nonneg ht.1] using hd.le⟩
      simp only [Nat.cast_zero]
      exact ⟨eq_of_vertical (S.arc_contDiff i) (fun s hs => (hv i s (.inl hs)).1) ht',
        eq_of_vertical (S.arc_contDiff i) (fun s hs => (hv i s (.inl hs)).2) ht'⟩
    · have ht' : t ∈ Icc (1 - ε) 1 := ⟨by
        simp only [Nat.cast_one, abs_lt] at hd
        linarith [hd.1], ht.2⟩
      have h1 : (1 : ℝ) ∈ Icc (1 - ε) 1 := ⟨by linarith, le_rfl⟩
      simp only [Nat.cast_one]
      have key : ∀ j : Fin 3, (∀ s ∈ Icc (1 - ε) 1, deriv (S.arc i) s j = 0) →
          S.arc i t j = S.arc i 1 j := fun j hj =>
        (eq_of_vertical (S.arc_contDiff i) hj ht').trans
          (eq_of_vertical (S.arc_contDiff i) hj h1).symm
      exact ⟨key 0 fun s hs => (hv i s (.inr hs)).1, key 1 fun s hs => (hv i s (.inr hs)).2⟩

/-- The points are the same. -/
theorem toFun_eq_curve_ofBox (h : IsStandard S) (p : X.Point) : S.toFun p =
    (ofBox h).curve (pointEquiv (ofBox h) p).1.1 (pointEquiv (ofBox h) p).1.2 := by
  rcases p with ⟨i, z⟩ | ⟨i, t⟩
  · exact congrArg (S.circ i) (exp_circleParam z).symm
  · rfl

/-- The velocities are the same, up to the change of parameter. -/
theorem velocity_eq_deriv_ofBox (h : IsStandard S) (p : X.Point) : S.velocity p =
    speed (ofBox h) p • deriv ((ofBox h).curve (pointEquiv (ofBox h) p).1.1)
      (pointEquiv (ofBox h) p).1.2 := by
  rcases p with ⟨i, z⟩ | ⟨i, t⟩
  · obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) 1, Circle.exp (2 * π * t) = z :=
      ⟨circleParam z, circleParam_mem z, exp_circleParam z⟩
    refine (SharedLemmasB.GenericTangle.velocity_exp S i (2 * π * t)).trans ?_
    change _ = (2 * π)⁻¹ • deriv (fun s => S.circ i (Circle.exp (2 * π * s)))
      (circleParam (Circle.exp (2 * π * t)))
    rw [deriv_comp_mul_left (2 * π) fun s => S.circ i (Circle.exp s), circleParam_exp ht,
      inv_smul_smul₀ two_pi_pos.ne']
  · exact (one_smul ℝ _).symm

end OfBox

end Published.Links.SqueezedTangle
