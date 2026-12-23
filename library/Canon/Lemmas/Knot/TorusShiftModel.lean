/-
Tori in the complement of the great circle, stacked along a line and shifted.
-/
import Canon.Lemmas.Knot.GreatCircleCover

/-!
# Stacked tori in the complement of the great circle

The space `ℝ × S¹ × S¹` is mapped off the great circle `x₂ = x₃ = 0` by
`(r, u, v) ↦ (a r · u, b r · v)` with `a r = sin r / 2` and `a² + b² = 1`, and shifted by one
along the line.  Here the loop `{0} × S¹ × {1}` and its translate bound an annulus, which the
loop `{1/3} × {1} × S¹` crosses once.

* `Knot.TorusShiftModel.alphaLoop`, `Knot.TorusShiftModel.betaLoop`,
  `Knot.TorusShiftModel.annulus`, `Knot.TorusShiftModel.singularChainBoundary_annulus`
* `Knot.TorusShiftModel.fderiv_alphaCoord`, `Knot.TorusShiftModel.fderiv_highCoord`
-/

namespace Knot.TorusShiftModel

open scoped Manifold ContDiff
open GreatCircleCover
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Real

noncomputable section

/-- The stacked tori. -/
abbrev Stack : Type := ℝ × Circle × Circle

/-- The shift by one along the line. -/
def shift : Stack ≃ₜ Stack :=
  (Homeomorph.addRight (1 : ℝ)).prodCongr (Homeomorph.refl (Circle × Circle))

/-- The `k`-th shift adds `k` to the line coordinate. -/
theorem shift_zpow_apply (k : ℤ) (e : Stack) : (shift ^ k) e = (e.1 + k, e.2) := by
  have hnat : ∀ (n : ℕ) (e : Stack), (shift ^ n) e = (e.1 + n, e.2) := by
    intro n
    induction n with
    | zero => intro e; simp
    | succ n ih =>
      intro e
      rw [pow_succ, Homeomorph.mul_apply, ih]
      simp [shift, add_assoc, add_comm (1 : ℝ)]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hnat n e
  · apply (shift ^ (n : ℤ)).injective
    rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
    simp [hnat]

/-- The radius of the first circle. -/
def radius₁ (r : ℝ) : ℝ := Real.sin r / 2

/-- The radius of the second circle. -/
def radius₂ (r : ℝ) : ℝ := √(1 - radius₁ r ^ 2)

/-- The square of the first radius is less than one. -/
theorem radius₂_sq_pos (r : ℝ) : 0 < 1 - radius₁ r ^ 2 := by
  unfold radius₁
  nlinarith [Real.sin_sq_le_one r]

/-- The second radius is positive. -/
theorem radius₂_pos (r : ℝ) : 0 < radius₂ r := Real.sqrt_pos.2 (radius₂_sq_pos r)

/-- A point of the stack in space. -/
def point (e : Stack) : EuclideanSpace ℝ (Fin 4) :=
  !₂[radius₁ e.1 * (e.2.1 : ℂ).re, radius₁ e.1 * (e.2.1 : ℂ).im,
    radius₂ e.1 * (e.2.2 : ℂ).re, radius₂ e.1 * (e.2.2 : ℂ).im]

/-- The last entry of a triple. -/
theorem cons_two (a b c : ℝ) : ![a, b, c] 2 = c := rfl

/-- The squares of the real and imaginary parts of a point of the circle add to one. -/
theorem sq_re_add_sq_im (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith

/-- The map of the stack into the complement of the great circle. -/
def toComplement (e : Stack) : SphereTube.greatCircle.complement :=
  ⟨⟨point e, by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      Sphere3.norm_sq_eq]
    simp [point, radius₂, mul_pow, sq_sqrt (radius₂_sq_pos e.1).le]
    linear_combination radius₁ e.1 ^ 2 * sq_re_add_sq_im e.2.1 +
      (1 - radius₁ e.1 ^ 2) * sq_re_add_sq_im e.2.2⟩, by
    refine (Link.mem_complement _ _).2 fun i s hs => ?_
    have h2 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => z.1 2) hs
    have h3 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => z.1 3) hs
    simp only [SphereTube.coe_greatCircle] at h2 h3
    simp [point, (radius₂_pos e.1).ne'] at h2 h3
    have := sq_re_add_sq_im e.2.2
    simp_all⟩

/-- The point of the circle at the time `s` of the unit interval. -/
def wind (s : ℝ) : Circle := Circle.exp (2 * π * (s - 1 / 2))

/-- At half time the winding is at `1`. -/
theorem wind_half' : wind 2⁻¹ = 1 := by simp [wind]

/-- The winding returns to its start at time one. -/
theorem wind_one : wind 1 = wind 0 := by
  rw [wind, wind, show 2 * π * ((1 : ℝ) - 1 / 2) = 2 * π * (0 - 1 / 2) + 2 * π by ring,
    Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- On the unit interval the winding is at `1` only at half time. -/
theorem eq_half_of_wind_eq_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (h : wind s = 1) :
    s = 1 / 2 := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have hs : s - 1 / 2 = (n : ℝ) := by
    have : (s - 1 / 2) * (2 * π) = (n : ℝ) * (2 * π) := by linarith
    exact mul_right_cancel₀ (by positivity) this
  have hn1 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have hn2 : ((-1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
  obtain rfl : n = 0 := by
    have := Int.cast_lt.1 hn1
    have := Int.cast_lt.1 hn2
    omega
  simpa [sub_eq_zero] using hs

/-- A simplex of the stack given by its three coordinates. -/
def coordSimplex {m : ℕ} (r s w : (Fin (m + 1) → ℝ) → ℝ) (hr : Continuous r) (hs : Continuous s)
    (hw : Continuous w) : C(stdSimplex ℝ (Fin (m + 1)), Stack) :=
  ⟨fun x => (r x.1, wind (s x.1), wind (w x.1)), by unfold wind; fun_prop⟩

/-- The crossing loop `{1/3} × {1} × S¹`. -/
def alphaArc : C(stdSimplex ℝ (Fin 2), Stack) :=
  coordSimplex (fun _ => 1 / 3) (fun _ => 1 / 2) (fun x => x 1) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- The loop `{0} × S¹ × {1}`. -/
def betaArc : C(stdSimplex ℝ (Fin 2), Stack) :=
  coordSimplex (fun _ => 0) (fun x => x 1) (fun _ => 1 / 2) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- The half of the annulus below the diagonal. -/
def lowTriangle : C(stdSimplex ℝ (Fin 3), Stack) :=
  coordSimplex (fun y => y 1 + y 2) (fun y => y 2) (fun _ => 1 / 2) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- The half of the annulus above the diagonal. -/
def highTriangle : C(stdSimplex ℝ (Fin 3), Stack) :=
  coordSimplex (fun y => y 2) (fun y => y 1 + y 2) (fun _ => 1 / 2) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- The crossing loop as a singular simplex. -/
def alphaSimplex : (TopCat.toSSet.obj (TopCat.of Stack)) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋1⦌)).symm alphaArc

/-- The loop of the torus as a singular simplex. -/
def betaSimplex : (TopCat.toSSet.obj (TopCat.of Stack)) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋1⦌)).symm betaArc

/-- The lower triangle as a singular simplex. -/
def lowSimplex : (TopCat.toSSet.obj (TopCat.of Stack)) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋2⦌)).symm lowTriangle

/-- The upper triangle as a singular simplex. -/
def highSimplex : (TopCat.toSSet.obj (TopCat.of Stack)) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋2⦌)).symm highTriangle

/-- The crossing loop as a chain. -/
def alphaLoop : singularChain Stack 1 := Finsupp.single alphaSimplex 1

/-- The loop of the torus as a chain. -/
def betaLoop : singularChain Stack 1 := Finsupp.single betaSimplex 1

/-- The annulus between the loop and its translate. -/
def annulus : singularChain Stack 2 :=
  Finsupp.single lowSimplex 1 - Finsupp.single highSimplex 1

/-- A coordinate arc with equal ends is a cycle. -/
theorem singularChainBoundary_arc (r s w : (Fin 2 → ℝ) → ℝ) (hr : Continuous r)
    (hs : Continuous s) (hw : Continuous w) (h : r ![0, 1] = r ![1, 0] ∧
      wind (s ![0, 1]) = wind (s ![1, 0]) ∧ wind (w ![0, 1]) = wind (w ![1, 0])) :
    singularChainBoundary Stack 1 (Finsupp.single
      ((TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋1⦌)).symm (coordSimplex r s w hr hs hw)) 1) =
      0 := by
  have hval : ∀ z : stdSimplex ℝ (Fin 1),
      (stdSimplex.map (Fin.succ : Fin 1 → Fin 2) z).1 = ![0, 1] ∧
        (stdSimplex.map (Fin.succAbove (1 : Fin 2)) z).1 = ![1, 0] := fun z => by
    have hz : z.1 0 = 1 := by simpa using z.2.2
    constructor <;>
      (funext i
       show FunOnFinite.linearMap ℝ ℝ _ z.1 i = _
       fin_cases i <;> simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, hz])
  have hglue : (TopCat.toSSet.obj (TopCat.of Stack)).δ 0
      ((TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋1⦌)).symm (coordSimplex r s w hr hs hw)) =
      (TopCat.toSSet.obj (TopCat.of Stack)).δ 1
        ((TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋1⦌)).symm
          (coordSimplex r s w hr hs hw)) := by
    refine (TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋0⦌)).injective
      (ContinuousMap.ext fun z => ?_)
    rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
    simp [coordSimplex, (hval z).1, (hval z).2, h]
  simp [singularChainBoundary, Fin.sum_univ_two, Finsupp.mapDomain_single, hglue]

/-- The crossing loop is a cycle. -/
theorem singularChainBoundary_alphaLoop : singularChainBoundary Stack 1 alphaLoop = 0 :=
  singularChainBoundary_arc _ _ _ _ _ _ (by simp [wind_one])

/-- The loop of the torus is a cycle. -/
theorem singularChainBoundary_betaLoop : singularChainBoundary Stack 1 betaLoop = 0 :=
  singularChainBoundary_arc _ _ _ _ _ _ (by simp [wind_one])

/-- The boundary of the annulus is the translate of the loop less the loop. -/
theorem singularChainBoundary_annulus :
    singularChainBoundary Stack 2 annulus =
      Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋1⦌)).symm
        ((shift : C(Stack, Stack)).comp betaArc)) 1 - betaLoop := by
  have hval : ∀ (z : stdSimplex ℝ (Fin 2)),
      (stdSimplex.map (Fin.succ : Fin 2 → Fin 3) z).1 = ![0, z.1 0, z.1 1] ∧
        (stdSimplex.map (Fin.succAbove (1 : Fin 3)) z).1 = ![z.1 0, 0, z.1 1] ∧
        (stdSimplex.map (Fin.succAbove (2 : Fin 3)) z).1 = ![z.1 0, z.1 1, 0] := fun z => by
    refine ⟨?_, ?_, ?_⟩ <;>
      (funext i
       show FunOnFinite.linearMap ℝ ℝ _ z.1 i = _
       fin_cases i <;>
        simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two,
          Fin.succAbove, Fin.castSucc, Fin.succ, Fin.castAdd])
  have hz : ∀ z : stdSimplex ℝ (Fin 2), z.1 0 + z.1 1 = 1 := fun z => by
    simpa [Fin.sum_univ_two] using z.2.2
  have e : ∀ (i : Fin 3) (g : C(stdSimplex ℝ (Fin 3), Stack)) (g' : C(stdSimplex ℝ (Fin 2), Stack)),
      (∀ z, g (stdSimplex.map i.succAbove z) = g' z) →
      (TopCat.toSSet.obj (TopCat.of Stack)).δ i
        ((TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋2⦌)).symm g) =
      (TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋1⦌)).symm g' := fun i g g' hg => by
    refine (TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋1⦌)).injective
      (ContinuousMap.ext fun z => ?_)
    rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hg]
  let diag : C(stdSimplex ℝ (Fin 2), Stack) :=
    coordSimplex (fun x => x 1) (fun x => x 1) (fun _ => 1 / 2) (by fun_prop) (by fun_prop)
      (by fun_prop)
  let side : C(stdSimplex ℝ (Fin 2), Stack) :=
    coordSimplex (fun x => x 1) (fun _ => 0) (fun _ => 1 / 2) (by fun_prop) (by fun_prop)
      (by fun_prop)
  have l0 := e 0 lowTriangle ((shift : C(Stack, Stack)).comp betaArc) fun z => by
    simp [lowTriangle, betaArc, coordSimplex, shift, (hval z).1, hz z]
  have l1 := e 1 lowTriangle diag fun z => by simp [lowTriangle, diag, coordSimplex, (hval z).2.1]
  have l2 := e 2 lowTriangle side fun z => by simp [lowTriangle, side, coordSimplex, (hval z).2.2]
  have h0 := e 0 highTriangle side fun z => by
    simp [highTriangle, side, coordSimplex, (hval z).1, hz z, wind_one]
  have h1 := e 1 highTriangle diag fun z => by simp [highTriangle, diag, coordSimplex, (hval z).2.1]
  have h2 := e 2 highTriangle betaArc fun z => by
    simp [highTriangle, betaArc, coordSimplex, (hval z).2.2]
  have hb : ∀ σ : (TopCat.toSSet.obj (TopCat.of Stack)) _⦋2⦌,
      singularChainBoundary Stack 2 (Finsupp.single σ 1) =
        (Finsupp.single ((TopCat.toSSet.obj (TopCat.of Stack)).δ 0 σ) 1 -
          Finsupp.single ((TopCat.toSSet.obj (TopCat.of Stack)).δ 1 σ) 1 +
          Finsupp.single ((TopCat.toSSet.obj (TopCat.of Stack)).δ 2 σ) 1 : singularChain Stack 1) :=
    fun σ => by
      simp [singularChainBoundary, Fin.sum_univ_three, Finsupp.mapDomain_single, sub_eq_add_neg,
        add_assoc]
  simp only [annulus, map_sub, hb, betaLoop, betaSimplex, lowSimplex, highSimplex, l0, l1, l2, h0,
    h1, h2]
  abel

/-- The point of the stack with given coordinates, in space. -/
def torusCoord (r s w : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[radius₁ r * Real.cos (2 * π * (s - 1 / 2)), radius₁ r * Real.sin (2 * π * (s - 1 / 2)),
    radius₂ r * Real.cos (2 * π * (w - 1 / 2)), radius₂ r * Real.sin (2 * π * (w - 1 / 2))]

/-- The point of given coordinates in space is `torusCoord`. -/
theorem point_wind (r s w : ℝ) : point (r, wind s, wind w) = torusCoord r s w := by
  simp only [point, torusCoord, wind, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The crossing loop in coordinates. -/
def alphaCoord (v : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin 4) := torusCoord (1 / 3) (1 / 2) (v 0)

/-- The upper triangle in coordinates. -/
def highCoord (v : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 4) := torusCoord (v 1) (v 0 + v 1) (1 / 2)

/-- The crossing loop in space is `alphaCoord`. -/
theorem point_alphaArc (x : stdSimplex ℝ (Fin 2)) :
    point (alphaArc x) = alphaCoord (Fin.tail x.1) := by
  simpa [alphaArc, coordSimplex, alphaCoord, Fin.tail] using point_wind (1 / 3) (1 / 2) (x.1 1)

/-- The upper triangle in space is `highCoord`. -/
theorem point_highTriangle (y : stdSimplex ℝ (Fin 3)) :
    point (highTriangle y) = highCoord (Fin.tail y.1) := by
  simpa [highTriangle, coordSimplex, highCoord, Fin.tail] using
    point_wind (y.1 2) (y.1 1 + y.1 2) (1 / 2)

/-- The second radius depends smoothly on the line coordinate. -/
theorem contDiffAt_radius₂ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : V → ℝ}
    {v : V} (hr : ContDiffAt ℝ ∞ r v) : ContDiffAt ℝ ∞ (fun w => radius₂ (r w)) v := by
  unfold radius₂ radius₁
  have h := radius₂_sq_pos (r v)
  unfold radius₁ at h
  fun_prop (disch := exact h.ne')

/-- A simplex with smooth coordinates is smooth in space. -/
theorem isSmoothOnSimplex_coordSimplex {m : ℕ} (r s w : (Fin (m + 1) → ℝ) → ℝ) (hr : Continuous r)
    (hs : Continuous s) (hw : Continuous w) (hr' : ContDiff ℝ ∞ r) (hs' : ContDiff ℝ ∞ s)
    (hw' : ContDiff ℝ ∞ w) :
    Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) m
      fun x => point (coordSimplex r s w hr hs hw x) := by
  refine isSmoothOnSimplex_of_coords _ Set.univ (fun v => torusCoord (r v) (s v) (w v)) isOpen_univ
    (Set.subset_univ _) (fun i v _ => ?_) fun x => (point_wind _ _ _).symm
  have h2 := contDiffAt_radius₂ (hr'.contDiffAt (x := v))
  have h1 : ContDiffAt ℝ ∞ (fun v => radius₁ (r v)) v := by unfold radius₁; fun_prop
  fin_cases i <;> simp [torusCoord] <;> fun_prop

/-- The crossing point on the loop. -/
def loopMid : stdSimplex ℝ (Fin 2) := edgeCentre

/-- The crossing point on the upper triangle. -/
def highMid : stdSimplex ℝ (Fin 3) :=
  ⟨![1 / 2, 1 / 6, 1 / 3], fun i => by fin_cases i <;> norm_num, by
    norm_num [Fin.sum_univ_three, cons_two]⟩

/-- The crossing loop misses every translate of the lower triangle. -/
theorem alphaArc_eq_translate_low (k : ℤ) (x : stdSimplex ℝ (Fin 2)) (y : stdSimplex ℝ (Fin 3)) :
    alphaArc x ≠ (shift ^ k) (lowTriangle y) := by
  intro h
  rw [shift_zpow_apply] at h
  simp [alphaArc, lowTriangle, coordSimplex, Prod.ext_iff] at h
  obtain ⟨hr, hs, -⟩ := h
  have hy2 := eq_half_of_wind_eq_one (y.2.1 2) (stdSimplex.le_one y 2) (hs.symm.trans wind_half')
  have h1 : 0 ≤ y.1 1 := y.2.1 1
  have h0 : 0 ≤ y.1 0 := y.2.1 0
  have hsum := y.2.2
  rw [Fin.sum_univ_three] at hsum
  have hk1 : (k : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
  have hk2 : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
  have := Int.cast_lt.1 hk1
  have := Int.cast_lt.1 hk2
  omega

/-- The crossing loop meets the translates of the upper triangle in one point only. -/
theorem alphaArc_eq_translate_high_iff (k : ℤ) (x : stdSimplex ℝ (Fin 2))
    (y : stdSimplex ℝ (Fin 3)) :
    alphaArc x = (shift ^ k) (highTriangle y) ↔ k = 0 ∧ x = loopMid ∧ y = highMid := by
  rw [shift_zpow_apply]
  constructor
  · intro h
    simp [alphaArc, highTriangle, coordSimplex, Prod.ext_iff] at h
    obtain ⟨hr, hs, hw⟩ := h
    have hsum := y.2.2
    rw [Fin.sum_univ_three] at hsum
    have h0 : 0 ≤ y.1 0 := y.2.1 0
    have h1 : 0 ≤ y.1 1 := y.2.1 1
    have h2 : 0 ≤ y.1 2 := y.2.1 2
    have hy : y.1 1 + y.1 2 = 1 / 2 :=
      eq_half_of_wind_eq_one (by linarith) (by linarith) (hs.symm.trans wind_half')
    have hx := eq_half_of_wind_eq_one (x.2.1 1) (stdSimplex.le_one x 1) (hw.trans wind_half')
    have hk1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hk2 : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
    obtain rfl : k = 0 := by
      have := Int.cast_lt.1 hk1
      have := Int.cast_lt.1 hk2
      omega
    refine ⟨rfl, Subtype.ext (funext fun i => ?_), Subtype.ext (funext fun i => ?_)⟩
    · have hs' := x.2.2
      rw [Fin.sum_univ_two] at hs'
      fin_cases i <;> simp [loopMid, edgeCentre] <;> linarith
    · fin_cases i <;> simp [highMid] <;> simp at hr <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [alphaArc, highTriangle, coordSimplex, loopMid, edgeCentre, highMid, cons_two]

/-- The velocity of the crossing loop at the crossing point. -/
theorem fderiv_alphaCoord :
    fderiv ℝ alphaCoord (fun _ => 1 / 2) (Pi.single 0 1) =
      !₂[0, 0, 0, radius₂ (1 / 3) * (2 * π)] := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_euclidean.2 fun i => by
    unfold alphaCoord torusCoord; fin_cases i <;> simp <;> fun_prop) fun k => ?_
  have hinner : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * π)
  fin_cases k
  · simpa [alphaCoord, torusCoord] using hasDerivAt_const (0 : ℝ) (radius₁ 3⁻¹)
  · simpa [alphaCoord, torusCoord] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [alphaCoord, torusCoord] using hinner.cos.const_mul (radius₂ 3⁻¹)
  · simpa [alphaCoord, torusCoord] using hinner.sin.const_mul (radius₂ 3⁻¹)

/-- The derivative of the first radius at `1/3`. -/
theorem hasDerivAt_radius₁ :
    HasDerivAt (fun s : ℝ => radius₁ (1 / 3 + s)) (Real.cos (1 / 3) / 2) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_add (1 / 3)).sin).div_const 2
  simpa [radius₁] using h

/-- The derivative of the second radius at `1/3`. -/
theorem hasDerivAt_radius₂ :
    HasDerivAt (fun s : ℝ => radius₂ (1 / 3 + s))
      (-(radius₁ (1 / 3) * (Real.cos (1 / 3) / 2)) / radius₂ (1 / 3)) 0 := by
  have h := ((hasDerivAt_radius₁.pow 2).const_sub 1).sqrt
    (by simpa using (radius₂_sq_pos (1 / 3)).ne')
  simp [radius₂] at h ⊢
  refine h.congr_deriv ?_
  ring

/-- The partial derivatives of the upper triangle at the crossing point. -/
theorem fderiv_highCoord :
    fderiv ℝ highCoord ![1 / 6, 1 / 3] (Pi.single 0 1) = !₂[0, radius₁ (1 / 3) * (2 * π), 0, 0] ∧
      fderiv ℝ highCoord ![1 / 6, 1 / 3] (Pi.single 1 1) =
        !₂[Real.cos (1 / 3) / 2, radius₁ (1 / 3) * (2 * π),
          -(radius₁ (1 / 3) * (Real.cos (1 / 3) / 2)) / radius₂ (1 / 3), 0] := by
  have hd : DifferentiableAt ℝ highCoord ![1 / 6, 1 / 3] := by
    refine differentiableAt_euclidean.2 fun i => ?_
    have := (radius₂_sq_pos (1 / 3)).ne'
    simp [radius₁] at this
    unfold highCoord torusCoord radius₂ radius₁
    fin_cases i <;> simp <;> fun_prop (disch := simpa using this)
  have hinner : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * π)
  constructor
  · refine fderiv_apply_eq_of_hasDerivAt hd fun k => ?_
    fin_cases k
    · simpa [highCoord, torusCoord] using (hinner.cos.const_mul (radius₁ 3⁻¹)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp; left; ring_nf)
    · simpa [highCoord, torusCoord] using (hinner.sin.const_mul (radius₁ 3⁻¹)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp; left; ring_nf)
    · simpa [highCoord, torusCoord] using hasDerivAt_const (0 : ℝ) (radius₂ 3⁻¹)
    · simpa [highCoord, torusCoord] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · refine fderiv_apply_eq_of_hasDerivAt hd fun k => ?_
    fin_cases k
    · simpa [highCoord, torusCoord] using
        ((hasDerivAt_radius₁.mul hinner.cos).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => by simp; left; ring_nf))
    · simpa [highCoord, torusCoord] using
        ((hasDerivAt_radius₁.mul hinner.sin).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => by simp; left; ring_nf))
    · simpa [highCoord, torusCoord] using hasDerivAt_radius₂
    · simpa [highCoord, torusCoord] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

end

end Knot.TorusShiftModel
