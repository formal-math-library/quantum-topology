/-
The infinite cyclic covering of the complement of the great circle of the 3-sphere, with some
singular simplices on it.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Geometry.Manifold.SmoothSingularChains
import Canon.Lemmas.Covering.CircleFibreProduct
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Knot.GreatCircleWinding
import Canon.Knot.Complement
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.SphereFramingLinking

/-!
# The covering of the complement of the great circle

The complement of the great circle `x₂ = x₃ = 0` of the 3-sphere is covered by the pairs of a
point and a value, in turns, of the angle of its last two coordinates.  On this covering:

* `Knot.GreatCircleCover.crossingArc`, `Knot.GreatCircleCover.crossingTriangle m`: an arc along
  the other great circle and a triangle across it at height `m`;
* `Knot.GreatCircleCover.crossingLoop`: a loop made of that arc and an arc beside the triangle.
-/

namespace Knot.GreatCircleCover

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Real

noncomputable section

/-- A point of the complement of the great circle link lies off the great circle. -/
theorem coe_mem_compl (x : SphereTube.greatCircle.complement) :
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Sphere3.greatCircleᶜ := by
  rw [← SphereTube.range_greatCircle 0]
  exact fun ⟨s, hs⟩ => (Link.mem_complement _ _).1 x.2 0 s hs

/-- The complement of the great circle link, read as the complement of the great circle. -/
def toCompl : C(SphereTube.greatCircle.complement, ↥(Sphere3.greatCircleᶜ)) :=
  ⟨fun x => ⟨x.1, coe_mem_compl x⟩, continuous_subtype_val.subtype_mk _⟩

/-- The angle of the last two coordinates, in turns. -/
def turnMap : C(SphereTube.greatCircle.complement, AddCircle (1 : ℝ)) :=
  ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm :
    C(Circle, AddCircle (1 : ℝ))).comp
    (Sphere3.toCircle.comp toCompl)

/-- The covering space: pairs of a point and a value of its angle. -/
abbrev Cover : Type :=
  Function.Pullback turnMap ((↑) : ℝ → AddCircle (1 : ℝ))

/-- The covering map onto the complement of the great circle. -/
def coverMap : Cover → SphereTube.greatCircle.complement := Function.Pullback.fst

/-- The deck translation that raises the angle by one turn. -/
def deck : Cover ≃ₜ Cover := AddCircle.pullbackShift turnMap

/-- The angle of a point of the covering is its height, in turns. -/
theorem toCircle_eq (e : Cover) :
    Sphere3.toCircle (toCompl e.1.1) = Circle.exp (2 * π * e.1.2) := by
  have h : turnMap e.1.1 = (e.1.2 : AddCircle (1 : ℝ)) := e.2
  have h' := congrArg (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) h
  simp only [turnMap, ContinuousMap.comp_apply, ContinuousMap.coe_coe,
    Homeomorph.apply_symm_apply] at h'
  rw [h', AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  norm_num

/-- The point over `(0, 0, cos 2πr, sin 2πr)` of height `r`. -/
def helix (r : ℝ) : Cover :=
  ⟨(⟨(Sphere3.ofCircle (Circle.exp (2 * π * r))).1, by
      refine (Link.mem_complement _ _).2 fun i s hs =>
        (Sphere3.ofCircle (Circle.exp (2 * π * r))).2 ?_
      rw [← hs, ← SphereTube.range_greatCircle i]
      exact ⟨s, rfl⟩⟩, r), by
    show turnMap _ = (r : AddCircle (1 : ℝ))
    apply (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).injective
    simp only [turnMap, ContinuousMap.comp_apply, ContinuousMap.coe_coe,
      Homeomorph.apply_symm_apply]
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    refine (Sphere3.toCircle_ofCircle _).trans ?_
    norm_num⟩

/-- The point of height `r` over the other great circle depends continuously on `r`. -/
theorem continuous_helix : Continuous helix := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_id) _
  exact Continuous.subtype_mk (continuous_subtype_val.comp
    (Sphere3.ofCircle.continuous.comp (by fun_prop))) _

/-- The covering space is path connected. -/
theorem pathConnectedSpace_cover : PathConnectedSpace Cover := by
  have : PathConnectedSpace SphereTube.greatCircle.complement := by
    have h : Function.Surjective (fun y : ↥(Sphere3.greatCircleᶜ) =>
        (⟨y.1, (Link.mem_complement _ _).2 fun i s hs => y.2 (by
          rw [← hs, ← SphereTube.range_greatCircle i]; exact ⟨s, rfl⟩)⟩ :
          SphereTube.greatCircle.complement)) :=
      fun x => ⟨toCompl x, rfl⟩
    exact h.pathConnectedSpace (continuous_subtype_val.subtype_mk _)
  have key : ∀ e : Cover, Joined e (helix 0) := by
    intro e
    let γ : Path e.1.1 (helix 0).1.1 := PathConnectedSpace.somePath _ _
    have h0 : (turnMap.comp γ.toContinuousMap) 0 = (e.1.2 : AddCircle (1 : ℝ)) := by
      show turnMap (γ 0) = _
      rw [γ.source]
      exact e.2
    obtain ⟨h, hj⟩ := AddCircle.exists_joined_liftPath turnMap γ e.1.2 e.2 h0
    refine hj.trans ?_
    generalize (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath _ e.1.2 h0 1 = r at h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      ((h.symm.trans ((helix 0).2 : turnMap (helix 0).1.1 = _)).trans
        (show (((0 : ℝ)) : AddCircle (1 : ℝ)) = 0 by simp))
    have hn' : r = (n : ℝ) := by simpa using hn.symm
    let c : Path (helix r) (helix 0) :=
      { toFun := fun u => helix ((1 - (u : ℝ)) * r)
        continuous_toFun := continuous_helix.comp (by fun_prop)
        source' := by simp
        target' := by simp }
    have he : helix r = ⟨((helix 0).1.1, r), h⟩ := by
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
      show (Sphere3.ofCircle (Circle.exp (2 * π * r))).1 =
        (Sphere3.ofCircle (Circle.exp (2 * π * 0))).1
      rw [hn', mul_zero, Circle.exp_zero, show (2 * π * (n : ℝ)) = (n : ℝ) * (2 * π) by ring,
        Circle.exp_int_mul_two_pi]
    exact he ▸ (⟨c⟩ : Joined (helix r) (helix 0))
  exact ⟨⟨helix 0⟩, fun a b => (key a).trans (key b).symm⟩

/-- The point `(a, b, √(1 - a² - b²), 0)` of the covering at the whole height `m`. -/
def discPoint (a b : ℝ) (h : a ^ 2 + b ^ 2 < 1) (m : ℤ) : Cover :=
  ⟨(⟨⟨!₂[a, b, √(1 - a ^ 2 - b ^ 2), 0], by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        Sphere3.norm_sq_eq]
      simp [sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - a ^ 2 - b ^ 2)]⟩, by
      refine (Link.mem_complement _ _).2 fun i s hs => ?_
      have h2 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => z.1 2) hs
      simp only [SphereTube.coe_greatCircle] at h2
      simp at h2
      linarith [Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 1 - a ^ 2 - b ^ 2)]⟩, (m : ℝ)), by
    show turnMap _ = ((m : ℝ) : AddCircle (1 : ℝ))
    apply (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).injective
    simp only [turnMap, ContinuousMap.comp_apply, ContinuousMap.coe_coe,
      Homeomorph.apply_symm_apply]
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      Sphere3.toCircle_eq_exp _ (θ := 0) (Real.sqrt_pos.2 (by linarith : 0 < 1 - a ^ 2 - b ^ 2))
        (by simp [toCompl]) (by simp [toCompl])]
    rw [Circle.exp_zero, show 2 * π / 1 * (m : ℝ) = (m : ℝ) * (2 * π) by ring,
      Circle.exp_int_mul_two_pi]⟩

/-- The first two coordinates of the triangle lie in the open unit disc. -/
theorem crossingTriangle_aux (y : stdSimplex ℝ (Fin 3)) :
    ((y.1 1 - 1 / 3) / 4) ^ 2 + ((y.1 2 - 1 / 3) / 4) ^ 2 < 1 := by
  have h0 : 0 ≤ y.1 1 := y.2.1 1
  have h1 : y.1 1 ≤ 1 := stdSimplex.le_one y 1
  have h2 : 0 ≤ y.1 2 := y.2.1 2
  have h3 : y.1 2 ≤ 1 := stdSimplex.le_one y 2
  nlinarith [sq_nonneg (y.1 1), sq_nonneg (y.1 2)]

/-- A barycentric coordinate is continuous. -/
theorem continuous_coord {n : ℕ} (i : Fin n) :
    Continuous fun x : stdSimplex ℝ (Fin n) => x.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The arc through `(0, 0, 1, 0)` along the other great circle, a quarter turn long. -/
def crossingArc : C(stdSimplex ℝ (Fin 2), Cover) :=
  ⟨fun x => helix ((x.1 1 - 1 / 2) / 4), continuous_helix.comp (((continuous_coord 1).sub
    continuous_const).div_const _)⟩

/-- The flat triangle around `(0, 0, 1, 0)`, at the height `m`. -/
def crossingTriangle (m : ℤ) : C(stdSimplex ℝ (Fin 3), Cover) :=
  ⟨fun y => discPoint ((y.1 1 - 1 / 3) / 4) ((y.1 2 - 1 / 3) / 4) (crossingTriangle_aux y) m,
    by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have c1 := continuous_coord (n := 3) 1
      have c2 := continuous_coord (n := 3) 2
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      have e1 := (c1.sub (continuous_const (y := (3 : ℝ)⁻¹))).div_const (4 : ℝ)
      have e2 := (c2.sub (continuous_const (y := (3 : ℝ)⁻¹))).div_const (4 : ℝ)
      fin_cases i <;> simp <;>
        first
        | exact e1
        | exact e2
        | exact continuous_const
        | exact ((continuous_const.sub (e1.pow 2)).sub (e2.pow 2)).sqrt⟩

/-- The map of `ℝ⁴` under the covering. -/
def coverVec (e : Cover) : EuclideanSpace ℝ (Fin 4) :=
  ((coverMap e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))

/-- The arc and the triangle at height `m` in coordinates. -/
def arcCoord (v : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[0, 0, Real.cos (2 * π * ((v 0 - 1 / 2) / 4)), Real.sin (2 * π * ((v 0 - 1 / 2) / 4))]

/-- The triangle in coordinates. -/
def triangleCoord (v : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(v 0 - 1 / 3) / 4, (v 1 - 1 / 3) / 4,
    √(1 - ((v 0 - 1 / 3) / 4) ^ 2 - ((v 1 - 1 / 3) / 4) ^ 2), 0]

/-- The arc projects to `arcCoord`. -/
theorem coverVec_crossingArc (x : stdSimplex ℝ (Fin 2)) :
    coverVec (crossingArc x) = arcCoord (Fin.tail x.1) := by
  show (Sphere3.ofCircle (Circle.exp _)).1.1 = _
  rw [arcCoord]
  show !₂[0, 0, (Circle.exp _ : ℂ).re, (Circle.exp _ : ℂ).im] = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rfl

/-- The triangle at any height projects to `triangleCoord`. -/
theorem coverVec_crossingTriangle (m : ℤ) (y : stdSimplex ℝ (Fin 3)) :
    coverVec (crossingTriangle m y) = triangleCoord (Fin.tail y.1) := rfl

/-- The centre of the 1-simplex. -/
def edgeCentre : stdSimplex ℝ (Fin 2) :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- The centre of the 2-simplex. -/
def triangleCentre : stdSimplex ℝ (Fin 3) :=
  ⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num [Fin.sum_univ_three]⟩

/-- The `k`-th deck translate keeps the point and adds `k` to the height. -/
theorem deck_zpow_apply (k : ℤ) (e : Cover) : ((deck ^ k) e).1 = (e.1.1, e.1.2 + k) := by
  rw [deck, AddCircle.pullbackShift_zpow_apply]
  simp

/-- A directional derivative is computed coordinate by coordinate along a line. -/
theorem fderiv_apply_eq_of_hasDerivAt {m : ℕ} {g : (Fin m → ℝ) → EuclideanSpace ℝ (Fin 4)}
    {v w : Fin m → ℝ} {u : EuclideanSpace ℝ (Fin 4)} (hg : DifferentiableAt ℝ g v)
    (h : ∀ k, HasDerivAt (fun s : ℝ => g (v + s • w) k) (u k) 0) : fderiv ℝ g v w = u := by
  ext k
  have hl : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((by simpa using hg.hasFDerivAt : HasFDerivAt g (fderiv ℝ g v) (v + (0 : ℝ) • w)
      ).comp_hasDerivAt (0 : ℝ) hl)
  exact h1.unique (h k)

/-- The number `(18/5) s (1 - s)`, the first coordinate along the returning arc. -/
def returnHeight (s : ℝ) : ℝ := 18 / 5 * s * (1 - s)

/-- On `[0, 1]` the first coordinate of the returning arc has absolute value below one. -/
theorem returnHeight_sq_lt {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : returnHeight s ^ 2 < 1 := by
  unfold returnHeight
  nlinarith [sq_nonneg (s - 1 / 2), mul_nonneg h0 (sub_nonneg.2 h1)]

/-- The point `(a, 0, √(1 - a²) cos 2πr, √(1 - a²) sin 2πr)` of the covering of height `r`. -/
def liftPoint (a r : ℝ) (h : a ^ 2 < 1) : Cover :=
  ⟨(⟨⟨!₂[a, 0, √(1 - a ^ 2) * Real.cos (2 * π * r), √(1 - a ^ 2) * Real.sin (2 * π * r)], by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        Sphere3.norm_sq_eq]
      simp [mul_pow, sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - a ^ 2)]
      linear_combination (1 - a ^ 2) * Real.sin_sq_add_cos_sq (2 * π * r)⟩, by
      refine (Link.mem_complement _ _).2 fun i s hs => ?_
      have hr : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 (by linarith)
      have h2 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => z.1 2) hs
      have h3 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => z.1 3) hs
      simp only [SphereTube.coe_greatCircle] at h2 h3
      simp [hr.ne'] at h2 h3
      have := Real.sin_sq_add_cos_sq (2 * π * r)
      simp_all⟩, r), by
    show turnMap _ = (r : AddCircle (1 : ℝ))
    apply (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).injective
    simp only [turnMap, ContinuousMap.comp_apply, ContinuousMap.coe_coe,
      Homeomorph.apply_symm_apply]
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      Sphere3.toCircle_eq_exp _ (θ := 2 * π * r) (Real.sqrt_pos.2 (by linarith : 0 < 1 - a ^ 2))
        (by simp [toCompl]) (by simp [toCompl])]
    norm_num⟩

/-- The returning arc, which keeps off the triangle. -/
def returnArc : C(stdSimplex ℝ (Fin 2), Cover) :=
  ⟨fun x => liftPoint (returnHeight (x.1 1)) ((1 / 2 - x.1 1) / 4)
    (returnHeight_sq_lt (x.2.1 1) (stdSimplex.le_one x 1)), by
      have hr := (continuous_const (y := (1 / 2 : ℝ))).sub (continuous_coord (n := 2) 1)
      have ha : Continuous fun x : stdSimplex ℝ (Fin 2) => returnHeight (x.1 1) :=
        (continuous_const.mul (continuous_coord 1)).mul
          (continuous_const.sub (continuous_coord 1))
      have hs := ((continuous_const (y := (1 : ℝ))).sub (ha.pow 2)).sqrt
      refine Continuous.subtype_mk (Continuous.prodMk ?_ (hr.div_const 4)) _
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact ha
      · exact continuous_const
      · exact hs.mul (Real.continuous_cos.comp (continuous_const.mul (hr.div_const 4)))
      · exact hs.mul (Real.continuous_sin.comp (continuous_const.mul (hr.div_const 4)))⟩

/-- The arc as a singular simplex. -/
def arcSimplex : (TopCat.toSSet.obj (TopCat.of Cover)) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌)).symm crossingArc

/-- The returning arc as a singular simplex. -/
def returnSimplex : (TopCat.toSSet.obj (TopCat.of Cover)) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌)).symm returnArc

/-- The triangle as a singular simplex. -/
def triangleSimplex : (TopCat.toSSet.obj (TopCat.of Cover)) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋2⦌)).symm (crossingTriangle 0)

/-- The loop around the edge of the triangle. -/
def edgeLoop : singularChain Cover 1 :=
  singularChainBoundary Cover 2 (Finsupp.single triangleSimplex 1)

/-- The loop through the middle of the triangle. -/
def crossingLoop : singularChain Cover 1 :=
  Finsupp.single arcSimplex 1 + Finsupp.single returnSimplex 1

/-- The coordinates of the returning arc. -/
theorem coverVec_returnArc (x : stdSimplex ℝ (Fin 2)) :
    coverVec (returnArc x) =
      !₂[returnHeight (x.1 1), 0,
        √(1 - returnHeight (x.1 1) ^ 2) * Real.cos (2 * π * ((1 / 2 - x.1 1) / 4)),
        √(1 - returnHeight (x.1 1) ^ 2) * Real.sin (2 * π * ((1 / 2 - x.1 1) / 4))] := rfl

/-- A point of the returning arc is not above a point of the triangle. -/
theorem coverVec_returnArc_ne (x : stdSimplex ℝ (Fin 2)) (m : ℤ) (y : stdSimplex ℝ (Fin 3)) :
    coverVec (returnArc x) ≠ coverVec (crossingTriangle m y) := by
  intro h
  rw [coverVec_returnArc, coverVec_crossingTriangle] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp [triangleCoord, Fin.tail] at h0 h3
  have hx0 : 0 ≤ x.1 1 := x.2.1 1
  have hx1 : x.1 1 ≤ 1 := stdSimplex.le_one x 1
  have hs : 0 < √(1 - returnHeight (x.1 1) ^ 2) :=
    Real.sqrt_pos.2 (by linarith [returnHeight_sq_lt hx0 hx1])
  have hsin : Real.sin (2 * π * ((2⁻¹ - x.1 1) / 4)) = 0 := h3.resolve_left hs.ne'
  have hang := (Real.sin_eq_zero_iff_of_lt_of_lt
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).1 hsin
  have hx : x.1 1 = 1 / 2 := by
    rcases mul_eq_zero.1 hang with h' | h'
    · linarith [Real.pi_pos]
    · linarith
  have hy : y.1 1 ≤ 1 := stdSimplex.le_one y 1
  rw [hx, returnHeight] at h0
  linarith

/-- The crossing loop is a cycle. -/
theorem singularChainBoundary_crossingLoop : singularChainBoundary Cover 1 crossingLoop = 0 := by
  have ends : ∀ (i : Fin 2) (g : C(stdSimplex ℝ (Fin 2), Cover)) (z : stdSimplex ℝ (Fin 1)),
      TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋0⦌)
        ((TopCat.toSSet.obj (TopCat.of Cover)).δ i
          ((TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌)).symm g)) z =
        g (stdSimplex.map (Fin.succAbove i) z) := fun i g z => by
    rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
  have hz : ∀ z : stdSimplex ℝ (Fin 1), z.1 0 = 1 := fun z => by simpa using z.2.2
  have hval : ∀ (z : stdSimplex ℝ (Fin 1)),
      (stdSimplex.map (Fin.succAbove (0 : Fin 2)) z).1 1 = 1 ∧
        (stdSimplex.map (Fin.succAbove (1 : Fin 2)) z).1 1 = 0 := fun z => by
    show FunOnFinite.linearMap ℝ ℝ (Fin.succAbove (0 : Fin 2)) z.1 1 = 1 ∧
      FunOnFinite.linearMap ℝ ℝ (Fin.succAbove (1 : Fin 2)) z.1 1 = 0
    simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, hz]
  have hglue : (TopCat.toSSet.obj (TopCat.of Cover)).δ 0 arcSimplex =
        (TopCat.toSSet.obj (TopCat.of Cover)).δ 1 returnSimplex ∧
      (TopCat.toSSet.obj (TopCat.of Cover)).δ 0 returnSimplex =
        (TopCat.toSSet.obj (TopCat.of Cover)).δ 1 arcSimplex := by
    constructor <;>
      refine (TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋0⦌)).injective
        (ContinuousMap.ext fun z => ?_) <;>
      rw [arcSimplex, returnSimplex, ends, ends] <;>
      apply Subtype.ext <;>
      refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
    · refine (coverVec_crossingArc _).trans (Eq.trans ?_ (coverVec_returnArc _).symm)
      simp only [arcCoord, Fin.tail, show Fin.succ (0 : Fin 1) = 1 from rfl, (hval z).1,
        (hval z).2]
      norm_num [returnHeight]
    · show (_ - 1 / 2) / 4 = (1 / 2 - _) / 4
      rw [(hval z).1, (hval z).2]
      ring
    · refine (coverVec_returnArc _).trans (Eq.trans ?_ (coverVec_crossingArc _).symm)
      simp only [arcCoord, Fin.tail, show Fin.succ (0 : Fin 1) = 1 from rfl, (hval z).1,
        (hval z).2]
      norm_num [returnHeight, neg_div]
    · show (1 / 2 - _) / 4 = (_ - 1 / 2) / 4
      rw [(hval z).1, (hval z).2]
      ring
  simp [crossingLoop, singularChainBoundary, Fin.sum_univ_two, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, hglue.1, hglue.2]
  abel

/-- A map into `ℝ⁴` with smooth coordinates on a neighbourhood of the simplex is smooth on it. -/
theorem isSmoothOnSimplex_of_coords {m : ℕ}
    (f : stdSimplex ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin 4))
    (U : Set (Fin (m + 1) → ℝ)) (g : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin 4))
    (hU : IsOpen U) (hsub : stdSimplex ℝ (Fin (m + 1)) ⊆ U)
    (hg : ∀ i, ∀ v ∈ U, ContDiffAt ℝ ∞ (fun w => g w i) v)
    (hf : ∀ x : stdSimplex ℝ (Fin (m + 1)), g x.1 = f x) :
    Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) m f :=
  ⟨U, g, hU, hsub, contMDiffOn_iff_contDiffOn.2 fun v hv =>
    (contDiffAt_euclidean.2 fun i => hg i v hv).contDiffWithinAt, hf⟩

/-- The projected arc is smooth on the simplex. -/
theorem isSmoothOnSimplex_crossingArc :
    Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 1
      fun x => coverVec (crossingArc x) := by
  refine isSmoothOnSimplex_of_coords _ Set.univ (fun v => arcCoord (Fin.tail v)) isOpen_univ
    (Set.subset_univ _) (fun i v _ => ?_) fun x => (coverVec_crossingArc x).symm
  fin_cases i <;> simp [arcCoord, Fin.tail] <;> fun_prop

/-- The projected returning arc is smooth on the simplex. -/
theorem isSmoothOnSimplex_returnArc :
    Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 1
      fun x => coverVec (returnArc x) := by
  refine isSmoothOnSimplex_of_coords _ {v | returnHeight (v 1) ^ 2 < 1}
    (fun v => !₂[returnHeight (v 1), 0,
      √(1 - returnHeight (v 1) ^ 2) * Real.cos (2 * π * ((1 / 2 - v 1) / 4)),
      √(1 - returnHeight (v 1) ^ 2) * Real.sin (2 * π * ((1 / 2 - v 1) / 4))])
    (isOpen_lt (by unfold returnHeight; fun_prop) continuous_const)
    (fun v hv => returnHeight_sq_lt (hv.1 1) (stdSimplex.le_one ⟨v, hv⟩ 1))
    (fun i v hv => ?_) fun x => (coverVec_returnArc x).symm
  have hv' : 1 - (18 / 5 * v 1 * (1 - v 1)) ^ 2 ≠ 0 := by
    simp only [Set.mem_ofPred_eq, returnHeight] at hv
    linarith
  fin_cases i <;> simp [returnHeight] <;> fun_prop (disch := simpa using hv')

/-- The projected triangle is smooth on the simplex. -/
theorem isSmoothOnSimplex_crossingTriangle (m : ℤ) :
    Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 2
      fun y => coverVec (crossingTriangle m y) := by
  refine isSmoothOnSimplex_of_coords _
    {v | ((v 1 - 1 / 3) / 4) ^ 2 + ((v 2 - 1 / 3) / 4) ^ 2 < 1}
    (fun v => triangleCoord (Fin.tail v)) (isOpen_lt (by fun_prop) continuous_const)
    (fun v hv => crossingTriangle_aux ⟨v, hv⟩)
    (fun i v hv => ?_) fun y => (coverVec_crossingTriangle m y).symm
  have hv' : 1 - ((v 1 - 1 / 3) / 4) ^ 2 - ((v 2 - 1 / 3) / 4) ^ 2 ≠ 0 := by
    simp only [Set.mem_ofPred_eq] at hv
    linarith
  fin_cases i <;> simp [triangleCoord, Fin.tail] <;> fun_prop (disch := simpa using hv')

/-- The crossing loop and the edge of the triangle project to disjoint sets. -/
theorem disjoint_crossingLoop_edgeLoop :
    ∀ σ ∈ crossingLoop.support, ∀ ρ ∈ edgeLoop.support,
      Disjoint (coverMap '' Set.range (TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌) σ))
        (coverMap '' Set.range (TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌) ρ)) := by
  classical
  intro σ hσ ρ hρ
  obtain ⟨i, rfl⟩ : ∃ i, (TopCat.toSSet.obj (TopCat.of Cover)).δ i triangleSimplex = ρ := by
    by_contra hne
    push Not at hne
    refine Finsupp.mem_support_iff.1 hρ ?_
    simp [edgeLoop, singularChainBoundary, Finsupp.mapDomain_single, Finsupp.finsetSum_apply, hne]
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, h⟩
  rw [TopCat.toSSetObjEquiv_δ_apply, triangleSimplex, Equiv.apply_symm_apply] at h
  replace h : coverVec (crossingTriangle 0 (stdSimplex.map i.succAbove y)) =
      coverVec (TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌) σ x) :=
    congrArg (fun q : SphereTube.greatCircle.complement => (q.1 : EuclideanSpace ℝ (Fin 4))) h
  rcases Finset.mem_union.1 (Finsupp.support_add hσ) with hs | hs <;>
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs)
  · rw [arcSimplex, Equiv.apply_symm_apply, coverVec_crossingTriangle,
      coverVec_crossingArc] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
    simp [triangleCoord, arcCoord, Fin.tail] at h0 h1
    have hsum := (stdSimplex.map i.succAbove y).2.2
    rw [Fin.sum_univ_three] at hsum
    have hi : (stdSimplex.map i.succAbove y).1 i = 0 := by
      show FunOnFinite.linearMap ℝ ℝ i.succAbove y.1 i = 0
      simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
    fin_cases i <;> simp_all
    linarith
  · rw [returnSimplex, Equiv.apply_symm_apply] at h
    exact coverVec_returnArc_ne _ _ _ h.symm

/-- The lift of a knot off the great circle ends at the translate of its start by the linking
number. -/
theorem lift_knot_end (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : ∀ s, L 0 s = SphereTube.greatCircle 0 s) (γ : ℝ → Cover) (hγ : Continuous γ)
    (hp : ∀ s, (coverMap (γ s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = L 1 s) :
    γ (2 * π) = (deck ^ L.sphereLinkingNumber 0 1) (γ 0) := by
  let r : ℝ → ℝ := fun s => (γ s).1.2
  have hr : Continuous r := continuous_snd.comp (continuous_subtype_val.comp hγ)
  have hc : ∀ s, ((L 1 s : EuclideanSpace ℝ (Fin 4)) 2 =
      Sphere3.radius (toCompl (γ s).1.1) * cos (2 * π * r s)) ∧
      ((L 1 s : EuclideanSpace ℝ (Fin 4)) 3 =
      Sphere3.radius (toCompl (γ s).1.1) * sin (2 * π * r s)) := fun s => by
    have h := Sphere3.coord_eq_radius_mul_toCircle (toCompl (γ s).1.1)
    rw [toCircle_eq, Circle.coe_exp] at h
    rw [← hp s]
    constructor
    · have h2 := congrArg Complex.re h
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h2
      exact h2
    · have h2 := congrArg Complex.im h
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h2
      exact h2
  have h := SphereTube.angle_eq_add_sphereLinkingNumber_of_eq_greatCircle L hL
    (fun s => 2 * π * r s) (fun s => Sphere3.radius (toCompl (γ s).1.1)) (by fun_prop)
    (fun s => Sphere3.radius_pos _) (fun s => (hc s).1) (fun s => (hc s).2)
  have hr2 : r (2 * π) = r 0 + L.sphereLinkingNumber 0 1 := by
    have hpi : (2 * π) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    linarith
  apply Subtype.ext
  rw [deck, AddCircle.pullbackShift_zpow_apply]
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    show ((coverMap (γ (2 * π))) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = coverMap (γ 0)
    rw [hp, hp]
    simpa using L.periodic 1 0
  · show r (2 * π) = r 0 + L.sphereLinkingNumber 0 1 • (1 : ℝ)
    rw [hr2]
    simp

/-- A meridian of linking number one has a continuous lift. -/
theorem exists_lift_meridian :
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (γ : ℝ → Cover),
      (∀ s, L 0 s = SphereTube.greatCircle 0 s) ∧ Continuous γ ∧
      (∀ s, (coverMap (γ s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = L 1 s) ∧
      L.sphereLinkingNumber 0 1 = 1 := by
  obtain ⟨T, -, hT, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere
    SphereTube.greatCircle isOpen_univ (Set.subset_univ _)
  have hframe := (Tube.preservesOrientation_sphere_iff T).1 hT 0 (0, 0)
  let L := T.meridianPair 0
  have hmem : ∀ s : ℝ, L 1 s ∈ SphereTube.greatCircle.complement := fun s =>
    (Link.mem_complement _ _).2 fun i u hu => by
      rw [Fin.fin_one_eq_zero i, ← Tube.meridianPair_zero T 0 u] at hu
      exact absurd (L.injective hu).1 (by decide)
  let m : C(ℝ, SphereTube.greatCircle.complement) :=
    ⟨fun s => ⟨L 1 s, hmem s⟩, Continuous.subtype_mk (L.contMDiff 1).continuous _⟩
  obtain ⟨e, he⟩ := AddCircle.pullback_fst_surjective turnMap (m 0)
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible _
  obtain ⟨γ, ⟨-, hγ⟩, -⟩ :=
    (AddCircle.isCoveringMap_pullback_fst turnMap).existsUnique_continuousMap_lifts m 0 e he
  exact ⟨L, γ, fun s => Tube.meridianPair_zero T 0 s, γ.continuous,
    fun s => congrArg Subtype.val (congrFun hγ s),
    Tube.sphereLinkingNumber_meridianPair_of_frameDet_pos T 0 hframe⟩

/-- The square of the deck translation moves every point. -/
theorem deck_sq_apply_ne (e : Cover) : (deck ^ (2 : ℤ)) e ≠ e := fun h =>
  absurd (AddCircle.eq_zero_of_pullbackShift_zpow_apply_eq one_ne_zero turnMap h) (by norm_num)

/-- The arc meets only the translate by `-m` of the triangle at height `m`, in the centres. -/
theorem crossingArc_eq_translate_iff (m k : ℤ) (x : stdSimplex ℝ (Fin 2))
    (y : stdSimplex ℝ (Fin 3)) :
    crossingArc x = (deck ^ k) (crossingTriangle m y) ↔
      k = -m ∧ x = edgeCentre ∧ y = triangleCentre := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    rw [deck_zpow_apply] at h'
    have hr : (x.1 1 - 1 / 2) / 4 = (m : ℝ) + k := congrArg Prod.snd h'
    have hb : (x.1 1 - 1 / 2) / 4 < 1 ∧ -1 < (x.1 1 - 1 / 2) / 4 := by
      have h0 : 0 ≤ x.1 1 := x.2.1 1
      have h1 : x.1 1 ≤ 1 := stdSimplex.le_one x 1
      constructor <;> linarith
    have hmk : m + k = 0 := by
      have h1 : ((m + k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have h2 : ((-1 : ℤ) : ℝ) < ((m + k : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 h1
      have := Int.cast_lt.1 h2
      omega
    have hx1 : x.1 1 = 1 / 2 := by
      have : (m : ℝ) + k = 0 := by exact_mod_cast hmk
      linarith
    have hpt := congrArg Prod.fst h'
    have hv : coverVec (crossingArc x) = coverVec (crossingTriangle m y) :=
      congrArg (fun q : SphereTube.greatCircle.complement => (q.1 : EuclideanSpace ℝ (Fin 4))) hpt
    rw [coverVec_crossingArc, coverVec_crossingTriangle] at hv
    have hy1 : y.1 1 = 1 / 3 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hv
      simp [arcCoord, triangleCoord, Fin.tail] at this
      linarith
    have hy2 : y.1 2 = 1 / 3 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hv
      simp [arcCoord, triangleCoord, Fin.tail] at this
      linarith
    refine ⟨by omega, ?_, ?_⟩
    · refine Subtype.ext (funext fun i => ?_)
      have hs := x.2.2
      rw [Fin.sum_univ_two] at hs
      fin_cases i <;> simp only [edgeCentre] <;> (simp; linarith)
    · refine Subtype.ext (funext fun i => ?_)
      have hs := y.2.2
      rw [Fin.sum_univ_three] at hs
      fin_cases i <;> simp only [triangleCentre] <;> (simp; linarith)
  · rintro ⟨rfl, rfl, rfl⟩
    apply Subtype.ext
    rw [deck_zpow_apply]
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
    · show coverVec (crossingArc edgeCentre) = coverVec (crossingTriangle m triangleCentre)
      rw [coverVec_crossingArc, coverVec_crossingTriangle]
      simp [arcCoord, triangleCoord, edgeCentre, triangleCentre, Fin.tail]
    · show (edgeCentre.1 1 - 1 / 2) / 4 = (m : ℝ) + ((-m : ℤ) : ℝ)
      simp [edgeCentre]

/-- The derivative of the arc at its centre. -/
theorem fderiv_arcCoord :
    fderiv ℝ arcCoord (fun _ => 1 / 2) (Pi.single 0 1) = !₂[0, 0, 0, π / 2] := by
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_euclidean.2 fun i => by
    unfold arcCoord; fin_cases i <;> simp <;> fun_prop) fun k => ?_
  have hinner : HasDerivAt (fun s : ℝ => 2 * π * (s / 4)) (π / 2) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).div_const 4).const_mul (2 * π)
    simpa using this.congr_deriv (by ring)
  fin_cases k
  · simpa [arcCoord] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [arcCoord] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [arcCoord] using hinner.cos
  · simpa [arcCoord] using hinner.sin

/-- The partial derivatives of the triangle at its centre. -/
theorem fderiv_triangleCoord :
    fderiv ℝ triangleCoord (fun _ => 1 / 3) (Pi.single 0 1) = !₂[1 / 4, 0, 0, 0] ∧
      fderiv ℝ triangleCoord (fun _ => 1 / 3) (Pi.single 1 1) = !₂[0, 1 / 4, 0, 0] := by
  have hd : DifferentiableAt ℝ triangleCoord (fun _ => 1 / 3) := by
    refine differentiableAt_euclidean.2 fun i => ?_
    unfold triangleCoord
    fin_cases i <;> simp <;> fun_prop (disch := simp)
  have hquad : HasDerivAt (fun s : ℝ => √(1 - (s / 4) ^ 2)) 0 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).div_const 4).pow 2).const_sub 1).sqrt (by simp)
  have h4 : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) 0 := (hasDerivAt_id (0 : ℝ)).div_const 4
  have hb₀ : fderiv ℝ triangleCoord (fun _ => 1 / 3) (Pi.single 0 1) =
      !₂[1 / 4, 0, 0, 0] := by
    refine fderiv_apply_eq_of_hasDerivAt hd fun k => ?_
    fin_cases k
    · simpa [triangleCoord] using h4
    · simpa [triangleCoord] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [triangleCoord] using hquad
    · simpa [triangleCoord] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hb₁ : fderiv ℝ triangleCoord (fun _ => 1 / 3) (Pi.single 1 1) =
      !₂[0, 1 / 4, 0, 0] := by
    refine fderiv_apply_eq_of_hasDerivAt hd fun k => ?_
    fin_cases k
    · simpa [triangleCoord] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [triangleCoord] using h4
    · simpa [triangleCoord] using hquad
    · simpa [triangleCoord] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  exact ⟨hb₀, hb₁⟩

/-- Maps that agree on the open simplex have the same derivative there. -/
theorem fderiv_eq_of_eqOn_openSimplex {m : ℕ} {F g : (Fin m → ℝ) → EuclideanSpace ℝ (Fin 4)}
    (h : ∀ y : Fin m → ℝ, (∀ i, 0 < y i) → ∑ i, y i < 1 → F y = g y)
    {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) (hx' : ∑ i, x i < 1) :
    fderiv ℝ F x = fderiv ℝ g x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  have hopen : IsOpen ((⋂ i : Fin m, (fun y : Fin m → ℝ => y i) ⁻¹' Set.Ioi 0) ∩
      (fun y : Fin m → ℝ => ∑ i, y i) ⁻¹' Set.Iio 1) :=
    (isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)).inter
      (isOpen_Iio.preimage (by fun_prop))
  filter_upwards [hopen.mem_nhds ⟨Set.mem_iInter.2 hx, hx'⟩] with y hy
  exact h y (Set.mem_iInter.1 hy.1) hy.2

/-- Positive coordinates of sum below one complete to a point of the simplex. -/
theorem cons_mem_stdSimplex {m : ℕ} {y : Fin m → ℝ} (hy : ∀ i, 0 < y i) (hy' : ∑ i, y i < 1) :
    Fin.cons (1 - ∑ i, y i) y ∈ stdSimplex ℝ (Fin (m + 1)) := by
  refine ⟨Fin.cases (by simp; linarith) (fun i => by simpa using (hy i).le), ?_⟩
  rw [Fin.sum_univ_succ]
  simp

end

end Knot.GreatCircleCover
