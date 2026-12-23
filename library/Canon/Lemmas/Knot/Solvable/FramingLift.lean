/-
Framings of tubes of knots in the 3-sphere, read from lifts of circle-valued maps.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Knot.ComplementCircleMap
import Canon.Lemmas.Knot.Longitude

/-!
# Framings read from lifts of circle-valued maps

Let `T` be a tube of a knot `K` in the 3-sphere and `u` a map from the complement of `K` to the
circle.  The composition of `u` with the boundary torus `(t, s) ↦ T (t, e^{is})` lifts to a real
function on the plane.  The periods of a lift are the winding numbers of `u` along the parallel
and along the meridian.

## Main results

* `Knot.Tube.exists_torus_lift`, `Knot.Tube.exists_periods_lift`: the lift and its periods.
* `Knot.Tube.isZeroFramed_of_lift`: if some lift has period `0` along the parallel and a
  period other than `0` along the meridian, the tube is zero-framed.
* `Knot.Tube.exists_circleMap_lift`: some map winds once along the meridian, in one direction or
  the other.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace Knot.SumTubes

/-- A continuous function on a preconnected space whose values are integer multiples of a
number `c ≠ 0` is constant. -/
theorem exists_forall_eq_int_mul {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Nonempty X] {f : X → ℝ} (hf : Continuous f) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ x, ∃ m : ℤ, f x = m * c) : ∃ m : ℤ, ∀ x, f x = m * c := by
  choose g hg using h
  have hcont : Continuous g := by
    have hemb : Topology.IsEmbedding (Int.cast : ℤ → ℝ) := Int.isClosedEmbedding_coe_real.isEmbedding
    refine hemb.continuous_iff.2 ?_
    have h1 : ((Int.cast : ℤ → ℝ) ∘ g) = fun x => f x / c := by
      funext x
      rw [comp_apply, hg x, mul_div_assoc, div_self hc, mul_one]
    rw [h1]
    exact hf.div_const c
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨g x₀, fun x => by rw [hg x, PreconnectedSpace.constant inferInstance hcont (x := x)]⟩

/-- Two continuous functions on a preconnected space with the same composition with the
exponential map of the circle differ by a constant multiple of `2π`. -/
theorem exists_forall_eq_add_int_mul_two_pi {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Nonempty X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Circle.exp (f x) = Circle.exp (g x)) :
    ∃ m : ℤ, ∀ x, f x = g x + m * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := exists_forall_eq_int_mul (hf.sub hg) Real.two_pi_pos.ne' fun x => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h x)
    exact ⟨m, by show f x - g x = _; rw [hm]; ring⟩
  exact ⟨m, fun x => by have h := hm x; simp only [Pi.sub_apply] at h; linarith⟩

end Knot.SumTubes

open Knot.SumTubes

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The composition of a map of the complement of a component to the circle with the boundary
torus of a tube lifts to the plane. -/
theorem exists_torus_lift (T : Tube L) (i : Fin n) (u : C(↥(range (L i))ᶜ, Circle)) :
    ∃ F : C(ℝ × ℝ, ℝ), ∀ t s : ℝ, Circle.exp (F (t, s)) =
      u ⟨T i (t, Complex.exp (s * Complex.I)),
        T.apply_notMem_range i t (Complex.exp_ne_zero _)⟩ := by
  let g : C(ℝ × ℝ, Circle) :=
    ⟨fun p => u ⟨T i (p.1, Complex.exp (p.2 * Complex.I)),
      T.apply_notMem_range i p.1 (Complex.exp_ne_zero _)⟩,
      u.continuous.comp (Continuous.subtype_mk
        ((T.contMDiff i).continuous.comp (by fun_prop)) _)⟩
  obtain ⟨F, hF⟩ := Circle.exists_lift_of_forall_map_eq_one g (0, 0) fun α => by
    rw [Subsingleton.elim α 1, map_one]
  exact ⟨F, fun t s => hF (t, s)⟩

/-- The periods of a lift are multiples of `2π`. -/
theorem exists_periods_lift (T : Tube L) (i : Fin n) (u : C(↥(range (L i))ᶜ, Circle))
    (F : C(ℝ × ℝ, ℝ)) (hF : ∀ t s : ℝ, Circle.exp (F (t, s)) =
      u ⟨T i (t, Complex.exp (s * Complex.I)),
        T.apply_notMem_range i t (Complex.exp_ne_zero _)⟩) :
    ∃ a b : ℤ, (∀ t s, F (t + 2 * Real.pi, s) = F (t, s) + a * (2 * Real.pi)) ∧
      ∀ t s, F (t, s + 2 * Real.pi) = F (t, s) + b * (2 * Real.pi) := by
  obtain ⟨a, ha⟩ := exists_forall_eq_add_int_mul_two_pi
    (f := fun p : ℝ × ℝ => F (p.1 + 2 * Real.pi, p.2)) (g := F) (by fun_prop) F.continuous
    fun p => by
      rw [hF, hF p.1 p.2]
      exact congrArg u (Subtype.ext (T.periodic i p.1 _))
  obtain ⟨b, hb⟩ := exists_forall_eq_add_int_mul_two_pi
    (f := fun p : ℝ × ℝ => F (p.1, p.2 + 2 * Real.pi)) (g := F) (by fun_prop) F.continuous
    fun p => by
      rw [hF, hF p.1 p.2]
      refine congrArg u (Subtype.ext (congrArg (fun z => T i (p.1, z)) ?_))
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  exact ⟨a, b, fun t s => ha (t, s), fun t s => hb (t, s)⟩

/-- The winding numbers along the parallel and along the meridian are the periods of a lift. -/
theorem winding_eq_of_lift (T : Tube L) (i : Fin n) (u : C(↥(range (L i))ᶜ, Circle))
    (F : C(ℝ × ℝ, ℝ)) (hF : ∀ t s : ℝ, Circle.exp (F (t, s)) =
      u ⟨T i (t, Complex.exp (s * Complex.I)),
        T.apply_notMem_range i t (Complex.exp_ne_zero _)⟩) {a b : ℤ}
    (ha : F (2 * Real.pi, 0) = F (0, 0) + a * (2 * Real.pi))
    (hb : F (0, 2 * Real.pi) = F (0, 0) + b * (2 * Real.pi)) :
    Circle.fundamentalGroupEquiv (u (T.framingBase i)) (FundamentalGroup.map u (T.framingBase i)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i)))) =
      Multiplicative.ofAdd a ∧
    Circle.fundamentalGroupEquiv (u (T.framingBase i)) (FundamentalGroup.map u (T.framingBase i)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop i)))) =
      Multiplicative.ofAdd b := by
  constructor
  · refine (Circle.fundamentalGroupEquiv_apply_eq_iff ((T.parallelLoop i).map u.continuous)
      ⟨fun τ => F (2 * Real.pi * τ, 0), by fun_prop⟩ (fun τ => ?_) a).2 (by simpa using ha)
    show Circle.exp (F (2 * Real.pi * τ, 0)) = u _
    rw [hF]
    refine congrArg u (Subtype.ext ?_)
    show T i (2 * Real.pi * τ, Complex.exp ((0 : ℝ) * Complex.I)) = T i (2 * Real.pi * τ, 1)
    simp
  · refine (Circle.fundamentalGroupEquiv_apply_eq_iff ((T.meridianLoop i).map u.continuous)
      ⟨fun τ => F (0, 2 * Real.pi * τ), by fun_prop⟩ (fun τ => ?_) b).2 (by simpa using hb)
    show Circle.exp (F (0, 2 * Real.pi * τ)) = u _
    rw [hF]
    refine congrArg u (Subtype.ext ?_)
    show T i (0, Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I)) =
      T i (0, Complex.exp (2 * Real.pi * τ * Complex.I))
    push_cast
    rfl

/-- **A tube is zero-framed if some circle-valued map does not wind along the parallel and winds
along the meridian.** -/
theorem isZeroFramed_of_lift {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Tube K) (u : C(↥(range (K 0))ᶜ, Circle))
    (F : C(ℝ × ℝ, ℝ)) (hF : ∀ t s : ℝ, Circle.exp (F (t, s)) =
      u ⟨T 0 (t, Complex.exp (s * Complex.I)),
        T.apply_notMem_range 0 t (Complex.exp_ne_zero _)⟩)
    (hpar : F (2 * Real.pi, 0) = F (0, 0)) (hmer : F (0, 2 * Real.pi) ≠ F (0, 0)) :
    T.IsZeroFramed := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨a, b, -, hb⟩ := T.exists_periods_lift 0 u F hF
  obtain ⟨hp, hm⟩ := T.winding_eq_of_lift 0 u F hF (a := 0) (b := b) (by simpa using hpar)
    (by simpa using hb 0 0)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hmer (by simpa using hb 0 0)
  obtain ⟨k, hk⟩ := T.exists_hasFraming 0
  let Φ := Abelianization.lift ((Circle.fundamentalGroupEquiv
    (u (T.framingBase 0))).toMonoidHom.comp (FundamentalGroup.map u (T.framingBase 0)))
  have h1 : Φ (T.parallelHomology 0) = Φ (T.meridianHomology 0) ^ k := by
    rw [← map_zpow]
    exact congrArg Φ hk
  simp only [Φ, parallelHomology, meridianHomology, Abelianization.lift_apply_of,
    MonoidHom.coe_comp, comp_apply, MulEquiv.coe_toMonoidHom, hp, hm] at h1
  have h2 : (0 : ℤ) = k * b := by
    have h := congrArg Multiplicative.toAdd h1
    rwa [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, smul_eq_mul] at h
  have hk0 : k = 0 := (mul_eq_zero.1 h2.symm).resolve_right hb0
  intro i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have h3 := hk
  rw [HasFraming, hk0, zpow_zero] at h3
  exact h3

/-- **A circle-valued map that winds once along the meridian**, in one direction or the other. -/
theorem exists_circleMap_lift {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Tube K) :
    ∃ (u : C(↥(range (K 0))ᶜ, Circle)) (F : C(ℝ × ℝ, ℝ)),
      (∀ t s : ℝ, Circle.exp (F (t, s)) = u ⟨T 0 (t, Complex.exp (s * Complex.I)),
        T.apply_notMem_range 0 t (Complex.exp_ne_zero _)⟩) ∧
      ((∀ t s, F (t, s + 2 * Real.pi) = F (t, s) + 2 * Real.pi) ∨
        ∀ t s, F (t, s + 2 * Real.pi) = F (t, s) - 2 * Real.pi) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨v, -, -, hv⟩ := K.exists_circle_map_complement_surjective
  have hset : (range (K 0))ᶜ = (K.complement : Set _) := by
    show _ = K.carrierᶜ
    simp only [Link.carrier, Set.iUnion, iSup_unique]; rfl
  let e : ↥(range (K 0))ᶜ ≃ₜ ↥(K.complement : Set _) := Homeomorph.setCongr hset
  let u : C(↥(range (K 0))ᶜ, Circle) := v.comp (e : C(_, _))
  obtain ⟨F, hF⟩ := T.exists_torus_lift 0 u
  obtain ⟨a, b, ha, hb⟩ := T.exists_periods_lift 0 u F hF
  obtain ⟨-, hm⟩ := T.winding_eq_of_lift 0 u F hF (a := a) (b := b) (by simpa using ha 0 0)
    (by simpa using hb 0 0)
  obtain ⟨α, hα⟩ := hv (e (T.framingBase 0))
    ((Circle.fundamentalGroupEquiv (u (T.framingBase 0))).symm (Multiplicative.ofAdd 1))
  induction α using Path.Homotopic.Quotient.ind with | _ p
  let q : Path (T.framingBase 0) (T.framingBase 0) :=
    { toFun := fun τ => e.symm (p τ)
      continuous_toFun := e.symm.continuous.comp p.continuous
      source' := by rw [p.source]; exact e.symm_apply_apply _
      target' := by rw [p.target]; exact e.symm_apply_apply _ }
  let Φ := Abelianization.lift ((Circle.fundamentalGroupEquiv
    (u (T.framingBase 0))).toMonoidHom.comp (FundamentalGroup.map u (T.framingBase 0)))
  have hq : FundamentalGroup.map u (T.framingBase 0)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      (Circle.fundamentalGroupEquiv (u (T.framingBase 0))).symm (Multiplicative.ofAdd 1) := by
    rw [← hα]
    exact congrArg (fun r => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))
      (Path.ext (funext fun τ => congrArg v (e.apply_symm_apply (p τ))) :
        q.map u.continuous = p.map v.continuous)
  have hgen : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) ∈
      Subgroup.zpowers (T.meridianHomology 0) := by
    rw [T.zpowers_meridianHomology 0]
    exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hgen
  have h1 := congrArg Φ hk
  simp only [Φ, map_zpow, meridianHomology, Abelianization.lift_apply_of, MonoidHom.coe_comp,
    comp_apply, MulEquiv.coe_toMonoidHom, hm, hq, MulEquiv.apply_symm_apply] at h1
  have h2 : k * b = 1 := by
    have h := congrArg Multiplicative.toAdd h1
    rwa [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, smul_eq_mul] at h
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (by rwa [mul_comm] : b * k = 1)) with hb1 | hb1
  · exact ⟨u, F, hF, Or.inl fun t s => by rw [hb t s, hb1]; simp⟩
  · exact ⟨u, F, hF, Or.inr fun t s => by rw [hb t s, hb1]; push_cast; ring⟩

end Knot.Tube
