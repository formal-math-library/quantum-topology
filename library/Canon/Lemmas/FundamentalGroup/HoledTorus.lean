/-
The abelianised fundamental group of a torus with a hole around a point.
-/
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# The first homology of a holed torus

Let `X` be a subset of the torus `Circle × Circle` that misses the point `(1, 1)`, contains the
two coordinate circles through `(-1, -1)`, and contains with each of its points `(a, b)` every
point whose two coordinates have real parts at most those of `a` and `b`.  The complement of a
suitable open disc around `(1, 1)` is such a set.  Then the classes of the two coordinate circles
through `(-1, -1)` form a basis of the abelianised fundamental group of `X`.

The proof has two halves.

* Generation.  The sets `a ≠ 1` and `b ≠ 1` are open in `X` and cover it.  Moving the first
  coordinate along the arc that avoids `1` towards `-1` (`Circle.straighten`) stays inside `X`, so
  every loop in the set `a ≠ 1` is homotopic in `X` to a loop in the circle `a = -1`, hence to a
  power of that coordinate circle; likewise for `b ≠ 1`.  The generation half of the
  Seifert-van Kampen theorem (`FundamentalGroup.eq_top_of_isOpen_union`) gives the whole group.
* Independence.  The two winding numbers of the torus send the two coordinate circles to `(1, 0)`
  and `(0, 1)`.

## Main results

* `Circle.straighten`: the point at the fraction `t` of the arc from `-1` to `a` that avoids `1`.
* `FundamentalGroup.holedTorus_closure_eq_top`: the two coordinate circles generate the
  fundamental group.
* `FundamentalGroup.exists_basis_holedTorus`: their classes form a basis of the abelianised
  fundamental group.
-/

open Topology unitInterval

namespace Circle

/-- The point of the circle at the fraction `t` of the way from `-1` to `a`, along the arc that
avoids `1`. -/
noncomputable def straighten (t : ℝ) (a : Circle) : Circle :=
  Circle.exp (Real.pi + t * Complex.arg (-(a : ℂ)))

/-- The whole way from `-1` to `a` ends at `a`. -/
theorem straighten_one (a : Circle) : straighten 1 a = a := by
  apply Circle.ext
  have h := Complex.norm_mul_exp_arg_mul_I (-(a : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [straighten, one_mul, Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp, h,
    Complex.exp_pi_mul_I]
  ring

/-- The arc from `-1` to `a` starts at `-1`. -/
theorem straighten_zero (a : Circle) : straighten 0 a = Circle.exp Real.pi := by
  rw [straighten, zero_mul, add_zero]

/-- The real part of the point of the circle at angle `x` is `cos x`. -/
theorem re_exp (x : ℝ) : ((Circle.exp x : Circle) : ℂ).re = Real.cos x := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of the point of the circle at angle `x` is `sin x`. -/
theorem im_exp (x : ℝ) : ((Circle.exp x : Circle) : ℂ).im = Real.sin x := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The arc from `-1` to `-1` is constant. -/
theorem straighten_exp_pi (t : ℝ) : straighten t (Circle.exp Real.pi) = Circle.exp Real.pi := by
  have h : -((Circle.exp Real.pi : Circle) : ℂ) = 1 := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I, neg_neg]
  rw [straighten, h, Complex.arg_one, mul_zero, add_zero]

/-- On the arc from `-1` to `a` that avoids `1` the real part is at most that of `a`. -/
theorem re_straighten_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (a : Circle) :
    ((straighten t a : Circle) : ℂ).re ≤ (a : ℂ).re := by
  have ha : (a : ℂ).re = ((straighten 1 a : Circle) : ℂ).re := by rw [straighten_one]
  rw [ha, straighten, straighten, re_exp, re_exp, one_mul, add_comm Real.pi, add_comm Real.pi,
    Real.cos_add_pi, Real.cos_add_pi, neg_le_neg_iff, ← Real.cos_abs (Complex.arg _),
    ← Real.cos_abs (t * _)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (Complex.abs_arg_le_pi _) ?_
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

/-- A point of the circle other than `1` has real part less than one. -/
theorem re_lt_one_of_ne_one {a : Circle} (ha : a ≠ 1) : (a : ℂ).re < 1 := by
  have h := Circle.normSq_coe a
  rw [Complex.normSq_apply] at h
  by_contra hlt
  rw [not_lt] at hlt
  have hre : (a : ℂ).re = 1 := by nlinarith [mul_self_nonneg (a : ℂ).im]
  have him : (a : ℂ).im = 0 := by
    have : (a : ℂ).im * (a : ℂ).im = 0 := by rw [hre] at h; linarith
    simpa using this
  exact ha (Circle.ext (Complex.ext (by simp [hre]) (by simp [him])))

/-- The arc from `-1` to a point `a ≠ 1` does not pass through `1`. -/
theorem straighten_ne_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {a : Circle} (ha : a ≠ 1) :
    straighten t a ≠ 1 := by
  intro h
  have h2 := re_straighten_le h0 h1 a
  rw [h] at h2
  have h3 := re_lt_one_of_ne_one ha
  simp at h2
  linarith

/-- For a point `a ≠ 1` of the circle, `-a` is not a non-positive real number. -/
theorem neg_mem_slitPlane {a : Circle} (ha : a ≠ 1) : -(a : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (a : ℂ).im = 0
  · left
    have h := Circle.normSq_coe a
    rw [Complex.normSq_apply, him] at h
    have h3 := re_lt_one_of_ne_one ha
    have hre : (a : ℂ).re = -1 := by nlinarith
    simp [hre]
  · right
    simpa using him

/-- The point `Circle.straighten t a` depends continuously on `(t, a)` as long as `a ≠ 1`. -/
theorem continuousOn_straighten :
    ContinuousOn (fun p : ℝ × Circle => straighten p.1 p.2) {p | p.2 ≠ 1} := by
  intro p hp
  have h1 : ContinuousAt (fun p : ℝ × Circle => Complex.arg (-(p.2 : ℂ))) p := by
    have h2 : ContinuousAt (fun p : ℝ × Circle => -(p.2 : ℂ)) p := by fun_prop
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (neg_mem_slitPlane hp)) h2
  have h3 : ContinuousAt (fun p : ℝ × Circle => Real.pi + p.1 * Complex.arg (-(p.2 : ℂ))) p :=
    continuousAt_const.add (continuousAt_fst.mul h1)
  exact (Circle.exp.continuous.continuousAt.comp h3).continuousWithinAt

/-- For every `a` the arc `t ↦ Circle.straighten t a` is continuous. -/
theorem continuous_straighten_left (a : Circle) : Continuous fun t : ℝ => straighten t a := by
  unfold straighten
  fun_prop

end Circle

namespace FundamentalGroup

section HoledTorus

variable {X : Set (Circle × Circle)}

/-- The first coordinate circle through `(-1, -1)` of a subset of the torus that contains it:
the closed curve `z ↦ (-z, -1)`. -/
noncomputable def holedTorusLoopFst
    (hl : ∀ a : Circle, (a, Circle.exp Real.pi * 1) ∈ X) : C(Circle, X) :=
  ⟨fun z => ⟨(Circle.exp Real.pi * z, Circle.exp Real.pi * 1), hl _⟩, by fun_prop⟩

/-- The second coordinate circle through `(-1, -1)` of a subset of the torus that contains it:
the closed curve `z ↦ (-1, -z)`. -/
noncomputable def holedTorusLoopSnd
    (hm : ∀ b : Circle, (Circle.exp Real.pi * 1, b) ∈ X) : C(Circle, X) :=
  ⟨fun z => ⟨(Circle.exp Real.pi * 1, Circle.exp Real.pi * z), hm _⟩, by fun_prop⟩

/-- Every element of the fundamental group of the circle at `-1` is a power of the class of the
loop `t ↦ -exp (2πit)`. -/
theorem forall_mem_zpowers_circleLoop_mul :
    ∀ α : FundamentalGroup Circle (Circle.exp Real.pi * 1),
      α ∈ Subgroup.zpowers (fromPath (Path.Homotopic.Quotient.mk
        (circleLoop (⟨fun z => Circle.exp Real.pi * z, by fun_prop⟩ : C(Circle, Circle))))) := by
  intro α
  refine forall_mem_zpowers_of_homotopyEquiv_circle (ContinuousMap.HomotopyEquiv.refl Circle)
    (circleLoop (⟨fun z => Circle.exp Real.pi * z, by fun_prop⟩ : C(Circle, Circle)))
    ⟨fun t : I => Real.pi + 2 * Real.pi * t, by fun_prop⟩ ?_ ?_ α
  · intro t
    show Circle.exp (Real.pi + 2 * Real.pi * t) = Circle.exp Real.pi * Circle.exp (2 * Real.pi * t)
    rw [Circle.exp_add]
  · show Real.pi + 2 * Real.pi * ((1 : I) : ℝ) = Real.pi + 2 * Real.pi * ((0 : I) : ℝ) + 2 * Real.pi
    simp

/-- In a subset `X` of the torus that contains with each point all points whose coordinates have
smaller real parts, a loop at `(-1, -1)` whose first coordinate avoids `1` is homotopic to a
loop in the second coordinate circle: its class is a power of the class of that circle. -/
theorem holedTorus_mem_zpowers_snd
    (hlow : ∀ p q : Circle × Circle, p ∈ X → (q.1 : ℂ).re ≤ (p.1 : ℂ).re →
      (q.2 : ℂ).re ≤ (p.2 : ℂ).re → q ∈ X)
    (hm : ∀ b : Circle, (Circle.exp Real.pi * 1, b) ∈ X)
    (q : Path (holedTorusLoopSnd hm 1) (holedTorusLoopSnd hm 1))
    (hq : ∀ t, (q t).1.1 ≠ 1) :
    fromPath (Path.Homotopic.Quotient.mk q) ∈
      Subgroup.zpowers (circleClass (holedTorusLoopSnd hm)) := by
  let j : C(Circle, X) := ⟨fun b => ⟨(Circle.exp Real.pi * 1, b), hm b⟩, by fun_prop⟩
  let c : Path (Circle.exp Real.pi * 1) (Circle.exp Real.pi * 1) :=
    q.map (f := fun x : X => x.1.2) (by fun_prop)
  let q' : Path (holedTorusLoopSnd hm 1) (holedTorusLoopSnd hm 1) := c.map j.continuous
  have hmem : ∀ st : I × I,
      (Circle.straighten (st.1 : ℝ) (q st.2).1.1, (q st.2).1.2) ∈ X := fun st =>
    hlow _ _ (q st.2).2 (Circle.re_straighten_le st.1.2.1 st.1.2.2 _) le_rfl
  have hcont : Continuous fun st : I × I => Circle.straighten (st.1 : ℝ) (q st.2).1.1 := by
    have h1 : Continuous fun st : I × I => ((st.1 : ℝ), (q st.2).1.1) := by fun_prop
    exact Circle.continuousOn_straighten.comp_continuous h1 fun st => hq st.2
  have hq0 : ∀ s : ℝ, Circle.straighten s (Circle.exp Real.pi * 1) = Circle.exp Real.pi * 1 := by
    intro s
    rw [mul_one, Circle.straighten_exp_pi]
  have hqq' : q'.Homotopic q := ⟨
    { toFun := fun st => ⟨(Circle.straighten (st.1 : ℝ) (q st.2).1.1, (q st.2).1.2), hmem st⟩
      continuous_toFun := Continuous.subtype_mk (hcont.prodMk (by fun_prop)) _
      map_zero_left := fun t => by
        apply Subtype.ext
        show (Circle.straighten ((0 : I) : ℝ) (q t).1.1, (q t).1.2) =
          (Circle.exp Real.pi * 1, (q t).1.2)
        rw [Set.Icc.coe_zero, Circle.straighten_zero, mul_one]
      map_one_left := fun t => by
        apply Subtype.ext
        show (Circle.straighten ((1 : I) : ℝ) (q t).1.1, (q t).1.2) = (q t).1
        rw [Set.Icc.coe_one, Circle.straighten_one]
      prop' := fun s t ht => by
        apply Subtype.ext
        show (Circle.straighten (s : ℝ) (q t).1.1, (q t).1.2) =
          (Circle.exp Real.pi * 1, (q t).1.2)
        rcases ht with ht | ht
        · rw [ht, q.source]
          exact Prod.ext (hq0 s) rfl
        · rw [Set.mem_singleton_iff] at ht
          rw [ht, q.target]
          exact Prod.ext (hq0 s) rfl }⟩
  rw [← Path.Homotopic.Quotient.eq.2 hqq']
  exact mem_zpowers_of_lift j
    (circleLoop (⟨fun z => Circle.exp Real.pi * z, by fun_prop⟩ : C(Circle, Circle)))
    forall_mem_zpowers_circleLoop_mul (circleLoop (holedTorusLoopSnd hm)) (fun t => rfl) q' c
    (fun t => rfl)

/-- In a subset `X` of the torus that contains with each point all points whose coordinates have
smaller real parts, a loop at `(-1, -1)` whose second coordinate avoids `1` is homotopic to a
loop in the first coordinate circle: its class is a power of the class of that circle. -/
theorem holedTorus_mem_zpowers_fst
    (hlow : ∀ p q : Circle × Circle, p ∈ X → (q.1 : ℂ).re ≤ (p.1 : ℂ).re →
      (q.2 : ℂ).re ≤ (p.2 : ℂ).re → q ∈ X)
    (hl : ∀ a : Circle, (a, Circle.exp Real.pi * 1) ∈ X)
    (q : Path (holedTorusLoopFst hl 1) (holedTorusLoopFst hl 1))
    (hq : ∀ t, (q t).1.2 ≠ 1) :
    fromPath (Path.Homotopic.Quotient.mk q) ∈
      Subgroup.zpowers (circleClass (holedTorusLoopFst hl)) := by
  let j : C(Circle, X) := ⟨fun a => ⟨(a, Circle.exp Real.pi * 1), hl a⟩, by fun_prop⟩
  let c : Path (Circle.exp Real.pi * 1) (Circle.exp Real.pi * 1) :=
    q.map (f := fun x : X => x.1.1) (by fun_prop)
  let q' : Path (holedTorusLoopFst hl 1) (holedTorusLoopFst hl 1) := c.map j.continuous
  have hmem : ∀ st : I × I,
      ((q st.2).1.1, Circle.straighten (st.1 : ℝ) (q st.2).1.2) ∈ X := fun st =>
    hlow _ _ (q st.2).2 le_rfl (Circle.re_straighten_le st.1.2.1 st.1.2.2 _)
  have hcont : Continuous fun st : I × I => Circle.straighten (st.1 : ℝ) (q st.2).1.2 := by
    have h1 : Continuous fun st : I × I => ((st.1 : ℝ), (q st.2).1.2) := by fun_prop
    exact Circle.continuousOn_straighten.comp_continuous h1 fun st => hq st.2
  have hq0 : ∀ s : ℝ, Circle.straighten s (Circle.exp Real.pi * 1) = Circle.exp Real.pi * 1 := by
    intro s
    rw [mul_one, Circle.straighten_exp_pi]
  have hqq' : q'.Homotopic q := ⟨
    { toFun := fun st => ⟨((q st.2).1.1, Circle.straighten (st.1 : ℝ) (q st.2).1.2), hmem st⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.prodMk (by fun_prop) hcont) _
      map_zero_left := fun t => by
        apply Subtype.ext
        show ((q t).1.1, Circle.straighten ((0 : I) : ℝ) (q t).1.2) =
          ((q t).1.1, Circle.exp Real.pi * 1)
        rw [Set.Icc.coe_zero, Circle.straighten_zero, mul_one]
      map_one_left := fun t => by
        apply Subtype.ext
        show ((q t).1.1, Circle.straighten ((1 : I) : ℝ) (q t).1.2) = (q t).1
        rw [Set.Icc.coe_one, Circle.straighten_one]
      prop' := fun s t ht => by
        apply Subtype.ext
        show ((q t).1.1, Circle.straighten (s : ℝ) (q t).1.2) =
          ((q t).1.1, Circle.exp Real.pi * 1)
        rcases ht with ht | ht
        · rw [ht, q.source]
          exact Prod.ext rfl (hq0 s)
        · rw [Set.mem_singleton_iff] at ht
          rw [ht, q.target]
          exact Prod.ext rfl (hq0 s) }⟩
  rw [← Path.Homotopic.Quotient.eq.2 hqq']
  exact mem_zpowers_of_lift j
    (circleLoop (⟨fun z => Circle.exp Real.pi * z, by fun_prop⟩ : C(Circle, Circle)))
    forall_mem_zpowers_circleLoop_mul (circleLoop (holedTorusLoopFst hl)) (fun t => rfl) q' c
    (fun t => rfl)

/-- The class of the second coordinate circle, as an element of the fundamental group at the
common base point of the two coordinate circles. -/
noncomputable def holedTorusClassSnd (hl : ∀ a : Circle, (a, Circle.exp Real.pi * 1) ∈ X)
    (hm : ∀ b : Circle, (Circle.exp Real.pi * 1, b) ∈ X) :
    FundamentalGroup X (holedTorusLoopFst hl 1) :=
  circleClass (holedTorusLoopSnd hm)

/-- The class of the second coordinate circle represents it. -/
theorem representsLoop_holedTorusClassSnd (hl : ∀ a : Circle, (a, Circle.exp Real.pi * 1) ∈ X)
    (hm : ∀ b : Circle, (Circle.exp Real.pi * 1, b) ∈ X) :
    RepresentsLoop (holedTorusClassSnd hl hm) (holedTorusLoopSnd hm) :=
  representsLoop_circleClass (holedTorusLoopSnd hm)

/-- The classes of the two coordinate circles generate the fundamental group of the holed
torus. -/
theorem holedTorus_closure_eq_top
    (hlow : ∀ p q : Circle × Circle, p ∈ X → (q.1 : ℂ).re ≤ (p.1 : ℂ).re →
      (q.2 : ℂ).re ≤ (p.2 : ℂ).re → q ∈ X)
    (h11 : ((1 : Circle), (1 : Circle)) ∉ X)
    (hl : ∀ a : Circle, (a, Circle.exp Real.pi * 1) ∈ X)
    (hm : ∀ b : Circle, (Circle.exp Real.pi * 1, b) ∈ X) :
    Subgroup.closure {circleClass (holedTorusLoopFst hl), holedTorusClassSnd hl hm} = ⊤ := by
  have he1 : Circle.exp Real.pi * 1 ≠ 1 := by
    rw [mul_one]
    exact Circle.exp_pi_ne_one
  have hpath : ∀ x : X, ∃ γ : Path (holedTorusLoopFst hl 1) x,
      ∀ t, (x.1.1 ≠ 1 → (γ t).1.1 ≠ 1) ∧ (x.1.2 ≠ 1 → (γ t).1.2 ≠ 1) := by
    intro x
    refine ⟨
      { toFun := fun t => ⟨(Circle.straighten (t : ℝ) x.1.1, Circle.straighten (t : ℝ) x.1.2),
          hlow _ _ x.2 (Circle.re_straighten_le t.2.1 t.2.2 _)
            (Circle.re_straighten_le t.2.1 t.2.2 _)⟩
        continuous_toFun := Continuous.subtype_mk (Continuous.prodMk
          ((Circle.continuous_straighten_left _).comp continuous_subtype_val)
          ((Circle.continuous_straighten_left _).comp continuous_subtype_val)) _
        source' := by
          apply Subtype.ext
          show (Circle.straighten ((0 : I) : ℝ) x.1.1, Circle.straighten ((0 : I) : ℝ) x.1.2) =
            (Circle.exp Real.pi * 1, Circle.exp Real.pi * 1)
          rw [Set.Icc.coe_zero, Circle.straighten_zero, Circle.straighten_zero, mul_one]
        target' := by
          apply Subtype.ext
          show (Circle.straighten ((1 : I) : ℝ) x.1.1, Circle.straighten ((1 : I) : ℝ) x.1.2) =
            x.1
          rw [Set.Icc.coe_one, Circle.straighten_one, Circle.straighten_one] }, fun t => ?_⟩
    exact ⟨fun h => Circle.straighten_ne_one t.2.1 t.2.2 h,
      fun h => Circle.straighten_ne_one t.2.1 t.2.2 h⟩
  have hU : IsOpen {x : X | x.1.1 ≠ 1} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hV : IsOpen {x : X | x.1.2 ≠ 1} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hUV : {x : X | x.1.1 ≠ 1} ∪ {x : X | x.1.2 ≠ 1} = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    by_contra hx
    rw [Set.mem_union, not_or] at hx
    have h1 : x.1.1 = 1 := not_not.1 hx.1
    have h2 : x.1.2 = 1 := not_not.1 hx.2
    have h3 := x.2
    rw [show (x : Circle × Circle) = (1, 1) from Prod.ext h1 h2] at h3
    exact h11 h3
  have hw : holedTorusLoopFst hl 1 ∈ {x : X | x.1.1 ≠ 1} ∩ {x : X | x.1.2 ≠ 1} := ⟨he1, he1⟩
  have hU0 : IsPathConnected {x : X | x.1.1 ≠ 1} :=
    ⟨_, hw.1, fun x hx => by
      obtain ⟨γ, hγ⟩ := hpath x
      exact ⟨γ, fun t => (hγ t).1 hx⟩⟩
  have hV0 : IsPathConnected {x : X | x.1.2 ≠ 1} :=
    ⟨_, hw.2, fun x hx => by
      obtain ⟨γ, hγ⟩ := hpath x
      exact ⟨γ, fun t => (hγ t).2 hx⟩⟩
  have hW : IsPathConnected ({x : X | x.1.1 ≠ 1} ∩ {x : X | x.1.2 ≠ 1}) :=
    ⟨_, hw, fun x hx => by
      obtain ⟨γ, hγ⟩ := hpath x
      exact ⟨γ, fun t => ⟨(hγ t).1 hx.1, (hγ t).2 hx.2⟩⟩⟩
  refine eq_top_of_isOpen_union hU hV hUV hU0 hV0 hW hw _ (fun q hq => ?_) (fun q hq => ?_)
  · have h : fromPath (Path.Homotopic.Quotient.mk q) ∈
        Subgroup.zpowers (holedTorusClassSnd hl hm) :=
      holedTorus_mem_zpowers_snd hlow hm q hq
    rw [Subgroup.zpowers_eq_closure] at h
    exact Subgroup.closure_mono
      (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _))) h
  · have h := holedTorus_mem_zpowers_fst hlow hl q hq
    rw [Subgroup.zpowers_eq_closure] at h
    exact Subgroup.closure_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h

/-- The winding numbers of the first coordinate circle are `(1, 0)`. -/
theorem holedTorus_torusEquiv_fst (hl : ∀ a : Circle, (a, Circle.exp Real.pi * 1) ∈ X) :
    torusEquiv (Circle.exp Real.pi * 1) (Circle.exp Real.pi * 1)
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(X, Circle × Circle))
        (holedTorusLoopFst hl 1) (circleClass (holedTorusLoopFst hl))) =
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) := by
  refine (torusEquiv_apply_eq_iff
    ((circleLoop (holedTorusLoopFst hl)).map continuous_subtype_val)
    ⟨fun t : I => Real.pi + 2 * Real.pi * t, by fun_prop⟩ ⟨fun _ => Real.pi, continuous_const⟩
    ?_ ?_ 1 0).2 ⟨?_, ?_⟩
  · intro t
    show Circle.exp (Real.pi + 2 * Real.pi * t) = Circle.exp Real.pi * Circle.exp (2 * Real.pi * t)
    rw [Circle.exp_add]
  · intro t
    show Circle.exp Real.pi = Circle.exp Real.pi * 1
    rw [mul_one]
  · show Real.pi + 2 * Real.pi * ((1 : I) : ℝ) =
      Real.pi + 2 * Real.pi * ((0 : I) : ℝ) + ((1 : ℤ) : ℝ) * (2 * Real.pi)
    simp
  · show Real.pi = Real.pi + ((0 : ℤ) : ℝ) * (2 * Real.pi)
    simp

/-- The winding numbers of the second coordinate circle are `(0, 1)`. -/
theorem holedTorus_torusEquiv_snd (hl : ∀ a : Circle, (a, Circle.exp Real.pi * 1) ∈ X)
    (hm : ∀ b : Circle, (Circle.exp Real.pi * 1, b) ∈ X) :
    torusEquiv (Circle.exp Real.pi * 1) (Circle.exp Real.pi * 1)
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(X, Circle × Circle))
        (holedTorusLoopFst hl 1) (holedTorusClassSnd hl hm)) =
      (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) := by
  refine (torusEquiv_apply_eq_iff
    ((circleLoop (holedTorusLoopSnd hm)).map continuous_subtype_val)
    ⟨fun _ => Real.pi, continuous_const⟩ ⟨fun t : I => Real.pi + 2 * Real.pi * t, by fun_prop⟩
    ?_ ?_ 0 1).2 ⟨?_, ?_⟩
  · intro t
    show Circle.exp Real.pi = Circle.exp Real.pi * 1
    rw [mul_one]
  · intro t
    show Circle.exp (Real.pi + 2 * Real.pi * t) = Circle.exp Real.pi * Circle.exp (2 * Real.pi * t)
    rw [Circle.exp_add]
  · show Real.pi = Real.pi + ((0 : ℤ) : ℝ) * (2 * Real.pi)
    simp
  · show Real.pi + 2 * Real.pi * ((1 : I) : ℝ) =
      Real.pi + 2 * Real.pi * ((0 : I) : ℝ) + ((1 : ℤ) : ℝ) * (2 * Real.pi)
    simp

/-- **The first homology of a holed torus.**  Let `X` be a subset of the torus `Circle × Circle`
that misses the point `(1, 1)`, contains the two coordinate circles through `(-1, -1)`, and
contains with each point `(a, b)` all points whose two coordinates have real parts at most those
of `a` and `b`.  Then the classes of the two coordinate circles through `(-1, -1)` form a basis of
the abelianised fundamental group of `X`. -/
theorem exists_basis_holedTorus
    (hlow : ∀ p q : Circle × Circle, p ∈ X → (q.1 : ℂ).re ≤ (p.1 : ℂ).re →
      (q.2 : ℂ).re ≤ (p.2 : ℂ).re → q ∈ X)
    (h11 : ((1 : Circle), (1 : Circle)) ∉ X)
    (hl : ∀ a : Circle, (a, Circle.exp Real.pi * 1) ∈ X)
    (hm : ∀ b : Circle, (Circle.exp Real.pi * 1, b) ∈ X) :
    ∃ b : Module.Basis (Fin 2) ℤ
        (Additive (Abelianization (FundamentalGroup X (holedTorusLoopFst hl 1)))),
      b 0 = Additive.ofMul (Abelianization.of (circleClass (holedTorusLoopFst hl))) ∧
      b 1 = Additive.ofMul (Abelianization.of (holedTorusClassSnd hl hm)) := by
  let W : FundamentalGroup X (holedTorusLoopFst hl 1) →* Multiplicative ℤ × Multiplicative ℤ :=
    (torusEquiv (Circle.exp Real.pi * 1) (Circle.exp Real.pi * 1)).toMonoidHom.comp
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(X, Circle × Circle))
        (holedTorusLoopFst hl 1))
  let φ₁ : Additive (Abelianization (FundamentalGroup X (holedTorusLoopFst hl 1))) →+ ℤ :=
    MonoidHom.toAdditiveLeft (Abelianization.lift
      ((MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)).comp W))
  let φ₂ : Additive (Abelianization (FundamentalGroup X (holedTorusLoopFst hl 1))) →+ ℤ :=
    MonoidHom.toAdditiveLeft (Abelianization.lift
      ((MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ)).comp W))
  have hWl : W (circleClass (holedTorusLoopFst hl)) =
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) := holedTorus_torusEquiv_fst hl
  have hWm : W (holedTorusClassSnd hl hm) = (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) :=
    holedTorus_torusEquiv_snd hl hm
  have h1 : ∀ g, φ₁ (Additive.ofMul (Abelianization.of g)) = Multiplicative.toAdd (W g).1 :=
    fun g => by
      show Multiplicative.toAdd (Abelianization.lift _ (Abelianization.of g)) = _
      rw [Abelianization.lift_apply_of]
      rfl
  have h2 : ∀ g, φ₂ (Additive.ofMul (Abelianization.of g)) = Multiplicative.toAdd (W g).2 :=
    fun g => by
      show Multiplicative.toAdd (Abelianization.lift _ (Abelianization.of g)) = _
      rw [Abelianization.lift_apply_of]
      rfl
  have hli : LinearIndependent ℤ
      ![(Additive.ofMul (Abelianization.of (circleClass (holedTorusLoopFst hl))) :
          Additive (Abelianization (FundamentalGroup X (holedTorusLoopFst hl 1)))),
        Additive.ofMul (Abelianization.of (holedTorusClassSnd hl hm))] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e1 : φ₁ (s • Additive.ofMul (Abelianization.of (circleClass (holedTorusLoopFst hl))) +
        t • Additive.ofMul (Abelianization.of (holedTorusClassSnd hl hm))) = 0 := by
      rw [hst, map_zero]
    have e2 : φ₂ (s • Additive.ofMul (Abelianization.of (circleClass (holedTorusLoopFst hl))) +
        t • Additive.ofMul (Abelianization.of (holedTorusClassSnd hl hm))) = 0 := by
      rw [hst, map_zero]
    rw [map_add, map_zsmul, map_zsmul, h1, h1, hWl, hWm] at e1
    rw [map_add, map_zsmul, map_zsmul, h2, h2, hWl, hWm] at e2
    simp only [toAdd_ofAdd, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at e1 e2
    exact ⟨e1, e2⟩
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range
      ![(Additive.ofMul (Abelianization.of (circleClass (holedTorusLoopFst hl))) :
          Additive (Abelianization (FundamentalGroup X (holedTorusLoopFst hl 1)))),
        Additive.ofMul (Abelianization.of (holedTorusClassSnd hl hm))]) := by
    have key : ∀ g : FundamentalGroup X (holedTorusLoopFst hl 1),
        g ∈ Subgroup.closure {circleClass (holedTorusLoopFst hl), holedTorusClassSnd hl hm} →
        Additive.ofMul (Abelianization.of g) ∈ Submodule.span ℤ (Set.range
          ![(Additive.ofMul (Abelianization.of (circleClass (holedTorusLoopFst hl))) :
              Additive (Abelianization (FundamentalGroup X (holedTorusLoopFst hl 1)))),
            Additive.ofMul (Abelianization.of (holedTorusClassSnd hl hm))]) := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | hy
        · exact Submodule.subset_span ⟨0, rfl⟩
        · rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact Submodule.subset_span ⟨1, rfl⟩
      | one =>
        have h : Abelianization.of (1 : FundamentalGroup X (holedTorusLoopFst hl 1)) = 1 :=
          map_one _
        rw [h]
        exact Submodule.zero_mem _
      | mul y z _ _ hy hz =>
        have h : Abelianization.of (y * z) = Abelianization.of y * Abelianization.of z :=
          map_mul _ _ _
        rw [h]
        exact Submodule.add_mem _ hy hz
      | inv y _ hy =>
        have h : Abelianization.of y⁻¹ = (Abelianization.of y)⁻¹ := map_inv _ _
        rw [h]
        exact Submodule.neg_mem _ hy
    intro x _
    obtain ⟨g, rfl⟩ : ∃ g : FundamentalGroup X (holedTorusLoopFst hl 1),
        Additive.ofMul (Abelianization.of g) = x := by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
      exact ⟨g, congrArg Additive.ofMul hg⟩
    refine key g ?_
    rw [holedTorus_closure_eq_top hlow h11 hl hm]
    trivial
  exact ⟨Module.Basis.mk hli hsp, by rw [Module.Basis.mk_apply]; rfl,
    by rw [Module.Basis.mk_apply]; rfl⟩

end HoledTorus

end FundamentalGroup
