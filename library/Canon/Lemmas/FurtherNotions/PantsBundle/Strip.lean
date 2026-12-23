/-
The classes of a surface bundle over the pair of pants over the strip and over its two edges.
-/
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.FurtherNotions.PantsBundle.Edges

/-!
# The strip of a surface bundle over the pair of pants

The part of the bundle over the strip about the imaginary axis meets the boundary over two arcs of
the outer circle, round `3i` and `-3i`.  A class of degree one over the two arcs is determined by
its restrictions to the fibres over these points, and they are equal if the class comes from the
strip.

## Main results

* `FurtherNotions.PantsBundle.exists_strip_class_iff`: the classes which come from the strip.
* `FurtherNotions.PantsBundle.eq_zero_of_map_eq_zero`: the classes over the two arcs.
-/

open Set Function Module AlgebraicTopology Topology
open scoped unitInterval

noncomputable section

namespace FurtherNotions.PantsBundle

/-- A point of the disc of radius `3` in the strip is in the pair of pants. -/
theorem mem_pants_of_abs_re_le {w : ℂ} (h : w.re ^ 2 + w.im ^ 2 ≤ 9) (hw : |w.re| ≤ 1 / 4) :
    w ∈ pants := by
  obtain ⟨h1, h2⟩ := abs_le.1 hw
  refine mem_pants_of_sq (c := 1) (Or.inl rfl) ?_ (by nlinarith [sq_nonneg w.im])
    (by nlinarith [sq_nonneg w.im])
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

variable {F : Type} [TopologicalSpace F] {E : Type} [TopologicalSpace E] {p : E → pants}
  {R : E → F} {J : pants × F → E}

/-- **The classes from the strip.**  Let `V` be the part of the bundle over the strip, with or
without the points over the negative reals.  Two classes of the fibre are the restrictions of a
class of `V` to the fibres over `3i` and `-3i` if and only if they are equal. -/
theorem exists_strip_class_iff (h : IsStripCoord p R J) {V : Set E}
    (hV : ∀ x ∈ V, |(p x : ℂ).re| ≤ 1 / 4)
    (hV' : ∀ x, |(p x : ℂ).re| < 1 / 4 → ((p x : ℂ).im = 0 → 0 < (p x : ℂ).re) → x ∈ V)
    {z₀ z₁ : pants} (hz₀ : (z₀ : ℂ) = 3 * Complex.I) (hz₁ : (z₁ : ℂ) = -(3 * Complex.I))
    {η₀ η₁ : C(F, V)} (hη₀ : ∀ y, (η₀ y : E) = J (z₀, y)) (hη₁ : ∀ y, (η₁ y : E) = J (z₁, y))
    (u v : singularCohomologyB ℝ F ℝ 1) :
    (∃ a : singularCohomologyB ℝ V ℝ 1, singularCohomologyB.map ℝ ℝ 1 η₀ a = u ∧
      singularCohomologyB.map ℝ ℝ 1 η₁ a = v) ↔ u = v := by
  constructor
  · -- the path from `3i` to `-3i` which keeps to the right of the origin
    let γ : I → ℂ := fun t => ((t * (1 - t) / 2 : ℝ) : ℂ) + ((3 - 6 * t : ℝ) : ℂ) * Complex.I
    have hre : ∀ t, (γ t).re = t * (1 - t) / 2 := fun t => by simp [γ]
    have him : ∀ t, (γ t).im = 3 - 6 * t := fun t => by simp [γ]
    have hs : ∀ t : I, 0 ≤ (t : ℝ) * (1 - t) ∧ (t : ℝ) * (1 - t) ≤ 1 / 4 := fun t =>
      ⟨mul_nonneg t.2.1 (sub_nonneg.2 t.2.2), by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]⟩
    have hab : ∀ t, |(γ t).re| ≤ 1 / 8 := fun t => by
      rw [hre, abs_of_nonneg (by linarith [hs t])]
      linarith [hs t]
    have hγ : ∀ t, γ t ∈ pants := fun t =>
      mem_pants_of_abs_re_le (by rw [hre, him]; nlinarith [hs t]) ((hab t).trans (by norm_num))
    have hp : ∀ t y, p (J (⟨γ t, hγ t⟩, y)) = ⟨γ t, hγ t⟩ := fun t y =>
      h.proj_param _ _ ((hab t).trans (by norm_num))
    let G : C(I × F, V) := ⟨fun q => ⟨J (⟨γ q.1, hγ q.1⟩, q.2), hV' _ (by
        rw [hp]
        exact (hab q.1).trans_lt (by norm_num)) (by
        rw [hp]
        show (γ q.1).im = 0 → 0 < (γ q.1).re
        rw [hre, him]
        intro ht
        have ht' : (q.1 : ℝ) = 1 / 2 := by linarith
        rw [ht']
        norm_num)⟩, (h.continuous_param.comp (((by fun_prop : Continuous fun q : I × F =>
          γ q.1).subtype_mk _).prodMk continuous_snd)).subtype_mk _⟩
    rintro ⟨a, rfl, rfl⟩
    refine LinearMap.congr_fun (map_eq_of_homotopy G (fun y => Subtype.ext ?_)
      fun y => Subtype.ext ?_) a
    · rw [hη₀]
      exact congrArg (fun z => J (z, y)) (Subtype.ext (by simp [γ, hz₀]))
    · rw [hη₁]
      refine congrArg (fun z => J (z, y)) (Subtype.ext ?_)
      rw [hz₁]
      simp [γ]
      ring
  · rintro rfl
    let r : C(V, F) := ⟨fun x => R x, h.continuousOn_coord.comp_continuous continuous_subtype_val
      fun x => hV x x.2⟩
    have hr : ∀ (η : C(F, V)) (z : pants), |(z : ℂ).re| ≤ 1 / 4 → (∀ y, (η y : E) = J (z, y)) →
        singularCohomologyB.map ℝ ℝ 1 η (singularCohomologyB.map ℝ ℝ 1 r u) = u := by
      intro η z hz hη
      have h1 : r.comp η = ContinuousMap.id F := ContinuousMap.ext fun y => by
        show R (η y) = y
        rw [hη, h.coord_param z y hz]
      have h2 := LinearMap.congr_fun (singularCohomologyB.map_comp (R := ℝ) (A := ℝ) 1 r η) u
      rw [h1] at h2
      exact h2.symm.trans (LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ 1) u)
    exact ⟨singularCohomologyB.map ℝ ℝ 1 r u, hr η₀ z₀ (by simp [hz₀]) hη₀,
      hr η₁ z₁ (by simp [hz₁]) hη₁⟩

/-- **The classes over the two arcs.**  A class over the two arcs of the outer circle in the strip
is determined by its restrictions to the fibres over `3i` and `-3i`. -/
theorem eq_zero_of_map_eq_zero (hpc : Continuous p) (h : IsStripCoord p R J) {T : Set E}
    (hT : ∀ x, x ∈ T ↔ ‖(p x : ℂ)‖ = 3 ∧ |(p x : ℂ).re| < 1 / 4)
    {z₀ z₁ : pants} (hz₀ : (z₀ : ℂ) = 3 * Complex.I) (hz₁ : (z₁ : ℂ) = -(3 * Complex.I))
    {η₀ η₁ : C(F, T)} (hη₀ : ∀ y, (η₀ y : E) = J (z₀, y)) (hη₁ : ∀ y, (η₁ y : E) = J (z₁, y))
    {a : singularCohomologyB ℝ T ℝ 1} (h₀ : singularCohomologyB.map ℝ ℝ 1 η₀ a = 0)
    (h₁ : singularCohomologyB.map ℝ ℝ 1 η₁ a = 0) : a = 0 := by
  classical
  have hpT : Continuous fun x : T => (p x : ℂ) :=
    continuous_subtype_val.comp (hpc.comp continuous_subtype_val)
  have hsq : ∀ x : T, (p x : ℂ).re ^ 2 + (p x : ℂ).im ^ 2 = 9 := fun x => by
    have h1 := Complex.sq_norm_sub_sq_re (p x : ℂ)
    rw [((hT x).1 x.2).1] at h1
    linarith
  have him : ∀ x : T, (p x : ℂ).im ≠ 0 := fun x h0 => by
    have h1 := hsq x
    have h2 := abs_lt.1 ((hT x).1 x.2).2
    rw [h0] at h1
    nlinarith
  -- the coordinate on the two arcs
  have hR : Continuous fun x : T => R x := h.continuousOn_coord.comp_continuous
    continuous_subtype_val fun x => ((hT x).1 x.2).2.le
  let q : C(T, F ⊕ F) := ⟨fun x => if 0 < (p x : ℂ).im then .inl (R x) else .inr (R x),
    Continuous.if (fun x hx => (him x (frontier_lt_subset_eq continuous_const
      (Complex.continuous_im.comp hpT) hx).symm).elim) (continuous_inl.comp hR)
        (continuous_inr.comp hR)⟩
  let η : C(F ⊕ F, T) := ⟨Sum.elim η₀ η₁, η₀.continuous.sumElim η₁.continuous⟩
  -- the points of the arcs move to `3i` and `-3i`
  let r : I × T → ℝ := fun x => (1 - x.1) * (p x.2 : ℂ).re
  let γ : I × T → ℂ := fun x => (r x : ℂ) +
    ((p x.2 : ℂ).im / |(p x.2 : ℂ).im| * √(9 - r x ^ 2) : ℝ) * Complex.I
  have hγre : ∀ x, (γ x).re = r x := fun x => by simp [γ]
  have hγim : ∀ x, (γ x).im = (p x.2 : ℂ).im / |(p x.2 : ℂ).im| * √(9 - r x ^ 2) := fun x => by
    simp [γ]
  have hr : ∀ x, |r x| < 1 / 4 := fun x => by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 x.1.2.2)]
    have h1 := ((hT x.2).1 x.2.2).2
    nlinarith [x.1.2.1, x.1.2.2, abs_nonneg (p x.2 : ℂ).re]
  have hγ9 : ∀ x, (γ x).re ^ 2 + (γ x).im ^ 2 = 9 := fun x => by
    have h1 := abs_lt.1 (hr x)
    rw [hγre, hγim, mul_pow (_ / _), div_pow, sq_abs, div_self (pow_ne_zero 2 (him x.2)),
      Real.sq_sqrt (by nlinarith)]
    ring
  have hγp : ∀ x, γ x ∈ pants := fun x =>
    mem_pants_of_abs_re_le (hγ9 x).le (by rw [hγre]; exact (hr x).le)
  have hγc : Continuous γ := by
    have h1 : Continuous fun x : I × T => (p x.2 : ℂ) := hpT.comp continuous_snd
    have h2 : Continuous fun x : I × T => (p x.2 : ℂ).im / |(p x.2 : ℂ).im| :=
      (Complex.continuous_im.comp h1).div (Complex.continuous_im.comp h1).abs
        fun x => abs_ne_zero.2 (him x.2)
    have h3 : Continuous r := by fun_prop
    fun_prop
  have hpJ : ∀ x y, p (J (⟨γ x, hγp x⟩, y)) = ⟨γ x, hγp x⟩ := fun x y =>
    h.proj_param _ _ (by
      rw [show ((⟨γ x, hγp x⟩ : pants) : ℂ).re = r x from hγre x]
      exact (hr x).le)
  let G : C(I × T, T) := ⟨fun x => ⟨J (⟨γ x, hγp x⟩, R x.2), (hT _).2 (by
      rw [hpJ]
      refine ⟨?_, by rw [show (γ x).re = r x from hγre x]; exact hr x⟩
      rw [Complex.norm_eq_sqrt_sq_add_sq, hγ9, show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])⟩,
    (h.continuous_param.comp ((hγc.subtype_mk _).prodMk (hR.comp continuous_snd))).subtype_mk _⟩
  have hmap := map_eq_of_homotopy G (f := ContinuousMap.id T) (g := η.comp q)
    (fun x => Subtype.ext ?_) fun x => Subtype.ext ?_
  · have hη : ∀ k : C(F, F ⊕ F), singularCohomologyB.map ℝ ℝ 1 k
        (singularCohomologyB.map ℝ ℝ 1 η a) =
          singularCohomologyB.map ℝ ℝ 1 (η.comp k) a := fun k => by
      rw [singularCohomologyB.map_comp]
      rfl
    have h2 : singularCohomologyB.map ℝ ℝ 1 η a = 0 :=
      singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ 1 _
        ((hη _).trans h₀) ((hη _).trans h₁)
    have h3 := LinearMap.congr_fun hmap a
    rw [singularCohomologyB.map_comp, singularCohomologyB.map_id] at h3
    refine h3.trans ?_
    show singularCohomologyB.map ℝ ℝ 1 q (singularCohomologyB.map ℝ ℝ 1 η a) = 0
    rw [h2, map_zero]
  · have h1 : (⟨γ (0, x), hγp _⟩ : pants) = p x := by
      refine Subtype.ext (Complex.ext ?_ ?_)
      · rw [hγre]
        simp [r]
      · have h2 := hsq x
        rw [hγim]
        simp only [r, Icc.coe_zero, sub_zero, one_mul]
        rw [show 9 - (p x : ℂ).re ^ 2 = (p x : ℂ).im ^ 2 by linarith, Real.sqrt_sq_eq_abs,
          div_mul_cancel₀ _ (abs_ne_zero.2 (him x))]
    show J (⟨γ (0, x), hγp _⟩, R x) = x
    rw [h1]
    exact h.param_coord _ ((hT x).1 x.2).2.le
  · have h1 : γ (1, x) = ((p x : ℂ).im / |(p x : ℂ).im| * 3 : ℝ) * Complex.I := by
      have h2 : r (1, x) = 0 := by simp [r]
      simp only [γ]
      rw [h2, show (9 - 0 ^ 2 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        Complex.ofReal_zero, zero_add]
    show J (⟨γ (1, x), hγp _⟩, R x) = η (if 0 < (p x : ℂ).im then .inl (R x) else .inr (R x))
    split_ifs with h2
    · refine (congrArg (fun z => J (z, R x)) (Subtype.ext ?_)).trans (hη₀ _).symm
      rw [hz₀]
      refine h1.trans ?_
      rw [abs_of_pos h2, div_self h2.ne']
      norm_num
    · refine (congrArg (fun z => J (z, R x)) (Subtype.ext ?_)).trans (hη₁ _).symm
      rw [hz₁]
      refine h1.trans ?_
      rw [abs_of_nonpos (not_lt.1 h2), div_neg, div_self (him x)]
      norm_num

end FurtherNotions.PantsBundle
