/-
The classes on the fibres over two points of the outer circle which come from one side.
-/
import Canon.Lemmas.FurtherNotions.PantsBundle.Trivial
import Canon.Lemmas.SingularCohomology.Chains

/-!
# The two sides of a surface bundle over the pair of pants

Over the strip about the imaginary axis the bundle is a product.  A class of degree one of the part
of the boundary on the side of the hole at `c` restricts to the fibres over `-3ci` and `3ci`, in the
coordinates of the strip, to two classes of the fibre the first of which is the pull-back of the
second by the monodromy round that hole, and there are no other conditions.

## Main definitions

* `FurtherNotions.PantsBundle.IsStripCoord p R J`: coordinates over the strip.
* `FurtherNotions.PantsBundle.leftPart p`, `FurtherNotions.PantsBundle.rightPart p`: the two sides, which
  overlap over the strip.

## Main results

* `FurtherNotions.PantsBundle.exists_isStripCoord`.
* `FurtherNotions.PantsBundle.exists_side_class_iff`.
-/

open Set Function Module AlgebraicTopology Topology
open Bundle (Trivialization)
open scoped unitInterval

noncomputable section

namespace FurtherNotions.PantsBundle

variable {F : Type} [TopologicalSpace F] {E : Type} [TopologicalSpace E] {p : E → pants}

/-- The map `R` is a fibre coordinate over the strip about the imaginary axis, and `J` is the
parametrisation which goes with it. -/
structure IsStripCoord (p : E → pants) (R : E → F) (J : pants × F → E) : Prop where
  /-- The coordinate is continuous over the strip. -/
  continuousOn_coord : ContinuousOn R {x | |(p x : ℂ).re| ≤ 1 / 4}
  /-- The parametrisation is continuous. -/
  continuous_param : Continuous J
  /-- The parametrisation lies over the points of the strip. -/
  proj_param : ∀ (z : pants) y, |(z : ℂ).re| ≤ 1 / 4 → p (J (z, y)) = z
  /-- The coordinate undoes the parametrisation. -/
  coord_param : ∀ (z : pants) y, |(z : ℂ).re| ≤ 1 / 4 → R (J (z, y)) = y
  /-- The parametrisation undoes the coordinate. -/
  param_coord : ∀ x, |(p x : ℂ).re| ≤ 1 / 4 → J (p x, R x) = x

/-- The part of the bundle to the left of the strip about the imaginary axis, with the strip. -/
def leftPart (p : E → pants) : Set E := {x | (p x : ℂ).re < 1 / 4}

/-- The part of the bundle to the right of the strip, with the strip but without the fibres over
its real points which are not positive. -/
def rightPart (p : E → pants) : Set E :=
  {x | -(1 / 4) < (p x : ℂ).re ∧ ((p x : ℂ).im = 0 → 0 < (p x : ℂ).re)}

/-- The left part is open. -/
theorem isOpen_leftPart (hp : Continuous p) : IsOpen (leftPart p) :=
  isOpen_lt (Complex.continuous_re.comp (continuous_subtype_val.comp hp)) continuous_const

/-- The right part is open. -/
theorem isOpen_rightPart (hp : Continuous p) : IsOpen (rightPart p) := by
  have hC := continuous_subtype_val.comp hp
  have h : rightPart p = {x | -(1 / 4) < (p x : ℂ).re} ∩
      ({x | (p x : ℂ).im ≠ 0} ∪ {x | 0 < (p x : ℂ).re}) := by
    ext x
    exact and_congr_right fun _ => imp_iff_not_or
  rw [h]
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp hC)).inter
    ((isOpen_ne_fun (Complex.continuous_im.comp hC) continuous_const).union
      (isOpen_lt continuous_const (Complex.continuous_re.comp hC)))

omit [TopologicalSpace E] in
/-- The two parts cover the bundle. -/
theorem leftPart_union_rightPart (p : E → pants) : leftPart p ∪ rightPart p = univ :=
  eq_univ_of_forall fun x => by
    by_cases h : (p x : ℂ).re < 1 / 4
    · exact Or.inl h
    · exact Or.inr ⟨by linarith, fun _ => by linarith⟩

/-- **Coordinates over the strip** exist, and agree near the origin with those of a given
trivialisation. -/
theorem exists_isStripCoord (hp : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet)
    (e : Trivialization F p) (he : origin ∈ e.baseSet) :
    ∃ (R : E → F) (J : pants × F → E), IsStripCoord p R J ∧
      ∀ᶠ z in 𝓝 origin, ∀ x, p x = z → R x = (e x).2 := by
  obtain ⟨f, hf⟩ := exists_strip
  have hf0 : f (0, 0) = origin := by
    have h := hf origin (by norm_num [origin])
    simpa [origin] using h
  obtain ⟨Φ, Ψ, h, hΦ⟩ := exists_isTrivialPullback_of_mem hp e f (b₀ := (0, 0)) (hf0.symm ▸ he)
  have hpc := continuous_of_trivialization hp
  let k : pants → ℝ × ℝ := fun z => ((z : ℂ).re, (z : ℂ).im)
  have hk : Continuous k := (Complex.continuous_re.comp continuous_subtype_val).prodMk
    (Complex.continuous_im.comp continuous_subtype_val)
  have hΨ : Continuous Ψ := by
    have h1 := h.continuousOn_param
    rwa [univ_prod_univ, continuousOn_univ] at h1
  refine ⟨fun x => Φ (x, k (p x)), fun q => Ψ (k q.1, q.2), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact h.continuousOn_coord.comp (continuous_id.prodMk (hk.comp hpc)).continuousOn
      fun x hx => ⟨mem_univ _, (hf _ hx).symm⟩
  · exact hΨ.comp ((hk.comp continuous_fst).prodMk continuous_snd)
  · exact fun z y hz => (h.proj_param _ (mem_univ _) y).trans (hf z hz)
  · intro z y hz
    show Φ (Ψ (k z, y), k (p (Ψ (k z, y)))) = y
    rw [(h.proj_param (k z) (mem_univ _) y).trans (hf z hz)]
    exact h.coord_param _ (mem_univ _) y
  · exact fun x hx => h.param_coord x _ (mem_univ _) (hf _ hx).symm
  · have h1 : Filter.Tendsto k (𝓝 origin) (𝓝 (0, 0)) := by
      have h2 := hk.tendsto origin
      rwa [show k origin = (0, 0) by simp [k, origin]] at h2
    filter_upwards [h1.eventually hΦ] with z hz x hx
    rw [hx]
    exact hz x

/-- The two ends of a homotopy induce the same map on cohomology. -/
theorem map_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(I × X, Y)) {f g : C(X, Y)} (h0 : ∀ x, H (0, x) = f x) (h1 : ∀ x, H (1, x) = g x) :
    singularCohomologyB.map ℝ ℝ 1 f = singularCohomologyB.map ℝ ℝ 1 g :=
  singularCohomologyB.map_eq_of_homotopic _ _ 1
    ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := h1 }⟩

/-- **The classes from one side.**  Let `T` be a part of the boundary on the side of the hole at `c`
which contains the preimage of the half of the outer circle there.  Two classes of the fibre are the
restrictions of a class of `T` to the fibres over `-3ci` and `3ci` if and only if the first one is
the pull-back of the second one by the monodromy. -/
theorem exists_side_class_iff [Nonempty F] (hp : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet)
    {R : E → F} {J : pants × F → E} (h : IsStripCoord p R J) {e : Trivialization F p}
    (he : ∀ x, p x = origin → R x = (e x).2) {c : ℝ} (hc : c = 1 ∨ c = -1) {f : C(F, F)}
    (hf : IsMonodromy e c f) {T : Set E}
    (hT₁ : ∀ x, ‖(p x : ℂ)‖ = 3 → 0 ≤ c * (p x : ℂ).re → x ∈ T)
    (hT₂ : ∀ x ∈ T, -(1 / 4) ≤ c * (p x : ℂ).re)
    (hT₃ : ∀ x ∈ T, ‖(p x : ℂ)‖ = 3 ∨ ‖(p x : ℂ) - c‖ = 1 / 2) {z₀ z₁ : pants}
    (hz₀ : (z₀ : ℂ) = -(3 * c * Complex.I)) (hz₁ : (z₁ : ℂ) = 3 * c * Complex.I) {η₀ η₁ : C(F, T)}
    (hη₀ : ∀ y, (η₀ y : E) = J (z₀, y)) (hη₁ : ∀ y, (η₁ y : E) = J (z₁, y))
    (u v : singularCohomologyB ℝ F ℝ 1) :
    (∃ a : singularCohomologyB ℝ T ℝ 1, singularCohomologyB.map ℝ ℝ 1 η₀ a = u ∧
      singularCohomologyB.map ℝ ℝ 1 η₁ a = v) ↔ u = singularCohomologyB.map ℝ ℝ 1 f v := by
  have hpc := continuous_of_trivialization hp
  have hπ := Real.pi_pos
  obtain ⟨g, hcirc, hneg, hpos, hout⟩ := exists_side hc
  obtain ⟨Φ, Ψ, hΦ⟩ := exists_isTrivialPullback hp g
  obtain ⟨L, hL, -, hL0, hL1⟩ := hf
  have hΨ : Continuous Ψ := by
    have h1 := hΦ.continuousOn_param
    rwa [univ_prod_univ, continuousOn_univ] at h1
  have hpΨ : ∀ b y, p (Ψ (b, y)) = g b := fun b y => hΦ.proj_param b (mem_univ _) y
  -- the vertical paths
  have hre₀ : ∀ r ∈ Icc (0 : ℝ) 3, |(g (r, -(Real.pi / 2)) : ℂ).re| ≤ 1 / 4 := fun r hr => by
    rw [hneg r hr]
    simp
  have hre₁ : ∀ r ∈ Icc (0 : ℝ) 3, |(g (r, Real.pi / 2) : ℂ).re| ≤ 1 / 4 := fun r hr => by
    rw [hpos r hr]
    simp
  have h3 : ∀ t : I, 3 * (t : ℝ) ∈ Icc (0 : ℝ) 3 := fun t =>
    ⟨mul_nonneg (by norm_num) t.2.1, by linarith [t.2.2]⟩
  let H₀ : C(I × F, F) := ⟨fun q => R (Ψ ((3 * (q.1 : ℝ), -(Real.pi / 2)), q.2)),
    h.continuousOn_coord.comp_continuous (hΨ.comp (by fun_prop)) fun q => by
      show |(p (Ψ _) : ℂ).re| ≤ 1 / 4
      rw [hpΨ]
      exact hre₀ _ (h3 q.1)⟩
  let H₁ : C(I × F, F) := ⟨fun q => R (Ψ ((3 * (q.1 : ℝ), Real.pi / 2), q.2)),
    h.continuousOn_coord.comp_continuous (hΨ.comp (by fun_prop)) fun q => by
      show |(p (Ψ _) : ℂ).re| ≤ 1 / 4
      rw [hpΨ]
      exact hre₁ _ (h3 q.1)⟩
  let K : C(I × F, F) := ⟨fun q => Φ (L q, (0, Real.pi * (q.1 : ℝ) - Real.pi / 2)),
    hΦ.continuousOn_coord.comp_continuous (by fun_prop) fun q =>
      ⟨mem_univ _, Subtype.ext ((hL q.1 q.2).trans (hcirc q.1).symm)⟩⟩
  -- the path along the outer circle
  have harc : ∀ t : I, |Real.pi * (t : ℝ) - Real.pi / 2| ≤ Real.pi / 2 := fun t =>
    abs_le.2 (by constructor <;> nlinarith [t.2.1, t.2.2])
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hcn : ‖(c : ℂ)‖ = 1 := by rcases hc with rfl | rfl <;> simp
  have hgn : ∀ x, |x| ≤ 2 * Real.pi / 3 → ‖(g (3, x) : ℂ)‖ = 3 := fun x hx => by
    rw [hout x hx, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_mul, hcn]
    norm_num
  let O : C(I × F, T) := ⟨fun q => ⟨Ψ ((3, Real.pi * (q.1 : ℝ) - Real.pi / 2), q.2),
    hT₁ _ (by
      rw [hpΨ]
      exact hgn _ ((harc q.1).trans (by linarith))) (by
      rw [hpΨ, hout _ ((harc q.1).trans (by linarith)), show (3 * (c : ℂ)) = ((3 * c : ℝ) : ℂ) by
        push_cast; rfl, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have h1 := Real.cos_nonneg_of_mem_Icc (abs_le.1 (harc q.1))
      nlinarith)⟩, (hΨ.comp (by fun_prop)).subtype_mk _⟩
  let sl : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y], C(I × X, Y) → I → C(X, Y) :=
    fun H t => ⟨fun y => H (t, y), by fun_prop⟩
  have hsl : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (H : C(I × X, Y)),
      singularCohomologyB.map ℝ ℝ 1 (sl H 0) = singularCohomologyB.map ℝ ℝ 1 (sl H 1) := fun H =>
    map_eq_of_homotopy H (fun _ => rfl) fun _ => rfl
  have e0 : Real.pi * ((0 : I) : ℝ) - Real.pi / 2 = -(Real.pi / 2) := by simp
  have e1 : Real.pi * ((1 : I) : ℝ) - Real.pi / 2 = Real.pi / 2 := by
    rw [Icc.coe_one]
    ring
  have hparam : ∀ x b, p x = g b → Ψ (b, Φ (x, b)) = x := fun x b =>
    hΦ.param_coord x b (mem_univ _)
  have hLg : ∀ t y, p (L (t, y)) = g (0, Real.pi * (t : ℝ) - Real.pi / 2) := fun t y =>
    Subtype.ext ((hL t y).trans (hcirc t).symm)
  have hLo : ∀ t y, (t = 0 ∨ t = 1) → p (L (t, y)) = origin := fun t y ht => by
    refine Subtype.ext ((hL t y).trans ?_)
    rcases ht with rfl | rfl <;> simp [origin]
  have c0 : (sl H₀ 0).comp (sl K 0) = ContinuousMap.id F := ContinuousMap.ext fun y => by
    show R (Ψ ((3 * ((0 : I) : ℝ), -(Real.pi / 2)),
      Φ (L (0, y), (0, Real.pi * ((0 : I) : ℝ) - Real.pi / 2)))) = y
    rw [e0, Icc.coe_zero, mul_zero, hparam _ _ (by rw [hLg, e0]), he _ (hLo 0 y (Or.inl rfl)), hL0]
  have c1 : (sl H₁ 0).comp (sl K 1) = f := ContinuousMap.ext fun y => by
    show R (Ψ ((3 * ((0 : I) : ℝ), Real.pi / 2),
      Φ (L (1, y), (0, Real.pi * ((1 : I) : ℝ) - Real.pi / 2)))) = f y
    rw [e1, Icc.coe_zero, mul_zero, hparam _ _ (by rw [hLg, e1]), he _ (hLo 1 y (Or.inr rfl)), hL1]
  have hz₀' : g (3, -(Real.pi / 2)) = z₀ := Subtype.ext (by
    rw [hneg 3 ⟨by norm_num, le_rfl⟩, hz₀]
    push_cast
    ring)
  have hz₁' : g (3, Real.pi / 2) = z₁ := Subtype.ext (by
    rw [hpos 3 ⟨by norm_num, le_rfl⟩, hz₁]
    push_cast
    ring)
  have o0 : η₀.comp (sl H₀ 1) = sl O 0 := ContinuousMap.ext fun y => Subtype.ext (by
    show (η₀ (R (Ψ ((3 * ((1 : I) : ℝ), -(Real.pi / 2)), y))) : E) =
      Ψ ((3, Real.pi * ((0 : I) : ℝ) - Real.pi / 2), y)
    rw [e0, Icc.coe_one, mul_one, hη₀, ← hz₀', ← hpΨ _ y]
    refine h.param_coord _ ?_
    rw [hpΨ]
    exact hre₀ 3 ⟨by norm_num, le_rfl⟩)
  have o1 : η₁.comp (sl H₁ 1) = sl O 1 := ContinuousMap.ext fun y => Subtype.ext (by
    show (η₁ (R (Ψ ((3 * ((1 : I) : ℝ), Real.pi / 2), y))) : E) =
      Ψ ((3, Real.pi * ((1 : I) : ℝ) - Real.pi / 2), y)
    rw [e1, Icc.coe_one, mul_one, hη₁, ← hz₁', ← hpΨ _ y]
    refine h.param_coord _ ?_
    rw [hpΨ]
    exact hre₁ 3 ⟨by norm_num, le_rfl⟩)
  let m : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y], C(X, Y) →
    singularCohomologyB ℝ Y ℝ 1 →ₗ[ℝ] singularCohomologyB ℝ X ℝ 1 :=
      fun k => singularCohomologyB.map ℝ ℝ 1 k
  have hm : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (k : C(Y, Z)) (l : C(X, Y)) (a : singularCohomologyB ℝ Z ℝ 1), m l (m k a) = m (k.comp l) a :=
    fun k l a => by
      show _ = singularCohomologyB.map ℝ ℝ 1 (k.comp l) a
      rw [singularCohomologyB.map_comp]
      rfl
  have key : ∀ a : singularCohomologyB ℝ T ℝ 1, m η₀ a = m f (m η₁ a) := fun a => by
    calc m η₀ a = m (sl K 0) (m (sl H₀ 0) (m η₀ a)) := by
          rw [hm (sl H₀ 0), c0]
          exact (LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ 1) _).symm
      _ = m (sl K 0) (m (sl H₀ 1) (m η₀ a)) := by
          rw [show m (sl H₀ 0) = m (sl H₀ 1) from hsl H₀]
      _ = m (sl K 0) (m (sl H₁ 1) (m η₁ a)) := by
          rw [hm η₀, hm η₁, o0, o1, show m (sl O 0) = m (sl O 1) from hsl O]
      _ = m (sl K 1) (m (sl H₁ 0) (m η₁ a)) := by
          rw [show m (sl K 0) = m (sl K 1) from hsl K, show m (sl H₁ 0) = m (sl H₁ 1) from hsl H₁]
      _ = m f (m η₁ a) := by rw [hm (sl H₁ 0), c1]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact key a
  · rintro rfl
    -- the retraction of the outer part to the fibre
    classical
    obtain ⟨y₀⟩ := ‹Nonempty F›
    let ρ : T → F := fun x => if ‖(p x : ℂ)‖ = 3 then Φ (x, (3, Complex.arg (c * p x))) else y₀
    have hρ₃ : ∀ x : T, ‖(p x : ℂ)‖ = 3 → ρ x = Φ (x, (3, Complex.arg (c * p x))) := fun x hx =>
      if_pos hx
    have hn : ∀ x : T, ‖(p x : ℂ)‖ = 3 → ‖(c * p x : ℂ)‖ = 3 := fun x hx => by
      rw [norm_mul, hcn, one_mul, hx]
    have hre : ∀ x : T, -(1 / 4) ≤ (c * p x : ℂ).re := fun x => by
      rw [Complex.re_ofReal_mul]
      exact hT₂ _ x.2
    have harg : ∀ x : T, ‖(p x : ℂ)‖ = 3 → p x = g (3, Complex.arg (c * p x)) := fun x hx => by
      refine Subtype.ext ?_
      rw [hout]
      · have h1 := Complex.norm_mul_exp_arg_mul_I (c * p x : ℂ)
        rw [hn x hx] at h1
        push_cast at h1
        rw [mul_comm 3 (c : ℂ), mul_assoc, h1, ← mul_assoc, ← Complex.ofReal_mul, hcc,
          Complex.ofReal_one, one_mul]
      · by_contra hlt
        have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
          (Complex.abs_arg_le_pi (c * p x : ℂ)) (not_le.1 hlt)
        rw [Real.cos_abs, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three] at h1
        have h2 := Complex.norm_mul_cos_arg (c * p x : ℂ)
        rw [hn x hx] at h2
        linarith [hre x]
    have hpT : Continuous fun x : T => (p x : ℂ) :=
      continuous_subtype_val.comp (hpc.comp continuous_subtype_val)
    have hρ : Continuous ρ := by
      rw [← continuousOn_univ]
      refine IsTrivialPullback.continuousOn_of_cover
        (C₁ := {x : T | ‖(p x : ℂ)‖ = 3}) (C₂ := {x : T | ‖(p x : ℂ) - c‖ = 1 / 2})
        (isClosed_eq hpT.norm continuous_const)
        (isClosed_eq (hpT.sub continuous_const).norm continuous_const)
        (fun x _ => hT₃ _ x.2) ?_ ?_
      · refine ContinuousOn.congr (f := fun x : T => Φ (x, (3, Complex.arg (c * p x)))) ?_
          fun x hx => hρ₃ x hx.2
        refine hΦ.continuousOn_coord.comp (continuous_subtype_val.continuousOn.prodMk
          (continuousOn_const.prodMk fun x hx => ?_)) fun x hx => ⟨mem_univ _, harg x hx.2⟩
        refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (f := fun x : T => (c * p x : ℂ))
          (Complex.continuousAt_arg ?_) (continuous_const.mul hpT).continuousAt)
        rw [Complex.mem_slitPlane_iff]
        by_contra! h1
        have h2 := hn x hx.2
        rw [← Complex.abs_re_eq_norm.2 h1.2, abs_of_nonpos h1.1] at h2
        linarith [hre x]
      · refine ContinuousOn.congr (f := fun _ => y₀) continuousOn_const fun x hx =>
          if_neg fun h1 => ?_
        have h2 := norm_add_le ((p x : ℂ) - c) c
        rw [sub_add_cancel, h1, hcn, show ‖(p x : ℂ) - c‖ = 1 / 2 from hx.2] at h2
        norm_num at h2
    have hρη : (sl H₁ 1).comp ((⟨ρ, hρ⟩ : C(T, F)).comp η₁) = ContinuousMap.id F :=
      ContinuousMap.ext fun y => by
        have h1 : p (η₁ y) = z₁ := by
          rw [hη₁, h.proj_param]
          rw [hz₁]
          simp
        have h2 : ρ (η₁ y) = Φ (η₁ y, (3, Real.pi / 2)) := by
          rw [hρ₃ _ (by rw [h1, hz₁, norm_mul, Complex.norm_I, norm_mul, hcn]; norm_num), h1, hz₁,
            show (c * (3 * c * Complex.I) : ℂ) = ((3 * (c * c) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, hcc, Complex.arg_real_mul _ (by norm_num), Complex.arg_I]
        show R (Ψ ((3 * ((1 : I) : ℝ), Real.pi / 2), ρ (η₁ y))) = y
        rw [Icc.coe_one, mul_one, h2, hparam _ _ (by rw [h1, hz₁']), hη₁]
        refine h.coord_param _ _ ?_
        rw [hz₁]
        simp
    refine ⟨m ⟨ρ, hρ⟩ (m (sl H₁ 1) v), ?_, ?_⟩
    all_goals
      have h1 : m η₁ (m ⟨ρ, hρ⟩ (m (sl H₁ 1) v)) = v := by
        rw [hm ⟨ρ, hρ⟩, hm (sl H₁ 1), hρη]
        exact LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ 1) _
    · exact (key _).trans (congrArg _ h1)
    · exact h1

end FurtherNotions.PantsBundle
