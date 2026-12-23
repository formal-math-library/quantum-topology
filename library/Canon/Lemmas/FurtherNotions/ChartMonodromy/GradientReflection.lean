/-
Squares split off from holomorphic functions, and their reflections.
-/
import Canon.Lemmas.FurtherNotions.ChartMonodromy.GradientFamilies
import Canon.Lemmas.FurtherNotions.ChartMonodromy.Reflection
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The reflection of a square

Near a critical point where the second derivative is not zero, a holomorphic function is the sum of
a square and of a function of the other coordinates.
-/

noncomputable section

namespace FurtherNotions.ChartMonodromy

/-!
### Splitting off a square

Let `x` be a critical point of a holomorphic function `f`, and let `u` be a vector on which the
second derivative takes the value two.  Then there are coordinates near `x` in which `f` is the sum
of the square of a linear form and of a function which is constant along `u`.

#### Main definitions

* `FurtherNotions.ChartMonodromy.SquareChart f x u`: such coordinates.

#### Main results

* `FurtherNotions.ChartMonodromy.nonempty_squareChart`: their existence.
-/

section SplitSquare

open Set Filter Topology Matrix FurtherTheory.LagrangianFloer

open scoped Matrix.Norms.Operator

variable {n : ℕ} {f : Coord n → ℂ} {x u : Coord n}

/-- On the lines in a direction in which the second derivative is not zero, the function has a
critical point which depends holomorphically on the line. -/
theorem exists_criticalPoint (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    (hu : u ⬝ᵥ hessian f x *ᵥ u = 2) :
    ∃ h : Coord n → ℂ, AnalyticAt ℂ h x ∧ h x = 0 ∧
      ∀ᶠ q in 𝓝 x, u ⬝ᵥ differential f (q + h q • u) = 0 := by
  let l : Coord n →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (dotProductBilin ℂ ℂ u)
  have hl : ∀ v, l v = u ⬝ᵥ v := fun v => rfl
  let Ψ : Coord n × ℂ → ℂ := fun w => l (differential f (w.1 + w.2 • u))
  have hΨ : AnalyticAt ℂ Ψ (x, 0) := (l.analyticAt _).comp
    ((analyticAt_differential hf).comp_of_eq
      (analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)) (by simp))
  obtain ⟨h, hh⟩ := exists_implicit (Ψ := Ψ) (isCompact_singleton (x := x))
    (by rintro _ rfl; exact hΨ) (by rintro _ rfl; simp [Ψ, hx])
    (by
      rintro z rfl
      refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℂ) two_ne_zero), ?_⟩
      have h₁ : HasFDerivAt (fun s : ℂ => z + s • u)
          ((ContinuousLinearMap.id ℂ ℂ).smulRight u) 0 :=
        ((hasFDerivAt_id (0 : ℂ)).smul_const u).const_add z
      have h₂ : HasFDerivAt (differential f)
          (LinearMap.toContinuousLinearMap (hessian f z).toLin') (z + (0 : ℂ) • u) := by
        rw [zero_smul, add_zero]
        exact hasFDerivAt_differential hf
      refine (l.hasFDerivAt.comp 0 (h₂.comp 0 h₁)).congr_fderiv (ContinuousLinearMap.ext_ring ?_)
      simp [hl, toLin'_apply, hu])
  obtain ⟨h₁, h₂, h₃⟩ := hh x rfl
  exact ⟨h, h₁, h₃.self_of_nhds (by simp [Ψ, hx]), h₂⟩

/-- Coordinates near a critical point `x` in which a function is the sum of the square of a linear
form and of a function of the projection along `u` to its kernel. -/
structure SquareChart (f : Coord n → ℂ) (x u : Coord n) where
  /-- The linear form. -/
  form : Coord n →L[ℂ] ℂ
  /-- The coordinates. -/
  chart : OpenPartialHomeomorph (Coord n) (Coord n)
  /-- The function on the kernel. -/
  base : Coord n → ℂ
  form_apply : form u = 1
  mem_source : x ∈ chart.source
  chart_apply : chart x = 0
  analyticAt_base : AnalyticAt ℂ base 0
  analyticOnNhd : AnalyticOnNhd ℂ chart chart.source
  analyticOnNhd_symm : AnalyticOnNhd ℂ chart.symm chart.target
  sub_smul : ∀ q ∈ chart.source, chart q - form (chart q) • u = q - x - form (q - x) • u
  apply_eq : ∀ q ∈ chart.source,
    f q = base (chart q - form (chart q) • u) + form (chart q) ^ 2
  dotProduct_differential : ∀ q ∈ chart.source, form (chart q) = 0 → u ⬝ᵥ differential f q = 0

/-- **Splitting off a square** at a critical point. -/
theorem nonempty_squareChart (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    (hu : u ⬝ᵥ hessian f x *ᵥ u = 2) : Nonempty (SquareChart f x u) := by
  obtain ⟨h, hh, hhx, hhu⟩ := exists_criticalPoint hf hx hu
  obtain ⟨R, hRan, hR0, hR⟩ := exists_taylor hf
  let l : Coord n →L[ℂ] ℂ := (2⁻¹ : ℂ) • fderiv ℂ (fderiv ℂ f) x u
  have hlu : l u = 1 := by
    change (2⁻¹ : ℂ) • fderiv ℂ (fderiv ℂ f) x u u = 1
    rw [fderiv_fderiv_apply hf, dotProduct_comm, hu]
    norm_num
  let P : Coord n →L[ℂ] Coord n := ContinuousLinearMap.id ℂ _ - l.smulRight u
  have hP : ∀ v, P v = v - l v • u := fun v => rfl
  have hPu : P u = 0 := by rw [hP, hlu, one_smul, sub_self]
  have hlP : ∀ v, l (P v) = 0 := fun v => by
    rw [hP, map_sub, map_smul, hlu, smul_eq_mul, mul_one, sub_self]
  -- the critical point on the line through `q`, and the parameter of `q` on it
  let b : Coord n → Coord n := fun q => x + P (q - x)
  let m : Coord n → Coord n := fun q => b q + h (b q) • u
  let s : Coord n → ℂ := fun q => l (q - x) - h (b q)
  have hms : ∀ q, m q + s q • u = q := fun q => by
    simp only [m, s, b, hP]
    module
  have hbx : b x = x := by simp [b]
  have hmx : m x = x := by simp [m, hbx, hhx]
  have hsx : s x = 0 := by simp [s, hbx, hhx]
  have hban : ∀ q, AnalyticAt ℂ b q := fun q => analyticAt_const.add
    ((P.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  have hhb : AnalyticAt ℂ (fun q => h (b q)) x := hh.comp_of_eq (hban x) hbx
  have hman : AnalyticAt ℂ m x := (hban x).add (hhb.smul analyticAt_const)
  have hsan : AnalyticAt ℂ s x :=
    ((l.analyticAt _).comp (analyticAt_id.sub analyticAt_const)).sub hhb
  -- the value of the function, by Taylor's formula at the critical point
  let r : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => u ⬝ᵥ M *ᵥ u
      map_add' := fun M N => by rw [add_mulVec, dotProduct_add]
      map_smul' := fun a M => by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  let ρ : Coord n → ℂ := fun q => r (R (m q, s q • u))
  have hmsx : (m x, s x • u) = (x, 0) := by rw [hmx, hsx, zero_smul]
  have hmsan : AnalyticAt ℂ (fun q => (m q, s q • u)) x := hman.prod (hsan.smul analyticAt_const)
  have hρan : AnalyticAt ℂ ρ x := (r.analyticAt _).comp (hRan.comp_of_eq hmsan hmsx)
  have hρx : ρ x = 1 := by
    have h2 : (2 : ℂ) * r (R (x, 0)) = 2 := by
      rw [← smul_eq_mul, ← map_smul, hR0]
      exact hu
    have h3 : ρ x = r (R (x, 0)) := congrArg (fun p => r (R p)) hmsx
    rw [h3]
    exact mul_left_cancel₀ two_ne_zero (h2.trans (mul_one 2).symm)
  have hfm : ∀ᶠ q in 𝓝 x, f q = f (m q) + s q ^ 2 * ρ q := by
    have hR' := hmsx.symm ▸ hR
    have hhu' := hbx.symm ▸ hhu
    filter_upwards [hmsan.continuousAt.eventually hR', (hban x).continuousAt.eventually hhu']
      with q h₁ h₂
    have h₃ := h₁.2
    have h₄ : differential f (m q) ⬝ᵥ s q • u = 0 := by
      rw [dotProduct_smul, dotProduct_comm, h₂, smul_zero]
    have h₅ : (s q • u) ⬝ᵥ R (m q, s q • u) *ᵥ (s q • u) = s q ^ 2 * ρ q := by
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← pow_two]
      rfl
    rw [hms, h₄, h₅, add_zero] at h₃
    exact h₃
  -- the coordinates
  let w : Coord n → ℂ := fun q => s q * ρ q ^ ((2 : ℕ) : ℂ)⁻¹
  have hρ' : AnalyticAt ℂ (fun q => ρ q ^ ((2 : ℕ) : ℂ)⁻¹) x :=
    AnalyticAt.cpow hρan analyticAt_const (by rw [hρx]; exact Complex.one_mem_slitPlane)
  have hwan : AnalyticAt ℂ w x := hsan.mul hρ'
  have hw2 : ∀ q, w q ^ 2 = s q ^ 2 * ρ q := fun q => by
    rw [mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero]
  let e₀ : Coord n → Coord n := fun q => P (q - x) + w q • u
  have he₀ : AnalyticAt ℂ e₀ x :=
    ((P.analyticAt _).comp (analyticAt_id.sub analyticAt_const)).add (hwan.smul analyticAt_const)
  let N : Coord n →L[ℂ] Coord n := ((fderiv ℂ h x).comp P).smulRight u
  have hN : ∀ v, N v = fderiv ℂ h x (P v) • u := fun v => rfl
  have hNN : ∀ v, N (N v) = 0 := fun v => by rw [hN, hN, map_smul, hPu, smul_zero, map_zero,
    zero_smul]
  let i := ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.id ℂ (Coord n) - N)
    (ContinuousLinearMap.id ℂ (Coord n) + N) (fun v => by simp [hNN]) (fun v => by simp [hNN])
  have hi : HasFDerivAt e₀ (i : Coord n →L[ℂ] Coord n) x := by
    have hdx : HasFDerivAt (fun q => q - x) (ContinuousLinearMap.id ℂ (Coord n)) x :=
      (hasFDerivAt_id x).sub_const x
    have hdP : HasFDerivAt (fun q => P (q - x)) P x :=
      (P.hasFDerivAt.comp x hdx).congr_fderiv (P.comp_id)
    have hdh : HasFDerivAt (fun q => h (b q)) ((fderiv ℂ h x).comp P) x := by
      have h₁ : HasFDerivAt h (fderiv ℂ h x) (b x) := by
        rw [hbx]
        exact hh.differentiableAt.hasFDerivAt
      exact h₁.comp x (hdP.const_add x)
    have hds : HasFDerivAt s (l - (fderiv ℂ h x).comp P) x :=
      ((l.hasFDerivAt.comp x hdx).congr_fderiv l.comp_id).sub hdh
    refine (hdP.add ((hds.mul hρ'.differentiableAt.hasFDerivAt).smul_const u)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    change P v + (s x * fderiv ℂ (fun q => ρ q ^ ((2 : ℕ) : ℂ)⁻¹) x v +
      ρ x ^ ((2 : ℕ) : ℂ)⁻¹ * (l v - fderiv ℂ h x (P v))) • u = v - fderiv ℂ h x (P v) • u
    rw [hsx, hρx, Complex.one_cpow, hP v]
    module
  have hgood : ∀ᶠ q in 𝓝 x, f q = f (m q) + s q ^ 2 * ρ q ∧ ρ q ≠ 0 ∧
      u ⬝ᵥ differential f (b q + h (b q) • u) = 0 := by
    have hhu' := hbx.symm ▸ hhu
    exact hfm.and ((hρan.continuousAt.eventually_ne (by rw [hρx]; exact one_ne_zero)).and
      ((hban x).continuousAt.eventually hhu'))
  obtain ⟨e, h₁, h₂, h₃, h₄, h₅, -⟩ := FarTopology.SkeinFloer.exists_biholomorphism he₀ hi hgood
  have hle : ∀ q, l (e q) = w q := fun q => by
    rw [h₃, map_add, hlP, map_smul, hlu, smul_eq_mul, mul_one, zero_add]
  have hPe : ∀ q, e q - l (e q) • u = P (q - x) := fun q => by
    rw [hle, h₃]
    exact add_sub_cancel_right _ _
  have hadd : AnalyticAt ℂ (fun y : Coord n => x + y) 0 := analyticAt_const.add analyticAt_id
  have hh' : AnalyticAt ℂ (fun y => h (x + y)) 0 := hh.comp_of_eq hadd (add_zero x)
  exact ⟨{
    form := l
    chart := e
    base := fun y => f (x + y + h (x + y) • u)
    form_apply := hlu
    mem_source := h₁
    chart_apply := by simp [h₃, e₀, w, hsx]
    analyticAt_base := hf.comp_of_eq (hadd.add (hh'.smul analyticAt_const)) (by simp [hhx])
    analyticOnNhd := h₄
    analyticOnNhd_symm := h₅
    sub_smul := fun q _ => hPe q
    apply_eq := fun q hq => by
      rw [hPe, hle, hw2]
      exact (h₂ hq).1
    dotProduct_differential := fun q hq h₀ => by
      obtain ⟨-, h₇, h₈⟩ := h₂ hq
      rw [hle] at h₀
      have hs : s q = 0 := (mul_eq_zero.1 h₀).resolve_right
        ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 h₇)
      have hq' := hms q
      rw [hs, zero_smul, add_zero] at hq'
      rw [← hq']
      exact h₈ }⟩

end SplitSquare

/-!
### The reflection of a square

Where a holomorphic function is the sum of the square of one coordinate and of a function of the
others, it is preserved by the reflection which changes the sign of that coordinate.  This
reflection moves the points along the gradient of the function.  On its quotient the function has no
critical points.

#### Main definitions

* `FurtherNotions.ChartMonodromy.SquareChart.reflection`: the reflection.

#### Main results

* `FurtherNotions.ChartMonodromy.SquareChart.exists_reflection_eq`: it moves the points along the
  gradient, with determinant `-1`.
* `FurtherNotions.ChartMonodromy.SquareChart.exists_isFold`: the quotient by the reflection.
* `FurtherNotions.ChartMonodromy.exists_family_reflection`: every automorphism of determinant `-1` along
  the gradient is joined to such a reflection.
-/

section GradientReflection

open Set Filter Topology Matrix FurtherTheory.LagrangianFloer

open scoped Matrix.Norms.Operator

variable {n : ℕ}

section Square

/-- The map which takes the square of the linear form `l` and keeps the projection along `u`. -/
def squareMap (l : Coord n →L[ℂ] ℂ) (u y : Coord n) : Coord n :=
  y - l y • u + l y ^ 2 • u

variable {l : Coord n →L[ℂ] ℂ} {u : Coord n}

/-- A vector space is the product of the kernel of a linear form and a line. -/
def kernelHomeomorph (hu : l u = 1) : Coord n ≃ₜ {y : Coord n // l y = 0} × ℂ where
  toFun y := (⟨y - l y • u, by simp [hu]⟩, l y)
  invFun p := p.1 + p.2 • u
  left_inv y := sub_add_cancel _ _
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [hu, p.1.2]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- In the product of the kernel of `l` and a line, the map squares the coordinate of the line. -/
theorem squareMap_eq (hu : l u = 1) : squareMap l u =
    (kernelHomeomorph hu).symm ∘ Prod.map id (· ^ 2) ∘ kernelHomeomorph hu :=
  rfl

/-- The map that squares one coordinate is open. -/
theorem isOpenMap_squareMap (hu : l u = 1) : IsOpenMap (squareMap l u) := by
  rw [squareMap_eq hu]
  exact (kernelHomeomorph hu).symm.isOpenMap.comp
    ((IsOpenMap.id.prodMap (Complex.isOpenQuotientMap_pow 2).isOpenMap).comp
      (kernelHomeomorph hu).isOpenMap)

/-- The map that squares one coordinate is surjective. -/
theorem surjective_squareMap (hu : l u = 1) : Function.Surjective (squareMap l u) := by
  rw [squareMap_eq hu]
  exact (kernelHomeomorph hu).symm.surjective.comp ((Function.surjective_id.prodMap
    (Complex.isOpenQuotientMap_pow 2).surjective).comp (kernelHomeomorph hu).surjective)

/-- The map that squares one coordinate is closed. -/
theorem isClosedMap_squareMap (hu : l u = 1) : IsClosedMap (squareMap l u) := by
  have h : IsProperMap fun c : ℂ => c ^ 2 := isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨by fun_prop, isClosedMap_pow ℂ 2, fun c => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) two_pos
      exact ((Set.toFinite {z, -z}).subset fun w (hw : w ^ 2 = c) =>
        sq_eq_sq_iff_eq_or_eq_neg.1 (hw.trans hz.symm)).isCompact⟩
  rw [squareMap_eq hu]
  exact (kernelHomeomorph hu).symm.isClosedMap.comp
    ((isProperMap_id.prodMap h).isClosedMap.comp (kernelHomeomorph hu).isClosedMap)

/-- The linear form `l` at the image of `y` is the square of its value at `y`. -/
theorem form_squareMap (hu : l u = 1) (y : Coord n) : l (squareMap l u y) = l y ^ 2 := by
  simp [squareMap, hu]

/-- The map that squares one coordinate keeps the projection to the kernel of `l`. -/
theorem squareMap_sub (hu : l u = 1) (y : Coord n) :
    squareMap l u y - l (squareMap l u y) • u = y - l y • u := by
  rw [form_squareMap hu, squareMap, add_sub_cancel_right]

/-- The fibres of the map are the orbits of the reflection. -/
theorem squareMap_eq_iff (hu : l u = 1) {y z : Coord n} :
    squareMap l u y = squareMap l u z ↔ y = z ∨ y = z - (2 * l z) • u := by
  refine ⟨fun h => ?_, ?_⟩
  · have h₁ : l y ^ 2 = l z ^ 2 := by rw [← form_squareMap hu, h, form_squareMap hu]
    have h₂ : y - l y • u = z - l z • u := by rw [← squareMap_sub hu, h, squareMap_sub hu]
    rw [sub_eq_iff_eq_add] at h₂
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 h₁).imp (fun h₃ => ?_) fun h₃ => ?_
    · rw [h₂, h₃, sub_add_cancel]
    · rw [h₂, h₃]
      module
  · rintro (rfl | rfl)
    · rfl
    · simp only [squareMap, map_sub, map_smul, hu, smul_eq_mul, mul_one]
      module

end Square

variable {f : Coord n → ℂ} {x u : Coord n}

namespace SquareChart

variable (c : SquareChart f x u)

/-- The reflection which changes the sign of the coordinate whose square is split off. -/
def reflection (q : Coord n) : Coord n :=
  c.chart.symm (c.chart q - (2 * c.form (c.chart q)) • u)

/-- The reflection fixes the critical point. -/
theorem reflection_base : c.reflection x = x := by
  rw [reflection, c.chart_apply, map_zero, mul_zero, zero_smul, sub_zero, ← c.chart_apply,
    c.chart.left_inv c.mem_source]

/-- The origin lies in the image of the chart. -/
theorem zero_mem_target : 0 ∈ c.chart.target :=
  c.chart_apply ▸ c.chart.map_source c.mem_source

/-- The reflection is analytic at the critical point. -/
theorem analyticAt_reflection : AnalyticAt ℂ c.reflection x := by
  have h : AnalyticAt ℂ c.chart x := c.analyticOnNhd x c.mem_source
  refine (c.analyticOnNhd_symm 0 c.zero_mem_target).comp_of_eq (h.sub
    ((analyticAt_const.mul ((c.form.analyticAt _).comp h)).smul analyticAt_const)) ?_
  simp [c.chart_apply]

/-- The reflection in the coordinates. -/
theorem chart_reflection {q : Coord n}
    (hq : c.chart q - (2 * c.form (c.chart q)) • u ∈ c.chart.target) :
    c.chart (c.reflection q) = c.chart q - (2 * c.form (c.chart q)) • u :=
  c.chart.right_inv hq

/-- The reflection changes the sign of the coordinate whose square is split off. -/
theorem form_chart_reflection {q : Coord n}
    (hq : c.chart q - (2 * c.form (c.chart q)) • u ∈ c.chart.target) :
    c.form (c.chart (c.reflection q)) = -c.form (c.chart q) := by
  rw [c.chart_reflection hq, map_sub, map_smul, c.form_apply, smul_eq_mul]
  ring

/-- The reflection stays in the domain of the chart. -/
theorem reflection_mem_source {q : Coord n}
    (hq : c.chart q - (2 * c.form (c.chart q)) • u ∈ c.chart.target) :
    c.reflection q ∈ c.chart.source :=
  c.chart.map_target hq

/-- The reflection keeps the other coordinates. -/
theorem projection_reflection {q : Coord n}
    (hq : c.chart q - (2 * c.form (c.chart q)) • u ∈ c.chart.target) :
    c.chart (c.reflection q) - c.form (c.chart (c.reflection q)) • u =
      c.chart q - c.form (c.chart q) • u := by
  rw [c.form_chart_reflection hq, c.chart_reflection hq]
  module

/-- The reflection preserves the function `f`. -/
theorem apply_reflection {q : Coord n} (hq : q ∈ c.chart.source)
    (hq' : c.chart q - (2 * c.form (c.chart q)) • u ∈ c.chart.target) :
    f (c.reflection q) = f q := by
  rw [c.apply_eq _ (c.reflection_mem_source hq'), c.apply_eq q hq, c.projection_reflection hq',
    c.form_chart_reflection hq', neg_sq]

/-- The reflection moves the points in the direction of `u`. -/
theorem reflection_eq_add {q : Coord n} (hq : q ∈ c.chart.source)
    (hq' : c.chart q - (2 * c.form (c.chart q)) • u ∈ c.chart.target) :
    c.reflection q = q + c.form (c.reflection q - q) • u := by
  have h := c.projection_reflection hq'
  rw [c.sub_smul _ (c.reflection_mem_source hq'), c.sub_smul q hq, ← sub_eq_zero] at h
  rw [← sub_eq_zero, ← h, map_sub, map_sub, map_sub]
  module

/-- Near the critical point the reflection stays in the image of the chart. -/
theorem eventually_mem_target :
    ∀ᶠ q in 𝓝 x, c.chart q - (2 * c.form (c.chart q)) • u ∈ c.chart.target := by
  have h : ContinuousAt c.chart x := (c.analyticOnNhd x c.mem_source).continuousAt
  have h' : ContinuousAt (fun q => c.chart q - (2 * c.form (c.chart q)) • u) x :=
    h.sub ((continuousAt_const.mul (c.form.continuous.continuousAt.comp h)).smul continuousAt_const)
  refine h'.eventually (c.chart.open_target.mem_nhds ?_)
  simpa [c.chart_apply] using c.zero_mem_target

/-- The reflection moves the points along the gradient. -/
theorem exists_reflection_eq (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    (hu : u ⬝ᵥ hessian f x *ᵥ u = 2) :
    ∃ A : Coord n → Fin n → Fin n → ℂ, AnalyticAt ℂ A x ∧
      (∀ᶠ q in 𝓝 x, c.reflection q = q + of (A q) *ᵥ differential f q) ∧
      (fderiv ℂ (fun q => q + of (A q) *ᵥ differential f q) x).det = -1 := by
  obtain ⟨R, hRan, hR0, hR⟩ := exists_taylor hf
  let r : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => u ⬝ᵥ M *ᵥ u
      map_add' := fun M N => by rw [add_mulVec, dotProduct_add]
      map_smul' := fun a M => by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  let t : Coord n → ℂ := fun q => c.form (c.reflection q - q)
  have htx : t x = 0 := by simp [t, c.reflection_base]
  have htan : AnalyticAt ℂ t x :=
    (c.form.analyticAt _).comp (c.analyticAt_reflection.sub analyticAt_id)
  let ρ : Coord n → ℂ := fun q => r (R (q, t q • u))
  have hxt : (x, t x • u) = (x, 0) := by rw [htx, zero_smul]
  have hxan : AnalyticAt ℂ (fun q => (q, t q • u)) x :=
    analyticAt_id.prod (htan.smul analyticAt_const)
  have hρan : AnalyticAt ℂ ρ x := (r.analyticAt _).comp (hRan.comp_of_eq hxan hxt)
  have hρx : ρ x = 1 := by
    have h2 : (2 : ℂ) * r (R (x, 0)) = 2 := by
      rw [← smul_eq_mul, ← map_smul, hR0]
      exact hu
    have h3 : ρ x = r (R (x, 0)) := congrArg (fun p => r (R p)) hxt
    rw [h3]
    exact mul_left_cancel₀ two_ne_zero (h2.trans (mul_one 2).symm)
  let A : Coord n → Fin n → Fin n → ℂ := fun q i j => -(ρ q)⁻¹ * (u i * u j)
  have hA : ∀ q, of (A q) = vecMulVec (-(ρ q)⁻¹ • u) u := fun q => by
    ext i j
    simp [A, vecMulVec_apply, mul_assoc]
  have hAan : AnalyticAt ℂ A x := analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
    (hρan.inv (by rw [hρx]; exact one_ne_zero)).neg.mul analyticAt_const
  refine ⟨A, hAan, ?_, ?_⟩
  · have hR' := hxt.symm ▸ hR
    filter_upwards [c.chart.open_source.mem_nhds c.mem_source, c.eventually_mem_target,
      hxan.continuousAt.eventually hR',
      hρan.continuousAt.eventually_ne (by rw [hρx]; exact one_ne_zero)] with q h₁ h₂ h₃ h₄
    have h₅ : c.reflection q = q + t q • u := c.reflection_eq_add h₁ h₂
    have h₆ : t q * (u ⬝ᵥ differential f q + t q * ρ q) = 0 := by
      have h := h₃.2
      have hr : (t q • u) ⬝ᵥ R (q, t q • u) *ᵥ (t q • u) = t q * (t q * ρ q) := by
        rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        rfl
      rw [← h₅, c.apply_reflection h₁ h₂, hr, dotProduct_smul, smul_eq_mul,
        dotProduct_comm] at h
      linear_combination -h
    have h₇ : u ⬝ᵥ differential f q = -(t q * ρ q) := by
      rcases mul_eq_zero.1 h₆ with h | h
      · rw [h, zero_mul, neg_zero]
        have h₈ := c.form_chart_reflection h₂
        rw [h₅, h, zero_smul, add_zero] at h₈
        exact c.dotProduct_differential q h₁ (by linear_combination h₈ / 2)
      · exact eq_neg_of_add_eq_zero_left h
    rw [h₅, hA, vecMulVec_mulVec, h₇, op_smul_eq_smul, smul_smul, neg_mul_neg,
      mul_inv_cancel_right₀ h₄]
  · rw [det_fderiv_add_mulVec hf hx hAan, hA, hρx, vecMulVec_mul, vecMulVec_eq Unit,
      det_one_add_replicateCol_mul_replicateRow, ← dotProduct_mulVec, mulVec_smul, dotProduct_smul,
      hu]
    norm_num

/-- **The quotient by the reflection**: near the critical point the function comes from a function
on the quotient which has no critical points. -/
theorem exists_isFold {N : Set (Coord n)} (hN : N ∈ 𝓝 x) :
    ∃ (W V : TopologicalSpace.Opens (Coord n)) (σ : C(W, W)) (G : C(W, V)) (φ : Coord n → ℂ),
      x ∈ W ∧ (W : Set (Coord n)) ⊆ N ∧ IsFold G σ ∧ IsClosedMap G ∧
      (∀ q : W, (σ q : Coord n) = c.reflection q) ∧ (∀ q : W, f q = φ (G q)) ∧
      ∀ z ∈ V, AnalyticAt ℂ φ z ∧ fderiv ℂ φ z ≠ 0 := by
  -- a small neighbourhood in the coordinates
  have hev : ∀ᶠ y in 𝓝 0, y ∈ c.chart.target ∧ c.chart.symm y ∈ N ∧ AnalyticAt ℂ c.base y := by
    have h := (c.analyticOnNhd_symm 0 c.zero_mem_target).continuousAt
    have hx : c.chart.symm 0 = x := by rw [← c.chart_apply, c.chart.left_inv c.mem_source]
    exact (c.chart.open_target.eventually_mem c.zero_mem_target).and
      ((h.eventually (by rw [hx]; exact hN)).and c.analyticAt_base.eventually_analyticAt)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨r, hr, hrδ⟩ : ∃ r > 0, r * (1 + ‖u‖) ≤ δ :=
    ⟨δ / (1 + ‖u‖), by positivity, (div_mul_cancel₀ _ (by positivity)).le⟩
  have hVo : IsOpen {z : Coord n | ‖z - c.form z • u‖ < r ∧ ‖c.form z‖ < r ^ 2} :=
    (isOpen_lt (f := fun z => ‖z - c.form z • u‖) (by fun_prop) continuous_const).and
      (isOpen_lt (f := fun z => ‖c.form z‖) (by fun_prop) continuous_const)
  let V : TopologicalSpace.Opens (Coord n) := ⟨_, hVo⟩
  let S := squareMap c.form u
  have hS : Continuous S := by
    unfold S squareMap
    fun_prop
  have hV : ∀ y, S y ∈ V → y ∈ Metric.ball 0 δ := fun y hy => by
    obtain ⟨h₁, h₂⟩ : ‖S y - c.form (S y) • u‖ < r ∧ ‖c.form (S y)‖ < r ^ 2 := hy
    rw [squareMap_sub c.form_apply] at h₁
    rw [form_squareMap c.form_apply, norm_pow] at h₂
    have h₃ : ‖c.form y‖ < r := lt_of_pow_lt_pow_left₀ 2 hr.le h₂
    rw [mem_ball_zero_iff]
    calc ‖y‖ = ‖y - c.form y • u + c.form y • u‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - c.form y • u‖ + ‖c.form y‖ * ‖u‖ := by
        rw [← norm_smul]
        exact norm_add_le _ _
      _ < r + r * ‖u‖ := add_lt_add_of_lt_of_le h₁ (by gcongr)
      _ ≤ δ := by linarith
  have hSV : IsOpen (S ⁻¹' V) := V.2.preimage hS
  let W : TopologicalSpace.Opens (Coord n) := ⟨c.chart.source ∩ c.chart ⁻¹' (S ⁻¹' V),
    c.chart.continuousOn.isOpen_inter_preimage c.chart.open_source hSV⟩
  let ψ : W ≃ₜ S ⁻¹' V :=
    { toFun := fun q => ⟨c.chart q, q.2.2⟩
      invFun := fun y => ⟨c.chart.symm y, c.chart.map_target (hball _ (hV _ y.2)).1, by
        rw [mem_preimage, c.chart.right_inv (hball _ (hV _ y.2)).1]
        exact y.2⟩
      left_inv := fun q => Subtype.ext (c.chart.left_inv q.2.1)
      right_inv := fun y => Subtype.ext (c.chart.right_inv (hball _ (hV _ y.2)).1)
      continuous_toFun := (c.chart.continuousOn.comp_continuous continuous_subtype_val
        fun q => q.2.1).subtype_mk _
      continuous_invFun := (c.chart.continuousOn_symm.comp_continuous continuous_subtype_val
        fun y => (hball _ (hV _ y.2)).1).subtype_mk _ }
  have hρ : ∀ y, S (y - (2 * c.form y) • u) = S y := fun y =>
    (squareMap_eq_iff c.form_apply).2 (Or.inr rfl)
  have hτ : ∀ y : S ⁻¹' V, (y : Coord n) - (2 * c.form y) • u ∈ S ⁻¹' V := fun y => by
    rw [mem_preimage, hρ]
    exact y.2
  let τ : C(S ⁻¹' V, S ⁻¹' V) := ⟨fun y => ⟨_, hτ y⟩, Continuous.subtype_mk (by fun_prop) hτ⟩
  let σ : C(W, W) := ⟨fun q => ψ.symm (τ (ψ q)), by fun_prop⟩
  let G : C(W, V) := ⟨(V : Set (Coord n)).restrictPreimage S ∘ ψ,
    (hS.restrictPreimage).comp ψ.continuous⟩
  have hG : ∀ q, (G q : Coord n) = S (c.chart q) := fun q => rfl
  have hσ : ∀ q, (σ q : Coord n) = c.reflection q := fun q => rfl
  have hψσ : ∀ q, ψ (σ q) = τ (ψ q) := fun q => ψ.apply_symm_apply _
  refine ⟨W, V, σ, G, fun z => c.base (z - c.form z • u) + c.form z, ?_, ?_, ?_, ?_, hσ, ?_, ?_⟩
  · refine ⟨c.mem_source, ?_⟩
    rw [mem_preimage, c.chart_apply]
    change ‖_‖ < r ∧ ‖_‖ < r ^ 2
    simp [S, squareMap, hr]
  · intro q hq
    rw [← c.chart.left_inv hq.1]
    exact (hball _ (hV _ hq.2)).2.1
  · refine ⟨fun q => ?_, fun q => Subtype.ext ?_, fun q q' h => ?_, ?_, ?_⟩
    · refine ψ.injective (Subtype.ext ?_)
      rw [hψσ, hψσ]
      change (τ (ψ q) : Coord n) - (2 * c.form (τ (ψ q))) • u = ψ q
      simp only [τ, ContinuousMap.coe_mk, map_sub, map_smul, c.form_apply, smul_eq_mul, mul_one]
      module
    · exact (congrArg (fun y : S ⁻¹' V => S y) (hψσ q)).trans (hρ _)
    · have h' : S (ψ q) = S (ψ q') := congrArg Subtype.val h
      refine ((squareMap_eq_iff c.form_apply).1 h').imp (fun h => ψ.injective (Subtype.ext h))
        fun h => ψ.injective (Subtype.ext (h.trans ?_))
      rw [hψσ]
      rfl
    · exact ((isOpenMap_squareMap c.form_apply).restrictPreimage V).comp ψ.isOpenMap
    · intro z
      obtain ⟨y, hy⟩ := surjective_squareMap c.form_apply z
      let y' : S ⁻¹' V := ⟨y, (congrArg (· ∈ V) hy).mpr z.2⟩
      exact ⟨ψ.symm y', Subtype.ext ((congrArg (fun y : S ⁻¹' V => S y)
        (ψ.apply_symm_apply y')).trans hy)⟩
  · exact ((isClosedMap_squareMap c.form_apply).restrictPreimage V).comp ψ.isClosedMap
  · intro q
    change f q = c.base (S (c.chart q) - c.form (S (c.chart q)) • u) + c.form (S (c.chart q))
    rw [c.apply_eq q q.2.1, squareMap_sub c.form_apply, form_squareMap c.form_apply]
  · rintro z ⟨hz, -⟩
    have hb : AnalyticAt ℂ c.base (z - c.form z • u) := by
      refine (hball _ ?_).2.2
      rw [mem_ball_zero_iff]
      nlinarith [norm_nonneg u]
    have hP : AnalyticAt ℂ (fun z => z - c.form z • u) z :=
      analyticAt_id.sub ((c.form.analyticAt z).smul analyticAt_const)
    refine ⟨(hb.comp_of_eq hP rfl).add (c.form.analyticAt z), fun h => ?_⟩
    have hd := (hb.differentiableAt.hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub (c.form.hasFDerivAt.smul_const u))).add (c.form.hasFDerivAt (x := z))
    have h₁ := DFunLike.congr_fun (h.symm.trans hd.fderiv) u
    simp [c.form_apply] at h₁

end SquareChart

/-- A second derivative which is not zero takes the value two on some vector. -/
theorem exists_dotProduct_hessian (hf : AnalyticAt ℂ f x) (h : hessian f x ≠ 0) :
    ∃ u, u ⬝ᵥ hessian f x *ᵥ u = 2 := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_bilinForm_self_ne_zero
    (B := Matrix.toBilin' (hessian f x)) (by simpa using h) ⟨fun a b => by
      rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', RingHom.id_apply, dotProduct_mulVec,
        ← mulVec_transpose, transpose_hessian hf, dotProduct_comm]⟩
  have hv' : v ⬝ᵥ hessian f x *ᵥ v ≠ 0 := fun h' => hv (by
    change Matrix.toBilin' (hessian f x) v v = 0
    rw [Matrix.toBilin'_apply', h'])
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (2 / (v ⬝ᵥ hessian f x *ᵥ v)) (n := 2) two_pos
  refine ⟨z • v, ?_⟩
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, ← pow_two, hz, smul_eq_mul,
    div_mul_cancel₀ _ hv']

/-- **An automorphism of determinant minus one is joined to a reflection** by a holomorphic family
of automorphisms along the gradient. -/
theorem exists_family_reflection (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    {A : Coord n → Fin n → Fin n → ℂ} (hA : AnalyticAt ℂ A x)
    (hfA : ∀ᶠ q in 𝓝 x, f (q + of (A q) *ᵥ differential f q) = f q)
    (hdet : (fderiv ℂ (fun q => q + of (A q) *ᵥ differential f q) x).det = -1) :
    ∃ (u : Coord n) (c : SquareChart f x u) (B : ℂ × Coord n → Fin n → Fin n → ℂ),
      (∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ B ((t : ℂ), x) ∧
        ∀ᶠ w in 𝓝 ((t : ℂ), x), f (w.2 + of (B w) *ᵥ differential f w.2) = f w.2) ∧
      (∀ᶠ q in 𝓝 x, q + of (B (0, q)) *ᵥ differential f q = c.reflection q) ∧
      ∀ᶠ q in 𝓝 x, B (1, q) = A q := by
  have hH : hessian f x ≠ 0 := fun h => by
    rw [det_fderiv_add_mulVec hf hx hA, h, Matrix.mul_zero, add_zero, det_one] at hdet
    norm_num at hdet
  obtain ⟨u, hu⟩ := exists_dotProduct_hessian hf hH
  obtain ⟨c⟩ := nonempty_squareChart hf hx hu
  obtain ⟨A₀, hA₀, hr, hdet₀⟩ := c.exists_reflection_eq hf hx hu
  have hf₀ : ∀ᶠ q in 𝓝 x, f (q + of (A₀ q) *ᵥ differential f q) = f q := by
    filter_upwards [c.chart.open_source.mem_nhds c.mem_source, c.eventually_mem_target, hr]
      with q h₁ h₂ h₃
    rw [← h₃, c.apply_reflection h₁ h₂]
  obtain ⟨B, hB, hB₀, hB₁⟩ := exists_family hf hx hA₀ hA hf₀ hfA (hdet₀.trans hdet.symm)
  refine ⟨u, c, B, hB, ?_, hB₁⟩
  filter_upwards [hB₀, hr] with q h₁ h₂
  rw [h₁, h₂]

end GradientReflection

end FurtherNotions.ChartMonodromy

end
