/-
The holomorphic and antiholomorphic parts of invariant pairs.
-/
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Invariant

/-!
# The parts of an invariant pair

On the chart a pair `(a, b)` is given by the value `f` of `a` on the fibre, its values `u`, `v` on
the horizontal lifts of `1` and `I` and the function `h` of `b`, and it is determined by them. The
symbol takes `(f, h, u, v)` to `(-h, f, -v, u)`. In each entry of a column with integral fibre
difference the holomorphic part consists of the slices of `h + I f` and `u - I v` and the
antiholomorphic part of the conjugates of those of `h - I f` and `u + I v`.

* `Gauge.SeifertFlow.pair_eq_of_chart`: the readings determine the pair.
* `Gauge.SeifertFlow.chartValue_symbol`, `Gauge.SeifertFlow.chartFunction_symbol`: the symbol.
* `Gauge.SeifertFlow.holoParts`, `Gauge.SeifertFlow.antiParts`: the two parts.
* `Gauge.SeifertFlow.eq_of_frameEntry_eq_chart`: the entries determine the pair.
* `Gauge.SeifertFlow.sliceEntry_eq_of_parts`: the parts determine the slices.
-/

open Set Function Filter Topology Manifold3.SeifertBlocks
open scoped Manifold ContDiff ComplexConjugate Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- The readings of functions, as a linear map. -/
def functionReading (B : Manifold3.SeifertBlocks o α β a b) :
    valuedForms (𝓡 3) M MatrixValues 0 →ₗ[ℝ] ℝ × ℂ → MatrixValues where
  toFun h := chartFunction B h.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The readings of one-forms on a constant vector, as a linear map. -/
def valueReading (B : Manifold3.SeifertBlocks o α β a b) (u : ℝ × ℂ) :
    valuedForms (𝓡 3) M MatrixValues 1 →ₗ[ℝ] ℝ × ℂ → MatrixValues where
  toFun η := chartValue B η.1 u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The readings of one-forms on the lift of a constant vector of the base, as a linear map. -/
def liftReading (B : Manifold3.SeifertBlocks o α β a b) (w : ℂ) :
    valuedForms (𝓡 3) M MatrixValues 1 →ₗ[ℝ] ℝ × ℂ → MatrixValues where
  toFun η := chartLift B η.1 w
  map_add' η η' := funext fun p => by
    change (chartValue B η.1 _ p + chartValue B η'.1 _ p) -
      connectionForm α β p.2 w • (chartValue B η.1 _ p + chartValue B η'.1 _ p) = _
    simp only [chartLift, Pi.add_apply, smul_add]
    abel
  map_smul' r η := funext fun p => by
    change r • chartValue B η.1 _ p - connectionForm α β p.2 w • r • chartValue B η.1 _ p = _
    simp only [chartLift, Pi.smul_apply, RingHom.id_apply, smul_sub, smul_comm r]

/-- The star of three-forms of Seifert blocks to functions, as a linear map. -/
def densityReading (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i) :
    valuedForms (𝓡 3) M MatrixValues 3 →ₗ[ℝ] ℝ × ℂ → MatrixValues :=
  functionReading B ∘ₗ
    ((Manifold.hodgeStar (B.contactMetric hβ one_ne_zero) o 0).comp
      (valuedForms (𝓡 3) M MatrixValues 3).subtype).codRestrict _ fun η =>
        hasSmoothStar (B.contactMetric hβ one_ne_zero) o MatrixValues 3 0 η.1 η.2

variable {B : Manifold3.SeifertBlocks o α β a b} (hβ : ∀ i, 0 < β i)

/-- The value of a form on a constant vector by its fibre value and its lifts. -/
theorem chartValue_eq_lift (η : valuedForms (𝓡 3) M MatrixValues 1) (u p : ℝ × ℂ) :
    chartValue B η.1 u p = chartForm α β p.2 u • chartValue B η.1 ((1 : ℝ), 0) p +
      (u.2.re • chartLift B η.1 1 p + u.2.im • chartLift B η.1 Complex.I p) := by
  obtain ⟨L, hL⟩ := exists_chartValue_eq (B := B) η.1 p
  have hu : u = u.1 • ((1 : ℝ), (0 : ℂ)) +
      (u.2.re • ((0 : ℝ), (1 : ℂ)) + u.2.im • ((0 : ℝ), Complex.I)) := by
    refine Prod.ext (by simp) ?_
    simp
  have hA : connectionForm α β p.2 u.2 =
      u.2.re * connectionForm α β p.2 1 + u.2.im * connectionForm α β p.2 Complex.I := by
    conv_lhs => rw [show u.2 = u.2.re • (1 : ℂ) + u.2.im • Complex.I by simp]
    simp only [map_add, map_smul, smul_eq_mul]
  simp only [chartLift, hL, chartForm, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hA]
  conv_lhs => rw [hu, map_add, map_add, map_smul, map_smul, map_smul]
  module

include hβ in
/-- **The readings determine the pair.** -/
theorem pair_eq_of_chart
    {v w : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
    (hf : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      chartValue B v.1.1 ((1 : ℝ), 0) p = chartValue B w.1.1 ((1 : ℝ), 0) p)
    (hl : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ x : ℂ,
      chartLift B v.1.1 x p = chartLift B w.1.1 x p)
    (hh : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      densityReading B hβ v.2 p = densityReading B hβ w.2 p) : v = w := by
  refine Prod.ext (sub_eq_zero.1 ?_) (sub_eq_zero.1 ?_)
  · refine Subtype.ext (B.eq_zero_of_forall_chart hβ (v.1 - w.1).2 fun p hp => ?_)
    refine ContinuousAlternatingMap.ext fun y => ?_
    obtain ⟨u, hu⟩ : ∃ u : ℝ × ℂ, chartVector B p u = y 0 :=
      (B.bijective_mfderiv_chart hβ hp).2 (y 0)
    rw [show y = ![chartVector B p u] from funext fun i => by fin_cases i; exact hu.symm]
    change chartValue B v.1.1 u p - chartValue B w.1.1 u p = 0
    rw [chartValue_eq_lift v.1 u p, chartValue_eq_lift w.1 u p, hf p hp, hl p hp 1,
      hl p hp Complex.I, sub_self]
  · let g := B.contactMetric hβ one_ne_zero
    have h0 : Manifold.hodgeStar g o 0 (v.2 - w.2).1 = 0 := by
      refine B.eq_zero_of_forall_chart hβ (hasSmoothStar g o MatrixValues 3 0 _ (v.2 - w.2).2)
        fun p hp => FibreData.ext_zero ?_
      rw [Submodule.coe_sub, map_sub]
      exact sub_eq_zero.2 (hh p hp)
    have h2 := FibreData.hodgeStar_hodgeStar (W := MatrixValues) finrank_euclideanSpace_fin 3 0
      (v.2 - w.2).1
      (by norm_num) (B.fibreData hβ)
    rw [h0, map_zero] at h2
    exact Subtype.ext h2.symm

variable {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (MatrixValues →L[ℝ] MatrixValues)}
  (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
    twistedCurvature Φ x ((B.fibreData hβ).field x) v = 0)
  (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)

/-- **The one-form of the symbol.** -/
theorem chartValue_symbol
    (v : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3) {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (u : ℝ × ℂ) :
    chartValue B (((B.fibreData hβ).circleCalculus hF hΦ).symbol v).1.1 u p =
      -(u.2.re • chartLift B v.1.1 Complex.I p - u.2.im • chartLift B v.1.1 1 p) -
        chartForm α β p.2 u • densityReading B hβ v.2 p := by
  simp only [CircleCalculus.symbol, LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, CircleCalculus.star_wedge_one]
  refine (ContinuousAlternatingMap.sub_apply _ _ _).trans (congrArg₂ (· - ·) ?_ ?_)
  · refine (ContinuousAlternatingMap.neg_apply _ _).trans (congrArg Neg.neg ?_)
    exact chartValue_contract_star hβ hF hΦ v.1 u hp
  · refine (Manifold.wedgeOne_apply_zero (ContinuousLinearMap.lsmul ℝ ℝ) _ _ _ _).trans ?_
    rw [ContinuousLinearMap.lsmul_apply]
    exact congrArg (· • _) (B.contactForm_chart hβ hp u)

/-- **The function of the symbol.** -/
theorem chartFunction_symbol
    (v : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3) {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    densityReading B hβ (((B.fibreData hβ).circleCalculus hF hΦ).symbol v).2 p =
      chartValue B v.1.1 ((1 : ℝ), 0) p := by
  change chartFunction B (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0
    (((B.fibreData hβ).circleCalculus hF hΦ).symbol v).2).1 p = _
  simp only [CircleCalculus.symbol, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, CircleCalculus.star_wedge_star_one]
  exact chartFunction_contract hβ hF hΦ v.1 hp

variable {n n' : Fin 3 → Fin 2 → ℤ} {G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}

variable (B) in
/-- The slices of `h + σ f` and `u - σ v` in the column `j`. -/
def pairParts (G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) (σ : ℂ) :
    valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3 →ₗ[ℝ]
      Fin 2 → (ℂ → ℂ) × (ℂ → ℂ) :=
  LinearMap.pi fun i =>
    ((sliceEntry G G' i j ∘ₗ densityReading B hβ ∘ₗ LinearMap.snd ℝ _ _) +
      σ • (sliceEntry G G' i j ∘ₗ valueReading B ((1 : ℝ), 0) ∘ₗ LinearMap.fst ℝ _ _)).prod
    ((sliceEntry G G' i j ∘ₗ liftReading B 1 ∘ₗ LinearMap.fst ℝ _ _) +
      (-σ) • (sliceEntry G G' i j ∘ₗ liftReading B Complex.I ∘ₗ LinearMap.fst ℝ _ _))

variable (B) in
/-- The holomorphic part: the slices of `h + I f` and `u - I v`. -/
def holoParts (G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3 →ₗ[ℝ]
      Fin 2 → (ℂ → ℂ) × (ℂ → ℂ) :=
  pairParts B hβ G G' j Complex.I

variable (B) in
/-- The antiholomorphic part: the conjugate slices of `h - I f` and `u + I v`. -/
def antiParts (G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3 →ₗ[ℝ]
      Fin 2 → (ℂ → ℂ) × (ℂ → ℂ) :=
  LinearMap.compLeft ((Complex.conjCLE.toLinearEquiv.toLinearMap.compLeft ℂ).prodMap
      (Complex.conjCLE.toLinearEquiv.toLinearMap.compLeft ℂ)) (Fin 2) ∘ₗ
    pairParts B hβ G G' j (-Complex.I)

variable (v : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3)
  (i j : Fin 2) (z : ℂ)

/-- The holomorphic part of the function and the fibre value. -/
theorem holoParts_fst : (holoParts B hβ G G' j v i).1 z =
    sliceEntry G G' i j (densityReading B hβ v.2) z +
      Complex.I * sliceEntry G G' i j (valueReading B ((1 : ℝ), 0) v.1) z :=
  rfl

/-- The holomorphic part of the horizontal components. -/
theorem holoParts_snd : (holoParts B hβ G G' j v i).2 z =
    sliceEntry G G' i j (liftReading B 1 v.1) z +
      -Complex.I * sliceEntry G G' i j (liftReading B Complex.I v.1) z :=
  rfl

/-- The antiholomorphic part of the function and the fibre value. -/
theorem antiParts_fst : (antiParts B hβ G G' j v i).1 z =
    conj (sliceEntry G G' i j (densityReading B hβ v.2) z +
      -Complex.I * sliceEntry G G' i j (valueReading B ((1 : ℝ), 0) v.1) z) :=
  rfl

/-- The antiholomorphic part of the horizontal components. -/
theorem antiParts_snd : (antiParts B hβ G G' j v i).2 z =
    conj (sliceEntry G G' i j (liftReading B 1 v.1) z +
      - -Complex.I * sliceEntry G G' i j (liftReading B Complex.I v.1) z) :=
  rfl

variable {v i j}

/-- **The parts determine the slices.** -/
theorem sliceEntry_eq_of_parts
    {w : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
    (h : holoParts B hβ G G' j v = holoParts B hβ G G' j w)
    (h' : antiParts B hβ G G' j v = antiParts B hβ G G' j w) (i : Fin 2) :
    sliceEntry G G' i j (densityReading B hβ v.2) z =
        sliceEntry G G' i j (densityReading B hβ w.2) z ∧
      sliceEntry G G' i j (valueReading B ((1 : ℝ), 0) v.1) z =
        sliceEntry G G' i j (valueReading B ((1 : ℝ), 0) w.1) z ∧
      sliceEntry G G' i j (liftReading B 1 v.1) z = sliceEntry G G' i j (liftReading B 1 w.1) z ∧
      sliceEntry G G' i j (liftReading B Complex.I v.1) z =
        sliceEntry G G' i j (liftReading B Complex.I w.1) z := by
  have e1 := congrFun (congrArg Prod.fst (congrFun h i)) z
  have e2 := congrFun (congrArg Prod.snd (congrFun h i)) z
  have e3 := congrArg conj (congrFun (congrArg Prod.fst (congrFun h' i)) z)
  have e4 := congrArg conj (congrFun (congrArg Prod.snd (congrFun h' i)) z)
  rw [holoParts_fst, holoParts_fst] at e1
  rw [holoParts_snd, holoParts_snd] at e2
  rw [antiParts_fst, antiParts_fst, Complex.conj_conj, Complex.conj_conj] at e3
  rw [antiParts_snd, antiParts_snd, Complex.conj_conj, Complex.conj_conj] at e4
  refine ⟨by linear_combination (e1 + e3) / 2,
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination (e1 - e3) / 2),
    by linear_combination (e2 + e4) / 2,
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination (e4 - e2) / 2)⟩

/-- **The entries determine the pair.** -/
theorem eq_of_frameEntry_eq_chart (hG : IsPantsFrame α β a b n G)
    (hG' : IsPantsFrame α β a b n' G')
    {w : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
    (h : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l : Fin 2,
      (frameEntry (G p) (G' p) i l (chartValue B v.1.1 ((1 : ℝ), 0) p) =
        frameEntry (G p) (G' p) i l (chartValue B w.1.1 ((1 : ℝ), 0) p)) ∧
      (frameEntry (G p) (G' p) i l (chartLift B v.1.1 1 p) =
        frameEntry (G p) (G' p) i l (chartLift B w.1.1 1 p)) ∧
      (frameEntry (G p) (G' p) i l (chartLift B v.1.1 Complex.I p) =
        frameEntry (G p) (G' p) i l (chartLift B w.1.1 Complex.I p)) ∧
      frameEntry (G p) (G' p) i l (densityReading B hβ v.2 p) =
        frameEntry (G p) (G' p) i l (densityReading B hβ w.2 p)) : v = w := by
  have he : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ {X X' : MatrixValues},
      (∀ i l, frameEntry (G p) (G' p) i l X = frameEntry (G p) (G' p) i l X') → X = X' :=
    fun p hp => fun h => eq_of_frameEntry_eq (hG.mem_unitaryGroup p.1 p.2 hp)
      (hG'.mem_unitaryGroup p.1 p.2 hp) h
  have hl : ∀ (η : valuedForms (𝓡 3) M MatrixValues 1) (p : ℝ × ℂ) (x : ℂ),
      chartLift B η.1 x p = x.re • chartLift B η.1 1 p + x.im • chartLift B η.1 Complex.I p :=
    fun η p x => by
      have h := chartValue_eq_lift (B := B) η ((-(connectionForm α β p.2 x), x) : ℝ × ℂ) p
      rw [chartValue_lift_eq, sub_self, zero_smul, add_zero] at h
      simpa [chartForm] using h
  refine pair_eq_of_chart hβ (fun p hp => he p hp fun i l => (h p hp i l).1) (fun p hp x => ?_)
    fun p hp => he p hp fun i l => (h p hp i l).2.2.2
  rw [hl v.1 p x, hl w.1 p x, he p hp fun i l => (h p hp i l).2.1,
    he p hp fun i l => (h p hp i l).2.2.1]

end Gauge.SeifertFlow

end
