/-
The cohomology of line bundles on the covers in a torus-fixed stable map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.EntirePair
import Canon.Lemmas.GromovWitten.FixedMaps.LineAction
import Canon.Lemmas.GromovWitten.FixedMaps.PowerMap
import Canon.Lemmas.GromovWitten.FixedMaps.SphereField
import Canon.FurtherNotions.CoverClass

/-!
# Covers of the sphere

A component of a torus-fixed stable map that is not contracted is a sphere, and the map is the
cover `z ↦ z ^ d`.  The monomials are bases of the sections of a pulled back line bundle and of the
differentials with values in one, and the torus multiplies them by its weights.

## Main results

* `GromovWitten.FixedMaps.exists_sectionBasis`, `GromovWitten.FixedMaps.exists_formBasis`: bases.
* `GromovWitten.FixedMaps.coverClass_eq_det`: the contribution of a cover to the virtual normal
  bundle is the Euler class of `H¹` over that of the moving part of `H⁰`.
-/

open Filter Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

open RiemannSurface

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {κ : Type*} {node : κ → OnePoint ℂ × OnePoint ℂ} {d : ℕ} {l : ℤ}

/-- The coefficients of a section on a cover of the sphere are two entire functions. -/
theorem exists_polynomial_of_mem_lineSections {v : Bool → OnePoint ℂ → ℂ}
    (hv : v ∈ lineSections node (OnePoint.map fun z : ℂ => z ^ d) l) :
    ∃ p : Polynomial ℂ, (∀ z : ℂ, v false z = p.eval z) ∧ ∀ k : ℕ, l * d < k → p.coeff k = 0 := by
  have hz0 {z : ℂ} (hz : z ≠ 0) : sphereInv ((z⁻¹ : ℂ) : OnePoint ℂ) = z := by
    rw [sphereInv_coe_of_ne (inv_ne_zero hz), inv_inv]
  refine exists_polynomial_of_entire_pair (G := fun w => v true (sphereInv w)) (fun z => ?_)
    (fun w => ?_) fun z hz => ?_
  · have h := differentiableAt_comp_symm ((hv.1 false z).1 (OnePoint.coe_ne_infty _))
      ⟨chartZero, chartZero_mem_atlas⟩ (by rw [chartZero_source]; exact ⟨z, rfl⟩)
    simpa [Function.comp_def] using h
  · have hw : (OnePoint.map fun z : ℂ => z ^ d) (sphereInv w) ≠ framePole true := by
      by_cases hw : w = 0
      · simp [hw, framePole]
      · rw [sphereInv_coe_of_ne hw]
        exact fun h => pow_ne_zero d (inv_ne_zero hw) (OnePoint.coe_injective h)
    have h := differentiableAt_comp_symm ((hv.1 true _).1 hw)
      ⟨chartInfty, chartInfty_mem_atlas⟩ (by
        rw [chartInfty_source, mem_preimage, sphereInv_sphereInv]; exact ⟨w, rfl⟩)
    simpa [Function.comp_def, chartInfty_apply, chartInfty_symm_apply, sphereInv_sphereInv] using h
  · rw [hz0 hz, mul_comm l, zpow_mul, zpow_natCast]
    exact hv.2.1 z (z ^ d) (pow_ne_zero d hz) rfl

/-- A point of a cover lies over `0` or `∞` only if it is that point. -/
theorem map_pow_eq_framePole_iff (hd : d ≠ 0) {b : Bool} {x : OnePoint ℂ} :
    (OnePoint.map fun z : ℂ => z ^ d) x = framePole b ↔ x = framePole b := by
  induction x using OnePoint.rec with
  | infty => cases b <;> simp [framePole]
  | coe z => cases b <;> simp [framePole, hd]

/-- A section on a cover that is zero at the points other than `0` and `∞` is zero. -/
theorem eq_zero_of_mem_lineSections (hd : d ≠ 0) {v : Bool → OnePoint ℂ → ℂ}
    (hv : v ∈ lineSections node (OnePoint.map fun z : ℂ => z ^ d) l)
    (h : ∀ z : ℂ, z ≠ 0 → v false z = 0) : v = 0 := by
  have h1 (b : Bool) (z : ℂ) (hz : z ≠ 0) : v b z = 0 := by
    cases b
    · exact h z hz
    · have h2 := hv.2.1 z (z ^ d) (pow_ne_zero d hz) rfl
      rw [h z hz, zero_eq_mul] at h2
      exact h2.resolve_left (zpow_ne_zero _ (pow_ne_zero d hz))
  funext b x
  by_cases hx : x = framePole b
  · exact (hv.1 b x).2 ((map_pow_eq_framePole_iff hd).2 hx)
  have hc := ((hv.1 b x).1 fun h => hx ((map_pow_eq_framePole_iff hd).1 h)).continuousAt
  have : NeBot (𝓝[{x}ᶜ] x) := by induction x using OnePoint.rec <;> infer_instance
  refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ)))
    (tendsto_const_nhds.congr' ?_)
  have hfin : ({∞, ((0 : ℂ) : OnePoint ℂ)} \ {x} : Set (OnePoint ℂ)).Finite :=
    (toFinite _).subset sdiff_subset
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with y hy hy'
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hy' ⟨.inl h, hy⟩
  exact (h1 b z fun h => hy' ⟨.inr (by rw [h]; rfl), hy⟩).symm

/-- The monomial `z ^ k` as a section of a line bundle of degree `k + m` on the sphere: the
coefficients `z ^ k` and `(1 / z) ^ m` in the two frames. -/
def monomialSection (k m : ℕ) (b : Bool) : OnePoint ℂ → ℂ :=
  {x | x ≠ framePole b}.indicator fun x => if b then chartInfty x ^ m else chartZero x ^ k

/-- The coefficients of a monomial where the frame is defined. -/
theorem monomialSection_apply (k m : ℕ) {b : Bool} {x : OnePoint ℂ} (hx : x ≠ framePole b) :
    monomialSection k m b x = if b then chartInfty x ^ m else chartZero x ^ k :=
  indicator_of_mem (s := {x | x ≠ framePole b}) hx fun x =>
    if b then chartInfty x ^ m else chartZero x ^ k

/-- The value of a monomial. -/
theorem monomialSection_coe (k m : ℕ) (z : ℂ) : monomialSection k m false z = z ^ k :=
  (monomialSection_apply k m (OnePoint.coe_ne_infty z)).trans (congrArg (· ^ k) (chartZero_coe z))

/-- The coefficients of a monomial are holomorphic where the frame is defined. -/
theorem mdifferentiableAt_monomialSection (k m : ℕ) {b : Bool} {x : OnePoint ℂ}
    (hx : x ≠ framePole b) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (monomialSection k m b) x := by
  have hb : ∀ᶠ y in 𝓝 x, y ≠ framePole b := isOpen_ne.mem_nhds hx
  cases b
  · refine ((differentiable_pow k).mdifferentiable.mdifferentiableAt.comp x
      (mdifferentiableAt_atlas chartZero_mem_atlas ?_)).congr_of_eventuallyEq
        (hb.mono fun y hy => monomialSection_apply k m hy)
    rw [chartZero_source]
    exact OnePoint.ne_infty_iff_exists.1 hx
  · refine ((differentiable_pow m).mdifferentiable.mdifferentiableAt.comp x
      (mdifferentiableAt_atlas chartInfty_mem_atlas ?_)).congr_of_eventuallyEq
        (hb.mono fun y hy => monomialSection_apply k m hy)
    rw [chartInfty_source]
    refine OnePoint.ne_infty_iff_exists.1 fun h => hx ?_
    rw [← sphereInv_sphereInv x, h]
    rfl

/-- The monomials are sections. -/
theorem monomialSection_mem [IsEmpty κ] (hd : d ≠ 0) {k m : ℕ} (h : (k + m : ℤ) = l * d) :
    monomialSection k m ∈ lineSections node (OnePoint.map fun z : ℂ => z ^ d) l := by
  refine ⟨fun b x => ⟨fun hx => mdifferentiableAt_monomialSection k m fun h =>
      hx ((map_pow_eq_framePole_iff hd).2 h), fun hx =>
        indicator_of_notMem (s := {x | x ≠ framePole b})
          (not_not.2 ((map_pow_eq_framePole_iff hd).1 hx)) _⟩,
    fun x c hc hx => ?_, fun _ => isEmptyElim⟩
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h : x = ∞ => by
      rw [h] at hx
      exact OnePoint.infty_ne_coe c hx
    obtain rfl : z ^ d = c := OnePoint.coe_injective hx
    have hz : z ≠ 0 := fun h => hc (by rw [h, zero_pow hd])
    have hz' : ((z : ℂ) : OnePoint ℂ) ≠ framePole true := fun h => hz (OnePoint.coe_injective h)
    have h1 : (z ^ d) ^ l = z ^ k * z ^ m := by
      rw [← zpow_natCast z d, ← zpow_mul, mul_comm (d : ℤ), ← h, zpow_add₀ hz, zpow_natCast,
        zpow_natCast]
    rw [monomialSection_coe, monomialSection_apply k m hz', if_pos rfl, chartInfty_apply,
      sphereInv_coe_of_ne hz, chartZero_coe, h1, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero m hz), mul_one]

/-- The value of a polynomial of degree at most `n`. -/
private theorem eval_eq_sum_Icc {p : Polynomial ℂ} {n : ℤ} (hc : ∀ k : ℕ, n < k → p.coeff k = 0)
    (z : ℂ) : p.eval z = ∑ k : Finset.Icc 0 n, p.coeff (k : ℤ).toNat * z ^ (k : ℤ).toNat := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_coe_sort (Finset.Icc 0 n)
      fun k : ℤ => p.coeff k.toNat * z ^ k.toNat,
    ← Finset.sum_image (g := Int.toNat) (f := fun k => p.coeff k * z ^ k) fun k hk k' hk' h => by
      have h1 := Finset.mem_Icc.1 hk
      have h2 := Finset.mem_Icc.1 hk'
      omega]
  refine Finset.sum_subset (fun k hk => Finset.mem_image.2 ⟨k, Finset.mem_Icc.2
    ⟨Int.natCast_nonneg k, not_lt.1 fun h => Polynomial.mem_support_iff.1 hk (hc k h)⟩,
      Int.toNat_natCast k⟩) fun k _ hk => by rw [Polynomial.notMem_support_iff.1 hk, zero_mul]

/-- A space of polynomial functions with the monomials up to the degree `n` has these as a basis. -/
private theorem exists_basis_of_monomials {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : V →ₗ[ℂ] ℂ → ℂ) (hρ : Function.Injective ρ) {n : ℤ}
    (hp : ∀ v, ∃ p : Polynomial ℂ, (∀ z, ρ v z = p.eval z) ∧ ∀ k : ℕ, n < k → p.coeff k = 0)
    (hm : ∀ k ∈ Finset.Icc 0 n, ∃ v, ∀ z, ρ v z = z ^ k.toNat) :
    ∃ b : Module.Basis (Finset.Icc 0 n) ℂ V, ∀ k z, ρ (b k) z = z ^ (k : ℤ).toNat := by
  choose b hb using fun k : Finset.Icc 0 n => hm k k.2
  have hinj : Function.Injective fun k : Finset.Icc 0 n => (k : ℤ).toNat := fun k k' h => by
    have h1 := Finset.mem_Icc.1 k.2
    have h2 := Finset.mem_Icc.1 k'.2
    exact Subtype.ext (by have : (k : ℤ).toNat = (k' : ℤ).toNat := h; omega)
  have hli : LinearIndependent ℂ b := by
    have h1 := ((Polynomial.basisMonomials ℂ).linearIndependent.comp _ hinj).map'
      (LinearMap.pi fun z : ℂ => Polynomial.leval z) (LinearMap.ker_eq_bot.2 fun p q h =>
        Polynomial.funext fun z => congrFun h z)
    have h2 : ρ ∘ b = (LinearMap.pi fun z : ℂ => Polynomial.leval z) ∘
        Polynomial.basisMonomials ℂ ∘ fun k : Finset.Icc 0 n => (k : ℤ).toNat := by
      funext k z
      exact (hb k z).trans (by simp)
    exact .of_comp ρ (h2 ▸ h1)
  refine ⟨.mk hli fun v _ => ?_, fun k z => by rw [Module.Basis.mk_apply, hb]⟩
  obtain ⟨p, hp, hc⟩ := hp v
  have h : v = ∑ k : Finset.Icc 0 n, p.coeff (k : ℤ).toNat • b k := hρ <| funext fun z => by
    rw [hp, eval_eq_sum_Icc hc, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Pi.smul_apply, hb, smul_eq_mul]
  rw [h]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **The sections of a line bundle on a cover** have the monomials as a basis. -/
theorem exists_sectionBasis [IsEmpty κ] (hd : d ≠ 0) (node : κ → OnePoint ℂ × OnePoint ℂ) (l : ℤ) :
    ∃ b : Module.Basis (Finset.Icc 0 (l * d)) ℂ
      (lineSections node (OnePoint.map fun z : ℂ => z ^ d) l), ∀ k (z : ℂ),
        (b k : Bool → OnePoint ℂ → ℂ) false z = z ^ (k : ℤ).toNat := by
  refine exists_basis_of_monomials (n := l * d)
    (V := lineSections node (OnePoint.map fun z : ℂ => z ^ d) l)
    { toFun := fun v z => (v : Bool → OnePoint ℂ → ℂ) false (z : ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ?_
    (fun v => exists_polynomial_of_mem_lineSections v.2) fun k hk => ?_
  · exact (injective_iff_map_eq_zero _).2 fun v h =>
      Subtype.ext (eq_zero_of_mem_lineSections hd v.2 fun z _ => congrFun h z)
  · obtain ⟨h0, h1⟩ := Finset.mem_Icc.1 hk
    refine ⟨⟨_, monomialSection_mem (k := k.toNat) (m := (l * d - k).toNat) hd ?_⟩,
      monomialSection_coe _ _⟩
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (by omega)]
    ring

variable {t : ℂ} {ξ : atlas ℂ (OnePoint ℂ) → ℂ → ℂ}

/-- The derivative of a function on the plane along a field. -/
theorem fieldDerivative_coe (ξ : atlas ℂ (OnePoint ℂ) → ℂ → ℂ) (s : OnePoint ℂ → ℂ) (z : ℂ) :
    fieldDerivative ξ s z =
      ξ ⟨chartZero, chartZero_mem_atlas⟩ z * deriv (fun w : ℂ => s w) z := by
  change ξ ⟨chartZero, _⟩ (chartZero z) * deriv (s ∘ chartZero.symm) (chartZero z) = _
  rw [chartZero_coe]
  rfl

/-- The torus turns a cover of degree `d` with the weight `t / d` at `0`. -/
theorem IsTorusField.apply_chartZero (hd : d ≠ 0)
    (hξ : IsTorusField node (OnePoint.map fun z : ℂ => z ^ d) t ξ) {z : ℂ} (hz : z ≠ 0) :
    ξ ⟨chartZero, chartZero_mem_atlas⟩ z = t / d * z := by
  have h := hξ.fieldDerivative_eq z (z ^ d) rfl
  have h1 : (fun w : ℂ => (chartZero ∘ OnePoint.map fun z : ℂ => z ^ d) (w : OnePoint ℂ)) =
      fun w => w ^ d := funext fun w => chartZero_coe _
  rw [fieldDerivative_coe, h1, deriv_pow_field] at h
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [Nat.succ_sub_one, pow_succ] at h
  refine mul_left_cancel₀ (mul_ne_zero hd' (pow_ne_zero m hz)) ?_
  linear_combination h - t * z ^ m * z * mul_inv_cancel₀ hd'

/-- The field that lifts the turning of the sphere to a cover. -/
theorem isTorusField_sphereField (hd : d ≠ 0) (t : ℂ)
    (hn : ∀ x ∈ branches node, x = ((0 : ℂ) : OnePoint ℂ) ∨ x = ∞) :
    IsTorusField node (OnePoint.map fun z : ℂ => z ^ d) t (sphereField 0 (t / d) 0) where
  mem_vectorFields := sphereField_mem
  eq_zero := by
    rintro ⟨e, he⟩ z _ hz
    rcases (show e = chartZero ∨ e = chartInfty from he) with rfl | rfl
    · have h : z = 0 := OnePoint.coe_injective ((hn _ hz).resolve_right (OnePoint.coe_ne_infty z))
      rw [sphereField_zero, h]
      ring
    · have h : z = 0 := by
        by_contra h
        have h1 : chartInfty.symm z = ((z⁻¹ : ℂ) : OnePoint ℂ) := sphereInv_coe_of_ne h
        rcases hn _ hz with h2 | h2
        · exact inv_ne_zero h (OnePoint.coe_injective (h1.symm.trans h2))
        · exact OnePoint.coe_ne_infty _ (h1.symm.trans h2)
      rw [sphereField_infty, h]
      ring
  fieldDerivative_eq y z hy := by
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h : y = ∞ => by
      rw [h] at hy
      exact OnePoint.infty_ne_coe z hy
    obtain rfl : w ^ d = z := OnePoint.coe_injective hy
    have h1 : (fun w : ℂ => (chartZero ∘ OnePoint.map fun z : ℂ => z ^ d) (w : OnePoint ℂ)) =
        fun w => w ^ d := funext fun w => chartZero_coe _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    have hd' : ((m.succ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
    rw [fieldDerivative_coe, h1, deriv_pow_field, sphereField_zero, Nat.succ_sub_one]
    field_simp
    rw [Nat.succ_eq_add_one]
    ring

/-- **The weights of the torus on the sections** of a line bundle on a cover. -/
theorem sectionAction_eq_smul (hd : d ≠ 0)
    (hξ : IsTorusField node (OnePoint.map fun z : ℂ => z ^ d) t ξ) (a : ℂ) {k : ℕ}
    {v : lineSections node (OnePoint.map fun z : ℂ => z ^ d) l}
    (hv : ∀ z : ℂ, (v : Bool → OnePoint ℂ → ℂ) false z = z ^ k) :
    sectionAction (mdifferentiable_map_pow hd) hξ a l v = (a - k * (t / d)) • v := by
  refine sub_eq_zero.1 (Subtype.ext (eq_zero_of_mem_lineSections hd (Subtype.property _)
    fun z hz => ?_))
  rw [Submodule.coe_sub, Pi.sub_apply, Pi.sub_apply,
    sectionAction_apply _ _ _ _ _ (OnePoint.coe_ne_infty _), fieldDerivative_coe,
    hξ.apply_chartZero hd hz, funext hv, deriv_pow_field, Submodule.coe_smul, Pi.smul_apply,
    Pi.smul_apply, hv, smul_eq_mul]
  simp only [frameWeight, Bool.false_eq_true, if_false]
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.succ_sub_one, pow_succ]
    ring

/-! ### Differentials -/

/-- The coordinate in which a frame of a line bundle on the sphere is given. -/
def frameChart (b : Bool) : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  if b then chartInfty else chartZero

/-- The coordinate of a frame is defined where the frame is. -/
theorem mem_frameChart_source {b : Bool} {x : OnePoint ℂ} :
    x ∈ (frameChart b).source ↔ x ≠ framePole b := by
  cases b
  · simp only [frameChart, Bool.false_eq_true, if_false, chartZero_source, framePole]
    exact OnePoint.ne_infty_iff_exists.symm
  · simp only [frameChart, if_true, chartInfty_source, framePole, mem_preimage, mem_range]
    rw [← OnePoint.ne_infty_iff_exists, not_iff_not]
    exact ⟨fun h => by rw [← sphereInv_sphereInv x, h]; rfl, fun h => by rw [h, sphereInv_zero]⟩

/-- The coordinate of a frame is a chart. -/
theorem frameChart_mem_atlas (b : Bool) : frameChart b ∈ atlas ℂ (OnePoint ℂ) := by
  cases b
  exacts [chartZero_mem_atlas, chartInfty_mem_atlas]

/-- The differential `z ^ k dz` with values in a line bundle of degree `k + m + 2` on the sphere:
the coefficients `z ^ k dz` and `- w ^ m dw`, for `w = 1 / z`, in the two frames. -/
def monomialForm (k m : ℕ) (b : Bool) (e : atlas ℂ (OnePoint ℂ)) : ℂ → ℂ :=
  e.1.target.indicator fun z => (if b then -1 else 1) * monomialSection k m b (e.1.symm z) *
    deriv (frameChart b ∘ e.1.symm) z

/-- The first coefficient of a monomial. -/
theorem monomialForm_coe (k m : ℕ) (z : ℂ) :
    monomialForm k m false ⟨chartZero, chartZero_mem_atlas⟩ z = z ^ k := by
  have h : (frameChart false ∘ chartZero.symm : ℂ → ℂ) = id := funext chartZero_coe
  have hz : z ∈ chartZero.target := by rw [chartZero_target]; trivial
  refine (indicator_of_mem hz _).trans ?_
  rw [h, deriv_id, mul_one, if_neg Bool.false_ne_true, one_mul]
  exact monomialSection_coe k m z

/-- The monomials are differentials. -/
theorem monomialForm_mem [IsEmpty κ] (hd : d ≠ 0) {k m : ℕ} (h : (k + m + 2 : ℤ) = l * d) :
    monomialForm k m ∈ lineForms node (OnePoint.map fun z : ℂ => z ^ d) l := by
  have hS {b : Bool} {x : OnePoint ℂ} : x ∈ formPoles node (OnePoint.map fun z : ℂ => z ^ d) b ↔
      x = framePole b := by
    simp [formPoles, branches, map_pow_eq_framePole_iff hd]
  have hsrc {b : Bool} {e : atlas ℂ (OnePoint ℂ)} {z : ℂ} (hz : z ∈ e.1.target)
      (hzb : e.1.symm z ≠ framePole b) : z ∈ (e.1.symm.trans (frameChart b)).source :=
    ⟨hz, mem_frameChart_source.2 hzb⟩
  refine ⟨fun b e e' => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩, fun e z hz c hc hzc => ?_,
    fun _ => isEmptyElim⟩
  · have hzb : e.1.symm z ≠ framePole b := fun h => hz.2 (hS.2 h)
    have h1 := differentiableAt_comp_symm (mdifferentiableAt_monomialSection k m hzb) e
      (e.1.map_target hz.1)
    rw [e.1.right_inv hz.1] at h1
    have h2 := ((differentiableOn_transition ⟨frameChart b, frameChart_mem_atlas b⟩ e).analyticAt
      ((e.1.symm.trans (frameChart b)).open_source.mem_nhds (hsrc hz.1 hzb))).deriv
    refine (((h1.const_mul (if b then -1 else 1)).mul h2.differentiableAt).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    filter_upwards [e.1.open_target.mem_nhds hz.1] with w hw using indicator_of_mem hw _
  · by_cases hzt : z ∈ e.1.target
    · have hzb : e.1.symm z = framePole b := not_not.1 fun h => hz ⟨hzt, fun h' => h (hS.1 h')⟩
      rw [monomialForm, indicator_of_mem hzt, monomialSection,
        indicator_of_notMem (not_not.2 hzb), mul_zero, zero_mul]
      rfl
    · exact indicator_of_notMem hzt _
  · have hT := symm_transition e e' hz
    have hTt : (e'.1.symm.trans e.1) z ∈ e.1.target := e.1.map_source hz.2
    have hz1 : z ∈ e'.1.target := hz.1
    rw [monomialForm, monomialForm, indicator_of_mem hz1, indicator_of_mem hTt, hT]
    by_cases hzb : e'.1.symm z = framePole b
    · rw [monomialSection, indicator_of_notMem (not_not.2 hzb), mul_zero, zero_mul, zero_mul,
        zero_mul]
    have h1 : DifferentiableAt ℂ (frameChart b ∘ e.1.symm) ((e'.1.symm.trans e.1) z) :=
      differentiableAt_transition ⟨frameChart b, frameChart_mem_atlas b⟩ e
        (hsrc hTt (hT.symm ▸ hzb))
    have h2 : frameChart b ∘ e'.1.symm =ᶠ[𝓝 z] (frameChart b ∘ e.1.symm) ∘ e'.1.symm.trans e.1 := by
      filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with w hw
      exact congrArg (frameChart b) (symm_transition e e' hw).symm
    rw [h2.deriv_eq, deriv_comp z h1 (differentiableAt_transition e e' hz)]
    ring
  · obtain ⟨ζ, hζ⟩ := OnePoint.ne_infty_iff_exists.1 fun h : e.1.symm z = ∞ => by
      rw [h] at hzc
      exact OnePoint.infty_ne_coe c hzc
    rw [← hζ] at hzc
    obtain rfl : ζ ^ d = c := OnePoint.coe_injective hzc
    have hζ0 : ζ ≠ 0 := fun h => hc (by rw [h, zero_pow hd])
    have h0 : e.1.symm z ≠ framePole false := hζ ▸ OnePoint.coe_ne_infty ζ
    have h1 : e.1.symm z ≠ framePole true := hζ ▸ fun h => hζ0 (OnePoint.coe_injective h)
    have hp : HasDerivAt (frameChart false ∘ e.1.symm) (deriv (frameChart false ∘ e.1.symm) z) z :=
      (differentiableAt_transition ⟨frameChart false, frameChart_mem_atlas false⟩ e
        (hsrc hz h0)).hasDerivAt
    have hpz : (frameChart false ∘ e.1.symm) z = ζ :=
      (congrArg chartZero hζ.symm).trans (chartZero_coe ζ)
    have hq : frameChart true ∘ e.1.symm =ᶠ[𝓝 z] fun w => ((frameChart false ∘ e.1.symm) w)⁻¹ := by
      filter_upwards [(e.1.symm.trans (frameChart false)).open_source.mem_nhds (hsrc hz h0),
        (e.1.symm.trans (frameChart true)).open_source.mem_nhds (hsrc hz h1)] with w hw0 hw1
      have hw0' : e.1.symm w ∈ (frameChart false).source := hw0.2
      have hw1' : e.1.symm w ∈ (frameChart true).source := hw1.2
      obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (mem_frameChart_source.1 hw0')
      have hx0 : x ≠ 0 := fun h => mem_frameChart_source.1 hw1' (by rw [← hx, h]; rfl)
      change chartInfty (e.1.symm w) = (chartZero (e.1.symm w))⁻¹
      rw [← hx, chartInfty_apply, sphereInv_coe_of_ne hx0, chartZero_coe, chartZero_coe]
    have hq' := hq.deriv_eq.trans (hp.fun_inv (hpz.symm ▸ hζ0)).deriv
    have h2 : (ζ ^ d) ^ l = ζ ^ k * ζ ^ m * ζ ^ 2 := by
      rw [← zpow_natCast ζ d, ← zpow_mul, mul_comm (d : ℤ), ← h, zpow_add₀ hζ0, zpow_add₀ hζ0,
        zpow_natCast, zpow_natCast]
      rfl
    have hζ' : ((ζ : ℂ) : OnePoint ℂ) ≠ framePole true := fun h => hζ0 (OnePoint.coe_injective h)
    rw [monomialForm, monomialForm, indicator_of_mem hz, indicator_of_mem hz, hq', hpz, ← hζ,
      monomialSection_coe, monomialSection_apply k m hζ', if_pos rfl, chartInfty_apply,
      sphereInv_coe_of_ne hζ0, chartZero_coe, h2, inv_pow]
    simp only [Bool.false_eq_true, if_false, if_true]
    field_simp

/-- The coefficient of a differential on a cover is a polynomial. -/
theorem exists_polynomial_of_mem_lineForms [IsEmpty κ] (hd : d ≠ 0)
    {θ : Bool → atlas ℂ (OnePoint ℂ) → ℂ → ℂ}
    (hθ : θ ∈ lineForms node (OnePoint.map fun z : ℂ => z ^ d) l) :
    ∃ p : Polynomial ℂ, (∀ z : ℂ, θ false ⟨chartZero, chartZero_mem_atlas⟩ z = p.eval z) ∧
      ∀ k : ℕ, l * d - 2 < k → p.coeff k = 0 := by
  set e₀ : atlas ℂ (OnePoint ℂ) := ⟨chartZero, chartZero_mem_atlas⟩
  set e₁ : atlas ℂ (OnePoint ℂ) := ⟨chartInfty, chartInfty_mem_atlas⟩
  have hS {b : Bool} {x : OnePoint ℂ} (hx : x ≠ framePole b) :
      x ∉ branches node ∪ (OnePoint.map fun z : ℂ => z ^ d) ⁻¹' {framePole b} := by
    simpa [branches, map_pow_eq_framePole_iff hd] using hx
  have ht₀ (z : ℂ) : z ∈ e₀.1.target := by rw [chartZero_target]; trivial
  have ht₁ (z : ℂ) : z ∈ e₁.1.target := by rw [chartInfty_target]; trivial
  have hc := (mdifferentiable_map_pow hd).continuous
  refine exists_polynomial_of_entire_pair (G := fun w => -θ true e₁ w)
    (fun z => (analyticAt_of_mem_lineForms hc hθ
      ⟨ht₀ z, hS (b := false) (OnePoint.coe_ne_infty z)⟩).differentiableAt)
    (fun w => (analyticAt_of_mem_lineForms hc hθ ⟨ht₁ w, hS fun h => ?_⟩).differentiableAt.neg)
    fun z hz => ?_
  · refine OnePoint.coe_ne_infty w ?_
    rw [← sphereInv_sphereInv w, show sphereInv w = ((0 : ℂ) : OnePoint ℂ) from h, sphereInv_zero]
  · have hT : (e₀.1.symm.trans e₁.1 : ℂ → ℂ) =ᶠ[𝓝 z] fun w => w⁻¹ := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      change chartZero (sphereInv w) = w⁻¹
      rw [sphereInv_coe_of_ne hw, chartZero_coe]
    have hz' : z ∈ (e₀.1.symm.trans e₁.1).source := ⟨ht₀ z, (mem_frameChart_source (b := true)).2
      fun h => hz (OnePoint.coe_injective h)⟩
    rw [hθ.2.1 e₀ z (ht₀ z) (z ^ d) (pow_ne_zero d hz) rfl, (hθ.1 true e₁ e₀).2.2 z hz',
      hT.deriv_eq, hT.self_of_nhds, (hasDerivAt_inv hz).deriv, zpow_sub₀ hz, mul_comm l, zpow_mul,
      zpow_natCast]
    simp only [zpow_ofNat]
    ring

/-- A differential on a cover is zero if its first coefficient is. -/
theorem eq_zero_of_mem_lineForms [IsEmpty κ] (hd : d ≠ 0)
    {θ : Bool → atlas ℂ (OnePoint ℂ) → ℂ → ℂ}
    (hθ : θ ∈ lineForms node (OnePoint.map fun z : ℂ => z ^ d) l)
    (h : ∀ z : ℂ, z ≠ 0 → θ false ⟨chartZero, chartZero_mem_atlas⟩ z = 0) : θ = 0 := by
  set e₀ : atlas ℂ (OnePoint ℂ) := ⟨chartZero, chartZero_mem_atlas⟩
  have hc := (mdifferentiable_map_pow hd).continuous
  have ht₀ (z : ℂ) : z ∈ e₀.1.target := by rw [chartZero_target]; trivial
  have h1 (b : Bool) (z : ℂ) (hz : z ≠ 0) : θ b e₀ z = 0 := by
    cases b
    · exact h z hz
    · have h2 := hθ.2.1 e₀ z (ht₀ z) (z ^ d) (pow_ne_zero d hz) rfl
      rw [h z hz, zero_eq_mul] at h2
      exact h2.resolve_left (zpow_ne_zero _ (pow_ne_zero d hz))
  funext b e z
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹'
      (formPoles node (OnePoint.map fun z : ℂ => z ^ d) b)ᶜ
  swap
  · exact (hθ.1 b e e).2.1 hz
  refine tendsto_nhds_unique ((analyticAt_of_mem_lineForms hc hθ hz).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {z}ᶜ))) (tendsto_const_nhds.congr' ?_)
  have hfin : ({∞, ((0 : ℂ) : OnePoint ℂ)} \ {e.1.symm z} : Set (OnePoint ℂ)).Finite :=
    (toFinite _).subset sdiff_subset
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (e.1.open_target.mem_nhds hz.1),
    nhdsWithin_le_nhds ((e.1.continuousAt_symm hz.1).preimage_mem_nhds
      (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))] with w hw hwt hw'
  have hwz : e.1.symm w ≠ e.1.symm z := fun h => hw (e.1.symm.injOn hwt hz.1 h)
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hw' ⟨.inl h, hwz⟩
  have hx0 : x ≠ 0 := fun h => hw' ⟨.inr (by rw [← hx, h]; rfl), hwz⟩
  have hws : w ∈ (e.1.symm.trans e₀.1).source := ⟨hwt, (mem_frameChart_source (b := false)).2
    fun h => hw' ⟨.inl h, hwz⟩⟩
  have hT : (e.1.symm.trans e₀.1) w = x := (congrArg chartZero hx.symm).trans (chartZero_coe x)
  rw [(hθ.1 b e₀ e).2.2 w hws, hT, h1 b x hx0, zero_mul]
  rfl

/-- **The differentials with values in a line bundle on a cover** have the monomials as a basis. -/
theorem exists_formBasis [IsEmpty κ] (hd : d ≠ 0) (node : κ → OnePoint ℂ × OnePoint ℂ) (l : ℤ) :
    ∃ b : Module.Basis (Finset.Icc 0 (l * d - 2)) ℂ
      (lineForms node (OnePoint.map fun z : ℂ => z ^ d) l), ∀ k (z : ℂ),
        (b k : Bool → atlas ℂ (OnePoint ℂ) → ℂ → ℂ) false ⟨chartZero, chartZero_mem_atlas⟩ z =
          z ^ (k : ℤ).toNat := by
  refine exists_basis_of_monomials (n := l * d - 2)
    (V := lineForms node (OnePoint.map fun z : ℂ => z ^ d) l)
    { toFun := fun θ => (θ : Bool → atlas ℂ (OnePoint ℂ) → ℂ → ℂ) false
        ⟨chartZero, chartZero_mem_atlas⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ?_
    (fun θ => exists_polynomial_of_mem_lineForms hd θ.2) fun k hk => ?_
  · exact (injective_iff_map_eq_zero _).2 fun θ h =>
      Subtype.ext (eq_zero_of_mem_lineForms hd θ.2 fun z _ => congrFun h z)
  · obtain ⟨h0, h1⟩ := Finset.mem_Icc.1 hk
    refine ⟨⟨_, monomialForm_mem (k := k.toNat) (m := (l * d - 2 - k).toNat) hd ?_⟩,
      monomialForm_coe _ _⟩
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (by omega)]
    ring

/-- **The weights of the torus on the differentials** with values in a line bundle on a cover. -/
theorem formAction_eq_smul [IsEmpty κ] (hd : d ≠ 0)
    (hξ : IsTorusField node (OnePoint.map fun z : ℂ => z ^ d) t ξ) (a : ℂ) {k : ℕ}
    {θ : lineForms node (OnePoint.map fun z : ℂ => z ^ d) l}
    (hθ : ∀ z : ℂ, (θ : Bool → atlas ℂ (OnePoint ℂ) → ℂ → ℂ) false
      ⟨chartZero, chartZero_mem_atlas⟩ z = z ^ k) :
    formAction (mdifferentiable_map_pow hd) isEmptyElim hξ a l θ = (a - (k + 1) * (t / d)) • θ := by
  refine sub_eq_zero.1 (Subtype.ext (eq_zero_of_mem_lineForms hd (Subtype.property _)
    fun z hz => ?_))
  have hz' : z ∈ chartZero.target ∩ chartZero.symm ⁻¹'
      (formPoles node (OnePoint.map fun z : ℂ => z ^ d) false)ᶜ := by
    refine ⟨by rw [chartZero_target]; trivial, ?_⟩
    simp [formPoles, branches, framePole]
  have hξ' : ξ ⟨chartZero, chartZero_mem_atlas⟩ =ᶠ[𝓝 z] fun w => t / d * w :=
    (eventually_ne_nhds hz).mono fun w hw => hξ.apply_chartZero hd hw
  rw [Submodule.coe_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    formAction_apply _ _ _ _ _ _ hz', lieDerivative, hξ'.deriv_eq, hξ'.self_of_nhds, funext hθ,
    deriv_pow_field, deriv_const_mul_field, deriv_id'', Submodule.coe_smul, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, hθ, smul_eq_mul]
  simp only [frameWeight, Bool.false_eq_true, if_false, Int.cast_one]
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.succ_sub_one, pow_succ]
    ring

/-- An exponent as a complex number. -/
private theorem natCast_toNat {n : ℤ} (k : Finset.Icc 0 n) : ((k : ℤ).toNat : ℂ) = (k : ℤ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Finset.mem_Icc.1 k.2).1]

/-- **The Euler class of `H¹`** of a line bundle on a cover. -/
theorem det_obstructionAction [IsEmpty κ] (hd : d ≠ 0)
    (hξ : IsTorusField node (OnePoint.map fun z : ℂ => z ^ d) t ξ) (a : ℂ) (l : ℤ) :
    LinearMap.det (obstructionAction (mdifferentiable_map_pow hd) isEmptyElim hξ a l) =
      LinearMap.det (FurtherNotions.EdgeWeights.obstructionAction (t / d) a (l * d)) := by
  obtain ⟨b, hb⟩ := exists_formBasis hd node (-l)
  have hw (k : Finset.Icc 0 (-l * d - 2)) :
      formAction (mdifferentiable_map_pow hd) isEmptyElim hξ (-a) (-l) (b k) =
        -(a + ((k : ℤ) + 1) * (t / d)) • b k := by
    rw [formAction_eq_smul hd hξ (-a) (hb k), natCast_toNat k]
    congr 1
    ring
  rw [FurtherNotions.EdgeWeights.det_obstructionAction,
    FurtherNotions.EdgeWeights.det_eq_prod b.dualBasis _ (fun k => a + ((k : ℤ) + 1) * (t / d))
      fun k => b.ext fun j => ?_,
    Finset.prod_coe_sort (Finset.Icc 0 (-l * d - 2)) fun k : ℤ => a + ((k : ℂ) + 1) * (t / d)]
  · refine Finset.prod_nbij' (fun k => -k - 1) (fun k => -k - 1) (fun k hk => ?_) (fun k hk => ?_)
      (fun k _ => by ring) (fun k _ => by ring) fun k _ => by push_cast; ring
    · rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ioo]
      constructor <;> linarith
    · rw [Finset.mem_Ioo] at hk
      rw [Finset.mem_Icc]
      constructor <;> linarith
  · rw [obstructionAction, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.dualMap_apply, hw,
      map_smul, LinearMap.smul_apply, b.dualBasis_apply_self]
    split_ifs with h
    · simp [h]
    · simp

/-- **The Euler class of the moving part of `H⁰`** of a line bundle on a cover. -/
theorem movingDet_sectionAction [IsEmpty κ] (hd : d ≠ 0)
    (hξ : IsTorusField node (OnePoint.map fun z : ℂ => z ^ d) t ξ) (a : ℂ) (l : ℤ) :
    FurtherNotions.EdgeWeights.movingDet (sectionAction (mdifferentiable_map_pow hd) hξ a l) =
      FurtherNotions.EdgeWeights.movingDet (FurtherNotions.EdgeWeights.globalAction (t / d) a (l * d)) := by
  classical
  obtain ⟨b, hb⟩ := exists_sectionBasis hd node l
  rw [FurtherNotions.EdgeWeights.movingDet_globalAction,
    FurtherNotions.EdgeWeights.movingDet_eq_prod b _ (fun k => a - ((k : ℤ) : ℂ) * (t / d)) fun k => by
      rw [sectionAction_eq_smul hd hξ a (hb k), natCast_toNat k],
    Finset.prod_filter, Finset.prod_filter]
  exact Finset.prod_coe_sort (Finset.Icc 0 (l * d)) fun k : ℤ =>
    if a - (k : ℂ) * (t / d) ≠ 0 then a - k * (t / d) else 1

/-- **The contribution of a cover to the virtual normal bundle** is the Euler class of `H¹(f^* T)`
over that of the moving part of `H⁰(f^* T)`, where `T` is the sum of the line bundles `O(l i)`. -/
theorem coverClass_eq_det [IsEmpty κ] (hd : d ≠ 0)
    (hξ : IsTorusField node (OnePoint.map fun z : ℂ => z ^ d) t ξ) {r : ℕ} (a : Fin r → ℂ)
    (l : Fin r → ℤ) :
    FurtherNotions.coverClass t a l d =
      ∏ i, LinearMap.det
          (obstructionAction (mdifferentiable_map_pow hd) isEmptyElim hξ (a i) (l i)) /
        FurtherNotions.EdgeWeights.movingDet
          (sectionAction (mdifferentiable_map_pow hd) hξ (a i) (l i)) :=
  Finset.prod_congr rfl fun i _ => by
    rw [det_obstructionAction hd, movingDet_sectionAction hd]

end GromovWitten.FixedMaps
