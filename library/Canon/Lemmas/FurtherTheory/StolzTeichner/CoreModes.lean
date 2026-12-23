import Canon.Lemmas.FurtherTheory.StolzTeichner.BoundaryValues
import Canon.Lemmas.FurtherTheory.StolzTeichner.CoreContinuation
import Canon.Lemmas.FurtherTheory.StolzTeichner.CorePairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderPairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.LineCocycles

/-!
# Fourier modes on the core of a collar

The core of a collar over a point consists of closed curves.  Each spinor on it is a multiple of a
spinor without zeros, with a coefficient that is a function on the curves.

## Main results

* `FurtherTheory.Collar.exists_modes`: the spinors with the coefficient `exp (2πint/ℓ)` on one curve
  of length `ℓ` and zero on the others are boundary values of harmonic spinors.
-/

open TopologicalSpace Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory

open CSManifold SuperCylinder

/-- Periodic functions along closed curves that fill a space are a function on this space. -/
theorem exists_eq_comp_curves {X E : Type*} {k : ℕ} {ℓ : Fin k → ℝ} {γ : Fin k → ℝ → X}
    (hℓ : ∀ i, 0 < ℓ i ∧ ∀ t, γ i (t + ℓ i) = γ i t)
    (hγ : BijOn (fun p : Fin k × ℝ => γ p.1 p.2) {p | p.2 ∈ Ico 0 (ℓ p.1)} univ)
    {f : Fin k → ℝ → E} (hf : ∀ i t, f i (t + ℓ i) = f i t) :
    ∃ β : X → E, ∀ i t, β (γ i t) = f i t := by
  choose p hp hp' using fun x => hγ.surjOn (mem_univ x)
  refine ⟨fun x => f (p x).1 (p x).2, fun i t => ?_⟩
  have h : p (γ i t) = (i, toIcoMod (hℓ i).1 0 t) := hγ.injOn (hp _)
    (by simpa using toIcoMod_mem_Ico (hℓ i).1 0 t)
    ((hp' _).trans (Function.Periodic.sub_zsmul_eq (hℓ i).2 (toIcoDiv (hℓ i).1 0 t)).symm)
  simp only [h]
  exact Function.Periodic.sub_zsmul_eq (hf i) (toIcoDiv (hℓ i).1 0 t)

namespace CSManifold

variable {M : CSManifold.{0}} {U V V' : Opens M.space} {a : M.functions U} {b : M.functions V}
  {θ : M.functions V'} {x : M.space} {r s : ℂ}

theorem hasCoefficient_self (hx : x ∈ U) : HasCoefficient a a x 1 := by
  obtain ⟨φ, hφ⟩ := M.exists_value hx
  exact ⟨U, le_rfl, le_rfl, 1, hx, (hφ 1 1).2 (map_one φ), (one_mul _).symm⟩

theorem HasCoefficient.trans (ha : HasCoefficient a b x r) (hb : HasCoefficient b θ x s) :
    HasCoefficient a θ x (r * s) := by
  obtain ⟨W, h, h', f, hx, hf, e⟩ := ha
  obtain ⟨W', k, k', g, hx', hg, e'⟩ := hb
  have hy : x ∈ W ⊓ W' := ⟨hx, hx'⟩
  refine ⟨W ⊓ W', inf_le_left.trans h, inf_le_right.trans k',
    M.restrict inf_le_left f * M.restrict inf_le_right g, hy, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := M.exists_value hy
    have h₁ := hf.restrict (inf_le_left : W ⊓ W' ≤ W) hy
    have h₂ := hg.restrict (inf_le_right : W ⊓ W' ≤ W') hy
    rw [hφ] at h₁ h₂ ⊢
    rw [map_mul, h₁, h₂]
  · have e₁ := congrArg (M.restrict (inf_le_left : W ⊓ W' ≤ W)) e
    have e₂ := congrArg (M.restrict (inf_le_right : W ⊓ W' ≤ W')) e'
    rw [map_mul, M.restrict_restrict, M.restrict_restrict] at e₁ e₂
    rw [e₁, e₂, mul_assoc]

theorem HasCoefficient.symm (h : HasCoefficient b θ x s) (hs : s ≠ 0) :
    HasCoefficient θ b x s⁻¹ := by
  obtain ⟨W, h, h', f, hx, hf, e⟩ := h
  obtain ⟨O, hO, hxO, u, hu⟩ := hf 0 hs.symm
  rw [map_zero, sub_zero] at hu
  refine ⟨O, hO.trans h', hO.trans h, ↑u⁻¹, hxO, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := M.exists_value hxO
    have h₁ := hf.restrict hO hxO
    rw [← hu, hφ] at h₁
    rw [hφ]
    exact eq_inv_of_mul_eq_one_left (by rw [← h₁, ← map_mul, Units.inv_mul, map_one])
  · have e₁ := congrArg (M.restrict hO) e
    rw [map_mul, M.restrict_restrict, M.restrict_restrict, ← hu] at e₁
    rw [e₁, Units.inv_mul_cancel_left]

end CSManifold

variable {S : CSManifold.{0}} (hS : S.IsPoint) {Y : Collar S}

include hS

/-- The coefficients of a spinor in charts at neighbouring points of the core differ by factors. -/
theorem Collar.exists_turn {C : Y.core.space → PlaneChart Y.total}
    (hC : ∀ y, C y ∈ Y.atlas ∧ Y.incl y ∈ (C y).domain) :
    ∃ v : Y.core.space → Y.core.space → Circle,
      (∀ y x, Y.incl x ∈ (C y).domain → ∀ᶠ p in 𝓝 (Y.incl x), ∀ {U : Opens Y.total.space}
        (a : Y.total.functions U) (w : ℂ), HasCoefficient a (C y).coords.θ p w →
          HasCoefficient a (C x).coords.θ p (v y x * w)) ∧
        ∀ y, ∀ᶠ x in 𝓝 y, ∀ᶠ x' in 𝓝 x, v y x' = v y x * v x x' := by
  have h (y x) : ∃ v : Circle, Y.incl x ∈ (C y).domain → ∀ᶠ p in 𝓝 (Y.incl x),
      ∀ {U : Opens Y.total.space} (a : Y.total.functions U) (w : ℂ),
        HasCoefficient a (C y).coords.θ p w → HasCoefficient a (C x).coords.θ p (v * w) := by
    by_cases hx : Y.incl x ∈ (C y).domain
    · obtain ⟨b, v, hv⟩ := PlaneChart.IsometricAt.exists_turn_coefficient hS.1 hS.2.1
        (Y.isometricAt _ (hC y).1 _ (hC x).1 _ hx (hC x).2)
      exact ⟨v, fun _ => hv.mono fun p hp => hp.2⟩
    · exact ⟨1, fun h => (hx h).elim⟩
  choose v hv using h
  have hi (y) : ContinuousAt Y.incl y := Y.incl.toContinuousMap.continuous.continuousAt
  refine ⟨v, hv, fun y => ?_⟩
  filter_upwards [(hi y).eventually ((C y).domain.2.mem_nhds (hC y).2)] with x hx
  filter_upwards [(hi x).eventually ((C y).domain.2.mem_nhds hx),
    (hi x).eventually ((C x).domain.2.mem_nhds (hC x).2), (hi x).eventually (hv y x hx)]
    with x' h₁ h₂ h₃
  have h₀ := hasCoefficient_self (a := (C y).coords.θ) h₁
  have e := EuclideanFamily.coefficient_unique hS (hC x').1 ((hv y x' h₁).self_of_nhds _ _ h₀)
    ((hv x x' h₂).self_of_nhds _ _ (h₃ _ _ h₀))
  rw [mul_one, mul_one, mul_comm] at e
  exact Circle.ext e

/-- Each spinor on the core of a collar over a point is a multiple of a spinor without zeros, and
those with the coefficient `exp (2πint/ℓ)` on one of the closed curves, of length `ℓ`, and zero on
the others are boundary values of harmonic spinors. -/
theorem Collar.exists_modes {k : ℕ} {ℓ : Fin k → ℝ} {γ : Fin k → ℝ → Y.core.space}
    (hγ : ∀ i t, map (γ i) (𝓝 t) = 𝓝 (γ i t)) (hℓ : ∀ i, 0 < ℓ i ∧ ∀ t, γ i (t + ℓ i) = γ i t)
    (hb : BijOn (fun p : Fin k × ℝ => γ p.1 p.2) {p | p.2 ∈ Ico 0 (ℓ p.1)} univ)
    (hc : ∀ i t, ∀ c ∈ Y.atlas, Y.incl (γ i t) ∈ c.domain → ∃ ε v : ℝ, Y.HasSign c (γ i t) ε ∧
      ∀ᶠ r in 𝓝 t, Y.total.HasValue c.coords.z (Y.incl (γ i r)) ↑(v + ε * r)) :
    ∃ (b₀ : Y.core.oddFunctions ⊤) (b : Fin k → ℤ → Y.core.oddFunctions ⊤),
      (∀ y, ∃ c ∈ Y.atlas, Y.incl y ∈ c.domain ∧ ∃ r ≠ 0,
        HasCoefficient b₀.1 (Y.incl.pullback c.domain c.coords.θ) y r) ∧
      (∀ (a : Y.core.oddFunctions ⊤) y, ∃! r, HasCoefficient a.1 b₀.1 y r) ∧
        ∀ i n, b i n ∈ Y.boundaryValues ∧ ∀ j (t : ℝ), HasCoefficient (b i n).1 b₀.1 (γ j t)
          (if j = i then wind (t / ℓ i) ^ n else 0) := by
  choose C hC using fun y => Y.exists_chart (Y.incl y)
  obtain ⟨v, hv, hv'⟩ := exists_turn hS hC
  have hcoc (i t) : ∀ᶠ r in 𝓝 t, ∀ᶠ x in 𝓝 r,
      v (γ i t) (γ i x) = v (γ i t) (γ i r) * v (γ i r) (γ i x) := by
    have h := hv' (γ i t)
    rw [← hγ, eventually_map] at h
    exact h.mono fun r hr => by rwa [← hγ, eventually_map] at hr
  choose h m hh hm using fun i => exists_primitive_of_periodic (hcoc i) (hℓ i).1
    fun t x => by simp only [(hℓ i).2]
  have key (A κ : Fin k → ℂ) (hκ : ∀ i, Complex.exp (κ i * ℓ i) * m i = 1) :
      ∃ b ∈ Y.boundaryValues, ∀ i t, HasCoefficient b.1
        (Y.incl.pullback _ (C (γ i t)).coords.θ) (γ i t) (A i * Complex.exp (κ i * t) * h i t) := by
    obtain ⟨β, hβ⟩ := exists_eq_comp_curves hℓ hb
      (f := fun i t => A i * Complex.exp (κ i * t) * h i t) fun i t => by
        rw [hm, Circle.coe_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
        linear_combination A i * Complex.exp (κ i * t) * h i t * hκ i
    refine (exists_harmonicSpinor hS (β := β) hC fun y => ?_).elim fun U ⟨a, ha, hU, haβ⟩ => ?_
    · obtain ⟨⟨i, t⟩, -, rfl⟩ := hb.surjOn (mem_univ y)
      let c := C (γ i t)
      obtain ⟨hca, hyc⟩ : c ∈ Y.atlas ∧ Y.incl (γ i t) ∈ c.domain := hC (γ i t)
      obtain ⟨ε, r₀, hε, hr⟩ := hc i t c hca hyc
      have hε : (ε : ℂ) * ε = 1 := by rcases hε.1 with rfl | rfl <;> norm_num
      obtain ⟨a, ha, hac⟩ := EuclideanFamily.exists_harmonicSpinor hS hca
        (F := fun w => A i * Complex.exp (κ i * (ε * (conj w - r₀))) * h i t) (by
          simp only [map_mul, ← Complex.exp_conj, map_sub, Complex.conj_conj]
          fun_prop)
      refine ⟨c.domain, a, ha, hyc, ?_⟩
      rw [← hγ, eventually_map]
      have hi : Tendsto (fun r => Y.incl (γ i r)) (𝓝 t) (𝓝 (Y.incl (γ i t))) :=
        Y.incl.toContinuousMap.continuous.continuousAt.tendsto.comp (hγ i t).le
      filter_upwards [hr, hi (c.domain.2.mem_nhds hyc), hh i t] with r hr hrc hhr
      rw [hβ]
      convert (hv _ _ hrc).self_of_nhds a _ (hac _ hrc _ hr) using 1
      rw [hhr, Circle.coe_mul, Complex.conj_ofReal]
      push_cast
      rw [add_sub_cancel_left, ← mul_assoc (ε : ℂ), hε, one_mul]
      ring
    · have hU' (y) : Y.incl y ∈ U := hU ⟨y, rfl⟩
      have ho : (Y.core.functions ⊤).parity (Y.incl.onOpen U hU' a) = -Y.incl.onOpen U hU' a :=
        ((Y.incl.onOpen U hU').map_parity a).symm.trans
          ((congrArg (Y.incl.onOpen U hU').toAlgHom ha.1).trans (map_neg _ _))
      refine ⟨⟨Y.incl.onOpen U hU' a, ho⟩, Submodule.subset_span ⟨U,
        (Bordism.core_refl Y).trans_subset hU, a, ha, isPullback_comp_inclGerm.2 ⟨hU', rfl⟩⟩,
          fun i t => ?_⟩
      rw [← hβ]
      exact ((haβ (γ i t)).pullback Y.incl).restrict (top_le_comap hU') trivial
  have hℓ₀ (i) : (ℓ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hℓ i).1.ne'
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin k → ℂ, ∀ i, Complex.exp (κ i * ℓ i) * m i = 1 :=
    ⟨fun i => -Complex.log (m i) / ℓ i, fun i => by
      rw [div_mul_cancel₀ _ (hℓ₀ i), Complex.exp_neg, Complex.exp_log (m i).coe_ne_zero,
        inv_mul_cancel₀ (m i).coe_ne_zero]⟩
  obtain ⟨b₀, -, hb₀⟩ := key 1 κ hκ
  have hne (i t) : (1 : Fin k → ℂ) i * Complex.exp (κ i * (t : ℝ)) * h i t ≠ 0 :=
    mul_ne_zero (mul_ne_zero one_ne_zero (Complex.exp_ne_zero _)) (h i t).coe_ne_zero
  have key' (i : Fin k) (n : ℤ) := key (Pi.single i 1)
    (κ + Pi.single i (2 * Real.pi * Complex.I * n / ℓ i)) fun j => ?_
  · choose b hb' hb'' using key'
    refine ⟨b₀, b, fun y => ?_, fun a y => ?_, fun i n => ⟨hb' i n, fun j t => ?_⟩⟩
    · obtain ⟨⟨i, t⟩, -, rfl⟩ := hb.surjOn (mem_univ y)
      exact ⟨_, (hC _).1, (hC _).2, _, hne i t, hb₀ i t⟩
    · obtain ⟨⟨i, t⟩, -, rfl⟩ := hb.surjOn (mem_univ y)
      obtain ⟨r, hr⟩ := exists_hasCoefficient hS a (hC (γ i t)).1 (hC (γ i t)).2
      refine ⟨_, hr.trans ((hb₀ i t).symm (hne i t)), fun r' hr' => ?_⟩
      rw [hasCoefficient_unique hS (hC (γ i t)).1 (hC (γ i t)).2 hr (hr'.trans (hb₀ i t)),
        mul_inv_cancel_right₀ (hne i t)]
    · convert (hb'' i n j t).trans ((hb₀ j t).symm (hne j t)) using 1
      rcases eq_or_ne j i with rfl | hji
      · rw [if_pos rfl, Pi.single_eq_same, Pi.one_apply, one_mul, one_mul, mul_inv,
          mul_mul_mul_comm, mul_inv_cancel₀ (h j t).coe_ne_zero, mul_one, ← Complex.exp_neg,
          ← Complex.exp_add, Pi.add_apply, Pi.single_eq_same, wind, ← Complex.exp_int_mul]
        congr 1
        ring
      · rw [if_neg hji, Pi.single_eq_of_ne hji, zero_mul, zero_mul, zero_mul]
  · rcases eq_or_ne j i with rfl | hji
    · rw [Pi.add_apply, Pi.single_eq_same, add_mul, div_mul_cancel₀ _ (hℓ₀ j), Complex.exp_add,
        mul_comm _ (n : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one, hκ]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero, hκ]

end FurtherTheory

end
