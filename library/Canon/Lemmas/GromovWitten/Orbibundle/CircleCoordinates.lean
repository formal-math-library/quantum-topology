/-
Coordinates for linear actions of the multiplicative group on orbibundles.
-/
import Canon.Lemmas.GromovWitten.BranchMap.CentredPowerSum
import Canon.Lemmas.GromovWitten.Orbibundle.Extension
import Canon.Lemmas.GromovWitten.Orbibundle.Unweighted
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Coordinates for linear actions

Let the multiplicative group act by linear maps on the fibres of an orbibundle over a compact space,
and let the unit circle fix only the zero vectors.  Then there are finitely many functions on the
vectors on which the circle acts by positive powers, and which are all zero on the zero vectors
alone: the Fourier components of functions that separate the vectors over a point.

## Main results

* `GromovWitten.Orbibundle.exists_homogeneous_ne`: homogeneous functions separate the vectors.
* `GromovWitten.Orbibundle.LinearAction.exists_circle_coordinates`: the functions.
-/

open Set Topology MeasureTheory StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

/-- Sums of powers of linear forms separate the orbits of a finite group. -/
theorem exists_sum_pow_ne {v : ℕ} {G : Type*} [Group G] [Fintype G]
    (r : G →* ((Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ))) {y z : Fin v → ℂ} (h : ∀ γ, r γ y ≠ z) :
    ∃ (l : (Fin v → ℂ) →ₗ[ℂ] ℂ) (m : ℕ), 0 < m ∧ ∑ γ, l (r γ y) ^ m ≠ ∑ γ, l (r γ z) ^ m := by
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun γ => r γ y - z)
    fun γ => sub_ne_zero.2 (h γ)
  refine ⟨l, by_contra fun h1 => ?_⟩
  push Not at h1
  have h2 := eq_of_powerSum_eq (B := Finset.univ.val.map fun γ => l (r γ y))
    (B' := Finset.univ.val.map fun γ => l (r γ z)) (by rw [Multiset.card_map, Multiset.card_map])
    fun m hm _ => by
      rw [powerSum_apply, powerSum_apply, Multiset.map_map, Multiset.map_map]
      exact h1 m hm
  have h3 : l z ∈ Finset.univ.val.map fun γ => l (r γ y) := by
    rw [h2]
    exact Multiset.mem_map.2 ⟨1, Finset.mem_univ _, by rw [map_one]; rfl⟩
  obtain ⟨γ, -, hγ⟩ := Multiset.mem_map.1 h3
  exact hl γ (by rw [map_sub, hγ, sub_self])

namespace Orbibundle

/-- The point of the unit circle with a given angle, as a scalar. -/
def angleUnit : C(UnitAddCircle, ℂˣ) :=
  ⟨fun θ => Circle.toUnits (AddCircle.toCircle θ), Units.isEmbedding_val₀.continuous_iff.2
    (continuous_subtype_val.comp AddCircle.continuous_toCircle)⟩

/-- Sums of angles go to products. -/
theorem angleUnit_add (θ η : UnitAddCircle) : angleUnit (θ + η) = angleUnit θ * angleUnit η :=
  (congrArg Circle.toUnits (AddCircle.toCircle_add θ η)).trans (map_mul _ _ _)

/-- The powers are the functions of the Fourier series. -/
theorem coe_angleUnit_zpow (θ : UnitAddCircle) (n : ℤ) :
    ((angleUnit θ : ℂˣ) : ℂ) ^ n = fourier n θ := by
  rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]
  rfl

/-- Every point of the unit circle has an angle. -/
theorem exists_angleUnit_eq {z : ℂˣ} (hz : ‖(z : ℂ)‖ = 1) : ∃ θ, angleUnit θ = z := by
  obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle one_ne_zero).surjective
    (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Circle)
  rw [AddCircle.homeomorphCircle_apply] at hθ
  exact ⟨θ, Units.ext (congrArg Subtype.val hθ)⟩

/-- A continuous function on the circle with only one Fourier coefficient is constant. -/
theorem eq_of_fourierCoeff_eq_zero {f : C(UnitAddCircle, ℂ)}
    (h : ∀ n : ℤ, n ≠ 0 → fourierCoeff f n = 0) (θ η : UnitAddCircle) : f θ = f η := by
  have hs : Summable (fourierCoeff f) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => h n (by simpa using hn)
  have h1 : ∀ θ, f θ = fourierCoeff f 0 := fun θ => by
    refine (has_pointwise_sum_fourier_series_of_summable hs θ).unique ?_
    have h2 := hasSum_single (f := fun n => fourierCoeff f n • fourier n θ) 0 fun n hn => by
      rw [h n hn, zero_smul]
    rwa [fourier_zero, smul_eq_mul, mul_one] at h2
  rw [h1, h1 η]

variable {D v : ℕ} {B : Type} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {E : Orbibundle chart fun _ : Fin v => 1}

/-- The component of a function on which the unit circle acts by the `n`-th power. -/
def circleComponent (ρ : E.LinearAction) (n : ℤ) (F : C(E.Total, ℂ)) : C(E.Total, ℂ) :=
  ⟨fun x => fourierCoeff (fun θ => F (ρ.act (angleUnit θ) x)) n, by
    refine continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ
      (Continuous.continuousOn ?_) fun _ _ _ h => (h (mem_univ _)).elim)
    exact ((map_continuous (fourier (-n))).comp continuous_snd).smul (F.continuous.comp
      (ρ.continuous_act.comp ((angleUnit.continuous.comp continuous_snd).prodMk continuous_fst)))⟩

/-- The unit circle acts on the component by the `n`-th power. -/
theorem circleComponent_act (ρ : E.LinearAction) (n : ℤ) (F : C(E.Total, ℂ)) {z : ℂˣ}
    (hz : ‖(z : ℂ)‖ = 1) (x : E.Total) :
    circleComponent ρ n F (ρ.act z x) = (z : ℂ) ^ n * circleComponent ρ n F x := by
  obtain ⟨η, rfl⟩ := exists_angleUnit_eq hz
  refine Eq.trans (integral_congr_ae (.of_forall fun θ => ?_)) ((integral_add_right_eq_self
    (fun θ => (angleUnit η : ℂ) ^ n * (fourier (-n) θ • F (ρ.act (angleUnit θ) x))) η).trans
      (integral_const_mul _ _))
  simp only [angleUnit_add, ρ.mul_act, ← coe_angleUnit_zpow, smul_eq_mul, Units.val_mul, mul_zpow,
    zpow_neg]
  have h : (angleUnit η : ℂ) ^ n ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
  field_simp

variable [CompactSpace B] [T2Space B]

/-- **Homogeneous functions separate the vectors** over a point. -/
theorem exists_homogeneous_ne (E : Orbibundle chart fun _ : Fin v => 1) {b : B} {x x' : E.Total}
    (hb : E.proj x = b) (hb' : E.proj x' = b) (hx : x ≠ x') : ∃ (m : ℕ) (F : C(E.Total, ℂ)),
      (∀ t x, F (E.scale t x) = t ^ m * F x) ∧ F x ≠ F x' := by
  set e := E.chartAt b with he
  let _ : Fintype (chart b).G := Fintype.ofFinite _
  have h0 := e.zero_mem
  have hex : ∀ z, E.proj z = b → ∃ y, e.toFun (0, y) = z := fun z hz => by
    subst hz
    exact E.exists_eq z
  obtain ⟨y, rfl⟩ := hex x hb
  obtain ⟨y', rfl⟩ := hex x' hb'
  obtain ⟨l, m, hm, hl⟩ := exists_sum_pow_ne e.rep (y := y) (z := y') fun γ hγ =>
    hx ((e.eq_iff 0 h0 0 h0 _ _).2 ⟨γ, map_zero _, hγ⟩)
  -- the sum of powers on the vectors over the point
  let p : (Fin v → ℂ) → ℂ := fun y => ∑ γ, l (e.rep γ y) ^ m
  have hp : ∀ γ y, p (e.rep γ y) = p y := fun γ y => by
    refine (Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun δ => ?_)
    rw [Equiv.coe_mulRight, map_mul]
    rfl
  have hpc : Continuous p := by
    have := LinearMap.continuous_of_finiteDimensional l
    fun_prop
  classical
  let f : E.Total → ℂ := fun x => if h : ∃ y, e.toFun (0, y) = x then p h.choose else 0
  have hf : ∀ y, f (e.toFun (0, y)) = p y := fun y => by
    have h : ∃ y', e.toFun (0, y') = e.toFun (0, y) := ⟨y, rfl⟩
    obtain ⟨γ, -, hγ⟩ := (e.eq_iff 0 h0 0 h0 _ _).1 h.choose_spec
    exact (dif_pos h).trans ((hp γ _).symm.trans (congrArg p hγ))
  obtain ⟨F, hF, hFs⟩ := E.exists_extension_of_pos (Z := E.proj ⁻¹' {b}) (m := m) (f := f)
    (isClosed_singleton.preimage E.proj.continuous) (fun x hx t => (E.proj_scale t x).trans hx) hm
    (fun x hx W hW => by
      obtain ⟨y, rfl⟩ := hex x hx
      rw [hf] at hW
      have hO : IsOpen (e.source ×ˢ (p ⁻¹' interior W)) :=
        e.isOpen_source.prod (isOpen_interior.preimage hpc)
      refine Filter.mem_map.2 (mem_nhdsWithin.2 ⟨_, e.isOpen_image _ (prod_mono_right
        (subset_univ _)) hO, ⟨_, ⟨h0, mem_interior_iff_mem_nhds.2 hW⟩, rfl⟩, ?_⟩)
      rintro _ ⟨⟨⟨u, y'⟩, ⟨hu, hy'⟩, rfl⟩, hx'⟩
      obtain ⟨γ, hγ⟩ := ((chart b).eq_iff u (e.source_subset hu) 0 (chart b).zero_mem).1
        ((e.proj_apply u hu y').symm.trans (hx'.trans (E.apply_zero b).symm))
      obtain rfl : u = 0 := ((chart b).act γ).map_eq_zero_iff.1 hγ
      exact mem_preimage.2 (mem_of_eq_of_mem (hf y') (interior_subset (s := W) hy')))
    fun x hx t => by
      obtain ⟨y, rfl⟩ := hex x hx
      rw [E.scale_apply b 0 h0, hf, hf, show weightScale (fun _ => 1) t y = t • y from
        funext fun i => by rw [weightScale, pow_one]; rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => by rw [map_smul, map_smul, smul_eq_mul, mul_pow]
  exact ⟨m, F, hFs, by rwa [hF hb, hF hb', hf, hf]⟩

/-- **A function on which the unit circle acts by a positive power**, with a value other than zero
at a given vector that the circle moves. -/
theorem exists_circle_function (ρ : E.LinearAction)
    (hρ : ∀ t s x, ρ.act t (E.scale s x) = E.scale s (ρ.act t x)) {x : E.Total} {z : ℂˣ}
    (hz : ‖(z : ℂ)‖ = 1) (hx : ρ.act z x ≠ x) : ∃ (k : ℕ) (G : C(E.Total, ℂ)), 0 < k ∧
      (∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → ∀ y, G (ρ.act z y) = z ^ k * G y) ∧
        (∀ s y, G y = 0 → G (E.scale s y) = 0) ∧ G x ≠ 0 := by
  obtain ⟨m, F, hF, hne⟩ := E.exists_homogeneous_ne (ρ.proj_act z x) rfl hx
  obtain ⟨η, rfl⟩ := exists_angleUnit_eq hz
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℤ, n ≠ 0 ∧ circleComponent ρ n F x ≠ 0 := by
    by_contra! h
    refine hne ((eq_of_fourierCoeff_eq_zero (f := ⟨fun θ => F (ρ.act (angleUnit θ) x),
      F.continuous.comp (ρ.continuous_act.comp (angleUnit.continuous.prodMk continuous_const))⟩)
        (fun n hn => h n hn) η 0).trans (congrArg F ?_))
    have h0 : angleUnit 0 = 1 :=
      (congrArg Circle.toUnits AddCircle.toCircle_zero).trans (map_one _)
    rw [h0, ρ.one_act]
  have hs : ∀ s y, circleComponent ρ n F y = 0 → circleComponent ρ n F (E.scale s y) = 0 :=
    fun s y h => by
      refine Eq.trans ((congrArg (fun f => fourierCoeff f n) (funext fun θ => ?_)).trans
        (fourierCoeff.const_mul _ _ _)) ((congrArg (s ^ m * ·) h).trans (mul_zero _))
      rw [hρ, hF]
  rcases lt_or_gt_of_ne hn with hn0 | hn0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨n.natAbs, by omega⟩
    refine ⟨k, ⟨fun y => star (circleComponent ρ (-k) F y), by fun_prop⟩, by omega,
      fun z hz y => ?_, fun s y h => star_eq_zero.2 (hs s y (star_eq_zero.1 h)),
      star_ne_zero.2 hn'⟩
    refine (congrArg star (circleComponent_act ρ (-k) F hz y)).trans ?_
    rw [star_mul', zpow_neg, ← inv_zpow, Complex.inv_eq_conj hz, zpow_natCast, star_pow]
    exact congrArg (fun a => a ^ k * _) (Complex.conj_conj _)
  · lift n to ℕ using hn0.le
    exact ⟨n, circleComponent ρ n F, Int.natCast_pos.1 hn0, fun z hz y => by
      rw [circleComponent_act ρ n F hz, zpow_natCast], hs, hn'⟩

/-- **Coordinates for a linear action**: if the unit circle fixes only the zero vectors, then there
is a map on the coordinates of which it acts with weights, and which is zero on the zero vectors
alone. -/
theorem LinearAction.exists_circle_coordinates {w : Fin v → ℕ} {E : Orbibundle chart w}
    (ρ : E.LinearAction)
    (h : ∀ x, (∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ρ.act t x = x) → x ∈ range E.zero) :
    ∃ (N : ℕ) (k : Fin N → ℕ) (H : C(E.Total, Fin N → ℂ)), v ≤ N ∧ (∀ i, 0 < k i) ∧
      (∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → ∀ x, H (ρ.act z x) = weightScale k z (H x)) ∧
        ∀ x, H x = 0 → x ∈ range E.zero := by
  obtain ⟨g, hg, hg0, -, hgp⟩ := E.unweighted.exists_bump
  have hex : ∀ x : {x : E.Total // x ∉ range E.zero}, ∃ (k : ℕ) (G : C(E.Total, ℂ)), 0 < k ∧
      (∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → ∀ y, G (ρ.act z y) = z ^ k * G y) ∧
        (∀ s y, G y = 0 → G (E.unweighted.scale s y) = 0) ∧ G x ≠ 0 := fun x => by
    obtain ⟨z, hz, hx⟩ : ∃ z : ℂˣ, ‖(z : ℂ)‖ = 1 ∧ ρ.act z x ≠ x := by
      by_contra! h1
      exact x.2 (h x h1)
    exact exists_circle_function ρ.unweighted ρ.act_unweighted_scale hz hx
  choose k G hk hG hs hne using hex
  obtain ⟨t, ht⟩ := hg.isCompact.elim_finite_subcover (fun x => {y | G x y ≠ 0})
    (fun x => isOpen_ne_fun (G x).continuous continuous_const)
    fun y hy => mem_iUnion.2 ⟨⟨y, fun h0 => disjoint_left.1 hg0 hy h0⟩, hne _⟩
  let e (i : Fin t.card) : {x : E.Total // x ∉ range E.zero} := t.equivFin.symm i
  refine ⟨v + t.card, Fin.append (fun _ => 1) fun i => k (e i),
    .pi (Fin.append (fun _ => 0) fun i => G (e i)), Nat.le_add_right _ _, fun i => ?_,
    fun z hz x => funext fun i => ?_, fun x hx => by_contra fun hx0 => ?_⟩
  · induction i using Fin.addCases <;> simp [hk]
  · induction i using Fin.addCases <;> simp [weightScale, hG, hz]
  · obtain ⟨s, hs0⟩ := hgp x hx0
    obtain ⟨y, hy, hne⟩ := mem_iUnion₂.1 (ht (subset_tsupport _ hs0.ne'))
    have h1 := congrFun hx (Fin.natAdd v (t.equivFin ⟨y, hy⟩))
    refine hne (hs y s x ?_)
    simpa [e] using h1

end Orbibundle

end GromovWitten
