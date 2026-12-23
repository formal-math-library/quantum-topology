/-
The sheets of a covering of the product of a circle and a double torus.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.CircleMap
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.CoverSheet
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Coverings of the product of a circle and a double torus

Functions `aᵢ` on the product of the circle and a double torus are in normal form with respect to a
map `c` of the double torus to the circle when `aᵢ` is a power of the coordinate of the circle times
a power of `c` times a square, after a rotation of the circles `S¹ × {x}`.  Then the coordinates of
the two tori lift to the covering on which the functions have square roots.

## Main results

* `FurtherProofs.PropertyP.IsDoubleTorus.exists_isGenusTwoNeck`
-/

open scoped ContDiff Manifold Topology
open Set Function Real

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]

/-- The rotation of the circles `S¹ × {x}` by `σ x`. -/
def circleShear {σ : R → Circle} (hσ : ContMDiff J (𝓡 1) ∞ σ) :
    (Circle × R) ≃ₘ^∞⟮(𝓡 1).prod J, (𝓡 1).prod J⟯ (Circle × R) where
  toFun p := (p.1 * σ p.2, p.2)
  invFun p := (p.1 * (σ p.2)⁻¹, p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := (contMDiff_fst.mul (hσ.comp contMDiff_snd)).prodMk contMDiff_snd
  contMDiff_invFun := (contMDiff_fst.mul (hσ.comp contMDiff_snd).inv).prodMk contMDiff_snd

/-- The coordinates of the product of the circle and a torus with a hole. -/
def productSheet (σ : R → Circle) (p : ℂ → R) (x : ℝ × ℂ) : Circle × R :=
  (Circle.exp (2 * π * x.1) * σ (p x.2), p x.2)

theorem isLocalDiffeomorphAt_productSheet {σ : R → Circle} (hσ : ContMDiff J (𝓡 1) ∞ σ) {p : ℂ → R}
    (hp : IsHoledTorus J p) {x : ℝ × ℂ} (hx : x ∈ sheet) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod J) ∞ (productSheet σ p) x := by
  have h1 := (Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) (c := 2 * π) (by positivity)
    x.1).prodMap (hp.isLocalDiffeomorphAt x.2 hx)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h1.comp ((𝓡 1).prod J) (Circle × R) ((circleShear hσ).isLocalDiffeomorph _)

omit [TopologicalSpace R] [ChartedSpace H R] in
theorem productSheet_eq_iff {σ : R → Circle} {p p' : ℂ → R} {x y : ℝ × ℂ} :
    productSheet σ p x = productSheet σ p' y ↔ (∃ m : ℤ, y.1 = x.1 + m) ∧ p x.2 = p' y.2 := by
  rw [← MappingTorusB.exp_two_pi_mul_eq_iff, productSheet, productSheet, Prod.mk.injEq]
  refine and_congr_left fun h => ?_
  rw [h, mul_left_inj]

theorem IsHoledTorus.productSheet_eq_iff {σ : R → Circle} {p : ℂ → R} (hp : IsHoledTorus J p)
    {x y : ℝ × ℂ} (hx : x ∈ sheet) (hy : y ∈ sheet) :
    productSheet σ p x = productSheet σ p y ↔ ∃ m n k : ℤ, y = x + latticeVector m n k := by
  rw [PropertyP.productSheet_eq_iff, hp.eq_iff _ _ hx hy]
  constructor
  · rintro ⟨⟨b, hb⟩, n, b', h⟩
    exact ⟨b, n, b', Prod.ext hb h⟩
  · rintro ⟨b, n, b', rfl⟩
    exact ⟨⟨b, rfl⟩, n, b', rfl⟩

omit [TopologicalSpace R] [ChartedSpace H R] in
theorem exists_productSheet_eq (σ : R → Circle) {p : ℂ → R} {z : ℂ} {w : Circle × R}
    (h : p z = w.2) : ∃ t : ℝ, productSheet σ p (t, z) = w :=
  ⟨Complex.arg (w.1 * (σ w.2)⁻¹ : Circle) / (2 * π), Prod.ext (by
    rw [productSheet, mul_div_cancel₀ _ (by positivity), Circle.exp_arg, h,
      inv_mul_cancel_right]) h⟩

theorem exp_pi_mul_intCast (n : ℤ) : (Circle.exp (π * n) : ℂ) = (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) := by
  rw [mul_comm, Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rcases Int.even_or_odd n with h | h
  · simp [h.neg_one_zpow]
  · simp [h.neg_one_zpow]

/-- The sign of an angle which grows by an integer. -/
theorem exp_pi_mul_add_intCast (y : ℝ) (n : ℤ) :
    (Circle.exp (π * (y + n)) : ℂ) = (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) * Circle.exp (π * y) := by
  rw [mul_add, Circle.exp_add, Circle.coe_mul, exp_pi_mul_intCast, mul_comm]

section Lift

variable [IsManifold J ∞ R] {σ c : R → Circle} (hσ : ContMDiff J (𝓡 1) ∞ σ) {ι : Type*} [Finite ι]
  {a : RootData ι (Circle × R)} {m k : ι → ℤ} {S : ι → Circle × R → ℂ}
  (hS : ∀ i, Continuous (S i)) (ha : ∀ i ζ x, a.toFun i (ζ * σ x, x) =
    (ζ ^ m i * c x ^ k i : Circle) * S i (ζ, x) ^ 2)

include hσ hS ha

/-- The lift of one sheet. -/
theorem exists_isSheet_productSheet {p : ℂ → R} (hp : IsHoledTorus J p) {θ : ℂ → ℝ}
    (hθ : ContinuousOn θ holedPlane) (hpθ : ∀ z ∈ holedPlane, c (p z) = Circle.exp (2 * π * θ z))
    {l : ℤ} (hθ1 : ∀ z ∈ holedPlane, ∀ m n : ℤ, θ (z + ⟨m, n⟩) = θ z + l * n) :
    ∃ q : ℝ × ℂ → a.Cover, IsSheet ((𝓡 1).prod J)
      ![fun i => (-1 : ℤˣ) ^ m i, 1, fun i => (-1 : ℤˣ) ^ (k i * l)] q ∧
      (∀ x ∈ sheet, a.proj (q x) = productSheet σ p x) ∧ ∀ i, ∀ x ∈ sheet,
        a.root i (q x) = Circle.exp (π * (m i * x.1 + k i * θ x.2)) *
          S i (Circle.exp (2 * π * x.1), p x.2) := by
  refine RootData.exists_isSheet (fun x hx => isLocalDiffeomorphAt_productSheet hσ hp hx)
    (fun x hx y hy => hp.productSheet_eq_iff hx hy) (fun i => ?_) (fun i x hx => ?_)
    (fun i x hx => ?_) (fun i x hx => ?_) fun i x hx => ?_
  · have h1 : ContinuousOn (fun x : ℝ × ℂ => θ x.2) sheet :=
      hθ.comp continuous_snd.continuousOn fun _ hx => hx
    have h2 : ContinuousOn (fun x : ℝ × ℂ => p x.2) sheet :=
      hp.continuousOn.comp continuous_snd.continuousOn fun _ hx => hx
    have h3 : Continuous fun x : ℝ × ℂ => Circle.exp (2 * π * x.1) := by fun_prop
    refine ContinuousOn.mul ?_ ((hS i).comp_continuousOn (h3.continuousOn.prodMk h2))
    exact (continuous_subtype_val.comp Circle.exp.continuous).comp_continuousOn
      (continuousOn_const.mul ((continuousOn_const.mul continuous_fst.continuousOn).add
        (continuousOn_const.mul h1)))
  · rw [productSheet, ha, hpθ _ hx, mul_pow]
    congr 1
    rw [← Circle.coe_pow, ← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add,
      ← Circle.exp_nsmul]
    congr 2
    simp only [nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  · have h1 : (m i : ℝ) * (x + (1, 0)).1 + k i * θ (x + (1, 0)).2 =
        m i * x.1 + k i * θ x.2 + m i := by
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
      ring
    have h2 : Circle.exp (2 * π * (x + (1, 0)).1) = Circle.exp (2 * π * x.1) := by
      rw [Prod.fst_add, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    rw [h1, h2, exp_pi_mul_add_intCast, Prod.snd_add, add_zero, mul_assoc]
    rfl
  · have h1 := hθ1 x.2 hx 1 0
    have h2 := hp.add_eq hx 1 0
    have h3 : (⟨(1 : ℤ), (0 : ℤ)⟩ : ℂ) = 1 := by simp [Complex.ext_iff]
    rw [h3] at h1 h2
    rw [Prod.fst_add, Prod.snd_add, add_zero, h1, h2]
    simp
  · have h1 := hθ1 x.2 hx 0 1
    have h2 := hp.add_eq hx 0 1
    have h3 : (⟨(0 : ℤ), (1 : ℤ)⟩ : ℂ) = Complex.I := by simp [Complex.ext_iff]
    rw [h3] at h1 h2
    have h4 : (m i : ℝ) * x.1 + k i * (θ x.2 + l * (1 : ℤ)) =
        m i * x.1 + k i * θ x.2 + (k i * l : ℤ) := by
      push_cast
      ring
    rw [Prod.fst_add, Prod.snd_add, add_zero, h1, h2, h4, exp_pi_mul_add_intCast, mul_assoc]
    rfl

/-- **The sheets of a covering** of the product of a circle and a double torus. -/
theorem IsDoubleTorus.exists_isGenusTwoNeck {up low : ℂ → R} (h : IsDoubleTorus J up low)
    {α β : ℂ → ℝ} (hc : IsTorusAngle up low c α β) :
    ∃ p q : ℝ × ℂ → a.Cover, IsGenusTwoNeck ((𝓡 1).prod J) ![fun i => (-1 : ℤˣ) ^ m i, 1, 1]
      ![fun i => (-1 : ℤˣ) ^ m i, 1, fun i => (-1 : ℤˣ) ^ k i] p q ∧
      (∀ x ∈ sheet, a.proj (p x) = productSheet σ up x) ∧
      ∀ x ∈ sheet, a.proj (q x) = productSheet σ low x := by
  obtain ⟨p, hp, hp1, hp2⟩ := exists_isSheet_productSheet hσ hS ha h.isHoledTorus_up
    hc.continuousOn_up hc.apply_up (l := 0) fun z hz m n => by simp [hc.up_add z m n hz]
  obtain ⟨q, hq, hq1, hq2⟩ := exists_isSheet_productSheet hσ hS ha h.isHoledTorus_low
    hc.continuousOn_low hc.apply_low (l := 1) fun z hz m n => by simp [hc.low_add z m n hz]
  simp only [mul_zero, mul_one, zpow_zero] at hp hq
  refine ⟨p, q, ⟨hp, hq, fun t z hz => ?_, fun g x y hx hy h1 => ?_, fun w => ?_⟩, hp1, hq1⟩
  · have hz1 : (t, z) ∈ sheet := mem_sheet_of_mem_gluingRing hz t
    have hz2 : (t, ringInversion z) ∈ sheet := mem_sheet_of_mem_gluingRing (ringInversion_mem hz) t
    refine RootData.Cover.ext ?_ fun i => ?_
    · rw [hp1 _ hz1, hq1 _ hz2, productSheet, productSheet, h.up_eq hz]
    · rw [hp2 i _ hz1, hq2 i _ hz2, h.up_eq hz, hc.eq_ringInversion z hz]
  · have h2 := congrArg a.proj h1
    rw [RootData.proj_smul, hp1 x hx, hq1 y hy, productSheet_eq_iff, h.eq_iff _ _ hx hy] at h2
    obtain ⟨⟨b, hb⟩, w, hw, n, n', l, l', h3, h4⟩ := h2
    refine ⟨x.1, w, hw, 0, n, n', b, l, l', Prod.ext ?_ h3, Prod.ext hb h4⟩
    simp [latticeVector]
  · obtain ⟨z, hz, h1⟩ := h.exists_eq (a.proj w).2
    rcases h1 with h1 | h1
    · obtain ⟨t, ht⟩ := exists_productSheet_eq σ h1
      obtain ⟨g, hg⟩ := RootData.proj_eq_iff.1 ((hp1 (t, z) hz).trans ht)
      exact ⟨g, (t, z), hz, Or.inl hg⟩
    · obtain ⟨t, ht⟩ := exists_productSheet_eq σ h1
      obtain ⟨g, hg⟩ := RootData.proj_eq_iff.1 ((hq1 (t, z) hz).trans ht)
      exact ⟨g, (t, z), hz, Or.inr hg⟩

end Lift

end FurtherProofs.PropertyP
