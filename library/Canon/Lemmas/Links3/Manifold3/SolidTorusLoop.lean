/-
Loops of the boundary torus of a fibred solid torus.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.WindingAnnulus
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# Loops of the boundary torus of the solid torus

* `Published3.solidTorusLoop a b`: the loop `z ↦ (z ^ a, z ^ b)` of the boundary torus of the solid
  torus `D² × S¹`.
* `Published3.injective_solidTorusLoop`: it is simple if `a` and `b` are coprime.
* `Published3.image_range_solidTorusLoop_mem_classes`: for `k ≠ 0` the loop `z ↦ (z ^ kp, z ^ kq)`
  runs along a fibre of the fibred solid torus of type `(p, q)`.
* `Published3.exists_seifertFibration_solidTorus`: the fibred solid tori are Seifert fibred.
-/

namespace Published3

open Set Metric Manifold3

/-- The loop `z ↦ (z ^ a, z ^ b)` of the boundary torus of the solid torus `D² × S¹`. -/
noncomputable def solidTorusLoop (a b : ℤ) :
    C(Circle, TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle)) where
  toFun z := ⟨(⟨(z ^ a : Circle), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩, z ^ b), by
    rw [TopManifold.boundary_solidTorus]
    exact Circle.norm_coe _⟩
  continuous_toFun := by
    have h : ∀ n : ℤ, Continuous fun z : Circle => z ^ n := fun n => continuous_zpow n
    exact (((continuous_subtype_val.comp (h a)).subtype_mk _).prodMk (h b)).subtype_mk _

/-- The loop `z ↦ (z ^ p, z ^ q)` is simple if `p` and `q` are coprime. -/
theorem injective_solidTorusLoop {p q : ℤ} (hpq : IsCoprime p q) :
    Function.Injective (solidTorusLoop p q) := fun z z' h => by
  obtain ⟨m, n, hmn⟩ := hpq
  have h0 := congrArg Subtype.val h
  have h1 : z ^ p = z' ^ p := Circle.ext
    (congrArg (fun w : closedBall (0 : ℂ) 1 => (w : ℂ)) (congrArg Prod.fst h0))
  have h2 : z ^ q = z' ^ q := congrArg Prod.snd h0
  rw [← zpow_one z, ← zpow_one z', ← hmn, zpow_add, zpow_add, mul_comm m, mul_comm n, zpow_mul,
    zpow_mul, zpow_mul, zpow_mul, h1, h2]

/-- Every point of the circle is a `k`-th power, for `k ≠ 0`. -/
theorem exists_zpow_eq {k : ℤ} (hk : k ≠ 0) (θ : Circle) : ∃ z : Circle, z ^ k = θ := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
  refine ⟨Circle.exp (t / k), ?_⟩
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hk)]

/-- For `k ≠ 0` the loop `z ↦ (z ^ kp, z ^ kq)` runs along a fibre of the fibred solid torus of type
`(p, q)`. -/
theorem image_range_solidTorusLoop_mem_classes (p q : ℤ) {k : ℤ} (hk : k ≠ 0) :
    Subtype.val '' range (solidTorusLoop (k * p) (k * q)) ∈ (fibredSolidTorus p q).classes := by
  refine ⟨(⟨1, by simp⟩, 1), ?_⟩
  ext x
  constructor
  · rintro ⟨-, ⟨z, rfl⟩, rfl⟩
    refine ⟨(z ^ k)⁻¹, ?_, ?_⟩
    · change (1 : ℂ) = (((z ^ k)⁻¹ ^ p : Circle) : ℂ) * ((z ^ (k * p) : Circle) : ℂ)
      rw [← Circle.coe_mul, inv_zpow, zpow_mul, inv_mul_cancel, Circle.coe_one]
    · change 1 = (z ^ k)⁻¹ ^ q * z ^ (k * q)
      rw [inv_zpow, zpow_mul, inv_mul_cancel]
  · rintro ⟨θ, h1, h2⟩
    obtain ⟨z, hz⟩ := exists_zpow_eq hk θ⁻¹
    have h3 : (1 : ℂ) = (θ ^ p : Circle) * (x.1 : ℂ) := h1
    refine ⟨_, ⟨z, rfl⟩, Prod.ext (Subtype.ext ?_) ?_⟩
    · change ((z ^ (k * p) : Circle) : ℂ) = x.1
      rw [zpow_mul, hz, ← mul_one ((θ⁻¹ ^ p : Circle) : ℂ), h3, ← mul_assoc, ← Circle.coe_mul,
        inv_zpow, inv_mul_cancel, Circle.coe_one, one_mul]
    · change z ^ (k * q) = x.2
      rw [zpow_mul, hz, inv_zpow, inv_eq_iff_mul_eq_one, ← h2]

/-- The fibred solid torus of type `(p, q)`, with `p` and `q` coprime and `q ≠ 0`, is Seifert
fibred by its fibres. -/
theorem exists_seifertFibration_solidTorus {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    ∃ S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle), S.fibres = fibredSolidTorus p q :=
  ⟨SeifertFibration.ofLocalModels FurtherTheory.isOrientableManifold_discCircle
    (fibredSolidTorus p q) fun _ => ⟨univ, p, q, Homeomorph.Set.univ _, Filter.univ_mem,
      fun _ _ _ _ => mem_univ _, hpq, hq, fun _ _ => Iff.rfl⟩, rfl⟩

end Published3
