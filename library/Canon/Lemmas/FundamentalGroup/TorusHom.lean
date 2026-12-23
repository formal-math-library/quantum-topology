/-
Homomorphisms out of a fundamental group under a change of base point, and the homomorphisms
out of the fundamental group of the torus.
-/
import Canon.Lemmas.FundamentalGroup.OuterAut
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Homomorphisms out of a fundamental group and the base point

Two changes of base point along paths with the same end points differ by an inner automorphism,
so a homomorphism out of `π₁(X, y)`, read at `x` along two paths from `x` to `y`, gives two
conjugate homomorphisms out of `π₁(X, x)`.

For the torus `Circle × Circle`, a commuting pair `u`, `v` of a group `G` gives at every base
point `p` the homomorphism `FundamentalGroup.torusHom u v h p : π₁(T², p) → G` sending the class
with winding numbers `(m, n)` to `u ^ m * v ^ n`.  These homomorphisms are compatible with every
change of base point, every homomorphism `π₁(T², p) → G` is of this form, and two of them are
conjugate exactly when the two pairs are conjugate by one element of `G`.
-/

open unitInterval

namespace FundamentalGroup

section BasePoint

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- Two changes of base point along paths `p`, `q` from `x` to `y` differ by the inner
automorphism of `π₁(X, y)` given by the class of the loop `p⁻¹ · q`. -/
theorem fundamentalGroupMulEquivOfPath_eq_conj {x y : X} (p q : Path x y)
    (f : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath q f =
      MulAut.conj (fromPath (Path.Homotopic.Quotient.mk (p.symm.trans q)))
        (fundamentalGroupMulEquivOfPath p f) := by
  rw [← fundamentalGroupMulEquivOfPath_loop, fundamentalGroupMulEquivOfPath_trans,
    fundamentalGroupMulEquivOfPath_symm_apply]

/-- A homomorphism `ψ` out of `π₁(X, y)`, read at `x` along two paths from `x` to `y`, gives
conjugate homomorphisms out of `π₁(X, x)`. -/
theorem exists_forall_apply_mulEquivOfPath_eq_conj {x y : X} (p q : Path x y)
    (ψ : FundamentalGroup X y →* G) :
    ∃ g : G, ∀ a, ψ (fundamentalGroupMulEquivOfPath q a) =
      g * ψ (fundamentalGroupMulEquivOfPath p a) * g⁻¹ :=
  ⟨ψ (fromPath (Path.Homotopic.Quotient.mk (p.symm.trans q))), fun a => by
    rw [fundamentalGroupMulEquivOfPath_eq_conj p q, MulAut.conj_apply, map_mul, map_mul, map_inv]⟩

/-- A homomorphism `ψ` out of `π₁(X, x)`, composed with the change of base point along a loop
at `x`, is the conjugate of `ψ` by the image of the class of the loop. -/
theorem apply_mulEquivOfPath_loop {x : X} (l : Path x x) (ψ : FundamentalGroup X x →* G)
    (a : FundamentalGroup X x) :
    ψ (fundamentalGroupMulEquivOfPath l a) =
      ψ (fromPath (Path.Homotopic.Quotient.mk l)) * ψ a *
        (ψ (fromPath (Path.Homotopic.Quotient.mk l)))⁻¹ := by
  rw [fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul, map_mul, map_inv]

end BasePoint

section Torus

variable {G : Type*} [Group G]

/-- The homomorphism `π₁(T², p) → G` of a commuting pair `u`, `v`: it sends the class with
winding numbers `(m, n)` to `u ^ m * v ^ n`. -/
noncomputable def torusHom (u v : G) (h : Commute u v) (p : Circle × Circle) :
    FundamentalGroup (Circle × Circle) p →* G :=
  ((zpowersHom G u).noncommCoprod (zpowersHom G v) fun m n => by
    simpa only [zpowersHom_apply] using h.zpow_zpow _ _).comp (torusEquiv p.1 p.2).toMonoidHom

/-- The value of `torusHom` on a class in terms of its winding numbers. -/
theorem torusHom_apply (u v : G) (h : Commute u v) (p : Circle × Circle)
    (α : FundamentalGroup (Circle × Circle) p) :
    torusHom u v h p α =
      u ^ (torusEquiv p.1 p.2 α).1.toAdd * v ^ (torusEquiv p.1 p.2 α).2.toAdd :=
  rfl

/-- The homomorphisms `torusHom u v h p` at the various base points `p` correspond to each other
under every change of base point. -/
theorem torusHom_mulEquivOfPath (u v : G) (h : Commute u v) {p q : Circle × Circle}
    (γ : Path p q) (α : FundamentalGroup (Circle × Circle) p) :
    torusHom u v h q (fundamentalGroupMulEquivOfPath γ α) = torusHom u v h p α := by
  rw [torusHom_apply, torusHom_apply]
  have h' := torusEquiv_mulEquivOfPath (z := p.1) (w := p.2) (z' := q.1) (w' := q.2) γ α
  rw [h']

/-- On the loop `t ↦ (exp (a + 2πmt), exp (b + 2πnt))`, winding `m` times around the first
factor and `n` times around the second, `torusHom u v h` takes the value `u ^ m * v ^ n`. -/
theorem torusHom_torusLoop (u v : G) (h : Commute u v) (a b : ℝ) (m n : ℤ) :
    torusHom u v h (Circle.exp a, Circle.exp b)
      (fromPath (Path.Homotopic.Quotient.mk (torusLoop a b m n))) = u ^ m * v ^ n := by
  rw [torusHom_apply, torusEquiv_torusLoop]
  rfl

/-- The value of `torusHom u v h p` on the class with winding numbers `(m, n)`. -/
theorem torusHom_symm_apply (u v : G) (h : Commute u v) (p : Circle × Circle) (m n : ℤ) :
    torusHom u v h p ((torusEquiv p.1 p.2).symm (Multiplicative.ofAdd m, Multiplicative.ofAdd n)) =
      u ^ m * v ^ n := by
  rw [torusHom_apply, MulEquiv.apply_symm_apply]
  rfl

/-- Every homomorphism `π₁(T², p) → G` is the homomorphism of a commuting pair. -/
theorem exists_eq_torusHom (p : Circle × Circle) (ρ : FundamentalGroup (Circle × Circle) p →* G) :
    ∃ (u v : G) (h : Commute u v), ρ = torusHom u v h p := by
  let e := torusEquiv p.1 p.2
  have hc : Commute (ρ (e.symm (Multiplicative.ofAdd 1, 1)))
      (ρ (e.symm (1, Multiplicative.ofAdd 1))) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← map_mul, ← map_mul, Prod.mk_mul_mk,
      Prod.mk_mul_mk, mul_one, one_mul]
  refine ⟨_, _, hc, MonoidHom.ext fun α => ?_⟩
  have hα : α = e.symm (Multiplicative.ofAdd 1, 1) ^ (e α).1.toAdd *
      e.symm (1, Multiplicative.ofAdd 1) ^ (e α).2.toAdd := by
    apply e.injective
    rw [map_mul, map_zpow, map_zpow, e.apply_symm_apply, e.apply_symm_apply, Prod.pow_mk,
      Prod.pow_mk, Prod.mk_mul_mk, one_zpow, one_zpow, mul_one, one_mul, ← ofAdd_zsmul,
      ← ofAdd_zsmul]
    simp only [smul_eq_mul, mul_one, ofAdd_toAdd]
  rw [torusHom_apply]
  conv_lhs => rw [hα]
  rw [map_mul, map_zpow, map_zpow]

/-- The pair is determined by the homomorphism. -/
theorem torusHom_eq_torusHom_iff {u v u' v' : G} (h : Commute u v) (h' : Commute u' v')
    (p : Circle × Circle) : torusHom u v h p = torusHom u' v' h' p ↔ u = u' ∧ v = v' := by
  refine ⟨fun hh => ⟨?_, ?_⟩, ?_⟩
  · simpa only [torusHom_symm_apply, zpow_one, zpow_zero, mul_one] using
      DFunLike.congr_fun hh
        ((torusEquiv p.1 p.2).symm (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0))
  · simpa only [torusHom_symm_apply, zpow_one, zpow_zero, one_mul] using
      DFunLike.congr_fun hh
        ((torusEquiv p.1 p.2).symm (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1))
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Two homomorphisms of commuting pairs are conjugate exactly when the pairs are conjugate by
one element of `G`. -/
theorem exists_torusHom_eq_conj_iff {u v u' v' : G} (h : Commute u v) (h' : Commute u' v')
    (p : Circle × Circle) :
    (∃ g : G, ∀ α, torusHom u' v' h' p α = g * torusHom u v h p α * g⁻¹) ↔
      ∃ g : G, u' = g * u * g⁻¹ ∧ v' = g * v * g⁻¹ := by
  refine exists_congr fun g => ⟨fun hh => ⟨?_, ?_⟩, ?_⟩
  · simpa only [torusHom_symm_apply, zpow_one, zpow_zero, mul_one] using
      hh ((torusEquiv p.1 p.2).symm (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0))
  · simpa only [torusHom_symm_apply, zpow_one, zpow_zero, one_mul] using
      hh ((torusEquiv p.1 p.2).symm (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1))
  · rintro ⟨rfl, rfl⟩ α
    rw [torusHom_apply, torusHom_apply, conj_zpow, conj_zpow, conj_mul]

/-- The torus `Circle × Circle` is path connected. -/
theorem pathConnectedSpace_torus : PathConnectedSpace (Circle × Circle) := by
  have : PathConnectedSpace Circle := by
    have : Fact (1 < Module.finrank ℝ ℂ) := ⟨by rw [Complex.finrank_real_complex]; norm_num⟩
    exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) zero_le_one)
  infer_instance

end Torus

end FundamentalGroup
