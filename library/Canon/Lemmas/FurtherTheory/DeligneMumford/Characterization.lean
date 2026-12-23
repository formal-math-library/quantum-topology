/-
Deligne–Mumford intersection data and the intersection theory of the spaces of stable curves.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.Data
import Canon.Lemmas.FurtherTheory.DeligneMumford.Uniqueness

/-!
# Deligne–Mumford data are those of the spaces of stable curves

Intersection data are Deligne–Mumford data exactly if they are isomorphic to the spaces of stable
curves with their maps, integrals and cotangent line classes.

## Main results

* `ModuliIntersectionData.isDeligneMumford_iff_exists_equiv`
-/

open FurtherTheory

open StableNodalCurve (Moduli)

namespace ModuliIntersectionData

/-- **There is exactly one system of Deligne–Mumford data, up to isomorphism**: the spaces of stable
curves. Under homeomorphisms with these, relabelling and gluing do so to curves, the forgetful map
is stabilisation, the integrals are those over the orbifolds and over their products, and the `ψ_i`
are the cotangent line classes. -/
theorem isDeligneMumford_iff_exists_equiv (M : ModuliIntersectionData.{1}) :
    M.IsDeligneMumford ↔ ∃ e : ∀ g n, M.space g n ≃ₜ Moduli g n,
      (∀ {g n : ℕ} (σ : Equiv.Perm (Fin n)) x,
        e g n (M.relabel σ x) = DeligneMumford.relabel σ (e g n x)) ∧
      (∀ {g₁ n₁ g₂ n₂ g n : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) x y,
        e g n (M.glueSep h h' (x, y)) =
          DeligneMumford.glueSep h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y)) ∧
      (∀ {g g' n : ℕ} (h : g' + 1 = g) x,
        e g n (M.glueNonsep h x) = DeligneMumford.glueNonsep h (e g' (n + 2) x)) ∧
      (∀ {g n : ℕ} (Γ : StableGraph g n) x,
        e g n (M.glueGraph Γ x) = DeligneMumford.glueGraph Γ fun v => e _ _ (x v)) ∧
      (∀ {g n : ℕ} (h : 2 < 2 * g + n) x,
        e g n (M.forget h x) = DeligneMumford.forget h (e g (n + 1) x)) ∧
      (∀ (g n : ℕ) x, M.integral g n
        (ComplexCohomology.pullback (e g n : C(M.space g n, Moduli g n)) x) =
          DeligneMumford.integral g n x) ∧
      (∀ {N : ℕ} (gs ns : Fin N → ℕ) x, M.productIntegral gs ns (ComplexCohomology.pullback
        ⟨fun y v => e (gs v) (ns v) (y v), by fun_prop⟩ x) =
          DeligneMumford.productIntegral gs ns x) ∧
      ∀ {g n : ℕ} (i : Fin n), M.psiClass i = ComplexCohomology.pullback
        (e g n : C(M.space g n, Moduli g n)) (DeligneMumford.psi i) := by
  constructor
  · rintro ⟨e, h₁, h₂, h₃, -⟩
    obtain ⟨e, he, hΓ, hf, hI, hP, hψ⟩ := DeligneMumford.exists_equiv_data M ⟨e, h₁, h₂, h₃⟩
    refine ⟨e, DeligneMumford.map_relabel he, fun h h' => DeligneMumford.map_glueSep he h h', ?_,
      hΓ, hf, hI, hP, fun i => ?_⟩
    · intro g g' n h x
      have hu := DFunLike.congr_fun ((DeligneMumford.existsUnique_glueNonsep (n := n) h).unique
        (y₁ := ⟨fun z => e g n (M.glueNonsep h ((e g' (n + 2)).symm z)), by fun_prop⟩)
        (he.2.2 g g' n h) (DeligneMumford.existsUnique_glueNonsep h).choose_spec.1) (e g' (n + 2) x)
      rw [ContinuousMap.coe_mk, Homeomorph.symm_apply_apply] at hu
      exact hu
    · rw [← DeligneMumford.psiClass_data]
      exact hψ i
  · rintro ⟨e, hr, hs, hn, -⟩
    obtain ⟨k₁, k₂, k₃⟩ := DeligneMumford.gluesStableCurves_gluing
    obtain ⟨e, ⟨h₁, h₂, h₃⟩, h₄, h₅, h₆, h₇, h₈⟩ := M.of_stableCurves ⟨e,
      fun g n σ C D h => by
        rw [hr, Homeomorph.apply_symm_apply]
        exact k₁ g n σ C D h,
      fun gs ns g n h h' Cs C hC => by
        rw [hs, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
        exact k₂ gs ns g n h h' Cs C hC,
      fun g g' n h C₀ C hC => by
        rw [hn, Homeomorph.apply_symm_apply]
        exact k₃ g g' n h C₀ C hC⟩
    refine ⟨e, h₁, h₂, h₃, h₄, h₅, h₆, fun _ => h₇, fun g m i pt h s hs => ?_⟩
    obtain rfl : s = M.pointSection i pt := ContinuousMap.ext hs
    exact h₈ g m i pt h

end ModuliIntersectionData
