/-
Atlases of the moduli spaces of stable curves to whose charts relabellings lift.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Integral
import Canon.Lemmas.GromovWitten.FixedMaps.RelabelledChart
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationIntegral

/-!
# The orbifolds of stable curves

The space `M̄_{g,n}` has an atlas in which every stable curve has its number of automorphisms as
weight.  Integration over `M̄_{g,n}` is the integral of this orbifold, and the permutations of the
marked points are automorphisms of it.

## Main results

* `GromovWitten.FixedMaps.exists_moduliAtlas`
-/

open Metric StableMappingClass.Moduli FurtherTheory

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

attribute [local instance] StableMappingClass.Moduli.t2Space
  StableMappingClass.Moduli.compactSpace_moduli

/-- The atlas of one of the spaces. -/
theorem exists_atlas_hasHyperplanes (g n : ℕ) :
    ∃ (weight : Moduli g n → ℕ) (chart : Moduli g n → OrbifoldChart (3 * g + n - 3) (Moduli g n))
      (h : IsOrbifoldAtlas weight chart), (∀ C, weight (.mk C) = Nat.card (automorphisms C)) ∧
      h.integral = DeligneMumford.integral g n ∧
      ∀ x, (∀ v ∈ (chart x).source, ∀ C, Moduli.mk C = (chart x).toFun v →
        Nat.card (automorphisms C) = (chart x).stabilizerCard v) ∧ LiftsFamilies (chart x) ∧
        HasHyperplanes (chart x) := by
  by_cases hs : 2 < 2 * g + n
  swap
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hs)
    have := DeligneMumford.subsingleton_cohomology_of_isEmpty (X := Moduli g n)
    exact ⟨fun _ => 0, isEmptyElim, ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩,
      fun C => isEmptyElim (Moduli.mk C), LinearMap.ext fun x => by
        rw [Subsingleton.elim x 0, map_zero, map_zero], isEmptyElim⟩
  obtain ⟨weight, chart, h, hsmooth, hc⟩ := exists_isOrbifoldAtlas_of
    (P := fun c => (∀ v ∈ c.source, ∀ C', Moduli.mk C' = c.toFun v →
      Nat.card (automorphisms C') = c.stabilizerCard v) ∧ HasHyperplanes c)
    fun C => (exists_chart_hasHyperplanes hs C).imp fun _ hc =>
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.1, hc.2.2.2.2⟩
  refine ⟨weight, chart, h, fun C => ?_,
    (DeligneMumford.existsUnique_integral g n).unique
    ⟨fun k a hk => h.integral_of_ne hk a, fun φ B hφ => ?_⟩
    (DeligneMumford.existsUnique_integral g n).choose_spec.1,
    fun x => ⟨(hc x).2.1, (hc x).1, (hc x).2.2⟩⟩
  · have h0 := h.apply_zero (.mk C)
    rw [(hc (.mk C)).2.1 0 (chart (.mk C)).zero_mem C h0.symm,
      ← h.weight_eq _ 0 (chart (.mk C)).zero_mem, h0]
  · obtain ⟨U, ψ, hU, hUo, h0, hd, hmaps, heq⟩ := h.exists_lift (fun x => (hc x).1) φ B hφ
    have hw : weight (φ ⟨0, mem_ball_self one_pos⟩) =
        (B ⟨0, mem_ball_self one_pos⟩).automorphismCount := by
      rw [hφ.2.1]
      exact hsmooth _ (hφ.2.2.1 _)
    exact hw ▸ h.countsPoint_integral hφ.1 hUo h0 hU hd hmaps heq

/-- **The orbifolds `M̄_{g,n}`** have atlases in which every stable curve has its number of
automorphisms as weight.  Integration over `M̄_{g,n}` is the integral of this orbifold, and
relabellings lift to the charts. -/
theorem exists_moduliAtlas :
    ∃ (weight : ∀ g n, Moduli g n → ℕ)
      (chart : ∀ g n, Moduli g n → OrbifoldChart (3 * g + n - 3) (Moduli g n))
      (h : ∀ g n, IsOrbifoldAtlas (weight g n) (chart g n)),
      (∀ g n C, weight g n (.mk C) = Nat.card (automorphisms C)) ∧
      (∀ g n, (h g n).integral = DeligneMumford.integral g n) ∧
      ∀ {g g' n n'} (hg : g = g') (σ : Fin n ≃ Fin n') (x : Moduli g n),
        ∃ φ, (chart g n x).IsLift (chart g' n' (relabelModuli hg σ x)) (relabelModuli hg σ) φ := by
  choose weight chart h hw hI hc using exists_atlas_hasHyperplanes
  refine ⟨weight, chart, h, hw, hI, fun {g g' n n'} hg σ x => ?_⟩
  subst hg
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  refine exists_isLift_relabelHomeomorph (hc _ _ _).1 (hc _ _ _).1 (hc _ _ _).2.2 (hc _ _ _).2.1 σ
    ?_
  rw [(h _ _).apply_zero, (h _ _).apply_zero]
  rfl

end GromovWitten.FixedMaps
