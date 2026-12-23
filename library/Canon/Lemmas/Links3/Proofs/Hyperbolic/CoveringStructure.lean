import Canon.Lemmas.Hyperbolic.CompleteQuotientStructure
import Canon.Lemmas.Hyperbolic.QuotientManifoldCovering
import Canon.Published3.Hyperbolic.CoveringStructure

/-!
# Hyperbolic structures on the bases of coverings by hyperbolic space

A covering of a space by hyperbolic space in which points with one image differ by an isometry is
the quotient by the group of these isometries. The structure that has the local sections as charts
is the structure on the quotient, and so is the one of the quotient by a given group.

## Main results

* `Published3.Links.CoveringStructure.ofCovering_eq`
* `Published3.Links.CoveringStructure.manifoldStructure_eq`
-/

open Hyperbolic Topology

namespace Published3.Links.CoveringStructure

section Covering

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- The isometries of hyperbolic space that a map does not see. -/
def deckGroup (p : Space d → M) : Subgroup (Space d ≃ᵢ Space d) where
  carrier := {g | ∀ c, p (g c) = p c}
  mul_mem' hg hh c := (hg _).trans (hh c)
  one_mem' _ := rfl
  inv_mem' {g} hg c := by rw [← hg, ← IsometryEquiv.mul_apply, mul_inv_cancel]; rfl

instance (p : Space d → M) : IsIsometricSMul (deckGroup p) (Space d) :=
  ⟨fun g => g.1.isometry⟩

variable {p : Space d → M}

/-- An isometry that a covering does not see is the identity if it has a fixed point. -/
theorem eq_one_of_apply_eq (hp : IsCoveringMap p) {g : Space d ≃ᵢ Space d}
    (hg : ∀ c, p (g c) = p c) {a : Space d} (ha : g a = a) : g = 1 := by
  have : PreconnectedSpace (Space d) := by
    cases d with
    | zero => exact inferInstanceAs (PreconnectedSpace Unit)
    | succ n => exact inferInstanceAs (PreconnectedSpace (HalfSpaceModel n))
  exact IsometryEquiv.ext (congrFun
    (hp.eq_of_comp_eq g.continuous continuous_id (funext hg) a ha))

/-- An isometric covering is the quotient by the isometries that it does not see. -/
theorem isQuotientCoveringMap_deckGroup (hp : IsIsometricCovering p) :
    IsQuotientCoveringMap p (deckGroup p) := by
  refine (isQuotientCoveringMap_iff_isCoveringMap_and _ _).2
    ⟨hp.isCoveringMap, hp.surjective, inferInstance, ?_, fun {a b} => ⟨fun h => ?_, ?_⟩⟩
  · exact isCancelSMul_iff_eq_one_of_smul_eq.2 fun g a h =>
      Subtype.ext (eq_one_of_apply_eq hp.isCoveringMap g.2 h)
  · obtain ⟨g, hg, hpg⟩ := hp.exists_deck b a h.symm
    exact ⟨⟨g, hpg⟩, hg⟩
  · rintro ⟨g, rfl⟩
    exact g.2 b

variable [T2Space M] [SecondCountableTopology M]

/-- The structure whose charts are compatible with the local sections of an isometric covering is
the structure on the quotient. -/
theorem ofCovering_eq (hp : IsIsometricCovering p) :
    ManifoldStructure.ofCovering hp = Published3.Hyperbolic.coveringStructure ⟨.refl _⟩
      (isQuotientCoveringMap_deckGroup hp) :=
  ManifoldStructure.eq_of_atlas_subset_atlas fun φ hφ a ha => by
    obtain ⟨ψ, hψ, h, hev⟩ := ManifoldStructure.exists_chart_ofCovering hp a
    obtain ⟨g, hg⟩ := (ManifoldStructure.ofCovering hp).compatible ψ hψ φ hφ (p a) ⟨h, ha⟩
    refine ⟨g, ?_⟩
    filter_upwards [hev, hp.isCoveringMap.continuous.continuousAt.eventually hg] with b h1 h2
    rw [h2, h1]
    rfl

end Covering

/-- The structure of the quotient of hyperbolic space by a group of isometries that acts freely and
properly discontinuously is the structure on the base of the projection. -/
theorem manifoldStructure_eq {n : ℕ} {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    (hfree : ∀ γ ∈ Γ, ∀ x : HalfSpaceModel n, γ x = x → γ = 1)
    (hpd : ∀ (c : HalfSpaceModel n) (r : ℝ), {γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n |
      γ ∈ Γ ∧ (γ '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite) :
    QuotientManifold.manifoldStructure hfree hpd =
      Published3.Hyperbolic.coveringStructure (d := n + 1) ⟨.refl (HalfSpaceModel n)⟩
        (QuotientManifold.isQuotientCoveringMap_mk hfree hpd) :=
  ManifoldStructure.eq_of_atlas_subset_atlas fun φ hφ a ha => by
    obtain ⟨g, hg⟩ := GX.Structure.eventually_eq_smul_of_mem_atlas_ofDeveloping
      (QuotientManifold.isQuotientCoveringMap_mk hfree hpd)
      (Homeomorph.refl (HalfSpaceModel n)).isLocalHomeomorph Γ.subtype (fun _ _ => rfl) a hφ ha
    exact ⟨(g⁻¹ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n),
      hg.mono fun b hb => eq_inv_smul_iff.2 hb.symm⟩

end Published3.Links.CoveringStructure
