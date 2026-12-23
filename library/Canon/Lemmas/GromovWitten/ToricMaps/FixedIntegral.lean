/-
Integration over the space of the fixed maps to a toric threefold.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Orbifold
import Canon.Lemmas.GromovWitten.ToricMaps.FixedSpace
import Canon.Lemmas.GromovWitten.ToricMaps.MapAutomorphisms

/-!
# Integration over the space of fixed maps to a toric threefold

The space of the stable maps to a toric threefold that the torus fixes is compact, and its
components are complex orbifolds.  A map with `a` automorphisms has the weight `a`, so that it
counts `1 / a`.

## Main definitions

* `GromovWitten.ToricMaps.FixedSpace.automorphismCount`: the weights.
* `GromovWitten.ToricMaps.FixedSpace.integral`: integration over the space of fixed maps.

## Main results

* `GromovWitten.ToricMaps.NumberedGraph.existsUnique_isGluedIntegral`: the integral is unique.
* `GromovWitten.ToricMaps.FixedSpace.isOrbifoldIntegral_integral`: it is the integral of an
  orbifold.
* `GromovWitten.ToricMaps.FixedSpace.integral_eq_finsum`: the integral as a sum over the numbered
  graphs.
-/

open FurtherTheory GromovWitten.FixedMaps Set StableMappingClass.Moduli
open scoped Nat

noncomputable section

namespace GromovWitten.ToricMaps

open ToricTriangulation (StableMap)

attribute [local instance] StableMappingClass.Moduli.t2Space
  StableMappingClass.Moduli.compactSpace_moduli

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}

namespace FixedSpace

/-- The **number of automorphisms** of a fixed map. -/
def automorphismCount (x : FixedSpace X g n β) : ℕ :=
  Nat.card (Quotient.out x.1).automorphisms

theorem automorphismCount_eq {x : FixedSpace X g n β} {f : X.StableMap g n β}
    (hf : f.toModuli = x.1) : x.automorphismCount = Nat.card f.automorphisms :=
  StableMap.card_automorphisms_eq ((Quotient.out_eq x.1).trans hf.symm)

end FixedSpace

namespace NumberedGraph

/-- The automorphisms of a glued map are those of the graph that keep the curves, those of the
curves, and the deck transformations of the covers. -/
theorem automorphismCount_glue (Γ : NumberedGraph X g n β)
    (C : ∀ v, StableNodalCurve (Γ.graph.genus v) (Γ.graph.numPoints v)) :
    (Γ.glue fun v => .mk (C v)).automorphismCount =
      Nat.card (MulAction.stabilizer Γ.automorphisms (fun v => .mk (C v) : Γ.Space)) *
        ((∏ k, Γ.graph.degree k) *
          ∏ v, Nat.card (StableMappingClass.Moduli.automorphisms (C v))) := by
  obtain ⟨f, i, j, hA⟩ := Γ.exists_isAssembly C
  exact (FixedSpace.automorphismCount_eq (glueMap_mk hA).symm).trans (card_automorphisms hA)

theorem glue_eq_iff {Γ : NumberedGraph X g n β} {x y : Γ.Space} :
    Γ.glue x = Γ.glue y ↔ ∃ ρ : Γ.automorphisms, ρ • x = y :=
  glue_eq_glue_iff.trans ⟨fun ⟨ρ, hρ, h⟩ => ⟨⟨ρ, hρ⟩, h⟩, fun ⟨ρ, h⟩ => ⟨ρ.1, ρ.2, h⟩⟩

/-- **Integration over the space of fixed maps** exists and is unique: the space is glued from the
products of the moduli spaces of the curves at the vertices of the numbered graphs. -/
theorem existsUnique_isGluedIntegral : ∃! J : ComplexCohomology (FixedSpace X g n β) →ₗ[ℂ] ℂ,
    IsGluedIntegral (fun Γ : NumberedGraph X g n β =>
      CurveGraph.familyChart (.refl (Fin Γ.a)) Γ.graph.genus Γ.graph.numPoints) glue
        FixedSpace.automorphismCount J := by
  refine CurveGraph.existsUnique_isGluedIntegral (I := NumberedGraph X g n β)
    (fun Γ => .refl (Fin Γ.a)) (fun Γ => Γ.graph.two_lt_numPoints) isOpenMap_glue exists_glue_eq
    (G := fun Γ => Γ.automorphisms) (fun Γ x y => glue_eq_iff)
    (fun Γ => Finset.prod_ne_zero_iff.2 fun k _ => (Γ.graph.degree_pos k).ne')
    automorphismCount_glue (fun Γ ρ => ⟨ρ.1.vertex, fun v => (ρ.2.genus v).symm, ρ.2.label,
      ρ.2.homeomorph_apply⟩) fun Γ Γ' x y hxy => ?_
  obtain ⟨ρ, hρ, -⟩ := glue_eq_glue_iff.1 hxy
  exact ⟨_, ⟨ρ.vertex, fun v => (hρ.genus v).symm, hρ.label, hρ.homeomorph_apply⟩,
    glue_homeomorph hρ⟩

end NumberedGraph

namespace FixedSpace

/-- **Integration over the space of fixed maps.**  Its components are complex orbifolds in which a
map with `a` automorphisms has the weight `a`, so that it counts `1 / a`. -/
def integral : ComplexCohomology (FixedSpace X g n β) →ₗ[ℂ] ℂ :=
  NumberedGraph.existsUnique_isGluedIntegral.choose

/-- The integral is that of an orbifold in which the weights are the numbers of automorphisms. -/
theorem isOrbifoldIntegral_integral :
    IsOrbifoldIntegral automorphismCount
      (integral : ComplexCohomology (FixedSpace X g n β) →ₗ[ℂ] ℂ) :=
  NumberedGraph.existsUnique_isGluedIntegral.choose_spec.1.isOrbifoldIntegral

/-- **The integral over the space of fixed maps is a sum over the numbered graphs.** -/
theorem integral_eq_finsum (x : ComplexCohomology (FixedSpace X g n β)) :
    integral x = ∑ᶠ Γ : NumberedGraph X g n β, (∏ k, (Γ.graph.degree k : ℂ))⁻¹ *
      DeligneMumford.productIntegral Γ.graph.genus Γ.graph.numPoints
        (ComplexCohomology.pullback Γ.glue x) / (Γ.a ! * Γ.e ! * 2 ^ Γ.e) := by
  refine (CurveGraph.isGluedIntegral_apply_eq _ (fun Γ : NumberedGraph X g n β =>
    Γ.graph.two_lt_numPoints) NumberedGraph.isOpenMap_glue exists_glue_eq
    (G := fun Γ => Γ.automorphisms) (fun Γ x y => NumberedGraph.glue_eq_iff)
    (fun Γ => Finset.prod_ne_zero_iff.2 fun k _ => (Γ.graph.degree_pos k).ne')
    NumberedGraph.automorphismCount_glue NumberedGraph.existsUnique_isGluedIntegral.choose_spec.1
    x).trans (finsum_congr fun Γ => ?_)
  have := fun v => StableMappingClass.Recon.connectedSpace_moduli (Γ.graph.two_lt_numPoints v)
  have h : (Γ.a ! * Γ.e ! * 2 ^ Γ.e : ℂ) =
      Nat.card {Γ' : NumberedGraph X g n β // ∃ x y, Γ.glue x = Γ'.glue y} *
        Nat.card Γ.automorphisms := by
    norm_cast
    rw [← NumberedGraph.card_range_renumber]
    refine congrArg (· * _) (Nat.card_congr (Equiv.subtypeEquivRight fun Γ' => ⟨?_, ?_⟩))
    · rintro ⟨ρ, rfl⟩
      exact ⟨Classical.arbitrary _, _,
        (NumberedGraph.glue_homeomorph (Γ.isRenumbering_renumber ρ) _).symm⟩
    · rintro ⟨x, y, h⟩
      obtain ⟨ρ, hρ, -⟩ := NumberedGraph.glue_eq_glue_iff.1 h
      exact NumberedGraph.exists_renumber_eq hρ
  rw [h, div_eq_inv_mul, ← mul_assoc, ← mul_inv, Nat.cast_prod, CurveGraph.integral_refl]

end FixedSpace

end GromovWitten.ToricMaps
