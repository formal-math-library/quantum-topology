/-
The equivariant homology of the stable maps as a tensor product.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.Localisation.StableMaps
import Canon.Lemmas.GromovWitten.VirtualClass.VirtualLocalisation
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationIntegral
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Finiteness

/-!
# The homology of the fixed maps

The space of the fixed maps is a compact orbifold, so its cohomology is finite-dimensional.  The
localised equivariant homology of the space of stable maps is the tensor product of the homology of
the space of fixed maps and the Laurent polynomials.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.finiteDimensional_complexCohomology`: the cohomology of
  a compact connected orbifold is finite-dimensional.
* `GromovWitten.FixedMaps.FixedSpace.bijective_inclusion`: the points that the multiplicative group
  fixes are the fixed maps.
* `GromovWitten.FixedMaps.bijective_ofFixedPoints_dualTensorHom`: the equivariant homology as a
  tensor product.
* `GromovWitten.EquivariantHomology.degree_ofFixedPoints_tmul`: the degree.
-/

open Function AlgebraicTopology StableMappingClass StableMappingClass.Recon
open StableMappingClass.Moduli MulAction
open scoped LaurentPolynomial TensorProduct

universe u

noncomputable section

/-- **The cohomology of a compact connected orbifold is finite-dimensional.** -/
theorem StableMappingClass.Moduli.IsOrbifoldAtlas.finiteDimensional_complexCohomology {X : Type u}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] {D : ℕ} {weight : X → ℕ}
    {chart : X → OrbifoldChart D X} (h : IsOrbifoldAtlas weight chart) :
    FiniteDimensional ℂ (ComplexCohomology X) := by
  have key : (∀ p, FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ p)) ∧
      ∀ p, 2 * D < p → ∀ a : singularCohomologyB ℂ X ℂ p, a = 0 := by
    rcases eq_or_ne D 0 with rfl | hD
    · have := h.subsingleton_of_dim_zero
      have : PathConnectedSpace X := ⟨inferInstance, fun x y => Subsingleton.elim x y ▸ .refl x⟩
      have h0 {p : ℕ} (hp : p ≠ 0) : Subsingleton (singularCohomologyB ℂ X ℂ p) :=
        subsingleton_singularCohomology_of_subsingleton (R := ℂ) (A := ℂ) (X := X) hp
      refine ⟨fun p => ?_, fun p hp a => (h0 (by omega)).elim a 0⟩
      obtain rfl | hp := eq_or_ne p 0
      · exact (singularCohomologyZeroEquivOfPathConnected
          (R := ℂ) (X := X) (A := ℂ)).symm.finiteDimensional
      · have := h0 hp
        infer_instance
    · exact ⟨h.finiteDimensional_cohomology hD, fun p => h.eq_zero_of_degree_lt hD⟩
  have := key.1
  refine Module.Finite.of_injective (LinearMap.pi fun p : Fin (2 * D + 1) =>
    DirectSum.component ℂ ℕ (fun n => singularCohomologyB ℂ X ℂ n) p) fun x y hxy =>
      DFinsupp.ext fun p => ?_
  by_cases hp : 2 * D < p
  · exact (key.2 p hp _).trans (key.2 p hp _).symm
  · exact congrFun hxy ⟨p, by omega⟩

namespace GromovWitten

attribute [local instance] StableMappingClass.Moduli.t2Space
  StableMappingClass.Moduli.compactSpace_moduli nonzeroSeqAction

/-- The degree of the tensor product of a class and a Laurent polynomial. -/
theorem EquivariantHomology.degree_ofFixedPoints_tmul {P : Type} [TopologicalSpace P]
    [MulAction (Unit → ℂˣ) P]
    (a : Module.Dual ℂ (ComplexCohomology (fixedPoints (Unit → ℂˣ) P))) (p : ℂ[T;T⁻¹]) :
    (ofFixedPoints P (dualTensorHom ℂ _ _ (a ⊗ₜ p))).degree = a 1 • p :=
  (degree_ofFixedPoints _).trans (dualTensorHom_apply a 1 p)

namespace FixedMaps

variable {g h n d : ℕ}

instance : FiniteDimensional ℂ (ComplexCohomology (FixedSpace g h n d)) := by
  have (Γ : NumberedGraph g h n d) : FiniteDimensional ℂ (ComplexCohomology Γ.Space) := by
    obtain ⟨K, _, _, weight, h, -⟩ := CurveGraph.exists_isOrbifoldAtlas (e := finSumFinEquiv.symm)
      Γ.two_lt one_ne_zero
    exact h.finiteDimensional_complexCohomology
  exact Module.Finite.of_injective (LinearMap.pi fun Γ : NumberedGraph g h n d =>
    (ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩).toLinearMap) fun x y hxy =>
      FixedSpace.ext_pullback fun Γ => congrFun hxy Γ

/-- **The points that the multiplicative group fixes** are the fixed maps. -/
theorem FixedSpace.bijective_inclusion (hd : 0 < d) : Bijective (inclusion (g := g) (d := d)) := by
  refine ⟨fun x y hxy => Subtype.ext (Subtype.ext ((StableMap.toSmallModuli g 0 d).injective
    (congrArg Subtype.val hxy))), fun z => ?_⟩
  obtain ⟨a, b, e, Γ, h⟩ := exists_forall_mem_range_toSpace hd z.1
  let K := residueObstructionChart hd Γ
  obtain ⟨y, hy⟩ := h K
  obtain ⟨x, hx⟩ := K.mem_range_zero_of_toSpace (y := y) fun t => by
    rw [hy]
    exact z.2 t
  exact ⟨NumberedGraph.glue ⟨Γ, ![], fun v _ => exists_slotVertex_eq_of_pos hd Γ v⟩ _,
    Subtype.ext ((K.toSpace_zero x).symm.trans ((congrArg _ (Subtype.ext hx)).trans hy))⟩

/-- The cohomology of the fixed points is finite-dimensional. -/
theorem finiteDimensional_fixedPoints (hd : 0 < d) : FiniteDimensional ℂ
    (ComplexCohomology (fixedPoints (Unit → ℂˣ) (StableMap.SmallModuli g 0 d))) := by
  have := StableMap.t2Space_stableMaps hd (g := g) (n := 0)
  let e : FixedSpace g 0 0 d ≃ₜ fixedPoints (Unit → ℂˣ) (StableMap.SmallModuli g 0 d) :=
    Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ (FixedSpace.bijective_inclusion hd))
      FixedSpace.inclusion.continuous
  refine Module.Finite.of_injective (cohomologyRingTransport ℂ
    (e : C(FixedSpace g 0 0 d, fixedPoints (Unit → ℂˣ) (StableMap.SmallModuli g 0 d)))).toLinearMap
    fun x y hxy => DFinsupp.ext fun n => (bijective_cohomologyTransport e n).1 ?_
  rw [← cohomologyRingTransport_apply, ← cohomologyRingTransport_apply]
  exact congrArg (· n) hxy

/-- **The localised equivariant homology of the space of stable maps** is the tensor product of the
homology of the space of fixed maps and the Laurent polynomials. -/
theorem bijective_ofFixedPoints_dualTensorHom (hd : 0 < d) : Bijective fun x =>
    EquivariantHomology.ofFixedPoints (StableMap.SmallModuli g 0 d)
      (dualTensorHom ℂ _ ℂ[T;T⁻¹] x) :=
  have := finiteDimensional_fixedPoints (g := g) hd
  (bijective_ofFixedPoints hd).comp (dualTensorHom_bijective ..)

end FixedMaps

end GromovWitten
