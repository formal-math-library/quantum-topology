/-
Linear forms with the class of a chart, at the multiples of the class of a fixed branch divisor.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Agreement
import Canon.Lemmas.GromovWitten.VirtualClass.PowerSumThom

/-!
# The class of a chart and branch divisors

Let a space with a chart of an obstruction theory have an equivariant map to the effective divisors
on the sphere.  If the power sums of the divisors extend from the zeros of the section to all
deformations, then the multiples of the class of a fixed divisor extend to the deformations too.  So
the class of the chart determines the values of a linear form there.

## Main results

* `GromovWitten.ObstructionChart.HasClass.apply_eq_of_ofPowerSums`
-/

open Set Topology AlgebraicTopology OpenCochains StableMappingClass.Recon StableMappingClass.Moduli
  Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.ObstructionChart

attribute [local instance] nonzeroSeqAction

variable {M B : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] [TopologicalSpace B] {D : ℕ}
  {aut : M → ℕ} {chart : B → OrbifoldChart D B} {i : C(B, M)} {K : ObstructionChart aut chart i}
  {q : ℕ} {j : Fin (q + 1 + 1)} {f : C(M, FormSpace (q + 1))}
  {Q : C(K.action.Space, WeightVector fun i => K.power * FormSpace.chartWeight j i)}

/-- The class of a fixed divisor along an equivariant map is that of the power sums. -/
theorem map_thomClass_sub_mem (hf : ∀ (t : Unit → ℂˣ) x, f (t • x) = t • f x)
    (hQ : ∀ (t : Unit → ℂˣ) x, Q (t • x) = t • Q x)
    (hQ0 : ∀ x, K.toFun x ∈ range K.obstructions.zero →
      (Q x = 0 ↔ x ∈ range K.deformations.zero))
    (hQf : ∀ x : K.domain, FormSpace.ofPowerSums j (Q x.1 : Fin (q + 1) → ℂ) = f (K.toSpace x)) :
    singularCochainMap ℂ ℂ (2 * (q + 1)) ((homotopyQuotientMap id Q hQ).comp K.borelInclusion)
        ((WeightVector.atlas _).thomClass ℂ).out.1 -
      singularCochainMap ℂ ℂ (2 * (q + 1)) K.borelToSpace (singularCochainMap ℂ ℂ (2 * (q + 1))
        (homotopyQuotientMap id f hf) (FormSpace.thomClass j).out.1) ∈
      relativeCoboundaries ℂ _ ℂ (K.borelInclusion ⁻¹' (range K.action.borelZero)ᶜ)
        (2 * (q + 1)) := by
  let w : Fin (q + 1) → ℤ := fun i => K.power * FormSpace.chartWeight j i
  let F : C(WeightVector w, FormSpace (q + 1)) :=
    ⟨fun v => FormSpace.ofPowerSums j v, (FormSpace.ofPowerSums j).continuous⟩
  have hF : ∀ (t : Unit → ℂˣ) v, F (t • v) = t ^ K.power • F v :=
    FormSpace.ofPowerSums_smul_pow j K.power
  have hF' : MapsTo (powerQuotientMap K.power F hF) (WeightVector.offOrigin w)
      (FormSpace.offPoint j) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(F p.1, fun i => seqPow K.power (p.2 i)),
      (FormSpace.ofPowerSums_eq_point_iff j).not.2 hp, rfl⟩
  have h := FormSpace.map_thomClass_of_ofPowerSums j (f := F) (fun _ => rfl) hF hF'
  rw [← Quotient.out_eq (FormSpace.thomClass j),
    ← Quotient.out_eq ((WeightVector.atlas w).thomClass ℂ)] at h
  have hK : MapsTo ((homotopyQuotientMap id Q hQ).comp K.borelInclusion)
      (K.borelInclusion ⁻¹' (range K.action.borelZero)ᶜ) (WeightVector.offOrigin w) :=
    mapsTo_borelInclusion hQ hQ0
  have h1 := singularCochainMap_mem_relativeCoboundaries hK
    ((relativeCohomology.mk_eq_mk_iff _ _).1 h.symm)
  rw [map_sub] at h1
  refine mem_of_eq_of_mem (congrArg (_ - ·) ?_) h1
  refine singularCochainMap_comm (f := K.borelToSpace) (g := homotopyQuotientMap id f hf)
    (f' := (homotopyQuotientMap id Q hQ).comp K.borelInclusion)
    (g' := powerQuotientMap K.power F hF) (homotopyQuotient_ext fun p => ?_) _
  exact congrArg (fun y => toHomotopyQuotient (ι := Unit) (y, fun i => seqPow K.power (p.2 i)))
    (hQf p.1).symm

variable [T2Space M] [ContinuousConstSMul (Unit → ℂˣ) M] [CompactSpace B] [T2Space B] [Nonempty B]
  {weight : B → ℕ} {hB : IsOrbifoldAtlas weight chart}
  {c c' : ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- **Two linear forms with the class of a chart agree at the multiples of the class of a fixed
divisor**, when the power sums of the divisors extend to the deformations. -/
theorem HasClass.apply_eq_of_ofPowerSums (hc : K.HasClass hB c) (hc' : K.HasClass hB c')
    (hf : ∀ (t : Unit → ℂˣ) x, f (t • x) = t • f x)
    (hQ : ∀ (t : Unit → ℂˣ) x, Q (t • x) = t • Q x)
    (hQ0 : ∀ x, K.toFun x ∈ range K.obstructions.zero →
      (Q x = 0 ↔ x ∈ range K.deformations.zero))
    (hQf : ∀ x : K.domain, FormSpace.ofPowerSums j (Q x.1 : Fin (q + 1) → ℂ) = f (K.toSpace x))
    (hK : ∀ s : unitInterval, ∀ x ∈ K.domain, K.deformations.scale ((s : ℝ) : ℂ) x ∈ K.domain)
    (hs : ∀ t s x, K.action.act t (K.deformations.scale s x) =
      K.deformations.scale s (K.action.act t x)) (hr : K.rank ≤ K.obstructionRank + (q + 1))
    {n k : ℕ} (hk : n + 2 * (q + 1) = k) {α : singularCochain (HomotopyQuotient Unit M) ℂ n}
    (hα : α ∈ singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ n)
    {x : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ k}
    (hx : x.1 ∈ relativeCochains ℂ _ ℂ (toHomotopyQuotient '' {p | p.1 ∉ range i}) k)
    (hxα : singularCochainMap ℂ ℂ k K.borelToSpace x.1 = singularCochainMap ℂ ℂ k K.borelToSpace
      (cochainCupAux (LinearMap.mul ℂ ℂ) n (2 * (q + 1)) k α (singularCochainMap ℂ ℂ (2 * (q + 1))
        (homotopyQuotientMap id f hf) (FormSpace.thomClass j).out.1))) :
    c (ComplexCohomology.of k (Submodule.Quotient.mk x)) =
      c' (ComplexCohomology.of k (Submodule.Quotient.mk x)) := by
  obtain ⟨w, S, hS, hSK, hw, hwx⟩ := exists_extension hQ hQ0 hK hs hk hα
    ((WeightVector.atlas _).thomClass ℂ).out.2 (x := x.1) (by
      rw [hxα, singularCochainMap_cochainCupAux, ← map_sub]
      exact cup_mem_relativeCoboundaries (singularCocycleMap ℂ ℂ n K.borelToSpace ⟨α, hα⟩).2
        (map_thomClass_sub_mem hf hQ hQ0 hQf) hk)
  exact hc.apply_eq hc' (by omega) hx hS hSK hw hwx

end GromovWitten.ObstructionChart
