/-
Classes on given generators and bijective maps of complexes.
-/
import Canon.Lemmas.FloerTheory.Naturality.InducedBijection
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Classes

/-!
# Classes matched by bijective maps

A bijective map of complexes matches the classes on a set of generators with those on another set
when it carries the chains on the one set onto those on the other.  Over the field with two elements
and finitely many generators, with one level, an injective map that carries the chains on a set to
such chains does so.

## Main results

* `FurtherProofs.ContactClass.isClassOn_iff`: the classes are matched.
* `FurtherProofs.ContactClass.exists_eq_of_injective`: finitely many generators.
-/

open FloerAnalysis HeegaardFloer Function
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {R : Type*} [CommRing R]

/-- A chain is a cycle when its image under an injective map of complexes is one. -/
theorem mem_stableCycles_of_injective {M M' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {U δ : Module.End R M} {U' δ' : Module.End R M'}
    {f : M →ₗ[R] M'} (hf : Injective f) (hδ : f ∘ₗ δ = δ' ∘ₗ f) (hU : f ∘ₗ U = U' ∘ₗ f) {v : M}
    (h : Module.AEval'.of U' (f v) ∈ stableCycles U' δ') :
    Module.AEval'.of U v ∈ stableCycles U δ := fun P => by
  have hfU : ∀ v, f (U v) = U' (f v) := LinearMap.congr_fun hU
  let g : Module.AEval' U →ₗ[R[X]] Module.AEval' U' :=
    LinearMap.ofAEval U ((Module.AEval'.of U').toLinearMap ∘ₗ f) fun v => by
      simp [hfU, Module.AEval'.X_smul_of]
  obtain ⟨w, hw⟩ := (Module.AEval'.of U).surjective (P • Module.AEval'.of U v)
  have h1 : Module.AEval'.of U' (f w) = P • Module.AEval'.of U' (f v) :=
    (congrArg g hw).trans (map_smul g P _)
  have h2 := h P
  rw [← h1, LinearEquiv.symm_apply_apply] at h2
  refine hf ?_
  rw [← hw, LinearEquiv.symm_apply_apply, map_zero]
  exact (LinearMap.congr_fun hδ w).trans h2

variable {G G' : Type*} {L : Set ℤ} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {T : Set G}
  {T' : Set G'} {f : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
  {m : levelHomology c L →ₗ[R[X]] levelHomology c' L}

/-- **The classes are matched** by a bijective map of complexes that carries the chains on `T` onto
those on `T'`. -/
theorem isClassOn_iff (hm : InducesOnHomology f m) (hf : Bijective f)
    (hT : ∀ v : G × L →₀ R, (∀ p ∈ v.support, p.1 ∈ T) → ∀ p ∈ (f v).support, p.1 ∈ T')
    (hT' : ∀ w : G' × L →₀ R, (∀ p ∈ w.support, p.1 ∈ T') →
      ∃ v : G × L →₀ R, (∀ p ∈ v.support, p.1 ∈ T) ∧ f v = w) (h : levelHomology c L) :
    IsClassOn T h ↔ IsClassOn T' (m h) := by
  constructor
  · rintro ⟨v, hv, hvT, rfl⟩
    obtain ⟨hfv, e⟩ := hm.2.2 v hv
    exact ⟨_, hfv, hT v hvT, e.symm⟩
  · rintro ⟨w, hw, hwT, hwh⟩
    obtain ⟨v, hvT, rfl⟩ := hT' w hwT
    have hv := mem_stableCycles_of_injective hf.1 hm.1 hm.2.1 hw
    obtain ⟨hfv, e⟩ := hm.2.2 v hv
    exact ⟨v, hv, hvT, (FloerTheory.InducesOnHomology.bijective_of_bijective hm hf).1 (e.trans hwh)⟩

/-- A map given by coefficients none of which leads from `T` out of `T'` carries the chains on `T`
to chains on `T'`. -/
theorem mem_of_mem_support_levelMap {k : G → G' → ℤ → R}
    (hk : ∀ x ∈ T, ∀ y ∉ T', ∀ i ∈ L, ∀ j ∈ L, k x y (i - j) = 0) {v : G × L →₀ R}
    (hv : ∀ p ∈ v.support, p.1 ∈ T) : ∀ q ∈ (levelMap k L v).support, q.1 ∈ T' := by
  intro q hq
  by_contra hqT
  refine Finsupp.mem_support_iff.1 hq ?_
  rw [levelMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finsupp.smul_apply, smul_eq_zero_of_right]
  by_cases hfin : (Function.support fun p' : G' × L =>
      Finsupp.single p' (k p.1 p'.1 ((p.2 : ℤ) - p'.2))).Finite
  · rw [finsum_eq_sum _ hfin, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p' _ => ?_
    by_cases hpq : p' = q
    · rw [hpq, Finsupp.single_eq_same, hk p.1 (hv p hp) q.1 hqT p.2 p.2.2 q.2 q.2.2]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hpq)]
  · rw [finsum_of_infinite_support hfin, Finsupp.coe_zero, Pi.zero_apply]

/-- **Finitely many generators.**  An injective map of the chains with finitely many generators and
levels over a finite ring carries the chains on a set onto them when it carries them to such
chains. -/
theorem exists_eq_of_injective [Finite R] [Finite G] [Finite L]
    {f : (G × L →₀ R) →ₗ[R] (G × L →₀ R)} (hf : Injective f)
    (hT : ∀ v : G × L →₀ R, (∀ p ∈ v.support, p.1 ∈ T) → ∀ p ∈ (f v).support, p.1 ∈ T)
    {w : G × L →₀ R} (hw : ∀ p ∈ w.support, p.1 ∈ T) :
    ∃ v : G × L →₀ R, (∀ p ∈ v.support, p.1 ∈ T) ∧ f v = w := by
  let g : {v : G × L →₀ R // ∀ p ∈ v.support, p.1 ∈ T} →
      {v : G × L →₀ R // ∀ p ∈ v.support, p.1 ∈ T} := fun v => ⟨f v.1, hT v.1 v.2⟩
  have hfin : Finite (G × L →₀ R) := Finite.of_injective _ DFunLike.coe_injective
  obtain ⟨v, hv⟩ := Finite.surjective_of_injective (f := g)
    (fun v v' h => Subtype.ext (hf (congrArg Subtype.val h))) ⟨w, hw⟩
  exact ⟨v.1, v.2, congrArg Subtype.val hv⟩

end FurtherProofs.ContactClass

end
