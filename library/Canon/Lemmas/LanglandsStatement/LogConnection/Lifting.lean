import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Derivation.Basic

/-!
# Connections on projective modules exist and lift along surjections

A connection along a derivation `δ` of `R` on an `R`-module `M` is an additive map with
`L (r • m) = δ r • m + r • L m`; for `δ = t • D` it is a connection with a pole of order one.
Projective modules have one, a retract of the coefficientwise derivative on a free module, and
connections form a torsor under linear endomorphisms. So along a surjection compatible with the
derivations every connection lifts, and the lifts differ by linear maps into the kernel: locally
on the curve the stack of connections with a pole of order one is unobstructed, so its
obstructions lie in the top de Rham cohomology of the adjoint bundle.

* `Derivation.exists_connection`: existence on projective modules.
* `Derivation.exists_connection_lift`: lifting along a surjection.
* `Derivation.exists_linearMap_of_connection_lift`: two lifts differ by a linear map into the
  kernel.
-/

namespace Derivation

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (δ : Derivation k R R)
  {M : Type*} [AddCommGroup M] [Module R M]

/-- The coefficientwise derivative on a free module. -/
theorem mapRange_smul {ι : Type*} (r : R) (v : ι →₀ R) :
    Finsupp.mapRange δ (map_zero δ) (r • v) = δ r • v + r • Finsupp.mapRange δ (map_zero δ) v := by
  ext i
  simp only [Finsupp.mapRange_apply, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, δ.leibniz]
  ring

/-- A projective module has a connection along any derivation. -/
theorem exists_connection [Module.Projective R M] :
    ∃ L : M →+ M, ∀ (r : R) (m : M), L (r • m) = δ r • m + r • L m := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective R M)
  refine ⟨(Finsupp.linearCombination R id).toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom δ.toLinearMap.toAddMonoidHom).comp s.toAddMonoidHom),
    fun r m => ?_⟩
  have h : Finsupp.linearCombination R id (s m) = m := LinearMap.congr_fun hs m
  change Finsupp.linearCombination R id (Finsupp.mapRange δ (map_zero δ) (s (r • m))) =
    δ r • m + r • Finsupp.linearCombination R id (Finsupp.mapRange δ (map_zero δ) (s m))
  rw [s.map_smul r m, mapRange_smul, map_add, (Finsupp.linearCombination R id).map_smul,
    (Finsupp.linearCombination R id).map_smul, h]

variable {R' : Type*} [CommRing R'] [Algebra k R'] (δ' : Derivation k R' R') {f : R' →+* R}
  {M' : Type*} [AddCommGroup M'] [Module R' M'] (q : M' →ₛₗ[f] M)

/-- Along a surjection onto a module with connection, compatible with the derivations, the
connection lifts to a projective module. -/
theorem exists_connection_lift [Module.Projective R' M'] (hδ : ∀ r, f (δ' r) = δ (f r))
    (hq : Function.Surjective q) {L : M →+ M}
    (hL : ∀ (r : R) (m : M), L (r • m) = δ r • m + r • L m) :
    ∃ L' : M' →+ M', (∀ (r : R') (m : M'), L' (r • m) = δ' r • m + r • L' m) ∧
      ∀ m, q (L' m) = L (q m) := by
  obtain ⟨L₀, hL₀⟩ := δ'.exists_connection (M := M')
  let _ : Module R' M := Module.compHom M f
  let g : M' →ₗ[R'] M :=
    { toFun := fun m => L (q m) - q (L₀ m)
      map_add' := fun m n => by simp only [map_add]; abel
      map_smul' := fun r m => by
        change _ = f r • (L (q m) - q (L₀ m))
        rw [map_smulₛₗ, hL, hL₀, map_add, map_smulₛₗ, map_smulₛₗ, hδ, smul_sub]
        abel }
  let q' : M' →ₗ[R'] M :=
    { toFun := q
      map_add' := q.map_add
      map_smul' := fun r m => q.map_smulₛₗ r m }
  obtain ⟨h, hh⟩ := Module.projective_lifting_property q' g hq
  refine ⟨L₀ + h.toAddMonoidHom, fun r m => ?_, fun m => ?_⟩
  · simp only [AddMonoidHom.add_apply, LinearMap.toAddMonoidHom_coe, hL₀, h.map_smul, smul_add]
    abel
  · have h' : q (h m) = L (q m) - q (L₀ m) := LinearMap.congr_fun hh m
    simp only [AddMonoidHom.add_apply, LinearMap.toAddMonoidHom_coe, map_add, h']
    abel

omit [Algebra k R] in
/-- Two lifts of a connection differ by a linear map into the kernel. -/
theorem exists_linearMap_of_connection_lift {L : M →+ M} {L₁ L₂ : M' →+ M'}
    (h₁ : ∀ (r : R') (m : M'), L₁ (r • m) = δ' r • m + r • L₁ m)
    (h₂ : ∀ (r : R') (m : M'), L₂ (r • m) = δ' r • m + r • L₂ m)
    (hq₁ : ∀ m, q (L₁ m) = L (q m)) (hq₂ : ∀ m, q (L₂ m) = L (q m)) :
    ∃ h : M' →ₗ[R'] M', (∀ m, L₁ m = L₂ m + h m) ∧ ∀ m, q (h m) = 0 :=
  ⟨{ toFun := fun m => L₁ m - L₂ m
     map_add' := fun m n => by simp only [map_add]; abel
     map_smul' := fun r m => by rw [h₁, h₂, RingHom.id_apply, smul_sub]; abel },
    fun m => by simp, fun m => by simp [hq₁, hq₂]⟩

end Derivation
