import Canon.Lemmas.LanglandsStatement.Hecke.GlueModules
import Canon.Lemmas.RingTheory.BaseChangeMap

/-!
# Modules over a completion along an equation

A change of base along a surjection is a quotient.  If `T` has the quotients of `S` by the powers
of `f`, a change of base `u : M → N` along `S → T` identifies the quotients by these powers; so an
element of `M[1/f]` comes from `M` as soon as its image comes from `N`.

## Main results

* `LanglandsSpectral.surjective_and_ker_of_isBaseChangeMap`
* `LanglandsSpectral.mem_smul_of_isPowerCompletion`,
  `LanglandsSpectral.exists_add_smul_of_isPowerCompletion`
* `LanglandsSpectral.exists_extension_of_isPowerCompletion`
-/

universe u

open TensorProduct BeilinsonDrinfeldGrassmannian

namespace LanglandsSpectral

section Surjective

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] {v : M →+ N}

/-- A change of base along a surjection is surjective and kills exactly the multiples by the
kernel. -/
theorem surjective_and_ker_of_isBaseChangeMap (hv : φ.IsBaseChangeMap v)
    (hφ : Function.Surjective φ) :
    Function.Surjective v ∧ ∀ x, v x = 0 ↔ x ∈ RingHom.ker φ • (⊤ : Submodule R M) := by
  let K : Submodule R M := RingHom.ker φ • ⊤
  refine ⟨fun n => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · refine Submodule.span_induction (p := fun n _ => ∃ x, v x = n) (fun _ h => h) ⟨0, map_zero v⟩
      ?_ ?_ (hv.span_range.ge (Submodule.mem_top (x := n)))
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, map_add v x y⟩
    · rintro s _ _ ⟨x, rfl⟩
      obtain ⟨r, rfl⟩ := hφ s
      exact ⟨r • x, hv.map_smul r x⟩
  · let e : S ≃+* R ⧸ RingHom.ker φ := (RingHom.quotientKerEquivOfSurjective hφ).symm
    let : Module S (M ⧸ K) := Module.compHom (M ⧸ K) e.toRingHom
    have he : ∀ r, e (φ r) = Ideal.Quotient.mk _ r := fun r => by
      rw [RingEquiv.symm_apply_eq]
      rfl
    obtain ⟨w, hw, -⟩ := hv.existsUnique (M ⧸ K) K.mkQ.toAddMonoidHom fun r y => by
      show Submodule.Quotient.mk (r • y) = e (φ r) • Submodule.Quotient.mk (p := K) y
      rw [he]
      rfl
    have h := hw x
    rw [hx, map_zero] at h
    exact (Submodule.Quotient.mk_eq_zero K).1 h.symm
  · refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) fun y z hy hz => ?_
    · rw [hv.map_smul, RingHom.mem_ker.1 hr, zero_smul]
    · rw [map_add, hy, hz, add_zero]

end Surjective

variable {S T : Type u} [CommRing S] [CommRing T] [Algebra S T] {f : S} {M N : Type u}
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module T N] {v : M →+ N}
  (hT : IsPowerCompletion f T) (hv : (algebraMap S T).IsBaseChangeMap v)

omit f in
include hv in
/-- The tensor product maps bijectively to a change of base. -/
theorem exists_addEquiv_tensor :
    ∃ e : T ⊗[S] M ≃+ N, (∀ m, e (1 ⊗ₜ m) = v m) ∧
      ∀ (s : S) x, e (s • x) = algebraMap S T s • e x := by
  let : Module S N := Module.compHom N (algebraMap S T)
  have : IsScalarTower S T N := .of_algebraMap_smul fun _ _ => rfl
  let g : M →ₗ[S] N := { v with map_smul' := hv.map_smul }
  have hg : IsBaseChange T g := hv.isBaseChange rfl g fun _ => rfl
  refine ⟨hg.equiv.toAddEquiv, fun m => (hg.equiv_tmul 1 m).trans (one_smul T (g m)), fun s x => ?_⟩
  exact (congrArg hg.equiv (algebraMap_smul T s x).symm).trans (map_smul hg.equiv _ x)

include hT hv

/-- An element whose image is divisible by a power of the equation is divisible by it. -/
theorem mem_smul_of_isPowerCompletion {e : ℕ} {m : M} {n : N}
    (h : v m = algebraMap S T f ^ e • n) : ∃ m', f ^ e • m' = m := by
  obtain ⟨E, hE, hs⟩ := exists_addEquiv_tensor hv
  refine hT.exists_smul_eq_of_tensor (z := E.symm n) (E.injective ?_)
  rw [hs, E.apply_symm_apply, hE, h, map_pow]

/-- Modulo every power of the equation an element of the change of base comes from the module. -/
theorem exists_add_smul_of_isPowerCompletion (e : ℕ) (n : N) :
    ∃ (m : M) (y : N), n = v m + algebraMap S T f ^ e • y := by
  obtain ⟨E, hE, hs⟩ := exists_addEquiv_tensor hv
  obtain ⟨m, y, hy⟩ := hT.exists_eq_tmul_add e (E.symm n)
  exact ⟨m, E y, by rw [← map_pow, ← hs, ← hE, ← map_add, ← hy, E.apply_symm_apply]⟩

/-- An equation that is regular on the module is regular on its change of base. -/
theorem isSMulRegular_of_isPowerCompletion (hM : IsSMulRegular M f) :
    IsSMulRegular N (algebraMap S T f) := by
  obtain ⟨E, -, hs⟩ := exists_addEquiv_tensor hv
  refine fun a b hab => E.symm.injective (hT.isSMulRegular_tensor hM (E.injective ?_))
  show E (f • E.symm a) = E (f • E.symm b)
  rw [hs, hs, E.apply_symm_apply, E.apply_symm_apply]
  exact hab

variable {M' N' : Type u} [AddCommGroup M'] [AddCommGroup N'] [Module S M'] [Module T N']
  (iM : M →ₗ[S] M') (iN : N →ₗ[T] N') (θ : M' →+ N')

/-- **An element off the divisor comes from the module once its image comes from the change of
base.** -/
theorem exists_extension_of_isPowerCompletion [IsLocalizedModule (Submonoid.powers f) iM]
    (hinj : Function.Injective iN)
    (hθs : ∀ x, θ (f • x) = algebraMap S T f • θ x) (hθ : ∀ m, θ (iM m) = iN (v m))
    {a : M'} {n : N} (h : θ a = iN n) : ∃ m, iM m = a ∧ v m = n := by
  obtain ⟨⟨m, ⟨_, e, rfl⟩⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers f) iM a
  have key : ∀ (e : ℕ) (x : M'), θ (f ^ e • x) = algebraMap S T f ^ e • θ x := fun e x => by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ', mul_smul, hθs, ih, pow_succ', mul_smul]
  have hm' : f ^ e • a = iM m := hm
  have hv' : v m = algebraMap S T f ^ e • n := hinj (by
    rw [← hθ, ← hm', key, h, map_smul])
  obtain ⟨m', rfl⟩ := mem_smul_of_isPowerCompletion hT hv hv'
  rw [map_smul] at hm'
  have hu : IsUnit (algebraMap S (Module.End S M') (f ^ e)) :=
    IsLocalizedModule.map_units iM (⟨f ^ e, e, rfl⟩ : Submonoid.powers f)
  have ha : iM m' = a := ((Module.End.isUnit_iff _).1 hu).1 hm'.symm
  exact ⟨m', ha, hinj (by rw [← hθ, ha, h])⟩

end LanglandsSpectral
