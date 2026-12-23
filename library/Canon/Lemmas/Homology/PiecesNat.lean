import Canon.Lemmas.Homology.Pieces

/-!
# Homology of a complex identified with the pieces of a differential module

A cochain complex indexed by `ℕ` whose terms are identified with submodules `P a` of one module,
compatibly with an endomorphism `d` of it, has as homology the cycles of `d` in `P a` modulo the
image of `P (a - 1)`, provided `P (-1) = ⊥`.
-/

open CategoryTheory

namespace ModuleComplex

universe u v

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Homology of an `ℕ`-indexed complex carried by pieces of a differential module. -/
theorem nonempty_homology_linearEquiv_subquotient (C : CochainComplex (ModuleCat.{v} R) ℕ)
    (d : M →ₗ[R] M) (P : ℤ → Submodule R M) (hP : P (-1) = ⊥) (e : ∀ a : ℕ, C.X a ≃ₗ[R] P a)
    (he : ∀ (a : ℕ) (x : C.X a),
      (e (a + 1) ((C.d a (a + 1)).hom x) : M) = d (e a x)) (a : ℕ) :
    Nonempty (C.homology a ≃ₗ[R] (↥(LinearMap.ker d ⊓ P a) ⧸
      ((P ((a : ℤ) - 1)).map d).comap (LinearMap.ker d ⊓ P a).subtype)) := by
  obtain ⟨p, hp⟩ : ∃ p, (ComplexShape.up ℕ).prev a = p := ⟨_, rfl⟩
  let E := (C.homologyIsoSc' p a (a + 1) hp (by simp)) ≪≫
    (C.sc' p a (a + 1)).moduleCatHomologyIso
  have hk : (LinearMap.ker (C.d a (a + 1)).hom).map
      ((P (a : ℤ)).subtype ∘ₗ (e a).toLinearMap) = LinearMap.ker d ⊓ P a := by
    ext m
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, (e a x).2⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hx
      change d (e a x) = 0
      rw [← he a x, hx, map_zero, Submodule.coe_zero]
    · rintro ⟨hm, hmP⟩
      refine ⟨(e a).symm ⟨m, hmP⟩, ?_, by simp⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      apply (e (a + 1)).injective
      apply Subtype.ext
      rw [he, LinearEquiv.apply_symm_apply, map_zero, Submodule.coe_zero]
      exact hm
  have hinj : Function.Injective ((P (a : ℤ)).subtype ∘ₗ (e a).toLinearMap) :=
    (P (a : ℤ)).injective_subtype.comp (e a).injective
  let θ := (Submodule.equivMapOfInjective _ hinj (LinearMap.ker (C.d a (a + 1)).hom)).trans
    (LinearEquiv.ofEq _ _ hk)
  refine ⟨E.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ θ ?_)⟩
  ext y
  rw [Submodule.mem_map, Submodule.mem_comap, Submodule.mem_map]
  cases a with
  | zero =>
    rw [CochainComplex.prev_nat_zero] at hp
    subst hp
    have hC : C.d 0 0 = 0 := C.shape _ _ (by simp)
    constructor
    · rintro ⟨x, ⟨w, rfl⟩, rfl⟩
      refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero]
      have hw : ((C.sc' 0 0 (0 + 1)).moduleCatToCycles w).1 = 0 := by
        change (C.d 0 0).hom w = 0
        rw [hC]
        rfl
      exact ((congrArg (fun z => (e 0 z : M)) hw).trans
        (congrArg Subtype.val (map_zero (e 0)))).symm
    · rintro ⟨m, hm, hmy⟩
      have hm0 : m = 0 := by simpa [hP] using hm
      refine ⟨0, zero_mem _, ?_⟩
      apply Subtype.ext
      simpa [hm0] using hmy
  | succ b =>
    rw [CochainComplex.prev_nat_succ] at hp
    subst hp
    have hb : ((b + 1 : ℕ) : ℤ) - 1 = (b : ℤ) := by omega
    constructor
    · rintro ⟨x, ⟨w, rfl⟩, rfl⟩
      exact ⟨e b w, hb.symm ▸ (e b w).2, (he b w).symm⟩
    · rintro ⟨m, hm, hmy⟩
      refine ⟨(C.sc' b (b + 1) (b + 1 + 1)).moduleCatToCycles ((e b).symm ⟨m, hb ▸ hm⟩),
        ⟨_, rfl⟩, Subtype.ext ?_⟩
      refine Eq.trans ?_ hmy
      exact (he b _).trans (by rw [LinearEquiv.apply_symm_apply])

end ModuleComplex
