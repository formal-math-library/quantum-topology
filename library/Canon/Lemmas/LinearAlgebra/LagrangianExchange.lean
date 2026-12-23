/-
Lagrangian submodules through a given vector which share a hyperplane with a given one.
-/
import Canon.Lemmas.LinearAlgebra.Lagrangian
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Tactic.LinearCombination

/-!
# Exchange of a vector in a Lagrangian submodule

For an alternating form over a domain, let `A` be a Lagrangian submodule and `b` a vector outside
it.  The vectors orthogonal to `b` and to the part of `A` orthogonal to `b` form a Lagrangian
submodule, which contains `b` and meets `A` in this part.

## Main results

* `Submodule.finrank_inf_add_one`: the kernel of a functional has corank one.
* `LinearMap.BilinForm.IsLagrangianB.exists_exchange`: the exchange.
-/

/-- The part of a submodule where a functional which is not zero on it vanishes has corank one. -/
theorem Submodule.finrank_inf_add_one {R V : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup V] [Module R V] {A A' : Submodule R V} [Module.Finite R A] {f : V →ₗ[R] R}
    (hf : ∃ a ∈ A, f a ≠ 0) (h : ∀ x ∈ A, x ∈ A' ↔ f x = 0) :
    Module.finrank R ↥(A ⊓ A') + 1 = Module.finrank R A := by
  have hker : (LinearMap.ker (f.domRestrict A)).map A.subtype = A ⊓ A' := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, (h y y.2).2 hy⟩
    · exact fun hx => ⟨⟨x, hx.1⟩, (h x hx.1).1 hx.2, rfl⟩
  have hrange : Module.finrank R (LinearMap.range (f.domRestrict A)) = 1 := by
    refine le_antisymm ((Submodule.finrank_le _).trans (Module.finrank_self R).le) ?_
    obtain ⟨a, ha, hfa⟩ := hf
    rw [Submodule.one_le_finrank_iff, Ne, LinearMap.range_eq_bot]
    exact fun h0 => hfa (LinearMap.congr_fun h0 ⟨a, ha⟩)
  have hsum := (LinearMap.ker (f.domRestrict A)).finrank_quotient_add_finrank
  rw [(f.domRestrict A).quotKerEquivRange.finrank_eq, hrange] at hsum
  rw [← hsum, add_comm, ← hker, ← LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective A.subtype A.injective_subtype _)]

/-- Two vectors of a submodule `A` which meets `B` in corank one have a combination in `B`. -/
theorem Submodule.exists_smul_add_smul_mem {R V : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup V] [Module R V] {A B : Submodule R V} [Module.Finite R A]
    (h : Module.finrank R ↥(A ⊓ B) + 1 = Module.finrank R A) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    ∃ s t : R, (s ≠ 0 ∨ t ≠ 0) ∧ s • x + t • y ∈ B := by
  have hmap : (B.comap A.subtype).map A.subtype = A ⊓ B := A.map_comap_subtype B
  have hsum := (B.comap A.subtype).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective A.subtype A.injective_subtype _), hmap]
    at hsum
  have hlin : ¬ LinearIndependent R ![(B.comap A.subtype).mkQ ⟨x, hx⟩,
      (B.comap A.subtype).mkQ ⟨y, hy⟩] := fun hli => by
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  rw [LinearIndependent.pair_iff] at hlin
  push Not at hlin
  obtain ⟨s, t, hst, h0⟩ := hlin
  refine ⟨s, t, ?_, ?_⟩
  · by_cases hs : s = 0
    · exact Or.inr (h0 hs)
    · exact Or.inl hs
  · rwa [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hst

namespace LinearMap.BilinForm

variable {R V : Type*} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
  {β : LinearMap.BilinForm R V} {A : Submodule R V}

/-- **Exchange of a vector**: the vectors orthogonal to a vector `b` outside a Lagrangian submodule
`A`, and to the part of `A` orthogonal to `b`, form a Lagrangian submodule. -/
theorem IsLagrangianB.exists_exchange (hβ : β.IsAlt) (hA : β.IsLagrangianB A) {b : V}
    (hb : b ∉ A) : ∃ A' : Submodule R V, β.IsLagrangianB A' ∧
      ∀ x, x ∈ A' ↔ β x b = 0 ∧ ∀ y ∈ A, β y b = 0 → β x y = 0 := by
  obtain ⟨a, ha, hab⟩ : ∃ a ∈ A, β a b ≠ 0 := by
    by_contra! h
    exact hb (hA.mem_of_forall_apply_eq_zero hβ fun y hy => by rw [← hβ.neg_eq, h y hy, neg_zero])
  let A' : Submodule R V :=
    { carrier := {x | β x b = 0 ∧ ∀ y ∈ A, β y b = 0 → β x y = 0}
      add_mem' := fun {x y} hx hy => ⟨by rw [map_add, LinearMap.add_apply, hx.1, hy.1, add_zero],
        fun z hz hzb => by
          rw [map_add, LinearMap.add_apply, hx.2 z hz hzb, hy.2 z hz hzb, add_zero]⟩
      zero_mem' := by simp
      smul_mem' := fun r x hx => ⟨by rw [map_smul, LinearMap.smul_apply, hx.1, smul_zero],
        fun z hz hzb => by rw [map_smul, LinearMap.smul_apply, hx.2 z hz hzb, smul_zero]⟩ }
  have hmem : ∀ x, x ∈ A' ↔ β x b = 0 ∧ ∀ y ∈ A, β y b = 0 → β x y = 0 := fun _ => Iff.rfl
  refine ⟨A', isLagrangian_of_forall_mem_iff fun x => ⟨fun hx c hc => ?_, fun hx => ⟨?_, ?_⟩⟩, hmem⟩
  · -- a multiple of `c` is a vector of `A` orthogonal to `b` plus a multiple of `b`
    have hy : β a b • c - β a c • b ∈ A := by
      refine hA.mem_of_forall_apply_eq_zero hβ fun a' ha' => ?_
      have h := hc.2 (β a b • a' - β a' b • a) (A.sub_mem (A.smul_mem _ ha') (A.smul_mem _ ha))
        (by simp [mul_comm])
      have h1 : β a b * β c a' - β a' b * β c a = 0 := by simpa using h
      have h2 : β b a' = -β a' b := (hβ.neg_eq a' b).symm
      have h3 : β a c = -β c a := (hβ.neg_eq c a).symm
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h2, h3]
      linear_combination h1
    have hyb : β (β a b • c - β a c • b) b = 0 := by
      simp [hc.1, hβ.self_eq_zero b]
    have h := hx.2 _ hy hyb
    rw [map_sub, map_smul, map_smul, hx.1, smul_zero, sub_zero, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hab
  · exact hx b ⟨hβ.self_eq_zero b, fun y _ hyb => by rw [← hβ.neg_eq, hyb, neg_zero]⟩
  · exact fun y hy hyb => hx y ⟨hyb, fun z hz _ => hA.1 y hy z hz⟩

end LinearMap.BilinForm
