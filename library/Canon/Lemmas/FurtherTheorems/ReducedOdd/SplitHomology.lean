/-
Splitting the homology of a complex by two commuting operators.
-/
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod

/-!
# Splitting homology

Two operators `δ` and `w` on a module that commute with a differential `d` and satisfy `δ² = 0`
and `δ w + w δ = 1` split the module into the kernel of `δ` and a copy of it, and the homology
accordingly, degree by degree.
-/

namespace FurtherTheorems.ReducedOdd

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The cycles of `d` in `P` modulo the boundaries of `P₀`. -/
abbrev Subquotient (d : Module.End R M) (P₀ P : Submodule R M) : Type _ :=
  ↥(LinearMap.ker d ⊓ P) ⧸ (P₀.map d).comap (LinearMap.ker d ⊓ P).subtype

/-- **Splitting homology.**  Let `δ` and `w` commute with `d`, with `δ² = 0` and
`δ w + w δ = 1`, and let `δ` take `P` to `Q` and `w` take `Q` to `P`, and likewise for `P₀` and
`Q₀`.  Then the homology at `P` is the sum of the homologies of the kernel of `δ` at `P` and at
`Q`. -/
theorem nonempty_subquotient_equiv_prod {d δ w : Module.End R M} {P₀ P Q₀ Q : Submodule R M}
    (hδ : ∀ x, δ (δ x) = 0) (hsum : ∀ x, δ (w x) + w (δ x) = x)
    (hδd : ∀ x, δ (d x) = d (δ x)) (hwd : ∀ x, w (d x) = d (w x))
    (hδP : ∀ x ∈ P, δ x ∈ Q) (hwQ : ∀ x ∈ Q, w x ∈ P)
    (hδP₀ : ∀ x ∈ P₀, δ x ∈ Q₀) (hwQ₀ : ∀ x ∈ Q₀, w x ∈ P₀) :
    Nonempty (Subquotient d P₀ P ≃ₗ[R]
      Subquotient d (P₀ ⊓ LinearMap.ker δ) (P ⊓ LinearMap.ker δ) ×
        Subquotient d (Q₀ ⊓ LinearMap.ker δ) (Q ⊓ LinearMap.ker δ)) := by
  have hδw : ∀ x, δ (w x) = x - w (δ x) := fun x => eq_sub_of_add_eq (hsum x)
  have h1 : ∀ x ∈ LinearMap.ker d ⊓ P, (δ ∘ₗ w) x ∈ LinearMap.ker d ⊓ (P ⊓ LinearMap.ker δ) := by
    rintro x ⟨hx, hxP⟩
    refine ⟨?_, ?_, hδ _⟩
    · change d (δ (w x)) = 0
      rw [← hδd, ← hwd, LinearMap.mem_ker.1 hx, map_zero, map_zero]
    · rw [LinearMap.comp_apply, hδw]
      exact P.sub_mem hxP (hwQ _ (hδP _ hxP))
  have h2 : ∀ x ∈ LinearMap.ker d ⊓ P, δ x ∈ LinearMap.ker d ⊓ (Q ⊓ LinearMap.ker δ) := by
    rintro x ⟨hx, hxP⟩
    refine ⟨?_, hδP _ hxP, hδ _⟩
    change d (δ x) = 0
    rw [← hδd, LinearMap.mem_ker.1 hx, map_zero]
  let f : ↥(LinearMap.ker d ⊓ P) →ₗ[R]
      Subquotient d (P₀ ⊓ LinearMap.ker δ) (P ⊓ LinearMap.ker δ) ×
        Subquotient d (Q₀ ⊓ LinearMap.ker δ) (Q ⊓ LinearMap.ker δ) :=
    (Submodule.mkQ _ ∘ₗ (δ ∘ₗ w).restrict h1).prod (Submodule.mkQ _ ∘ₗ δ.restrict h2)
  have hf : Function.Surjective f := by
    rintro ⟨y, z⟩
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    have hyδ : δ y = 0 := hy.2.2
    have hzδ : δ z = 0 := hz.2.2
    have ez : δ (w z) = z := by rw [hδw, hzδ, map_zero, sub_zero]
    have ey : δ (w y) = y := by rw [hδw, hyδ, map_zero, sub_zero]
    refine ⟨⟨y + w z, ?_, P.add_mem hy.2.1 (hwQ _ hz.2.1)⟩, Prod.ext ?_ ?_⟩
    · change d (y + w z) = 0
      rw [map_add, ← hwd, LinearMap.mem_ker.1 hy.1, LinearMap.mem_ker.1 hz.1, map_zero, add_zero]
    · refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
      show δ (w (y + w z)) = y
      rw [hδw, map_add, hyδ, ez, zero_add, add_sub_cancel_right]
    · refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
      show δ (y + w z) = z
      rw [map_add, hyδ, ez, zero_add]
  have hk : LinearMap.ker f = (P₀.map d).comap (LinearMap.ker d ⊓ P).subtype := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Prod.ext_iff]
    have e1 : (f ⟨x, hx⟩).1 = 0 ↔ δ (w x) ∈ (P₀ ⊓ LinearMap.ker δ).map d :=
      Submodule.Quotient.mk_eq_zero _
    have e2 : (f ⟨x, hx⟩).2 = 0 ↔ δ x ∈ (Q₀ ⊓ LinearMap.ker δ).map d :=
      Submodule.Quotient.mk_eq_zero _
    rw [Prod.fst_zero, Prod.snd_zero, e1, e2]
    constructor
    · rintro ⟨⟨y, hy, ey⟩, z, hz, ez⟩
      refine ⟨y + w z, P₀.add_mem hy.1 (hwQ₀ _ hz.1), ?_⟩
      rw [map_add, ey, ← hwd, ez, hsum]
      rfl
    · rintro ⟨u, hu, eu⟩
      change d u = x at eu
      subst eu
      refine ⟨⟨δ (w u), ⟨?_, hδ _⟩, by rw [← hδd, ← hwd]⟩, δ u, ⟨hδP₀ _ hu, hδ _⟩, (hδd u).symm⟩
      rw [hδw]
      exact P₀.sub_mem hu (hwQ₀ _ (hδP₀ _ hu))
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hf)⟩

/-- Under the hypotheses of the splitting and `w² = 0`, the homology of the kernel of `w` at `P` is
that of the kernel of `δ` at `Q`. -/
theorem nonempty_subquotient_equiv {d δ w : Module.End R M} {P₀ P Q₀ Q : Submodule R M}
    (hδ : ∀ x, δ (δ x) = 0) (hw : ∀ x, w (w x) = 0) (hsum : ∀ x, δ (w x) + w (δ x) = x)
    (hδd : ∀ x, δ (d x) = d (δ x)) (hwd : ∀ x, w (d x) = d (w x))
    (hδP : ∀ x ∈ P, δ x ∈ Q) (hwQ : ∀ x ∈ Q, w x ∈ P)
    (hδP₀ : ∀ x ∈ P₀, δ x ∈ Q₀) (hwQ₀ : ∀ x ∈ Q₀, w x ∈ P₀) :
    Nonempty (Subquotient d (P₀ ⊓ LinearMap.ker w) (P ⊓ LinearMap.ker w) ≃ₗ[R]
      Subquotient d (Q₀ ⊓ LinearMap.ker δ) (Q ⊓ LinearMap.ker δ)) := by
  have e1 : ∀ x, w x = 0 → w (δ x) = x := fun x hx => by
    have := hsum x
    rwa [hx, map_zero, zero_add] at this
  have e2 : ∀ x, δ x = 0 → δ (w x) = x := fun x hx => by
    have := hsum x
    rwa [hx, map_zero, add_zero] at this
  have h1 : ∀ x ∈ LinearMap.ker d ⊓ (P ⊓ LinearMap.ker w),
      δ x ∈ LinearMap.ker d ⊓ (Q ⊓ LinearMap.ker δ) := by
    rintro x ⟨hx, hxP, -⟩
    refine ⟨?_, hδP _ hxP, hδ _⟩
    change d (δ x) = 0
    rw [← hδd, LinearMap.mem_ker.1 hx, map_zero]
  have h2 : ∀ x ∈ LinearMap.ker d ⊓ (Q ⊓ LinearMap.ker δ),
      w x ∈ LinearMap.ker d ⊓ (P ⊓ LinearMap.ker w) := by
    rintro x ⟨hx, hxQ, -⟩
    refine ⟨?_, hwQ _ hxQ, hw _⟩
    change d (w x) = 0
    rw [← hwd, LinearMap.mem_ker.1 hx, map_zero]
  let e : ↥(LinearMap.ker d ⊓ (P ⊓ LinearMap.ker w)) ≃ₗ[R]
      ↥(LinearMap.ker d ⊓ (Q ⊓ LinearMap.ker δ)) :=
    LinearEquiv.ofLinearMap (δ.restrict h1) (w.restrict h2)
      (LinearMap.ext fun x => Subtype.ext (e2 x.1 x.2.2.2))
      (LinearMap.ext fun x => Subtype.ext (e1 x.1 x.2.2.2))
  refine ⟨Submodule.Quotient.equiv _ _ e ?_⟩
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨u, hu, eu⟩, hyx⟩
    exact ⟨δ u, ⟨hδP₀ _ hu.1, hδ _⟩, by
      rw [← hδd, eu]
      exact congrArg Subtype.val hyx⟩
  · rintro ⟨u, hu, eu⟩
    change d u = x at eu
    refine ⟨⟨w x, h2 x hx⟩, ⟨w u, ⟨hwQ₀ _ hu.1, hw _⟩, by rw [← hwd, eu]; rfl⟩, Subtype.ext ?_⟩
    exact e2 x hx.2.2

end FurtherTheorems.ReducedOdd
