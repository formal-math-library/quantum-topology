/-
The cocycle identity and the invariance of Wall's triple index.
-/
import Canon.LinearAlgebra.WallTripleIndex
import Canon.Lemmas.LinearAlgebra.MaslovCocycle

/-!
# The cocycle identity of Wall's triple index

Wall's triple index `σ(A, B, C)` of three isotropic subspaces of a real vector space of finite
dimension is the Maslov index `μ(B, A, C)`.  So for an alternating form and four Lagrangian
subspaces the cocycle identity of the Maslov index gives
`σ(B, C, D) - σ(A, C, D) + σ(A, B, D) - σ(A, B, C) = 0`.

The triple index is also invariant under isomorphisms of spaces with bilinear forms, in any
dimension: for a linear isomorphism `φ` from `W'` onto `W` with `ω (φ a) (φ b) = ω' a b`, the
triple index for `ω'` of three isotropic subspaces of `W'` is the triple index for `ω` of their
images, and the triple index for `ω` of three isotropic subspaces of `W` is the triple index for
`ω'` of their preimages.

## Main results

* `LinearMap.BilinForm.maslovIndexB_eq_wallTripleIndex`: `μ(B, A, C) = σ(A, B, C)`.
* `LinearMap.BilinForm.wallTripleIndex_cocycle`: the cocycle identity.
* `LinearMap.BilinForm.wallTripleIndex_eq_of_map_eq`, `LinearMap.BilinForm.wallTripleIndex_comap`:
  invariance under isomorphisms.
-/

open QuadraticMap

namespace LinearMap.BilinForm

variable {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
  {ω : LinearMap.BilinForm ℝ W} {ω' : LinearMap.BilinForm ℝ W'}

section Maslov

variable [FiniteDimensional ℝ W] {A B C D : Submodule ℝ W}

/-- For a space of finite dimension, the Maslov index `μ(B, A, C)` of three isotropic subspaces
is Wall's triple index `σ(A, B, C)`. -/
theorem maslovIndexB_eq_wallTripleIndex (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    ω.maslovIndexB B A C = wallTripleIndex ω hA hB hC := by
  have hmem : ∀ x : W × W, x ∈ maslovDomain B A C ↔ x.1 ∈ B ∧ x.2 ∈ A ∧ x.1 + x.2 ∈ C :=
    fun x => by simp [maslovDomain, and_assoc]
  let g : maslovDomain B A C →ₗ[ℝ] wallSolutions A B C :=
    ((LinearMap.snd ℝ W W).prod (LinearMap.fst ℝ W W)).restrict fun x hx => by
      obtain ⟨hb, ha, hc⟩ := (hmem x).1 hx
      refine mem_wallSolutions.2 ⟨ha, hb, ?_⟩
      simpa [add_comm] using hc
  have hg : ∀ x, (g x : W × W) = ((x : W × W).2, (x : W × W).1) := fun x => rfl
  have hs : Function.Surjective (wallClass A B C ∘ₗ g) := by
    intro u
    obtain ⟨p, rfl⟩ := wallClass_surjective A B C u
    obtain ⟨ha, hb, hc⟩ := mem_wallSolutions.1 p.2
    refine ⟨⟨((p : W × W).2, (p : W × W).1), (hmem _).2 ⟨hb, ha, ?_⟩⟩, rfl⟩
    simpa [add_comm] using hc
  have e : maslovForm ω B A C =
      (wallForm ω hA hB hC).toQuadraticMap.comp (wallClass A B C ∘ₗ g) := by
    ext x
    obtain ⟨-, ha, -⟩ := (hmem _).1 x.2
    have h := hA _ ha _ ha
    change ω (x : W × W).2 ((x : W × W).1 + (x : W × W).2) = _
    simp [hg, h]
  rw [maslovIndexB, e, Goeritz.sigPos_comp_of_surjective _ _ hs,
    Goeritz.sigNeg_comp_of_surjective _ _ hs]
  rfl

/-- **The cocycle identity of Wall's triple index.**  For an alternating form on a real vector
space of finite dimension and Lagrangian subspaces `A`, `B`, `C`, `D`,
`σ(B, C, D) - σ(A, C, D) + σ(A, B, D) - σ(A, B, C) = 0`. -/
theorem wallTripleIndex_cocycle (hω : ω.IsAlt) (LA : ω.IsLagrangianB A) (LB : ω.IsLagrangianB B)
    (LC : ω.IsLagrangianB C) (LD : ω.IsLagrangianB D) (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0)
    (hD : ∀ x ∈ D, ∀ y ∈ D, ω x y = 0) :
    wallTripleIndex ω hB hC hD - wallTripleIndex ω hA hC hD + wallTripleIndex ω hA hB hD -
      wallTripleIndex ω hA hB hC = 0 := by
  rw [← maslovIndexB_eq_wallTripleIndex hB hC hD, ← maslovIndexB_eq_wallTripleIndex hA hC hD,
    ← maslovIndexB_eq_wallTripleIndex hA hB hD, ← maslovIndexB_eq_wallTripleIndex hA hB hC,
    maslovIndexB_rotate hω LC LB LA]
  have h := maslovIndexB_cocycle hω LC LB LA LD
  omega

end Maslov

section Invariance

/-- **Invariance of Wall's triple index.**  For a linear isomorphism `φ` from `W'` onto `W` with
`ω (φ a) (φ b) = ω' a b`, the triple index for `ω'` of three isotropic subspaces of `W'` is the
triple index for `ω` of their images under `φ`. -/
theorem wallTripleIndex_eq_of_map_eq (φ : W' ≃ₗ[ℝ] W) (h : ∀ a b, ω (φ a) (φ b) = ω' a b)
    {A' B' C' : Submodule ℝ W'} {A B C : Submodule ℝ W}
    (eA : A'.map (φ : W' →ₗ[ℝ] W) = A) (eB : B'.map (φ : W' →ₗ[ℝ] W) = B)
    (eC : C'.map (φ : W' →ₗ[ℝ] W) = C) (hA' : ∀ x ∈ A', ∀ y ∈ A', ω' x y = 0)
    (hB' : ∀ x ∈ B', ∀ y ∈ B', ω' x y = 0) (hC' : ∀ x ∈ C', ∀ y ∈ C', ω' x y = 0)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    wallTripleIndex ω' hA' hB' hC' = wallTripleIndex ω hA hB hC := by
  subst eA eB eC
  have h₁ : (A' ⊓ (B' ⊔ C')).map (φ : W' →ₗ[ℝ] W) =
      A'.map (φ : W' →ₗ[ℝ] W) ⊓ (B'.map (φ : W' →ₗ[ℝ] W) ⊔ C'.map (φ : W' →ₗ[ℝ] W)) := by
    rw [Submodule.map_inf _ φ.injective, Submodule.map_sup]
  have h₂ : ((A' ⊓ B') ⊔ (A' ⊓ C')).map (φ : W' →ₗ[ℝ] W) =
      (A'.map (φ : W' →ₗ[ℝ] W) ⊓ B'.map (φ : W' →ₗ[ℝ] W)) ⊔
        (A'.map (φ : W' →ₗ[ℝ] W) ⊓ C'.map (φ : W' →ₗ[ℝ] W)) := by
    rw [Submodule.map_sup, Submodule.map_inf _ φ.injective, Submodule.map_inf _ φ.injective]
  let f := φ.ofSubmodules _ _ h₁
  have h₃ : (((A' ⊓ B') ⊔ (A' ⊓ C')).submoduleOf (A' ⊓ (B' ⊔ C'))).map f.toLinearMap =
      ((A'.map (φ : W' →ₗ[ℝ] W) ⊓ B'.map (φ : W' →ₗ[ℝ] W)) ⊔
        (A'.map (φ : W' →ₗ[ℝ] W) ⊓ C'.map (φ : W' →ₗ[ℝ] W))).submoduleOf _ := by
    ext x
    rw [Submodule.mem_map_equiv]
    change ((f.symm x : ↥(A' ⊓ (B' ⊔ C'))) : W') ∈ (A' ⊓ B') ⊔ (A' ⊓ C') ↔
      (x : W) ∈ (A'.map (φ : W' →ₗ[ℝ] W) ⊓ B'.map (φ : W' →ₗ[ℝ] W)) ⊔
        (A'.map (φ : W' →ₗ[ℝ] W) ⊓ C'.map (φ : W' →ₗ[ℝ] W))
    rw [← h₂, Submodule.mem_map_equiv]
    rfl
  let g := Submodule.Quotient.equiv _ _ f h₃
  have hg : ∀ p : wallSolutions A' B' C', ∃ q : wallSolutions (A'.map (φ : W' →ₗ[ℝ] W))
      (B'.map (φ : W' →ₗ[ℝ] W)) (C'.map (φ : W' →ₗ[ℝ] W)),
      g (wallClass A' B' C' p) = wallClass _ _ _ q ∧
        (q : W × W) = (φ (p : W' × W').1, φ (p : W' × W').2) := by
    intro p
    obtain ⟨ha, hb, hc⟩ := mem_wallSolutions.1 p.2
    refine ⟨⟨(φ (p : W' × W').1, φ (p : W' × W').2), mem_wallSolutions.2
      ⟨Submodule.mem_map_of_mem ha, Submodule.mem_map_of_mem hb, ?_⟩⟩, rfl, rfl⟩
    rw [← map_add]
    exact Submodule.mem_map_of_mem hc
  have he : Equivalent (wallForm ω' hA' hB' hC').toQuadraticMap
      (wallForm ω hA hB hC).toQuadraticMap :=
    ⟨{ toLinearEquiv := g
       map_app' := fun u => by
        obtain ⟨p, rfl⟩ := wallClass_surjective A' B' C' u
        obtain ⟨q, hq, hq'⟩ := hg p
        change (wallForm ω hA hB hC) (g (wallClass A' B' C' p)) (g (wallClass A' B' C' p)) =
          (wallForm ω' hA' hB' hC') (wallClass A' B' C' p) (wallClass A' B' C' p)
        rw [hq, wallForm_wallClass, wallForm_wallClass, hq', h] }⟩
  unfold wallTripleIndex
  rw [he.sigPos_eq, he.sigNeg_eq]

/-- **Invariance of Wall's triple index, for preimages.**  For a bijective linear map `φ` from
`W'` to `W` with `ω (φ a) (φ b) = ω' a b`, the triple index for `ω'` of the preimages under `φ`
of three isotropic subspaces of `W` is their triple index for `ω`. -/
theorem wallTripleIndex_comap (φ : W' →ₗ[ℝ] W) (hφ : Function.Bijective φ)
    (h : ∀ a b, ω (φ a) (φ b) = ω' a b) {A B C : Submodule ℝ W}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) (hA' : ∀ x ∈ A.comap φ, ∀ y ∈ A.comap φ, ω' x y = 0)
    (hB' : ∀ x ∈ B.comap φ, ∀ y ∈ B.comap φ, ω' x y = 0)
    (hC' : ∀ x ∈ C.comap φ, ∀ y ∈ C.comap φ, ω' x y = 0) :
    wallTripleIndex ω' hA' hB' hC' = wallTripleIndex ω hA hB hC :=
  wallTripleIndex_eq_of_map_eq (LinearEquiv.ofBijective φ hφ) h
    (Submodule.map_comap_eq_of_surjective hφ.2 A) (Submodule.map_comap_eq_of_surjective hφ.2 B)
    (Submodule.map_comap_eq_of_surjective hφ.2 C) hA' hB' hC' hA hB hC

end Invariance

end LinearMap.BilinForm
