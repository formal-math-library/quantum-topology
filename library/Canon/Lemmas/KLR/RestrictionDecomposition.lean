import Canon.KLR.GrothendieckRing
import Canon.Lemmas.GradedModule.Basic

/-!
# Restriction decompositions of products

Restriction decompositions `1_{ν',ν''} X = ⨁ₐ M a ⊠ N a` and `1_{ν',ν''} Y = ⨁ₐ M' a ⊠ N' a` of
graded `R(ν' + ν'')`-modules (`KLRAlgebra.IsRestrictionDecomposition`) give one of the product
`X × Y`. The decomposition of a shift is `KLRAlgebra.IsRestrictionDecomposition.shift`.

## Main results

* `KLRAlgebra.IsRestrictionDecomposition.prod`: the decomposition of `X × Y` by the two
  families, one after the other.
-/

universe u v

open scoped TensorProduct DirectSum

namespace KLRAlgebra

open GradedModuleCatB

variable {I : Type u} {k : Type v} [Field k] {c : I → I → ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsHomogeneous c Q)] {ν' ν'' : Multiset I}

/-- Restriction decompositions of `X` by the first `n` modules of two families and of `Y` by the
last `n'` modules give a restriction decomposition of the product `X × Y` by the families. -/
theorem IsRestrictionDecomposition.prod_of_castAdd_of_natAdd
    {X Y : GradedModuleCatB (grading c Q (ν' + ν''))}
    {n n' : ℕ} {M₂ : Fin (n + n') → GradedModuleCatB (grading c Q ν')}
    {N₂ : Fin (n + n') → GradedModuleCatB (grading c Q ν'')}
    (h : IsRestrictionDecomposition c Q X (fun i => M₂ (Fin.castAdd n' i))
      (fun i => N₂ (Fin.castAdd n' i)))
    (h' : IsRestrictionDecomposition c Q Y (fun j => M₂ (Fin.natAdd n j))
      (fun j => N₂ (Fin.natAdd n j))) :
    IsRestrictionDecomposition c Q (X.prod Y) M₂ N₂ := by
  unfold IsRestrictionDecomposition at h h' ⊢
  obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨φ', h₁', h₂', h₃', h₄'⟩ := h'
  let _ (a : Fin (n + n')) : Module k (M₂ a) :=
    Module.compHom (M₂ a) (algebraMap k (KLRAlgebra Q ν'))
  let _ (a : Fin (n + n')) : Module k (N₂ a) :=
    Module.compHom (N₂ a) (algebraMap k (KLRAlgebra Q ν''))
  let _ : Module k X := Module.compHom X (algebraMap k (KLRAlgebra Q (ν' + ν'')))
  let _ : Module k Y := Module.compHom Y (algebraMap k (KLRAlgebra Q (ν' + ν'')))
  let _ : Module k (X.prod Y) :=
    Module.compHom (X.prod Y) (algebraMap k (KLRAlgebra Q (ν' + ν'')))
  let iX : X →ₗ[k] X.prod Y :=
    { toFun := fun x => ((x, 0) : X × Y)
      map_add' := fun x y => Prod.ext rfl (add_zero 0).symm
      map_smul' := fun r x => Prod.ext rfl (smul_zero _).symm }
  let iY : Y →ₗ[k] X.prod Y :=
    { toFun := fun y => ((0, y) : X × Y)
      map_add' := fun x y => Prod.ext (add_zero 0).symm rfl
      map_smul' := fun r x => Prod.ext (smul_zero _).symm rfl }
  let ψ : ∀ a, M₂ a →ₗ[k] N₂ a →ₗ[k] X.prod Y := fun a =>
    Fin.addCases (motive := fun a => M₂ a →ₗ[k] N₂ a →ₗ[k] X.prod Y)
      (fun i => (φ i).compr₂ iX) (fun j => (φ' j).compr₂ iY) a
  have hψl : ∀ i, ψ (Fin.castAdd n' i) = (φ i).compr₂ iX := fun i => Fin.addCases_left i
  have hψr : ∀ j, ψ (Fin.natAdd n j) = (φ' j).compr₂ iY := fun j => Fin.addCases_right j
  let Φ := DirectSum.toModule k (Fin (n + n')) (X.prod Y) fun a => TensorProduct.lift (ψ a)
  let Φ₁ := DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)
  let Φ₂ := DirectSum.toModule k (Fin n') Y fun a => TensorProduct.lift (φ' a)
  let J₁ : (⨁ i : Fin n, M₂ (Fin.castAdd n' i) ⊗[k] N₂ (Fin.castAdd n' i)) →ₗ[k]
      ⨁ a, M₂ a ⊗[k] N₂ a :=
    DirectSum.toModule k (Fin n) _ fun i =>
      DirectSum.lof k (Fin (n + n')) (fun a => M₂ a ⊗[k] N₂ a) (Fin.castAdd n' i)
  let J₂ : (⨁ j : Fin n', M₂ (Fin.natAdd n j) ⊗[k] N₂ (Fin.natAdd n j)) →ₗ[k]
      ⨁ a, M₂ a ⊗[k] N₂ a :=
    DirectSum.toModule k (Fin n') _ fun j =>
      DirectSum.lof k (Fin (n + n')) (fun a => M₂ a ⊗[k] N₂ a) (Fin.natAdd n j)
  have hΦ₁ : ∀ t, Φ (J₁ t) = ((Φ₁ t, 0) : X × Y) := by
    intro t
    have : Φ ∘ₗ J₁ = iX ∘ₗ Φ₁ := by
      refine DirectSum.linearMap_ext k fun i => TensorProduct.ext' fun m x => ?_
      simp [Φ, J₁, Φ₁, hψl]
    exact LinearMap.congr_fun this t
  have hΦ₂ : ∀ t, Φ (J₂ t) = ((0, Φ₂ t) : X × Y) := by
    intro t
    have : Φ ∘ₗ J₂ = iY ∘ₗ Φ₂ := by
      refine DirectSum.linearMap_ext k fun i => TensorProduct.ext' fun m x => ?_
      simp [Φ, J₂, Φ₂, hψr]
    exact LinearMap.congr_fun this t
  have hJ : ∀ t, ∃ t₁ t₂, t = J₁ t₁ + J₂ t₂ := by
    intro t
    induction t using DirectSum.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | of a x =>
      induction a using Fin.addCases with
      | left i =>
        exact ⟨DirectSum.lof k (Fin n) (fun i => M₂ (Fin.castAdd n' i) ⊗[k]
          N₂ (Fin.castAdd n' i)) i x, 0, by simp [J₁]; rfl⟩
      | right j =>
        exact ⟨0, DirectSum.lof k (Fin n') (fun j => M₂ (Fin.natAdd n j) ⊗[k]
          N₂ (Fin.natAdd n j)) j x, by simp [J₂]; rfl⟩
    | add t t' ih ih' =>
      obtain ⟨t₁, t₂, rfl⟩ := ih
      obtain ⟨t₁', t₂', rfl⟩ := ih'
      exact ⟨t₁ + t₁', t₂ + t₂', by simp only [map_add]; abel⟩
  have hΦ : ∀ t₁ t₂, Φ (J₁ t₁ + J₂ t₂) = ((Φ₁ t₁, Φ₂ t₂) : X × Y) := by
    intro t₁ t₂
    rw [map_add, hΦ₁, hΦ₂]
    exact Prod.ext (add_zero _) (zero_add _)
  refine ⟨ψ, fun a r s m x => ?_, fun a d d' m x hm hx => ?_, ?_, fun x => ?_⟩
  · induction a using Fin.addCases with
    | left i =>
      rw [hψl]
      exact Prod.ext (h₁ i r s m x) (smul_zero _).symm
    | right j =>
      rw [hψr]
      exact Prod.ext (smul_zero _).symm (h₁' j r s m x)
  · induction a using Fin.addCases with
    | left i =>
      rw [hψl]
      exact ⟨h₂ i d d' m x hm hx, (Y.deg _).zero_mem⟩
    | right j =>
      rw [hψr]
      exact ⟨(X.deg _).zero_mem, h₂' j d d' m x hm hx⟩
  · refine (injective_iff_map_eq_zero Φ).2 fun t ht => ?_
    obtain ⟨t₁, t₂, rfl⟩ := hJ t
    rw [hΦ] at ht
    have e₁ : t₁ = 0 := h₃ ((congrArg Prod.fst ht).trans (map_zero Φ₁).symm)
    have e₂ : t₂ = 0 := h₃' ((congrArg Prod.snd ht).trans (map_zero Φ₂).symm)
    rw [e₁, e₂, map_zero, map_zero, add_zero]
  · have hx : splitIdem Q ν' ν'' • x = x ↔
        splitIdem Q ν' ν'' • x.1 = x.1 ∧ splitIdem Q ν' ν'' • x.2 = x.2 := Prod.ext_iff
    rw [hx, ← h₄, ← h₄']
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨t₁, t₂, rfl⟩ := hJ t
      exact ⟨⟨t₁, congrArg Prod.fst (hΦ t₁ t₂).symm⟩,
        ⟨t₂, congrArg Prod.snd (hΦ t₁ t₂).symm⟩⟩
    · rintro ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩
      exact ⟨J₁ t₁ + J₂ t₂, (hΦ t₁ t₂).trans (Prod.ext h₁ h₂)⟩


/-- Restriction decompositions of `X` and of `Y` give a restriction decomposition of the product
`X × Y`, by the two families of modules one after the other. -/
theorem IsRestrictionDecomposition.prod {X Y : GradedModuleCatB (grading c Q (ν' + ν''))}
    {n n' : ℕ} {M : Fin n → GradedModuleCatB (grading c Q ν')}
    {N : Fin n → GradedModuleCatB (grading c Q ν'')}
    {M' : Fin n' → GradedModuleCatB (grading c Q ν')}
    {N' : Fin n' → GradedModuleCatB (grading c Q ν'')}
    (h : IsRestrictionDecomposition c Q X M N) (h' : IsRestrictionDecomposition c Q Y M' N') :
    IsRestrictionDecomposition c Q (X.prod Y) (Fin.append M M') (Fin.append N N') :=
  IsRestrictionDecomposition.prod_of_castAdd_of_natAdd (by simpa only [Fin.append_left] using h)
    (by simpa only [Fin.append_right] using h')

end KLRAlgebra
