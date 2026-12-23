/-
Networks of local tensors of the string-net space with one edge left open.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.Network
import Canon.Lemmas.FurtherTheorems.WalkerWang.OpenContraction

/-!
# Networks of local tensors with an open edge

A network of local tensors with one edge left open is a matrix between families of local
configurations, for each pair of indices at the two ends of the edge. These matrices multiply as
the local tensors do, and closing the edge gives the entries of the operator of the network.

## Main definitions

* `FurtherTheorems.WalkerWang.openMatrix`: the matrix of a network with an open edge.

## Main results

* `FurtherTheorems.WalkerWang.openMatrix_mulTensor`: products of networks.
* `FurtherTheorems.WalkerWang.tensorNetwork_eq_sum_openMatrix`: closing the edge.
* `FurtherTheorems.WalkerWang.openMatrix_eq_sum`: changes of variables.
-/

-- the sums over configurations need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {β β' : Type*} [Fintype β] [Fintype β']
  [DecidableEq β] [DecidableEq β']

/-- The matrix, between families of local configurations, of a network with the edge `e₀` open:
`x` is the index at its tail and `x'` the one at its head. -/
noncomputable def openMatrix (dir : E → D) (e₀ : E)
    (τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ) (x x' : β) :
    Matrix (∀ v, T.LocalConfig Γ v) (∀ v, T.LocalConfig Γ v) ℂ :=
  Matrix.of fun ℓ' ℓ => openContraction Γ dir e₀ (fun v => τ v (ℓ' v) (ℓ v)) x x'

/-- The matrix of a product of networks is the product of the matrices. -/
theorem openMatrix_mulTensor (dir : E → D) (e₀ : E)
    (τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ)
    (τ' : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β') → ℂ)
    (x x' : β × β') :
    openMatrix dir e₀ (mulTensor Γ τ τ') x x' =
      openMatrix dir e₀ τ x.1 x'.1 * openMatrix dir e₀ τ' x.2 x'.2 := by
  ext ℓ'' ℓ
  simp only [openMatrix, Matrix.mul_apply, Matrix.of_apply, openContraction, mulTensor,
    Fintype.prod_sum, Finset.sum_mul_sum]
  have hsplit : ∀ Φ : (D → β × β') → ℂ,
      ∑ Y, Φ Y = ∑ g : D → β, ∑ g' : D → β', Φ fun d => (g d, g' d) := by
    intro Φ
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow D (fun _ => β) fun _ => β').symm Φ).symm
  rw [hsplit]
  refine Eq.trans ?_ (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)).symm
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
  simp only [ite_mul, mul_ite, mul_zero, zero_mul, ← ite_and, Finset.prod_mul_distrib]
  rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine if_congr ?_ rfl rfl
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := x'
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨fun e he => (h e he).2, h2, h4⟩, fun e he => (h e he).1, h1, h3⟩
  · rintro ⟨⟨h, h2, h4⟩, h', h1, h3⟩
    exact ⟨fun e he => ⟨h' e he, h e he⟩, ⟨h1, h2⟩, h3, h4⟩

/-- Closing the open edge gives the entries of the operator of a network. -/
theorem tensorNetwork_eq_sum_openMatrix (b : {dir : E → D // Γ.IsBranching dir}) {dir : E → D}
    (hdir : ∀ e, Γ.edge (dir e) = e) (e₀ : E)
    (τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ) :
    tensorNetwork Γ b τ = Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c =>
      (∑ x, openMatrix dir e₀ τ x x) (localConfig Γ b.1 c') (localConfig Γ b.1 c)) := by
  rw [tensorNetwork]
  congr 1
  ext c' c
  simp only [Matrix.of_apply, Matrix.sum_apply, openMatrix]
  exact (sum_openContraction hdir e₀ _).symm

/-- A change of variables at all slots changes the matrices of a network with an open edge by the
two changes at that edge, if the changes at every other edge contract to a diagonal matrix with
entries one on the terms that are not zero. -/
theorem openMatrix_eq_sum {dir : E → D} (hdir : ∀ e, Γ.edge (dir e) = e) (e₀ : E)
    {τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β) → ℂ}
    {τ' : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v → ({d // Γ.vert d = v} → β') → ℂ}
    (N : D → β' → β → ℂ) (w : E → β' → ℂ)
    (hτ : ∀ v ℓ' ℓ x, τ v ℓ' ℓ x = ∑ y, τ' v ℓ' ℓ y * ∏ d, N d.1 (y d) (x d))
    (hN : ∀ e, e ≠ e₀ → ∀ y y',
      ∑ x, N (dir e) y x * N (Γ.flip (dir e)) y' x = if y = y' then w e y else 0)
    (hw : ∀ v ℓ' ℓ Y, τ' v ℓ' ℓ Y ≠ 0 → ∀ d : {d // Γ.vert d = v}, w (Γ.edge d.1) (Y d) = 1)
    (x x' : β) :
    openMatrix dir e₀ τ x x' =
      ∑ y, ∑ y', (N (dir e₀) y x * N (Γ.flip (dir e₀)) y' x') • openMatrix dir e₀ τ' y y' := by
  ext ℓ' ℓ
  simp only [openMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [openContraction_eq_sum hdir e₀ (f' := fun v => τ' v (ℓ' v) (ℓ v)) N w
    (fun v => hτ v (ℓ' v) (ℓ v)) hN]
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro Y hY e _
    have h := hw _ _ _ _ (Finset.prod_ne_zero_iff.1 hY (Γ.vert (dir e)) (Finset.mem_univ _))
      ⟨dir e, rfl⟩
    rwa [hdir e] at h

end FurtherTheorems.WalkerWang
