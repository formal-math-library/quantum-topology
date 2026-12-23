/-
The action of the adjoint bundle of a torsor on the lattices of an associated bundle.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowLattice

/-!
# The action of the adjoint bundle on lattices

The adjoint bundle of a torsor on a two-chart curve acts on the generic fibre of every associated
bundle and keeps its lattices. The action is faithful if the representation is.

## Main definition and results

* `ClassicalLanglands.BunG.TwoChartTorsor.adjointAction`.
* `ClassicalLanglands.BunG.TwoChartTorsor.adjointAction_mem_lattice`.
* `ClassicalLanglands.BunG.TwoChartTorsor.injective_adjointAction`.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- **Bilinear maps keep generated lattices.** -/
theorem CurveField.map₂_mem_generatedLattice {k K V V' V'' ι ι' ι'' : Type*} [Field k] [Field K]
    [Algebra k K] [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
    [AddCommGroup V'] [Module k V'] [Module K V'] [IsScalarTower k K V'] [AddCommGroup V'']
    [Module k V''] [Module K V''] [IsScalarTower k K V''] (β : V →ₗ[K] V' →ₗ[K] V'') {w : ι → V}
    {w' : ι' → V'} {w'' : ι'' → V''} (h : ∀ i j, ∃ l, β (w i) (w' j) = w'' l) {x : Place k K}
    {a : V} {v : V'} (ha : a ∈ generatedLattice w x) (hv : v ∈ generatedLattice w' x) :
    β a v ∈ generatedLattice w'' x := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add a a' _ _ ha ha' =>
    rw [map_add]
    exact add_mem ha ha'
  | smul r a _ ha =>
    rw [← algebraMap_smul K r a, map_smul, LinearMap.smul_apply, algebraMap_smul]
    exact Submodule.smul_mem _ r ha
  | mem a ha =>
    obtain ⟨f, hf, i, rfl⟩ := ha
    induction hv using Submodule.span_induction with
    | zero => simp
    | add v v' _ _ hv hv' =>
      rw [map_add]
      exact add_mem hv hv'
    | smul r v _ hv =>
      rw [← algebraMap_smul K r v, map_smul, algebraMap_smul]
      exact Submodule.smul_mem _ r hv
    | mem v hv =>
      obtain ⟨g, hg, j, rfl⟩ := hv
      obtain ⟨l, hl⟩ := h i j
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, hl]
      exact smul_mem_generatedLattice _ (mul_mem hg hf) l

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} [Field K] [Algebra k K] [Field F] [Algebra K F] [Algebra k F]
  [IsScalarTower k K F] {d n : ℕ} (e : Basis (Fin d) k (adjointComodule k H))
  {c : Fin n → Fin n → H} (T : TwoChartTorsor H C K) (ψ : K ⊗[k] C.A →ₐ[K] F)

/-- The action of the adjoint bundle on an associated bundle. -/
def adjointAction (hc : FDComod.IsComatrix (k := k) c) :
    T.Fibre ψ (adjointCoeff e) →ₗ[F] T.Fibre ψ c →ₗ[F] T.Fibre ψ c :=
  (T.generic ψ).adjointAction e hc

/-- The coordinates of the action. -/
theorem adjointAction_apply (hc : FDComod.IsComatrix (k := k) c) (a : T.Fibre ψ (adjointCoeff e))
    (v : T.Fibre ψ c) (j : Fin n) : (adjointAction e T ψ hc a v).1 j =
      ∑ i, ∑ l, PointDerivation.toForm k H (e l) (c i j) • (a.1 l * v.1 i) :=
  rfl

variable {T ψ} in
/-- **The action keeps the lattices.** -/
theorem adjointAction_mem_lattice (hc : FDComod.IsComatrix (k := k) c) {x : Place K F} {a v}
    (ha : a ∈ T.lattice ψ (adjointCoeff e) x) (hv : v ∈ T.lattice ψ c x) :
    adjointAction e T ψ hc a v ∈ T.lattice ψ c x := by
  have h₀ (a v) : adjointAction e T ψ hc (T.toFibre₀ ψ _ a) (T.toFibre₀ ψ c v) =
      T.toFibre₀ ψ c (T.P₀.adjointAction e hc a v) :=
    ((T.genericHom₀ ψ).mapRows_adjointAction e hc a v).symm
  have h₁ (a v) : adjointAction e T ψ hc (T.toFibre₁ ψ _ a) (T.toFibre₁ ψ c v) =
      T.toFibre₁ ψ c (T.P₁.adjointAction e hc a v) :=
    ((T.genericHom₁ ψ).mapRows_adjointAction e hc a v).symm
  unfold lattice at *
  split_ifs at *
  · exact map₂_mem_generatedLattice _ (fun a v ↦ ⟨_, h₀ a v⟩) ha hv
  · exact map₂_mem_generatedLattice _ (fun a v ↦ ⟨_, h₁ a v⟩) ha hv

/-- **The action is faithful** if the representation is. -/
theorem injective_adjointAction (hc : FDComod.IsComatrix (k := k) c)
    (h : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) :
    Function.Injective (adjointAction e T ψ hc) :=
  (T.generic ψ).injective_adjointAction e hc h

end ClassicalLanglands.BunG.TwoChartTorsor
