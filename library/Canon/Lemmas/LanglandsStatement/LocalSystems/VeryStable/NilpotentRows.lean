/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.LieDeformation
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.Basic
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.LocalRows
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ComatrixRows

/-!
# Nilpotent sections of the adjoint bundle

A section of the adjoint bundle of a torsor is nilpotent if it acts on all associated bundles by
nilpotent operators. Over the residue field of a valuation ring this can be read off from the action
on the lattices of rows over the field of fractions.

## Main results

* `HopfAlgebra.AffineTorsor.isNilpotentRow_of_adjointAction`
* `HopfAlgebra.AffineTorsor.isNilpotentRow_mapRows`
-/

noncomputable section

open Module TensorProduct
open HopfAlgebra (PointDerivation adjointCoact adjointComodule adjointCoeff)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing B] [Algebra k B] {r : ℕ} {b : Basis (Fin r) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) =
    ∑ i, b i ⊗ₜ FDComod.coeff (adjointComodule k H) b i j)

/-- A section of the adjoint bundle is nilpotent if it acts on each row of an associated bundle by a
nilpotent operator. -/
theorem isNilpotentRow_of_adjointAction {P : AffineTorsor k H B} {v : P.rows (adjointCoeff b)}
    (h : ∀ {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) (w : P.rows c),
      ∃ N : ℕ, (P.adjointAction b hc v ^ N) w = 0) : P.IsNilpotentRow hb v := by
  intro a
  obtain ⟨n, c, w, hc, hw, -, ha⟩ := P.coaction.exists_equivariant_row (S := ⊤) (x := a)
    (fun x _ ↦ LinearMap.rTensor_surjective H (fun y ↦ ⟨⟨y, Submodule.mem_top⟩, rfl⟩) _)
    Submodule.mem_top
  obtain ⟨w', rfl⟩ : ∃ w' : P.rows c, (w' : Fin n → P) = w :=
    ⟨⟨w, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 hw⟩, rfl⟩
  obtain ⟨N, hN⟩ := h hc w'
  refine ⟨N, ?_⟩
  have key (N : ℕ) (w : P.rows c) (j) : (P.rowDerivation hb v)^[N] ((w : Fin n → P) j) =
      ((P.adjointAction b hc v ^ N) w : Fin n → P) j := by
    induction N generalizing w with
    | zero => rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply, P.rowDerivation_apply_row hb hc, ih, pow_succ]
      rfl
  have hk : Submodule.span k (Set.range (w' : Fin n → P)) ≤
      LinearMap.ker ((P.rowDerivation hb v : P →ₗ[k] P) ^ N) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Module.End.pow_apply]
    exact (key N w' j).trans (congrFun (congrArg Subtype.val hN) j)
  have h1 := hk ha
  rwa [LinearMap.mem_ker, Module.End.pow_apply] at h1

variable {𝒪 F κ : Type u} [CommRing 𝒪] [Algebra k 𝒪] [Field F] [Algebra k F] [Algebra 𝒪 F]
  [IsScalarTower k 𝒪 F] [Field κ] [Algebra k κ] {P : AffineTorsor k H 𝒪} {Q : AffineTorsor k H F}
  {P' : AffineTorsor k H κ} {ρ : 𝒪 →ₐ[k] κ}

/-- Sections of the adjoint bundle keep the lattices of the associated bundles. -/
theorem Hom.repr_adjointAction_mem (f : Hom (IsScalarTower.toAlgHom k 𝒪 F) P Q)
    {𝒱 : ValuationSubring F} (h𝒱 : ∀ y, algebraMap 𝒪 F y ∈ 𝒱) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) {e : Basis (Fin n) 𝒪 (P.rows c)}
    {E : Basis (Fin n) F (Q.rows c)} (hE : ∀ i, f.mapRows (e i) = E i)
    (hE' : ∀ v i, E.repr (f.mapRows v) i = algebraMap 𝒪 F (e.repr v i))
    (v : P.rows (adjointCoeff b)) (i j : Fin n) :
    E.repr (Q.adjointAction b hc (f.mapRows v) (E i)) j ∈ 𝒱 := by
  have h : f.mapRows (P.adjointAction b hc v (e i)) = Q.adjointAction b hc (f.mapRows v) (E i) :=
    (f.mapRows_adjointAction b hc v (e i)).trans (congrArg _ (hE i))
  rw [← h, hE']
  exact h𝒱 _

/-- A section of the adjoint bundle over a valuation ring is nilpotent over the residue field if it
acts on the generic fibre of each associated bundle by an operator of which a power carries the
lattice into its maximal multiple. -/
theorem isNilpotentRow_mapRows [IsLocalRing 𝒪] (f : Hom (IsScalarTower.toAlgHom k 𝒪 F) P Q)
    (s : Hom ρ P P') {𝒱 : ValuationSubring F}
    (h𝒱 : ∀ y, 𝒱.valuation (algebraMap 𝒪 F y) < 1 → ρ y = 0) {v : P.rows (adjointCoeff b)}
    (h : ∀ {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
      (e : Basis (Fin n) 𝒪 (P.rows c)) (E : Basis (Fin n) F (Q.rows c)),
      (∀ i, f.mapRows (e i) = E i) → (∀ v i, E.repr (f.mapRows v) i = algebraMap 𝒪 F (e.repr v i)) →
        ∃ N : ℕ, ∀ i j, 𝒱.valuation (E.repr ((Q.adjointAction b hc (f.mapRows v) ^ N) (E i)) j) <
          1) : P'.IsNilpotentRow hb (s.mapRows v) := by
  refine isNilpotentRow_of_adjointAction hb fun {n c} hc w ↦ ?_
  obtain ⟨e⟩ := P.exists_basis_rows hc
  obtain ⟨E, hE, hE'⟩ := f.exists_basis_mapRows hc e
  obtain ⟨E', hE₀, hE₁⟩ := s.exists_basis_mapRows hc e
  obtain ⟨N, hN⟩ := h hc e E hE hE'
  have key {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {φ : B →ₐ[k] B'}
      {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} (f : Hom φ P P')
      (v : P.rows (adjointCoeff b)) (w : P.rows c) : f.mapRows ((P.adjointAction b hc v ^ N) w) =
      (P'.adjointAction b hc (f.mapRows v) ^ N) (f.mapRows w) := by
    rw [Module.End.pow_apply, Module.End.pow_apply]
    exact Function.Semiconj.iterate_right (f := f.mapRows)
      (fun w ↦ f.mapRows_adjointAction b hc v w) N w
  have h0 : P'.adjointAction b hc (s.mapRows v) ^ N = 0 := E'.ext fun i ↦ by
    rw [← hE₀, ← key, LinearMap.zero_apply, ← map_eq_zero_iff _ E'.repr.injective]
    ext j
    rw [hE₁, Finsupp.zero_apply]
    have h1 := hN i j
    rw [← hE, ← key, hE'] at h1
    exact h𝒱 _ h1
  exact ⟨N, by rw [h0, LinearMap.zero_apply]⟩

end HopfAlgebra.AffineTorsor
