import Canon.Lemmas.Cluster.ToricFrameCriterion
import Canon.Lemmas.Cluster.TorusModel
import Canon.Other.Proofs.Lemmas.QuantumGroup.ToricFrame

/-!
# Toric frames agree

The official toric frames `Cluster.IsToricFrame` are maps from a lattice to the skew field of
fractions of a quantum torus. The toric frames `Canon.ToricFrame` of the proofs are families of
quasi-commuting monomials in any skew field. The two notions agree: a family of the second kind is
an official toric frame after an isomorphism of its skew field with the skew field of fractions of
the quantum torus of its form, and in such a skew field the official toric frames are exactly the
families of the second kind whose form is that of the quantum torus up to a change of basis.

## Main results

* `Published2.Links.ToricFrame.exists_isToricFrame`: the frames of the proofs are official ones.
* `Published2.Links.ToricFrame.exists_eq_iff`: a map to any skew field is a frame of the proofs
  exactly when an isomorphism of skew fields makes it the standard official toric frame.
* `Published2.Links.ToricFrame.isToricFrame_iff`: the official frames are frames of the proofs.
-/

open Matrix Skein

namespace Published2.Links.ToricFrame

open Cluster

variable {k : Type*} [CommRing k] {v : kˣ} {ι : Type*} [Fintype ι]

section General

variable {F : Type*} [DivisionRing F] [Algebra k F]

/-- The ground ring of a toric frame of the proofs is a domain, as the official notion asks. -/
theorem isDomain (S : Canon.ToricFrame v F ι) : IsDomain k := by
  refine Function.Injective.isDomain (algebraMap k F) fun a b h => ?_
  refine S.linearIndependent_M.smul_left_injective 0 ?_
  simpa [S.M_zero, Algebra.smul_def] using h

variable [IsDomain k]

/-- The skew field of a toric frame of the proofs is the skew field of fractions of the quantum
torus of its form, and the monomials are the images of the generators. -/
theorem exists_algEquiv (S : Canon.ToricFrame v F ι) :
    ∃ φ : QuantumTorus.FractionField k v (TorusModel.form S.Λ) ≃ₐ[k] F,
      ∀ c, φ (TorusModel.monomial v S.Λ c) = S.M c := by
  let f : QuantumTorus k v (TorusModel.form S.Λ) →ₐ[k] F := QuantumTorus.lift S.M S.M_mul S.M_zero
  have hf : ∀ a, f (QuantumTorus.e v _ a) = S.M a := QuantumTorus.lift_e _ _ _
  have hfl : f.toLinearMap = Finsupp.linearCombination k S.M ∘ₗ
      (QuantumTorus.basis v (TorusModel.form S.Λ)).repr.toLinearMap := by
    refine QuantumTorus.linearMap_ext fun a => ?_
    simp [hf, QuantumTorus.repr_e]
  have hinj : Function.Injective f := by
    have h : Function.Injective f.toLinearMap := by
      rw [hfl, LinearMap.coe_comp]
      exact Function.Injective.comp S.linearIndependent_M (LinearEquiv.injective _)
    exact h
  have hrange : ∀ a ∈ Submodule.span k (Set.range S.M), ∃ t, f t = a := by
    have h : Submodule.span k (Set.range S.M) ≤ LinearMap.range f.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      exact ⟨_, hf c⟩
    exact fun a ha => h ha
  refine ⟨AlgEquiv.ofBijective (QuantumTorus.FractionField.lift f hinj)
    ⟨QuantumTorus.FractionField.lift_injective f hinj,
      QuantumTorus.FractionField.lift_surjective f hinj fun d => ?_⟩, fun c => ?_⟩
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := S.exists_fraction d
    obtain ⟨P, rfl⟩ := hrange a ha
    obtain ⟨Q, rfl⟩ := hrange b hb
    exact ⟨P, Q, fun hQ => hb0 (by rw [hQ, map_zero]), rfl⟩
  · exact (QuantumTorus.FractionField.lift_toFractionField f hinj _).trans (hf c)

/-- Every toric frame of the proofs is an official toric frame, once its skew field is identified
with the skew field of fractions of the quantum torus of its form. -/
theorem exists_isToricFrame (S : Canon.ToricFrame v F ι) :
    ∃ ψ : F ≃ₐ[k] QuantumTorus.FractionField k v (TorusModel.form S.Λ),
      IsToricFrame v (TorusModel.form S.Λ) fun c => ψ (S.M c) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv S
  refine ⟨φ.symm, AlgEquiv.refl, AddEquiv.refl _, fun c => ?_⟩
  change φ.symm (S.M c) = TorusModel.monomial v S.Λ c
  rw [← hφ, AlgEquiv.symm_apply_apply]

end General

section Model

variable [IsDomain k] {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ}

/-- The toric frame of the proofs that belongs to an official toric frame for a skew-symmetric
form. -/
theorem exists_eq_of_isToricFrame (hω : ∀ a b, ω a b = -ω b a)
    {M : (ι → ℤ) → QuantumTorus.FractionField k v ω} (h : IsToricFrame v ω M) :
    ∃ S : Canon.ToricFrame v (QuantumTorus.FractionField k v ω) ι, S.M = M ∧
      ∃ η : (ι → ℤ) ≃+ L, ∀ c d, S.pairing c d = ω (η c) (η d) := by
  classical
  obtain ⟨η, hmul, hli, hfrac⟩ := Cluster.isToricFrame_iff.1 h
  have hform : ∀ c d : ι → ℤ,
      c ⬝ᵥ (Matrix.of fun i j => ω (η (Pi.single i 1)) (η (Pi.single j 1))) *ᵥ d =
        ω (η c) (η d) := by
    intro c d
    have hs : ∀ c : ι → ℤ, η c = ∑ i, c i • η (Pi.single i 1) := fun c => by
      conv_lhs => rw [← Finset.univ_sum_single c, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hs c, hs d]
    simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply,
      dotProduct, mulVec, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  exact ⟨{
    Λ := Matrix.of fun i j => ω (η (Pi.single i 1)) (η (Pi.single j 1))
    M := M
    Λ_skew := fun i j => hω _ _
    M_mul := fun c d => by rw [hform, hmul, Units.smul_def]
    linearIndependent_M := hli
    exists_fraction := fun x => by
      obtain ⟨a, ha, b, hb, ha0, hx⟩ := hfrac x
      exact ⟨b, hb, a, ha, ha0, hx⟩ }, rfl, η, hform⟩

/-- In the skew field of fractions of the quantum torus of a skew-symmetric form, the official
toric frames are exactly the toric frames of the proofs whose form is the given one up to an
isomorphism of lattices. -/
theorem isToricFrame_iff (hω : ∀ a b, ω a b = -ω b a)
    (M : (ι → ℤ) → QuantumTorus.FractionField k v ω) :
    IsToricFrame v ω M ↔ ∃ S : Canon.ToricFrame v (QuantumTorus.FractionField k v ω) ι, S.M = M ∧
      ∃ η : (ι → ℤ) ≃+ L, ∀ c d, S.pairing c d = ω (η c) (η d) := by
  refine ⟨exists_eq_of_isToricFrame hω, ?_⟩
  rintro ⟨S, rfl, η, hη⟩
  refine isToricFrame_of_mul η (fun c d => ?_) S.linearIndependent_M fun x => ?_
  · rw [S.M_mul_M, hη, Units.smul_def]
  · obtain ⟨a, ha, b, hb, hb0, hx⟩ := S.exists_fraction x
    exact ⟨b, hb, a, ha, hb0, hx⟩

end Model

/-- A map from a lattice to any skew field is a toric frame of the proofs with the skew-symmetric
form `Λ` exactly when an isomorphism of the skew field with the skew field of fractions of the
quantum torus of `Λ` carries it to the standard official toric frame, the generators. -/
theorem exists_eq_iff [IsDomain k] {F : Type*} [DivisionRing F] [Algebra k F] {Λ : Matrix ι ι ℤ}
    (hΛ : ∀ i j, Λ i j = -Λ j i) (M : (ι → ℤ) → F) :
    (∃ S : Canon.ToricFrame v F ι, S.Λ = Λ ∧ S.M = M) ↔
      ∃ ψ : F ≃ₐ[k] QuantumTorus.FractionField k v (TorusModel.form Λ),
        ∀ c, ψ (M c) = TorusModel.monomial v Λ c := by
  constructor
  · rintro ⟨S, rfl, rfl⟩
    obtain ⟨φ, hφ⟩ := exists_algEquiv S
    exact ⟨φ.symm, fun c => by rw [← hφ, AlgEquiv.symm_apply_apply]⟩
  · rintro ⟨ψ, hψ⟩
    have hM : ∀ c, M c = ψ.symm (TorusModel.monomial v Λ c) := fun c => by
      rw [← hψ, AlgEquiv.symm_apply_apply]
    have hspan : ∀ a ∈ Submodule.span k (Set.range (TorusModel.monomial v Λ)),
        ψ.symm a ∈ Submodule.span k (Set.range M) := by
      intro a ha
      have h := Submodule.mem_map_of_mem (f := ψ.symm.toLinearMap) ha
      rwa [Submodule.map_span, ← Set.range_comp, show ψ.symm.toLinearMap ∘ TorusModel.monomial v Λ =
        M from funext fun c => (hM c).symm] at h
    refine ⟨{
      Λ := Λ
      M := M
      Λ_skew := hΛ
      M_mul := fun c d => by
        rw [hM, hM, ← map_mul, TorusModel.monomial_mul, Units.smul_def, map_smul, ← hM]
      linearIndependent_M := by
        rw [show M = ψ.symm.toLinearMap ∘ TorusModel.monomial v Λ from funext hM]
        exact (TorusModel.linearIndependent_monomial v Λ).map_injOn _ ψ.symm.injective.injOn
      exists_fraction := fun x => by
        obtain ⟨a, ha, b, hb, ha0, hx⟩ := TorusModel.exists_fraction v Λ (ψ x)
        refine ⟨_, hspan b hb, _, hspan a ha, ?_, ?_⟩
        · rwa [Ne, EmbeddingLike.map_eq_zero_iff]
        · rw [← map_inv₀, ← map_mul, ← hx, AlgEquiv.symm_apply_apply] }, rfl, rfl⟩

end Published2.Links.ToricFrame
