/-
Coordinates of affine torsors under reductive groups.
-/
import Canon.Lemmas.AffineGroup.Cohomological.FreeQuotient
import Canon.Lemmas.AffineGroup.Torsor.Descent
import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.SatakeTheory.Existence.Haar.InjectiveComodules

/-!
# Coordinates of torsors

The functions on a torsor under a reductive group are a projective module over the base, so they
have coordinates; these extend along maps of torsors.

* `HopfAlgebra.AffineTorsor.projective`
* `HopfAlgebra.AffineTorsor.Hom.exists_coordinates`
-/

noncomputable section

open TensorProduct RightComodule

universe u

/-- A normalised integral gives a total integral of every comodule algebra. -/
theorem RightComodule.IsAlgebraCoaction.isTotalIntegral {k H A : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing A] [Algebra k A] {P : RightComodule k H A}
    (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) :
    P.IsTotalIntegral (Algebra.linearMap k A ∘ₗ μ ∘ₗ HopfAlgebra.antipode k) :=
  (SatakeTheory.isTotalIntegral_comp_antipode hμ).map (LinearMap.ext fun c ↦ by
    simp [hP.coact_one, Algebra.algebraMap_eq_smul_one, smul_tmul',
      Algebra.TensorProduct.one_def]) (by simp)

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']

/-- The functions on a torsor under a reductive group are projective over the base. -/
theorem projective {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (T : AffineTorsor k H B) :
    Module.Projective B T.A := by
  have hfree : Function.Surjective T.isAlgebraCoaction.shear := fun z ↦ by
    obtain ⟨z, rfl⟩ := T.isTorsor.bijective_relShear.2 z
    induction z with
    | zero => exact ⟨0, by simp⟩
    | add y z hy hz =>
      obtain ⟨y', hy⟩ := hy
      obtain ⟨z', hz⟩ := hz
      exact ⟨y' + z', by rw [map_add, map_add, hy, hz]⟩
    | tmul a b => exact ⟨a ⊗ₜ b, by simp⟩
  have := T.isAlgebraCoaction.projective_of_isTotalIntegral
    (T.isAlgebraCoaction.isTotalIntegral hμ) hfree
  have := T.isTorsor.faithfullyFlat
  let f : B →+* T.isAlgebraCoaction.invariantSubalgebra :=
    (algebraMap B T.A).codRestrict _ T.isTorsor.isInvariantOver
  let e : B ≃+* T.isAlgebraCoaction.invariantSubalgebra := RingEquiv.ofBijective f
    ⟨fun x y h ↦ FaithfulSMul.algebraMap_injective B T.A (congrArg Subtype.val h), fun y ↦ by
      obtain ⟨x, hx⟩ := T.isTorsor.mem_range_algebraMap y.2
      exact ⟨x, Subtype.ext hx⟩⟩
  let σ : T.isAlgebraCoaction.invariantSubalgebra →+* B := e.symm
  have : RingHomInvPair (e : B →+* _) σ := RingHomInvPair.of_ringEquiv e
  have : RingHomInvPair σ (e : B →+* _) := RingHomInvPair.symm _ _
  let l : T.A ≃ₛₗ[σ] T.A :=
    { AddEquiv.refl T.A with
      map_smul' := fun x y ↦ by
        obtain ⟨x, rfl⟩ := e.surjective x
        show e x • y = e.symm (e x) • y
        rw [e.symm_apply_apply, Algebra.smul_def, Algebra.smul_def]
        rfl }
  exact Module.Projective.of_equiv l

/-- **Coordinates extend along a map of torsors**, and are values of the map on its image. -/
theorem Hom.exists_coordinates {ψ : B →ₐ[k] B'} {U : AffineTorsor k H B} {V : AffineTorsor k H B'}
    (b : Hom ψ U V) (hU : Module.Projective B U.A) : ∃ σ : V.A →ₗ[B'] (U.A →₀ B'),
      (∀ v, ((σ v).sum fun u c ↦ algebraMap B' V.A c * b.toAlgHom u) = v) ∧
        ∀ u u', σ (b.toAlgHom u) u' ∈ Set.range ψ := by
  classical
  let _ : Algebra B B' := ψ.toAlgebra
  obtain ⟨e, he⟩ := b.exists_equiv_tmul
  obtain ⟨s, hs⟩ := hU
  let l : B' ⊗[B] U.A ≃ₗ[B'] V.A :=
    { e with
      map_smul' := fun c z ↦ by
        show e (c • z) = c • e z
        induction z with
        | zero => simp
        | add y z hy hz => rw [smul_add, map_add, hy, hz, map_add, smul_add]
        | tmul x a => rw [smul_tmul', he, he, smul_eq_mul, map_mul, mul_assoc, Algebra.smul_def] }
  let σ : V.A →ₗ[B'] (U.A →₀ B') :=
    (TensorProduct.finsuppScalarRight B B' B' U.A).toLinearMap ∘ₗ s.baseChange B' ∘ₗ
      l.symm.toLinearMap
  have hσ (x : B') (a : U.A) : σ (e (x ⊗ₜ a)) = (s a).mapRange (fun c ↦ x * ψ c) (by simp) := by
    have : l.symm (e (x ⊗ₜ a)) = x ⊗ₜ a := l.symm_apply_apply _
    ext i
    simp [σ, this, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
  refine ⟨σ, fun v ↦ ?_, fun u u' ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := e.surjective v
    induction z with
    | zero => simp
    | add y z hy hz =>
      rw [map_add, map_add, Finsupp.sum_add_index' (by simp) (by simp [add_mul]), hy, hz]
    | tmul x a =>
      rw [hσ, Finsupp.sum_mapRange_index (by simp), he]
      conv_rhs => rw [← hs a, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [Algebra.smul_def, b.map_algebraMap, mul_assoc]
  · have : b.toAlgHom u = e (1 ⊗ₜ u) := by rw [he, map_one, one_mul]
    rw [this, hσ]
    exact ⟨s u u', by simp⟩

end HopfAlgebra.AffineTorsor
