/-
Maps of torsors with connection along a curve are determined by their values at a point.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Hull

/-!
# Rigidity of torsors with connection

Let two torsors with connection along a curve have frames at a point. A horizontal map between them
is determined by its values in the frames, and it lifts along an injective map if these values do.

* `LanglandsStatement.OrbitClosure.hom_ext`
* `LanglandsStatement.OrbitClosure.mem_range_of_frame`
-/

noncomputable section

open TensorProduct Polynomial
open HopfAlgebra (AffineTorsor)
open LanglandsStatement.ProjectiveLine (baseDerivation)

universe u

namespace LanglandsStatement.OrbitClosure

variable {k R A H S J : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing R]
  [IsNoetherianRing R] [Algebra k R] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing S]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S] [CommRing J] [Algebra k J] [Algebra R J]
  [IsScalarTower k R J] {s : S →ₐ[R] J} {E : AffineTorsor k H (R ⊗[k] A)}
  {U : AffineTorsor k H (S ⊗[k] A)} {V : AffineTorsor k H (J ⊗[k] A)}
  {b : AffineTorsor.Hom (baseMap A s) U V} {w : A →ₐ[k] k} {D : Derivation k A A} {η : k[X] →ₐ[k] A}
  {δE : Derivation k E.A E.A} {δU : Derivation k U.A U.A} {δV : Derivation k V.A V.A}
  {φU : U.A →ₐ[k] S} {φV : V.A →ₐ[k] J}

/-- **Horizontal maps of torsors are determined by their values at a point.** -/
theorem hom_ext {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hη : η.toRingHom.Etale) (hD : D (η X) = 1) (hE : E.IsConnectionOver (baseDerivation R D) δE)
    (hV : V.IsConnectionOver (baseDerivation J D) δV)
    {c c' : AffineTorsor.Hom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R J)
      (AlgHom.id k A)) E V} (hc : c.IsRestriction 1 δE δV) (hc' : c'.IsRestriction 1 δE δV)
    (hφV : ∀ x, φV (algebraMap _ V.A x) = valueAt J w x)
    (h : ∀ x, φV (c.toAlgHom x) = φV (c'.toAlgHom x)) : c.toAlgHom = c'.toAlgHom := by
  have : IsNoetherianRing (R ⊗[k] A) := Algebra.FiniteType.isNoetherianRing R (R ⊗[k] A)
  let _ := curveAlgebra R V
  have (x : E.A) : (linearMap c - linearMap c') x = 0 := by
    refine (hasArtinRees_torsor hμ V).eq_zero (δ' := ((δV : V.A →ₗ[k] V.A) : V.A →+ V.A))
      (deriv_smul (R := R) hV) (isLocallyFinite_torsor hE) (D.isSimple_of_etale hη hD)
      (D.isEulerAt_of_etale hη hD w) (linearMap c - linearMap c')
      (fun x ↦ ?_) (fun x ↦ ?_) x
    · have h₁ := hc x
      have h₂ := hc' x
      rw [map_one, one_mul] at h₁ h₂
      exact (map_sub δV _ _).trans (congrArg₂ (· - ·) h₁ h₂)
    · refine mem_smul_top_of_mem_smul_top (V.mem_ker_smul_top_of_coact
        (v := (valueAt J w).restrictScalars k) (σ := Algebra.TensorProduct.includeLeft) (by simp)
        hφV ?_)
      refine (congrArg _ (map_sub V.coaction.coact (c.toAlgHom x) (c'.toAlgHom x))).trans ?_
      have h' : φV.toLinearMap ∘ₗ c.toAlgHom.toLinearMap =
        φV.toLinearMap ∘ₗ c'.toAlgHom.toLinearMap := LinearMap.ext h
      rw [map_sub, c.rTensor_coact, c'.rTensor_coact, h', sub_self]
  exact AlgHom.ext fun x ↦ sub_eq_zero.1 (this x)

/-- **Horizontal maps of torsors lift** along an injective one if their values at a point do. -/
theorem mem_range_of_frame {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hη : η.toRingHom.Etale) (hD : D (η X) = 1) (hE : E.IsConnectionOver (baseDerivation R D) δE)
    (hV : V.IsConnectionOver (baseDerivation J D) δV) (hb : b.IsRestriction 1 δU δV)
    {c : AffineTorsor.Hom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R J)
      (AlgHom.id k A)) E V} (hc : c.IsRestriction 1 δE δV)
    (hφU : ∀ x, φU (algebraMap _ U.A x) = valueAt S w x)
    (hφV : ∀ x, φV (algebraMap _ V.A x) = valueAt J w x)
    (hφb : ∀ x, φV (b.toAlgHom x) = s (φU x)) {φE : E.A →ₗ[k] S}
    (hφc : ∀ x, φV (c.toAlgHom x) = s (φE x)) (x : E.A) :
    c.toAlgHom x ∈ Set.range b.toAlgHom := by
  have : IsNoetherianRing (R ⊗[k] A) := Algebra.FiniteType.isNoetherianRing R (R ⊗[k] A)
  let _ := curveAlgebra R U
  let _ := curveAlgebra R V
  let N := LinearMap.range (curveMap b).toLinearMap
  have hN : ∀ v ∈ N, δV v ∈ N := by
    rintro _ ⟨u, rfl⟩
    exact ⟨δU u, (((hb u).trans (by rw [map_one, one_mul])).symm :)⟩
  let δW : V.A ⧸ N →+ V.A ⧸ N := QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup
    ((δV : V.A →ₗ[k] V.A) : V.A →+ V.A) hN
  refine (Submodule.Quotient.mk_eq_zero N).1 ((hasArtinRees_quotient hμ b).eq_zero (δ' := δW)
    (fun s y ↦ ?_) (isLocallyFinite_torsor hE) (D.isSimple_of_etale hη hD)
      (D.isEulerAt_of_etale hη hD w) (N.mkQ ∘ₗ linearMap c) (fun y ↦ ?_)
    (fun y ↦ ?_) x)
  · obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    exact congrArg N.mkQ (deriv_smul hV s y)
  · exact congrArg N.mkQ ((hc y).trans (by rw [map_one, one_mul]; rfl))
  · obtain ⟨u, hu⟩ := U.surjective_orbitMap (v := (valueAt S w).restrictScalars k)
      (σ := Algebra.TensorProduct.includeLeft) (by simp) hφU
      (φE.rTensor H (E.coaction.coact y))
    have h₁ : φV.toLinearMap.rTensor H (V.coaction.coact (c.toAlgHom y - b.toAlgHom u)) = 0 := by
      rw [map_sub, map_sub, c.rTensor_coact, b.rTensor_coact,
        show φV.toLinearMap ∘ₗ c.toAlgHom.toLinearMap = (s.toLinearMap.restrictScalars k) ∘ₗ φE from
          LinearMap.ext hφc, show φV.toLinearMap ∘ₗ b.toAlgHom.toLinearMap =
          (s.toLinearMap.restrictScalars k) ∘ₗ φU.toLinearMap from LinearMap.ext hφb,
        LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply, ← hu, sub_self]
    have h₂ : (N.mkQ ∘ₗ linearMap c) y = N.mkQ (c.toAlgHom y - b.toAlgHom u) := by
      rw [map_sub, show N.mkQ (b.toAlgHom u) = 0 from (Submodule.Quotient.mk_eq_zero N).2 ⟨u, rfl⟩,
        sub_zero]
      rfl
    have := Submodule.mem_map_of_mem (f := N.mkQ) (mem_smul_top_of_mem_smul_top (R := R)
      (V.mem_ker_smul_top_of_coact (v := (valueAt J w).restrictScalars k)
        (σ := Algebra.TensorProduct.includeLeft) (by simp) hφV h₁))
    rw [Submodule.map_smul'', ← h₂] at this
    exact Submodule.smul_mono le_rfl le_top this

end LanglandsStatement.OrbitClosure
