/-
Transport of maps of affine torsors along a connection.
-/
import Canon.Lemmas.AffineGroup.Torsor.Hom
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.TorsorTransport

/-!
# Transport of maps of torsors

A torsor with an equivariant derivation over a derivation `D` of its base moves a map `F` out of
it by a nilpotent `e` of the target base: the Taylor series of the derivation in `e` after `F` is
again a map of torsors, over the Taylor series of `D`. A map of torsors over a map of bases that
has a retraction linear over a common torsor below is injective.

## Main definitions

* `HopfAlgebra.AffineTorsor.Hom.transport`

## Main results

* `HopfAlgebra.AffineTorsor.Hom.map_transport`
* `HopfAlgebra.AffineTorsor.Hom.injective_of_retraction`
-/

noncomputable section

open TensorProduct RightComodule DerivedGeometry.DeRhamLine

universe u

namespace HopfAlgebra.AffineTorsor.Hom

variable {k H B C D : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
  {χ χ' : B →ₐ[k] C} {T : AffineTorsor k H B} {U : AffineTorsor k H C}

/-- The Taylor series of an equivariant derivation after a map of torsors is a map of torsors. -/
theorem exists_transport [Algebra ℚ C] (F : Hom χ T U) (d : Derivation k B B)
    (δ : Derivation k T.A T.A)
    (hext : ∀ b, δ (algebraMap B T.A b) = algebraMap B T.A (d b))
    (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap) {e : C} (he : IsNilpotent e)
    (hχ' : ∀ b, χ' b = taylor (d : B →ₗ[k] B) e χ.toLinearMap b) :
    ∃ G : Hom χ' T U,
      ∀ a, G.toAlgHom a = taylor (δ : T.A →ₗ[k] T.A) e F.toAlgHom.toLinearMap a := by
  let _ : Algebra ℚ U.A := ((algebraMap C U.A).comp (algebraMap ℚ C)).toAlgebra
  have : IsScalarTower ℚ C U.A := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨g, G, hg, hGg, hG, hρ⟩ := exists_torsor_transport (A := B) (B := T.A) (R := U.A)
    T.isAlgebraCoaction.algHom d δ hext
    (fun b ↦ (LinearMap.congr_fun hδ b).symm) χ F.toAlgHom F.map_algebraMap he
  refine ⟨⟨G, LinearMap.ext fun a ↦ ?_, fun b ↦ by rw [hGg, hg, ← hχ']⟩, hG⟩
  have hF : F.toAlgHom.toLinearMap.rTensor H ∘ₗ T.isAlgebraCoaction.algHom.toLinearMap =
      U.coaction.coact ∘ₗ F.toAlgHom.toLinearMap := F.isEquivariant
  have hU : ∀ (c : C) (x : U.A), U.coaction.coact (c • x) = c • U.coaction.coact x :=
    fun c x ↦ map_smul (U.isAlgebraCoaction.relAlgHom U.isTorsor.isInvariantOver) c x
  refine (hρ a).trans ?_
  rw [hF]
  refine (LinearMap.congr_fun (map_taylor (RingHom.id C) U.coaction.coact hU
    (δ : T.A →ₗ[k] T.A) he F.toAlgHom.toLinearMap) a).symm.trans ?_
  exact congrArg U.coaction.coact (hG a).symm

/-- The map of torsors `F` moved by `e` along `δ`. -/
def transport [Algebra ℚ C] (F : Hom χ T U) (d : Derivation k B B) (δ : Derivation k T.A T.A)
    (hext : ∀ b, δ (algebraMap B T.A b) = algebraMap B T.A (d b))
    (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap) {e : C} (he : IsNilpotent e)
    (hχ' : ∀ b, χ' b = taylor (d : B →ₗ[k] B) e χ.toLinearMap b) : Hom χ' T U :=
  (F.exists_transport d δ hext hδ he hχ').choose

/-- The value of a transported map. -/
theorem transport_apply [Algebra ℚ C] (F : Hom χ T U) (d : Derivation k B B)
    (δ : Derivation k T.A T.A) (hext : ∀ b, δ (algebraMap B T.A b) = algebraMap B T.A (d b))
    (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap) {e : C} (he : IsNilpotent e)
    (hχ' : ∀ b, χ' b = taylor (d : B →ₗ[k] B) e χ.toLinearMap b) (a : T.A) :
    (F.transport d δ hext hδ he hχ').toAlgHom a =
      taylor (δ : T.A →ₗ[k] T.A) e F.toAlgHom.toLinearMap a :=
  (F.exists_transport d δ hext hδ he hχ').choose_spec a

/-- A map of torsors after a Taylor series is the Taylor series in the image of the
displacement. -/
theorem map_taylor_toLinearMap [Algebra ℚ C] [Algebra ℚ D] {j : C →ₐ[k] D}
    {V : AffineTorsor k H D} (J : Hom j U V) (δ : T.A →ₗ[k] T.A) (F : T.A →ₗ[k] U.A) {e : C}
    (he : IsNilpotent e) :
    J.toAlgHom.toLinearMap ∘ₗ taylor δ e F =
      taylor δ (j e) (J.toAlgHom.toLinearMap ∘ₗ F) :=
  map_taylor j.toRingHom J.toAlgHom.toLinearMap (fun c x ↦ by
    change J.toAlgHom (c • x) = j c • J.toAlgHom x
    rw [Algebra.smul_def, map_mul, J.map_algebraMap, ← Algebra.smul_def]) δ he F

/-- A map of torsors commutes with transport. -/
theorem map_transport [Algebra ℚ C] [Algebra ℚ D] {j : C →ₐ[k] D} {V : AffineTorsor k H D}
    (J : Hom j U V) (F : Hom χ T U) (d : Derivation k B B) (δ : Derivation k T.A T.A)
    (hext : ∀ b, δ (algebraMap B T.A b) = algebraMap B T.A (d b))
    (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap) {e : C} (he : IsNilpotent e)
    (hχ' : ∀ b, χ' b = taylor (d : B →ₗ[k] B) e χ.toLinearMap b) (a : T.A) :
    J.toAlgHom ((F.transport d δ hext hδ he hχ').toAlgHom a) =
      taylor (δ : T.A →ₗ[k] T.A) (j e) (J.toAlgHom.comp F.toAlgHom).toLinearMap a := by
  rw [transport_apply, AlgHom.comp_toLinearMap]
  exact LinearMap.congr_fun (J.map_taylor_toLinearMap (δ : T.A →ₗ[k] T.A) F.toAlgHom.toLinearMap he) a

/-- The target of a map of torsors is generated over its base by the image. -/
theorem induction_target (F : Hom χ T U) {P : U.A → Prop} (hzero : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ c a, P (algebraMap C U.A c * F.toAlgHom a)) (x : U.A) : P x := by
  let _ : Algebra B C := χ.toAlgebra
  have : IsScalarTower k B C := .of_algebraMap_eq fun x ↦ (χ.commutes x).symm
  obtain ⟨e, he, -⟩ := (T.baseChangeHom χ).existsUnique_extend
    (χ := AlgHom.id k C) (fun _ ↦ rfl) F
  obtain ⟨y, rfl⟩ := (e.bijective fun _ ↦ rfl).2 x
  let eL : C ⊗[B] T.A →+ U.A := e.toAlgHom.toLinearMap.toAddMonoidHom
  show P (eL y)
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact hzero
  | add y z hy hz => rw [map_add]; exact hadd _ _ hy hz
  | tmul c a =>
    have hc : eL (c ⊗ₜ[B] a) = algebraMap C U.A c * F.toAlgHom a := by
      rw [← DFunLike.congr_fun he a, AlgHom.comp_apply,
        show algebraMap C U.A c = e.toAlgHom (algebraMap C (T.baseChange χ).A c) from
          (e.map_algebraMap c).symm, ← map_mul]
      refine congrArg e.toAlgHom ?_
      change _ = (algebraMap C (C ⊗[B] T.A) c * ((1 : C) ⊗ₜ[B] a) : C ⊗[B] T.A)
      simp [Algebra.TensorProduct.algebraMap_apply]
    exact hc ▸ hmul c a

/-- Two maps of torsors out of one torsor and a map of bases linear over the source base give a
linear map of the targets. -/
theorem exists_linearMap (F : Hom χ T U) {ψ' : B →ₐ[k] D} {V : AffineTorsor k H D}
    (G : Hom ψ' T V) (φ : C →ₗ[k] D) (hφ : ∀ b c, φ (χ b * c) = ψ' b * φ c) :
    ∃ L : U.A →ₗ[k] V.A, ∀ c a,
      L (algebraMap C U.A c * F.toAlgHom a) = algebraMap D V.A (φ c) * G.toAlgHom a := by
  let _ : Algebra B C := χ.toAlgebra
  let _ : Algebra B D := ψ'.toAlgebra
  have : IsScalarTower k B C := .of_algebraMap_eq fun x ↦ (χ.commutes x).symm
  have : IsScalarTower k B D := .of_algebraMap_eq fun x ↦ (ψ'.commutes x).symm
  let _ : Algebra B V.A := ((algebraMap D V.A).comp ψ'.toRingHom).toAlgebra
  let φB : C →ₗ[B] D := { φ with map_smul' := fun b c ↦ hφ b c }
  let GB : T.A →ₗ[B] V.A :=
    { G.toAlgHom.toLinearMap.toAddMonoidHom with
      map_smul' := fun b a ↦ by
        show G.toAlgHom (b • a) = algebraMap D V.A (ψ' b) * G.toAlgHom a
        rw [Algebra.smul_def, map_mul, G.map_algebraMap] }
  have : IsScalarTower B D V.A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let μ : C ⊗[B] T.A →ₗ[B] V.A :=
    TensorProduct.lift (((LinearMap.mul B V.A).comp
      ((Algebra.linearMap D V.A).restrictScalars B ∘ₗ φB)).compl₂ GB)
  have hμ : ∀ c a, μ (c ⊗ₜ[B] a) = algebraMap D V.A (φ c) * G.toAlgHom a := fun c a ↦ rfl
  obtain ⟨e, he, -⟩ := (T.baseChangeHom χ).existsUnique_extend
    (χ := AlgHom.id k C) (fun _ ↦ rfl) F
  let eL : C ⊗[B] T.A →+ U.A := e.toAlgHom.toLinearMap.toAddMonoidHom
  have hc : ∀ c a, eL (c ⊗ₜ[B] a) = algebraMap C U.A c * F.toAlgHom a := fun c a ↦ by
    rw [← DFunLike.congr_fun he a, AlgHom.comp_apply,
      show algebraMap C U.A c = e.toAlgHom (algebraMap C (T.baseChange χ).A c) from
        (e.map_algebraMap c).symm, ← map_mul]
    refine congrArg e.toAlgHom ?_
    change _ = (algebraMap C (C ⊗[B] T.A) c * ((1 : C) ⊗ₜ[B] a) : C ⊗[B] T.A)
    simp [Algebra.TensorProduct.algebraMap_apply]
  have hb : Function.Bijective eL := e.bijective fun _ ↦ rfl
  let eq := AddEquiv.ofBijective eL hb
  have hL : ∀ c a, μ (eq.symm (algebraMap C U.A c * F.toAlgHom a)) =
      algebraMap D V.A (φ c) * G.toAlgHom a := fun c a ↦ by
    rw [← hc, ← hμ]
    exact congrArg μ (eq.symm_apply_apply _)
  refine ⟨{ μ.toAddMonoidHom.comp eq.symm.toAddMonoidHom with
    map_smul' := fun r x ↦ ?_ }, hL⟩
  refine F.induction_target (P := fun x ↦ μ (eq.symm (r • x)) = r • μ (eq.symm x)) ?_ ?_ ?_ x
  · rw [smul_zero, map_zero, map_zero, smul_zero]
  · intro y z hy hz
    rw [smul_add, map_add, map_add, map_add, map_add, hy, hz, smul_add]
  · intro c a
    show μ (eq.symm (r • _)) = r • μ (eq.symm _)
    rw [← smul_mul_assoc, Algebra.smul_def r, IsScalarTower.algebraMap_apply k C U.A, ← map_mul,
      hL, hL, show φ (algebraMap k C r * c) = algebraMap k D r * φ c by
        rw [← Algebra.smul_def, map_smul, Algebra.smul_def],
      map_mul, ← IsScalarTower.algebraMap_apply, mul_assoc, ← Algebra.smul_def]

/-- A map of torsors over `j` is injective when `j` has a retraction linear over a base carrying a
torsor of which both are base changes. -/
theorem injective_of_retraction {j : C →ₐ[k] D} {V : AffineTorsor k H D} (F : Hom χ T U)
    (J : Hom j U V) (r : D →ₗ[k] C) (hr : ∀ b d, r (j (χ b) * d) = χ b * r d)
    (hrj : ∀ c, r (j c) = c) : Function.Injective J.toAlgHom := by
  obtain ⟨L, hL⟩ := exists_linearMap (J.comp F (χ := j.comp χ) fun _ ↦ rfl) F r hr
  refine Function.LeftInverse.injective (g := L) fun x ↦ ?_
  refine F.induction_target (P := fun x ↦ L (J.toAlgHom x) = x) (by simp) ?_ ?_ x
  · intro y z hy hz
    simp only [map_add, hy, hz]
  · intro c a
    rw [map_mul, J.map_algebraMap]
    exact (hL (j c) a).trans (by rw [hrj])

end HopfAlgebra.AffineTorsor.Hom

end
