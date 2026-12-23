import Canon.Lemmas.LanglandsStatement.Hecke.GlueTorsorAlgebra
import Canon.Lemmas.LanglandsStatement.Hecke.TorsorModelMap

/-!
# Gluing torsors on spectra

Let `T` be a completion of `S` along a regular `f`, `S'` be `S` and `T'` be `T` with `f`
inverted. Torsors on `Spec S'` and on `Spec T` that agree on `Spec T'` come from a torsor on
`Spec S`.

## Main result

* `BeilinsonDrinfeldGrassmannian.IsPowerCompletion.exists_glued_torsor`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open AlgebraicGeometry.SchemeTorsor

namespace BeilinsonDrinfeldGrassmannian

variable {S T S' T' : Type u} [CommRing S] [CommRing T] [CommRing S'] [CommRing T'] [Algebra S T]
  [Algebra S S'] {f : S} [IsLocalization.Away f S'] [Algebra T T']
  [IsLocalization.Away (algebraMap S T f) T'] [Algebra S T'] [IsScalarTower S T T']
  [Algebra S' T'] [IsScalarTower S S' T']

/-- A module over `S[1/f]` becomes its base change to `T[1/f]` already over `T`. -/
theorem bijective_liftBaseChange_of_away (f : S) [IsLocalization.Away f S']
    [IsLocalization.Away (algebraMap S T f) T'] {C N : Type u} [AddCommGroup C] [Module S C] [Module S' C]
    [IsScalarTower S S' C] [AddCommGroup N] [Module S N] [Module S' N] [Module T N] [Module T' N]
    [IsScalarTower S T N] [IsScalarTower S S' N] [IsScalarTower S' T' N] [IsScalarTower T T' N]
    [IsScalarTower S T' N] (θ : C →ₗ[S'] N)
    (h : Function.Bijective (θ.liftBaseChange T')) :
    Function.Bijective ((θ.restrictScalars S).liftBaseChange T) := by
  have h1 : IsBaseChange T' θ := IsBaseChange.of_equiv (LinearEquiv.ofBijective _ h) fun a => by simp
  have hid : IsLocalizedModule (Submonoid.powers f) (LinearMap.id : C →ₗ[S] C) :=
    isLocalizedModule_id (Submonoid.powers f) C S'
  have h0 := (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) S' _).1 hid
  have h2 : IsBaseChange T' (θ.restrictScalars S) := by
    have := h0.comp h1
    rwa [LinearMap.comp_id] at this
  let g := (θ.restrictScalars S).liftBaseChange T
  have hg : (g : T ⊗[S] C →ₗ[S] N) ∘ₗ TensorProduct.mk S T C 1 = θ.restrictScalars S :=
    LinearMap.ext fun a => by simp [g]
  have h3 : IsBaseChange T' g :=
    IsBaseChange.of_comp (TensorProduct.isBaseChange S C T) (hg ▸ h2)
  have h4 : IsLocalizedModule (Submonoid.powers (algebraMap S T f)) g :=
    (isLocalizedModule_iff_isBaseChange _ T' _).2 h3
  have hu : IsUnit (algebraMap S (Module.End S C) f) := by
    have := hid.map_units ⟨f, Submonoid.mem_powers f⟩
    exact this
  have hu' := (Module.End.isUnit_iff _).1 hu
  let E : T ⊗[S] C ≃ₗ[S] T ⊗[S] C :=
    TensorProduct.congr (LinearEquiv.refl S T) (LinearEquiv.ofBijective _ hu')
  have hE : ∀ z, E z = algebraMap S T f • z := fun z => by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul t c => rw [algebraMap_smul, ← TensorProduct.tmul_smul]; rfl
  have hT : IsLocalizedModule (Submonoid.powers (algebraMap S T f))
      (LinearMap.id : T ⊗[S] C →ₗ[T] T ⊗[S] C) :=
    { map_units := by
        rintro ⟨_, e, rfl⟩
        rw [map_pow]
        refine IsUnit.pow e ((Module.End.isUnit_iff _).2 ?_)
        refine (Function.Bijective.of_comp_iff' (Equiv.refl _).bijective _).1 ?_
        convert E.bijective
        exact funext fun z => (hE z).symm
      surj := fun y => ⟨⟨y, 1⟩, by simp⟩
      exists_of_eq := fun h => ⟨1, by simpa using h⟩ }
  convert (IsLocalizedModule.linearEquiv (Submonoid.powers (algebraMap S T f))
    (LinearMap.id : T ⊗[S] C →ₗ[T] T ⊗[S] C) g).bijective
  exact funext fun z => (IsLocalizedModule.linearEquiv_apply _ _ _ z).symm

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [Algebra k S] [Algebra k T] [IsScalarTower k S T] [Algebra k S'] [IsScalarTower k S S']
  [Algebra k T'] [IsScalarTower k T T'] [IsScalarTower k S T'] [IsScalarTower k S' T']

/-- The inclusion of a ring extension as a map of spectra over the ground field. -/
abbrev specInclusion (k : Type u) [Field k] (A B : Type u) [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] :
    (Spec (.of B)).asOver (Spec (.of k)) ⟶ (Spec (.of A)).asOver (Spec (.of k)) :=
  algHomEquivSpec (IsScalarTower.toAlgHom k A B)

/-- Torsors off the divisor and on the completion, with a common restriction to the punctured
completion, come from one torsor. -/
theorem IsPowerCompletion.exists_glued_torsor (hT : IsPowerCompletion f T)
    (hf : IsSMulRegular S f)
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of S')).asOver (Spec (.of k)))}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of T)).asOver (Spec (.of k)))}
    {M : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of T')).asOver (Spec (.of k)))}
    (ea : MapOver (specInclusion k S' T') M P) (eb : MapOver (specInclusion k T T') M Q) :
    ∃ (R : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        ((Spec (.of S)).asOver (Spec (.of k))))
      (a : MapOver (specInclusion k S S') P R) (b : MapOver (specInclusion k S T) Q R),
      ea.hom ≫ a.hom = eb.hom ≫ b.hom := by
  obtain ⟨C, _, _, _, _, ρC, hρC, eC, hC⟩ := P.exists_isModel
  obtain ⟨N, _, _, _, _, ρN, hρN, eN, hN⟩ := Q.exists_isModel
  obtain ⟨N', _, _, _, _, ρN', hρN', eN', hN'⟩ := M.exists_isModel
  obtain ⟨φa, hφaS, hφa, hea⟩ := hC.exists_algHom_of_mapOver hN' ea
  obtain ⟨φb, hφbS, hφb, heb⟩ := hN.exists_algHom_of_mapOver hN' eb
  let _ : Algebra S C := Algebra.compHom C (algebraMap S S')
  let _ : Algebra S N := Algebra.compHom N (algebraMap S T)
  let _ : Algebra S N' := Algebra.compHom N' (algebraMap S T')
  let _ : Algebra S' N' := Algebra.compHom N' (algebraMap S' T')
  let _ : Algebra T N' := Algebra.compHom N' (algebraMap T T')
  have : IsScalarTower S S' C := .of_algebraMap_eq' rfl
  have : IsScalarTower S T N := .of_algebraMap_eq' rfl
  have : IsScalarTower S T' N' := .of_algebraMap_eq' rfl
  have : IsScalarTower S' T' N' := .of_algebraMap_eq' rfl
  have : IsScalarTower T T' N' := .of_algebraMap_eq' rfl
  have : IsScalarTower S T N' := .of_algebraMap_eq fun s =>
    congrArg (algebraMap T' N') (IsScalarTower.algebraMap_apply S T T' s)
  have : IsScalarTower S S' N' := .of_algebraMap_eq fun s =>
    congrArg (algebraMap T' N') (IsScalarTower.algebraMap_apply S S' T' s)
  have : IsScalarTower k S C := .of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k S' C c).trans
      (congrArg (algebraMap S' C) (IsScalarTower.algebraMap_apply k S S' c))
  have : IsScalarTower k S N := .of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k T N c).trans
      (congrArg (algebraMap T N) (IsScalarTower.algebraMap_apply k S T c))
  have : IsScalarTower k S N' := .of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k T' N' c).trans
      (congrArg (algebraMap T' N') (IsScalarTower.algebraMap_apply k S T' c))
  have : IsScalarTower k S' N' := .of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k T' N' c).trans
      (congrArg (algebraMap T' N') (IsScalarTower.algebraMap_apply k S' T' c))
  have : IsScalarTower k T N' := .of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k T' N' c).trans
      (congrArg (algebraMap T' N') (IsScalarTower.algebraMap_apply k T T' c))
  let θ' : C →ₐ[S'] N' := { φa.toRingHom with commutes' := hφaS }
  let iT : N →ₐ[T] N' := { φb.toRingHom with commutes' := hφbS }
  let θ : C →ₐ[S] N' := θ'.restrictScalars S
  let iN : N →ₐ[S] N' := iT.restrictScalars S
  have hθ : ρC.IsEquivariant ρN' (θ.restrictScalars k).toLinearMap := hφa
  have hiN : ρN.IsEquivariant ρN' (iN.restrictScalars k).toLinearMap := hφb
  have hloc : IsLocalizedModule (Submonoid.powers f) (iT.toLinearMap.restrictScalars S) := by
    have hbc : IsBaseChange T' iT.toLinearMap := IsBaseChange.of_equiv
      (LinearEquiv.ofBijective _ (hN.isTorsor.bijective_liftBaseChange hN'.isTorsor iT hφb))
      fun a => by simp
    have h := (isLocalizedModule_iff_isBaseChange (Submonoid.powers (algebraMap S T f)) T' _).2 hbc
    rw [← Algebra.algebraMapSubmonoid_powers] at h
    exact (IsLocalizedModule.restrictScalars_iff (Submonoid.powers f) _).1 h
  have hbij : Function.Bijective (θ.toLinearMap.liftBaseChange T) :=
    bijective_liftBaseChange_of_away (S' := S') (T' := T') f θ'.toLinearMap
      (hC.isTorsor.bijective_liftBaseChange hN'.isTorsor θ' hφa)
  obtain ⟨hA, -, -⟩ := hT.isTorsor_glued (S' := S') hρC hρN hθ hiN hf hC.isTorsor hN.isTorsor
    iT.toLinearMap (fun _ => rfl) hbij
  have := hA.finitePresentation
  have hmodel := isModel_ofAlgebra _ hA
  obtain ⟨a, ha⟩ := hmodel.exists_mapOver_of_algHom hC
    (j := IsScalarTower.toAlgHom k S S') ((gluedFst θ iN).restrictScalars k) (fun s => rfl)
    (isEquivariant_gluedFst hρC hρN hθ hiN)
  obtain ⟨b, hb⟩ := hmodel.exists_mapOver_of_algHom hN
    (j := IsScalarTower.toAlgHom k S T) ((gluedSnd θ iN).restrictScalars k) (fun s => rfl)
    (isEquivariant_gluedSnd hρC hρN hθ hiN)
  refine ⟨_, a, b, ?_⟩
  rw [hea, heb, ha, hb]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
  congr 3
  exact AlgHom.ext fun x => x.2

end BeilinsonDrinfeldGrassmannian
