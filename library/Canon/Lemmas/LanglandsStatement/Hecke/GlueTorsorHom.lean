import Canon.Lemmas.LanglandsStatement.Hecke.GlueSections
import Canon.Lemmas.LanglandsStatement.Hecke.GlueTorsorSpec

/-!
# Maps of torsors from maps off the divisor and on the completion

Let `T` be a completion of `S` along a regular `f`. Two torsors on `Spec S` which receive one
compatible pair of torsors on `Spec S[1/f]` and on `Spec T` are identified by a map that respects
the pairs.

## Main result

* `BeilinsonDrinfeldGrassmannian.IsPowerCompletion.exists_hom`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open AlgebraicGeometry.SchemeTorsor

namespace BeilinsonDrinfeldGrassmannian

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {S T S' T' : Type u} [CommRing S] [CommRing T] [CommRing S'] [CommRing T'] [Algebra S T]
  [Algebra S S'] {f : S} [IsLocalization.Away f S'] [Algebra T T']
  [IsLocalization.Away (algebraMap S T f) T'] [Algebra S T'] [IsScalarTower S T T']
  [Algebra S' T'] [IsScalarTower S S' T']
  [Algebra k S] [Algebra k T] [IsScalarTower k S T] [Algebra k S'] [IsScalarTower k S S']
  [Algebra k T'] [IsScalarTower k T T'] [IsScalarTower k S' T']

/-- Torsors with the same restrictions off the divisor and to the completion, compatibly on the
punctured completion, are identified. -/
theorem IsPowerCompletion.exists_hom (hT : IsPowerCompletion f T) (hf : IsSMulRegular S f)
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of S')).asOver (Spec (.of k)))}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of T)).asOver (Spec (.of k)))}
    {M : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of T')).asOver (Spec (.of k)))}
    {N₁ N₂ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of S)).asOver (Spec (.of k)))}
    (eP : MapOver (specInclusion k S' T') M P) (eQ : MapOver (specInclusion k T T') M Q)
    (a₁ : MapOver (specInclusion k S S') P N₁) (b₁ : MapOver (specInclusion k S T) Q N₁)
    (h₁ : eP.hom ≫ a₁.hom = eQ.hom ≫ b₁.hom)
    (a₂ : MapOver (specInclusion k S S') P N₂) (b₂ : MapOver (specInclusion k S T) Q N₂)
    (h₂ : eP.hom ≫ a₂.hom = eQ.hom ≫ b₂.hom) :
    ∃ m : N₁ ⟶ N₂, a₁.hom ≫ m.hom = a₂.hom ∧ b₁.hom ≫ m.hom = b₂.hom := by
  obtain ⟨A₁, _, _, _, _, ρ₁, hρ₁, e₁, hA₁⟩ := N₁.exists_isModel
  obtain ⟨A₂, _, _, _, _, ρ₂, hρ₂, e₂, hA₂⟩ := N₂.exists_isModel
  obtain ⟨C, _, _, _, _, ρC, hρC, eC, hC⟩ := P.exists_isModel
  obtain ⟨N, _, _, _, _, ρN, hρN, eN, hN⟩ := Q.exists_isModel
  obtain ⟨N', _, _, _, _, ρN', hρN', eN', hN'⟩ := M.exists_isModel
  obtain ⟨φP, hφPS, -, hP⟩ := hC.exists_algHom_of_mapOver hN' eP
  obtain ⟨φQ, hφQS, hφQ, hQ⟩ := hN.exists_algHom_of_mapOver hN' eQ
  obtain ⟨u₁, hu₁S, hu₁, hu₁'⟩ := hA₁.exists_algHom_of_mapOver hC a₁
  obtain ⟨v₁, hv₁S, hv₁, hv₁'⟩ := hA₁.exists_algHom_of_mapOver hN b₁
  obtain ⟨u₂, hu₂S, hu₂, hu₂'⟩ := hA₂.exists_algHom_of_mapOver hC a₂
  obtain ⟨v₂, hv₂S, -, hv₂'⟩ := hA₂.exists_algHom_of_mapOver hN b₂
  have comm : ∀ {A : Type u} [CommRing A] [Algebra k A]
      {P' : Over (Spec (CommRingCat.of k))} (e : P' ≅ (Spec (.of A)).asOver (Spec (.of k)))
      (u : A →ₐ[k] C) (v : A →ₐ[k] N),
      eP.hom ≫ eC.hom ≫ algHomEquivSpec u ≫ e.inv = eQ.hom ≫ eN.hom ≫ algHomEquivSpec v ≫ e.inv →
      φP.comp u = φQ.comp v := fun e u v h => by
    apply algHomEquivSpec.injective
    rw [hP, hQ] at h
    simp only [Category.assoc, Iso.inv_hom_id_assoc, cancel_epi, ← algHomEquivSpec_comp_assoc,
      cancel_mono] at h
    exact h
  have c₁ := comm e₁ u₁ v₁ (by rw [← hu₁', ← hv₁', h₁])
  have c₂ := comm e₂ u₂ v₂ (by rw [← hu₂', ← hv₂', h₂])
  let _ : Algebra S C := Algebra.compHom C (algebraMap S S')
  let _ : Algebra S N := Algebra.compHom N (algebraMap S T)
  let _ : Algebra S N' := Algebra.compHom N' (algebraMap S T')
  let _ : Algebra T N' := Algebra.compHom N' (algebraMap T T')
  have : IsScalarTower S S' C := .of_algebraMap_eq' rfl
  have : IsScalarTower S T N := .of_algebraMap_eq' rfl
  have : IsScalarTower S T' N' := .of_algebraMap_eq' rfl
  have : IsScalarTower T T' N' := .of_algebraMap_eq' rfl
  have : IsScalarTower S T N' := .of_algebraMap_eq fun s =>
    congrArg (algebraMap T' N') (IsScalarTower.algebraMap_apply S T T' s)
  have : IsScalarTower k S C := .of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k S' C c).trans
      (congrArg (algebraMap S' C) (IsScalarTower.algebraMap_apply k S S' c))
  have : IsScalarTower k S N := .of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k T N c).trans
      (congrArg (algebraMap T N) (IsScalarTower.algebraMap_apply k S T c))
  have : IsScalarTower k T N' := .of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k T' N' c).trans
      (congrArg (algebraMap T' N') (IsScalarTower.algebraMap_apply k T T' c))
  let p₁ : A₁ →ₐ[S] C := { u₁.toRingHom with commutes' := hu₁S }
  let q₁ : A₁ →ₐ[S] N := { v₁.toRingHom with commutes' := hv₁S }
  let p₂ : A₂ →ₐ[S] C := { u₂.toRingHom with commutes' := hu₂S }
  let q₂ : A₂ →ₐ[S] N := { v₂.toRingHom with commutes' := hv₂S }
  let θ : C →ₐ[S] N' :=
    { φP.toRingHom with
      commutes' := fun s => (hφPS (algebraMap S S' s)).trans
        (congrArg (algebraMap T' N') (IsScalarTower.algebraMap_apply S S' T' s).symm) }
  let iT : N →ₐ[T] N' := { φQ.toRingHom with commutes' := hφQS }
  have hloc : IsLocalizedModule (Submonoid.powers f) (iT.restrictScalars S).toLinearMap := by
    have hbc : IsBaseChange T' iT.toLinearMap := IsBaseChange.of_equiv
      (LinearEquiv.ofBijective _ (hN.isTorsor.bijective_liftBaseChange hN'.isTorsor iT hφQ))
      fun a => by simp
    have h := (isLocalizedModule_iff_isBaseChange (Submonoid.powers (algebraMap S T f)) T' _).2 hbc
    rw [← Algebra.algebraMapSubmonoid_powers] at h
    exact (IsLocalizedModule.restrictScalars_iff (Submonoid.powers f) _).1 h
  have hloc₁ : IsLocalizedModule (Submonoid.powers f) p₁.toLinearMap :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) S' _).2 (IsBaseChange.of_equiv
      (LinearEquiv.ofBijective _ (hA₁.isTorsor.bijective_liftBaseChange hC.isTorsor p₁ hu₁))
      fun a => by simp)
  have hA : IsSMulRegular A₁ f := by
    have := hA₁.isTorsor.faithfullyFlat
    exact Module.Flat.isSMulRegular_of_isRegular (M := A₁) (Commute.isRegular_iff (Commute.all _)
      |>.2 fun x y hxy => hf (by simpa only [smul_eq_mul] using hxy))
  obtain ⟨γ, ⟨hγ₁, hγ₂⟩, -⟩ := hT.existsUnique_algHom hA p₁ q₁
    (hA₁.isTorsor.bijective_liftBaseChange hN.isTorsor q₁ hv₁) (iT.restrictScalars S) θ
    (AlgHom.ext (DFunLike.congr_fun c₁ :)) p₂ q₂ (AlgHom.ext (DFunLike.congr_fun c₂ :))
  have hinj : Function.Injective (u₁.toLinearMap.rTensor H) :=
    Module.Flat.rTensor_preserves_injective_linearMap _
      (IsLocalizedModule.injective_of_isSMulRegular p₁.toLinearMap hA)
  have hcomp : u₁.toLinearMap ∘ₗ (γ.restrictScalars k).toLinearMap = u₂.toLinearMap :=
    LinearMap.ext (DFunLike.congr_fun hγ₁ :)
  have hγ : ρ₂.IsEquivariant ρ₁ (γ.restrictScalars k).toLinearMap := LinearMap.ext fun x => hinj (by
    rw [LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply, hcomp, hu₂.apply,
      LinearMap.comp_apply, hu₁.apply]
    exact congrArg ρC.coact (DFunLike.congr_fun hcomp x).symm)
  obtain ⟨m, hm⟩ := hA₂.exists_mapOver_of_algHom hA₁ (j := AlgHom.id k S) (γ.restrictScalars k)
    γ.commutes hγ
  have hid : algHomEquivSpec (AlgHom.id k S) = 𝟙 ((Spec (.of S)).asOver (Spec (.of k))) :=
    algHomEquivSpec_id
  refine ⟨⟨m.hom, m.isPullback.w.trans (by rw [hid, Category.comp_id]), m.act_hom⟩, ?_, ?_⟩
  · show a₁.hom ≫ m.hom = a₂.hom
    rw [hu₁', hu₂', hm]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← algHomEquivSpec_comp_assoc]
    congr 3
    exact AlgHom.ext (DFunLike.congr_fun hγ₁ :)
  · show b₁.hom ≫ m.hom = b₂.hom
    rw [hv₁', hv₂', hm]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← algHomEquivSpec_comp_assoc]
    congr 3
    exact AlgHom.ext (DFunLike.congr_fun hγ₂ :)

end BeilinsonDrinfeldGrassmannian
