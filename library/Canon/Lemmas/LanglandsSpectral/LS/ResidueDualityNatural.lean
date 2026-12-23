import Canon.ClassicalLanglands.BundleSectionsPullback
import Canon.Lemmas.LanglandsSpectral.LS.CurveResidue
import Canon.Lemmas.LanglandsSpectral.LS.ResiduePairingPullback
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.FieldExtension

/-!
# Naturality of the residue dualities

The residue dualities of one residue on the curve commute with inverse images along all maps of
local systems over fields.

## Main results

* `LanglandsSpectral.pullback_residueDuality_of_isField`.
* `LanglandsSpectral.localSystemDuality_map`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.CurveBridge (constants)
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
open ClassicalLanglands.DetCohomology.Lattice ClassicalLanglands.DetCohomology.Trace
  ClassicalLanglands.Picard

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

variable (C : TwoChartCover X.hom)

section

variable {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- Residue dualities over fields with one residue on the curve agree along extensions. -/
theorem pullback_residueDuality_field {K K' : Type u} [Field K] [Field K'] [Algebra k K]
    [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    {S S' : Over (Spec (CommRingCat.of k))} {sA : S.left ⟶ Spec (CommRingCat.of K)}
    {sA' : S'.left ⟶ Spec (CommRingCat.of K')} (hS : IsSpecBase K S sA)
    (hS' : IsSpecBase K' S' sA')
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S')}
    {c : P.ConnectionAlongFst} {c' : P'.ConnectionAlongFst}
    {f : (X ⊗ S).left ⟶ Spec (CommRingCat.of K)}
    (hf : f = (CartesianMonoidalCategory.snd X S).left ≫ sA)
    {f' : (X ⊗ S').left ⟶ Spec (CommRingCat.of K')}
    (hf' : f' = (CartesianMonoidalCategory.snd X S').left ≫ sA')
    {F : Γ(X.left, C.U₀ ⊓ C.U₁) → Γ(X.left, C.U₀ ⊓ C.U₁) → k}
    (hU : IsAffineOpen (C.U₀ ⊓ C.U₁)) {e e'}
    (he : IsResidueDuality C B hB (sA := sA) c f F e)
    (he' : IsResidueDuality C B hB (sA := sA') c' f' F e') {q : S' ⟶ S}
    (hq : q.left ≫ sA = sA' ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')))
    (m : MapOver (X ◁ q) P' P) (s : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c'.derivative sA' V').hom.app (op ⊤)).hom)
    (hs : sectionsOf (sA := sA') (M := P'.associatedBundle V') s'.1 =
      pullSection m V' (sectionsOf (sA := sA) (M := P.associatedBundle V') s.1))
    (x : Γ(formsModule P V, (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₀ ⊓
      (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₁))
    (μ : Γ(formsModule P' V, (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₀ ⊓
      (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₁))
    (hμ : formValue V μ = ((P'.pullback (firstFst X ▷ _)).associatedBundle V).presheaf.map
      (homOfLE (preimage_firstFst_le (preimage_fst_le_whiskerLeft _ (C.U₀ ⊓ C.U₁)))).op
        (pullSection (neighbourhoodMap _ m) V (formValue V x))) :
    e' s' (Submodule.Quotient.mk μ) = algebraMap K K' (e s (Submodule.Quotient.mk x)) := by
  have hS₀ : (⟨S, sA⟩ : Σ S : Over (Spec (CommRingCat.of k)), S.left ⟶ Spec (CommRingCat.of K)) =
      ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))), 𝟙 _⟩ := hS
  have hS'₀ : (⟨S', sA'⟩ : Σ S : Over (Spec (CommRingCat.of k)), S.left ⟶
      Spec (CommRingCat.of K')) =
      ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K'))), 𝟙 _⟩ := hS'
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hS₀
  cases h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hS'₀
  cases h
  rw [Category.comp_id] at hf hf'
  subst hf hf'
  obtain ⟨θ, ρ, hθ, hρ, he⟩ := he
  obtain ⟨θ', ρ', hθ', hρ', he'⟩ := he'
  let π := (CartesianMonoidalCategory.fst X
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))).left
  let π' := (CartesianMonoidalCategory.fst X
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K'))))).left
  let g := (CartesianMonoidalCategory.snd X
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))).left
  let g' := (CartesianMonoidalCategory.snd X
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K'))))).left
  let _ := (constants g (π ⁻¹ᵁ C.U₀ ⊓ π ⁻¹ᵁ C.U₁)).toAlgebra
  let _ := (constants g' (π' ⁻¹ᵁ C.U₀ ⊓ π' ⁻¹ᵁ C.U₁)).toAlgebra
  have h : π' ⁻¹ᵁ C.U₀ ⊓ π' ⁻¹ᵁ C.U₁ ≤ (X ◁ q).left ⁻¹ᵁ (π ⁻¹ᵁ C.U₀ ⊓ π ⁻¹ᵁ C.U₁) :=
    preimage_fst_le_whiskerLeft q (C.U₀ ⊓ C.U₁)
  let _ : Algebra Γ((X ⊗ _).left, π ⁻¹ᵁ C.U₀ ⊓ π ⁻¹ᵁ C.U₁)
      Γ((X ⊗ _).left, π' ⁻¹ᵁ C.U₀ ⊓ π' ⁻¹ᵁ C.U₁) :=
    ((X ◁ q).left.appLE _ _ h).hom.toAlgebra
  let _ := ((constants g' (π' ⁻¹ᵁ C.U₀ ⊓ π' ⁻¹ᵁ C.U₁)).comp (algebraMap K K')).toAlgebra
  have hπ : IsPullback π g X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    IsPullback.of_hasPullback _ _
  have hπ' : IsPullback π' g' X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K'))) :=
    IsPullback.of_hasPullback _ _
  have hg : (X ◁ q).left ≫ π = π' := by
    rw [← Over.comp_left, whiskerLeft_fst]
  have hgY : (X ◁ q).left ≫ g =
      g' ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')) := by
    rw [← Over.comp_left, whiskerLeft_snd]
    exact congrArg (g' ≫ ·) (((Category.comp_id _).symm.trans hq).trans (Category.id_comp _))
  let _ : Algebra (CommRingCat.of K) (CommRingCat.of K') := ‹Algebra K K'›
  have : IsScalarTower (CommRingCat.of K) (CommRingCat.of K') Γ((X ⊗ Over.mk (Spec.map
      (CommRingCat.ofHom (algebraMap k K')))).left, π' ⁻¹ᵁ C.U₀ ⊓ π' ⁻¹ᵁ C.U₁) :=
    .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (CommRingCat.of K) Γ((X ⊗ _).left, π ⁻¹ᵁ C.U₀ ⊓ π ⁻¹ᵁ C.U₁)
      Γ((X ⊗ _).left, π' ⁻¹ᵁ C.U₀ ⊓ π' ⁻¹ᵁ C.U₁) :=
    isScalarTower_baseChange (Y := Over.mk g) (Y' := Over.mk g') hπ hπ' hg hgY h
  have hmap : ∀ ω, ρ' (KaehlerDifferential.map (CommRingCat.of K) (CommRingCat.of K')
      Γ((X ⊗ _).left, π ⁻¹ᵁ C.U₀ ⊓ π ⁻¹ᵁ C.U₁) Γ((X ⊗ _).left, π' ⁻¹ᵁ C.U₀ ⊓ π' ⁻¹ᵁ C.U₁) ω) =
      algebraMap (CommRingCat.of K) (CommRingCat.of K') (ρ ω) := by
    have := isScalarTower_baseChange (Y := Over.mk g) (Y' := Over.mk g') hπ hπ' hg hgY
      (preimage_fst_le_whiskerLeft q (C.U₀ ⊓ C.U₁))
    exact residue_map_eq_of_baseChange (Y := Over.mk g) (Y' := Over.mk g') hπ hg hU F
      (preimage_fst_le_whiskerLeft q (C.U₀ ⊓ C.U₁)) ρ ρ' hρ hρ'
  exact pullback_residuePairing B hB he he' hθ hθ' h (fun _ => rfl) hmap m s s' hs x μ hμ

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- Residue dualities over rings that are fields agree along maps. -/
theorem pullback_residueDuality_of_isField {K K' : Type u} [CommRing K] [CommRing K']
    (hK : IsField K) (hK' : IsField K') [Algebra k K] [Algebra k K'] (φ : K →ₐ[k] K')
    {S S' : Over (Spec (CommRingCat.of k))} {sA : S.left ⟶ Spec (CommRingCat.of K)}
    {sA' : S'.left ⟶ Spec (CommRingCat.of K')} (hS : IsSpecBase K S sA)
    (hS' : IsSpecBase K' S' sA')
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S')}
    {c : P.ConnectionAlongFst} {c' : P'.ConnectionAlongFst}
    {f : (X ⊗ S).left ⟶ Spec (CommRingCat.of K)}
    (hf : f = (CartesianMonoidalCategory.snd X S).left ≫ sA)
    {f' : (X ⊗ S').left ⟶ Spec (CommRingCat.of K')}
    (hf' : f' = (CartesianMonoidalCategory.snd X S').left ≫ sA')
    {F : Γ(X.left, C.U₀ ⊓ C.U₁) → Γ(X.left, C.U₀ ⊓ C.U₁) → k}
    (hU : IsAffineOpen (C.U₀ ⊓ C.U₁)) {e e'}
    (he : IsResidueDuality C B hB (sA := sA) c f F e)
    (he' : IsResidueDuality C B hB (sA := sA') c' f' F e') {q : S' ⟶ S}
    (hq : q.left ≫ sA = sA' ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    (m : MapOver (X ◁ q) P' P) (s : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c'.derivative sA' V').hom.app (op ⊤)).hom)
    (hs : sectionsOf (sA := sA') (M := P'.associatedBundle V') s'.1 =
      pullSection m V' (sectionsOf (sA := sA) (M := P.associatedBundle V') s.1))
    (x : Γ(formsModule P V, (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₀ ⊓
      (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₁))
    (μ : Γ(formsModule P' V, (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₀ ⊓
      (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₁))
    (hμ : formValue V μ = ((P'.pullback (firstFst X ▷ _)).associatedBundle V).presheaf.map
      (homOfLE (preimage_firstFst_le (preimage_fst_le_whiskerLeft _ (C.U₀ ⊓ C.U₁)))).op
        (pullSection (neighbourhoodMap _ m) V (formValue V x))) :
    e' s' (Submodule.Quotient.mk μ) = φ (e s (Submodule.Quotient.mk x)) := by
  obtain ⟨F₀, rfl⟩ : ∃ F₀ : Field K, F₀.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  obtain ⟨F₁, rfl⟩ : ∃ F₁ : Field K', F₁.toCommRing = ‹CommRing K'› := ⟨hK'.toField, rfl⟩
  let _ : Algebra K K' := φ.toRingHom.toAlgebra
  have : IsScalarTower k K K' := .of_algebraMap_eq fun r => (φ.commutes r).symm
  exact pullback_residueDuality_field C B hB hS hS' hf hf' hU he he' hq m s s' hs x μ hμ

end

variable [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  (hperf : Function.Bijective B)

/-- **The dualities over fields commute with inverse images.** -/
theorem residueEquiv_map {K K' : Type u} [CommRing K] [CommRing K'] (hK : IsField K)
    (hK' : IsField K') [Algebra k K] [Algebra k K'] (φ : K →ₐ[k] K')
    {S S' : Over (Spec (CommRingCat.of k))} {sA : S.left ⟶ Spec (CommRingCat.of K)}
    {sA' : S'.left ⟶ Spec (CommRingCat.of K')} (hS : IsSpecBase K S sA)
    (hS' : IsSpecBase K' S' sA')
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S')}
    (c : P.ConnectionAlongFst) (c' : P'.ConnectionAlongFst) {q : S' ⟶ S}
    (hq : q.left ≫ sA = sA' ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    (m : MapOver (X ◁ q) P' P)
    (s : LinearMap.ker ((c.covariantDerivative sA V').hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c'.covariantDerivative sA' V').hom.app (op ⊤)).hom)
    (hs : sectionsOf (sA := sA') (M := P'.associatedBundle V') s'.1 =
      pullSection m V' (sectionsOf (sA := sA) (M := P.associatedBundle V') s.1))
    (x : Γ(formsModule P V, (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₀ ⊓
      (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₁))
    (μ : Γ(formsModule P' V, (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₀ ⊓
      (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₁))
    (hμ : formValue V μ = ((P'.pullback (firstFst X ▷ _)).associatedBundle V).presheaf.map
      (homOfLE (preimage_firstFst_le (preimage_fst_le_whiskerLeft _ (C.U₀ ⊓ C.U₁)))).op
        (pullSection (neighbourhoodMap _ m) V (formValue V x))) :
    covariantKerEquiv c' (residueEquiv C B hB hperf hK' hS' c') s' (Submodule.Quotient.mk μ) =
      φ (covariantKerEquiv c (residueEquiv C B hB hperf hK hS c) s (Submodule.Quotient.mk x)) :=
  pullback_residueDuality_of_isField C B hB hK hK' φ hS hS' rfl rfl
    (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t)
    (isResidueDuality_residueEquiv C B hB hperf hK hS c)
    (isResidueDuality_residueEquiv C B hB hperf hK' hS' c') hq m
    (LinearEquiv.ofEq _ _ (c.ker_derivative sA ⊤).symm s)
    (LinearEquiv.ofEq _ _ (c'.ker_derivative sA' ⊤).symm s') hs x μ hμ

variable {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  (hA : IsField A.toBunPoint.algebra)

omit [IsAlgClosed k] [CharZero k] in
/-- An equation of values of dualities on the sections killed by the covariant derivatives is one
of the dualities of horizontal sections that they give. -/
private theorem sectionsResidueEquiv_map_of_covariantKerEquiv
    (e : ResidueEquiv (V := V) (V' := V') A.connection (A := CommRingCat.of A.toBunPoint.algebra)
      (𝟙 _) (chartPreimage A C.U₀) (chartPreimage A C.U₁))
    (e' : ResidueEquiv (V := V) (V' := V') A'.connection
      (A := CommRingCat.of A'.toBunPoint.algebra) (𝟙 _) (chartPreimage A' C.U₀)
      (chartPreimage A' C.U₁))
    {D : A.horizontalSections V' ≃ₗ[A.toBunPoint.algebra]
      Module.Dual (CommRingCat.of A.toBunPoint.algebra)
        (overlapForms C V A ⧸ overlapRelations C V A)}
    {D' : A'.horizontalSections V' ≃ₗ[A'.toBunPoint.algebra]
      Module.Dual (CommRingCat.of A'.toBunPoint.algebra)
        (overlapForms C V A' ⧸ overlapRelations C V A')}
    (hD : D = sectionsResidueEquiv C e) (hD' : D' = sectionsResidueEquiv C e')
    (m : A ⟶ A') (s : A.horizontalSections V') (s' : A'.horizontalSections V')
    (x : overlapForms C V A) (μ : overlapForms C V A')
    (h : covariantKerEquiv _ e' s' (Submodule.Quotient.mk μ) =
      m.toBunHom.map.hom (covariantKerEquiv _ e s (Submodule.Quotient.mk x))) :
    D' s' (Submodule.Quotient.mk μ) = m.toBunHom.map.hom (D s (Submodule.Quotient.mk x)) := by
  subst hD hD'
  exact h

/-- **The dualities commute with inverse images.** -/
theorem localSystemDuality_map (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra)
    (s : A.horizontalSections V') (s' : A'.horizontalSections V')
    (hs : LocalSystemPoint.pullbackSection m V' s.1 = s'.1) (x : overlapForms C V A)
    (μ : overlapForms C V A') (hμ : IsInverseImageForm C V m x μ) :
    localSystemDuality C B hB hperf A' hA' s' (Submodule.Quotient.mk μ) =
      m.toBunHom.map.hom (localSystemDuality C B hB hperf A hA s (Submodule.Quotient.mk x)) := by
  have h := residueEquiv_map C B hB hperf hA hA' m.toBunHom.map.hom
    (S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))
    (S' := (algSpec (CommRingCat.of k)).obj (op A'.toBunPoint.algebra))
    (sA := 𝟙 _) (sA' := 𝟙 _) rfl rfl A.connection A'.connection
    (q := (algSpec (CommRingCat.of k)).map m.toBunHom.map.op)
    ((Category.comp_id _).trans (Category.id_comp _).symm) m.toBunHom.torsor
  -- by the equations of the dualities: unfolding them in the goal is slow to check
  exact sectionsResidueEquiv_map_of_covariantKerEquiv C (residueEquiv C B hB hperf hA
      (S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)) (sA := 𝟙 _) rfl
      A.connection)
    (residueEquiv C B hB hperf hA' (S := (algSpec (CommRingCat.of k)).obj
      (op A'.toBunPoint.algebra)) (sA := 𝟙 _) rfl A'.connection)
    (localSystemDuality.eq_1 C B hB hperf A hA) (localSystemDuality.eq_1 C B hB hperf A' hA')
    m s s' x μ (h s s' hs.symm x μ hμ)

end LanglandsSpectral

end
