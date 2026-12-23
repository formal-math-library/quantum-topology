import Canon.ClassicalLanglands.ConnectionAlong
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.CurveDuality
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.DualityNatural
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.FieldExtension

/-!
# The duality on two charts of a curve is natural in the field

Let `K'` be an extension of a field `K` over `k`.  The dualities of horizontal sections and forms
on two charts of `X_K` and of `X_{K'}` given by residues with the values of the curve agree along
every map of torsors over the projection `X_{K'} ⟶ X_K`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsResiduePairing.pullback_field`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.CurveBridge (constants)

namespace AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K'))))}
  {c : P.ConnectionAlongFst} {c' : P'.ConnectionAlongFst}
  {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

variable (X K K') in
/-- The map of the parameters of a field extension. -/
abbrev fieldMap : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K'))) ⟶
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K K'))) (by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])

omit [IsSeparated X.hom] in
/-- The preimages of an open of the curve correspond under the extension. -/
theorem preimage_fst_le_fieldMap (D₀ : X.left.Opens) :
    (CartesianMonoidalCategory.fst X (Over.mk (Spec.map (CommRingCat.ofHom
        (algebraMap k K'))))).left ⁻¹ᵁ D₀ ≤
      (X ◁ fieldMap K K').left ⁻¹ᵁ (CartesianMonoidalCategory.fst X
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))).left ⁻¹ᵁ D₀ := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, whiskerLeft_fst]

/-- **The dualities by residues of the curve agree along field extensions.** -/
theorem IsResiduePairing.pullback_field {U₀ U₁ : X.left.Opens} (hD : IsAffineOpen (U₀ ⊓ U₁))
    (F : Γ(X.left, U₀ ⊓ U₁) → Γ(X.left, U₀ ⊓ U₁) → k) :
    let π := (CartesianMonoidalCategory.fst X
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))).left
    let π' := (CartesianMonoidalCategory.fst X
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K'))))).left
    letI := (constants (CartesianMonoidalCategory.snd X
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))).left
        (π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁)).toAlgebra
    letI := (constants (CartesianMonoidalCategory.snd X
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K'))))).left
        (π' ⁻¹ᵁ U₀ ⊓ π' ⁻¹ᵁ U₁)).toAlgebra
    ∀ {θ ρ θ' ρ' e e'},
      IsResiduePairing (A := CommRingCat.of K) c B hB (𝟙 _) (W₀ := π ⁻¹ᵁ U₀) (W₁ := π ⁻¹ᵁ U₁)
        θ ρ e →
      IsResiduePairing (A := CommRingCat.of K') c' B hB (𝟙 _) (W₀ := π' ⁻¹ᵁ U₀)
        (W₁ := π' ⁻¹ᵁ U₁) θ' ρ' e' →
      IsFormsMap θ → IsFormsMap θ' →
      (∀ a b, ρ ((show Γ((X ⊗ _).left, π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁) from π.app (U₀ ⊓ U₁) a) •
        D K _ (show Γ((X ⊗ _).left, π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁) from π.app (U₀ ⊓ U₁) b)) =
          algebraMap k K (F a b)) →
      (∀ a b, ρ' ((show Γ((X ⊗ _).left, π' ⁻¹ᵁ U₀ ⊓ π' ⁻¹ᵁ U₁) from π'.app (U₀ ⊓ U₁) a) •
        D K' _ (show Γ((X ⊗ _).left, π' ⁻¹ᵁ U₀ ⊓ π' ⁻¹ᵁ U₁) from π'.app (U₀ ⊓ U₁) b)) =
          algebraMap k K' (F a b)) →
      ∀ (m : MapOver (X ◁ fieldMap K K') P' P) (s s'),
        (show Γ(P'.associatedBundle V', ⊤) from (s' : LinearMap.ker
          ((c'.derivative (A := CommRingCat.of K') (𝟙 _) V').hom.app (op ⊤)).hom).1) =
          pullSection m V' (show Γ(P.associatedBundle V', ⊤) from (s : LinearMap.ker
            ((c.derivative (A := CommRingCat.of K) (𝟙 _) V').hom.app (op ⊤)).hom).1) →
        ∀ (x : Γ(formsModule P V, π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁))
          (μ : Γ(formsModule P' V, π' ⁻¹ᵁ U₀ ⊓ π' ⁻¹ᵁ U₁)),
          formValue V μ = ((P'.pullback (firstFst X ▷ _)).associatedBundle V).presheaf.map
            (homOfLE (preimage_firstFst_le (preimage_fst_le_fieldMap (U₀ ⊓ U₁)))).op
              (pullSection (neighbourhoodMap (fieldMap K K') m) V (formValue V x)) →
          e' s' (Submodule.Quotient.mk μ) = algebraMap K K' (e s (Submodule.Quotient.mk x)) := by
  intro π π' θ ρ θ' ρ' e e' he he' hθ hθ' hρ hρ' m s s' hs x μ hμ
  let f := (CartesianMonoidalCategory.snd X
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))).left
  let f' := (CartesianMonoidalCategory.snd X
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K'))))).left
  let _ := (constants f (π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁)).toAlgebra
  let _ := (constants f' (π' ⁻¹ᵁ U₀ ⊓ π' ⁻¹ᵁ U₁)).toAlgebra
  have h : π' ⁻¹ᵁ U₀ ⊓ π' ⁻¹ᵁ U₁ ≤ (X ◁ fieldMap K K').left ⁻¹ᵁ (π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁) :=
    preimage_fst_le_fieldMap (U₀ ⊓ U₁)
  let _ : Algebra Γ((X ⊗ _).left, π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁) Γ((X ⊗ _).left, π' ⁻¹ᵁ U₀ ⊓ π' ⁻¹ᵁ U₁) :=
    ((X ◁ fieldMap K K').left.appLE _ _ h).hom.toAlgebra
  let _ := ((constants f' (π' ⁻¹ᵁ U₀ ⊓ π' ⁻¹ᵁ U₁)).comp (algebraMap K K')).toAlgebra
  have hπ : IsPullback π f X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    IsPullback.of_hasPullback _ _
  have hπ' : IsPullback π' f' X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K'))) :=
    IsPullback.of_hasPullback _ _
  have hg : (X ◁ fieldMap K K').left ≫ π = π' := by
    rw [← Over.comp_left, whiskerLeft_fst]
  have hgY : (X ◁ fieldMap K K').left ≫ f =
      f' ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')) := by
    rw [← Over.comp_left, whiskerLeft_snd]
    rfl
  let _ : Algebra (CommRingCat.of K) (CommRingCat.of K') := ‹Algebra K K'›
  have : IsScalarTower (CommRingCat.of K) (CommRingCat.of K') Γ((X ⊗ Over.mk (Spec.map
      (CommRingCat.ofHom (algebraMap k K')))).left, π' ⁻¹ᵁ U₀ ⊓ π' ⁻¹ᵁ U₁) :=
    .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (CommRingCat.of K) Γ((X ⊗ _).left, π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁)
      Γ((X ⊗ _).left, π' ⁻¹ᵁ U₀ ⊓ π' ⁻¹ᵁ U₁) :=
    isScalarTower_baseChange (Y := Over.mk f) (Y' := Over.mk f') hπ hπ' hg hgY h
  have hmap : ∀ ω, ρ' (KaehlerDifferential.map (CommRingCat.of K) (CommRingCat.of K')
      Γ((X ⊗ _).left, π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁) Γ((X ⊗ _).left, π' ⁻¹ᵁ U₀ ⊓ π' ⁻¹ᵁ U₁) ω) =
      algebraMap (CommRingCat.of K) (CommRingCat.of K') (ρ ω) := by
    have := isScalarTower_baseChange (Y := Over.mk f) (Y' := Over.mk f') hπ hπ' hg hgY
      (preimage_fst_le_fieldMap (K := K) (K' := K') (X := X) (U₀ ⊓ U₁))
    exact residue_map_eq_of_baseChange (Y := Over.mk f) (Y' := Over.mk f') hπ hg hD F
      (preimage_fst_le_fieldMap (U₀ ⊓ U₁)) ρ ρ' hρ hρ'
  exact he.pullback B hB he' hθ hθ' h (fun _ => rfl) hmap m s s' hs x μ hμ

end AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
