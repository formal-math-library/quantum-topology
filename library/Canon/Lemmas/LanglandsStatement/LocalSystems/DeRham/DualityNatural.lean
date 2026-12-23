import Canon.ClassicalLanglands.ConnectionAlong
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.PairingNatural
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ResidueEquiv

/-!
# The duality by residues under change of parameters

Let `q : S' ⟶ S` be a map of parameters, `m` a map of torsors over it, and let two charts pull
back into two charts.  If the residue upstairs of an inverse image is that of the form downstairs,
the duality upstairs takes at inverse images of a horizontal section and a form the value
downstairs.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsResiduePairing.pullback`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle

namespace AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S S' : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {q : S' ⟶ S}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S')}
  {c : P.ConnectionAlongFst} {c' : P'.ConnectionAlongFst}
  {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  {A A' : CommRingCat.{u}} {sA : S.left ⟶ Spec A} {sA' : S'.left ⟶ Spec A'}
  {U₀ U₁ : (X ⊗ S).left.Opens} {U₀' U₁' : (X ⊗ S').left.Opens}
  [Algebra A A'] [Algebra A Γ((X ⊗ S).left, U₀ ⊓ U₁)] [Algebra A' Γ((X ⊗ S').left, U₀' ⊓ U₁')]
  [Algebra A Γ((X ⊗ S').left, U₀' ⊓ U₁')]
  [IsScalarTower A A' Γ((X ⊗ S').left, U₀' ⊓ U₁')]
  [Algebra Γ((X ⊗ S).left, U₀ ⊓ U₁) Γ((X ⊗ S').left, U₀' ⊓ U₁')]
  [IsScalarTower A Γ((X ⊗ S).left, U₀ ⊓ U₁) Γ((X ⊗ S').left, U₀' ⊓ U₁')]
  {θ : Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] →+
    Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ (U₀ ⊓ U₁))}
  {θ' : Ω[Γ((X ⊗ S').left, U₀' ⊓ U₁')⁄A'] →+
    Γ((firstOver X ⊗ S').left, (firstFst X ▷ S').left ⁻¹ᵁ (U₀' ⊓ U₁'))}
  {ρ : Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] →ₗ[A] A}
  {ρ' : Ω[Γ((X ⊗ S').left, U₀' ⊓ U₁')⁄A'] →ₗ[A'] A'}

/-- **Dualities by residues commute with inverse images.** -/
theorem IsResiduePairing.pullback
    {e : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom ≃ₗ[A] Module.Dual A
      (((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (U₀ ⊓ U₁)) ⧸
        c.chartRelations sA V U₀ U₁)}
    {e' : LinearMap.ker ((c'.derivative sA' V').hom.app (op ⊤)).hom ≃ₗ[A'] Module.Dual A'
      (((scalars (X := X) sA').obj (formsModule P' V)).obj.obj (op (U₀' ⊓ U₁')) ⧸
        c'.chartRelations sA' V U₀' U₁')}
    (he : IsResiduePairing c B hB sA θ ρ e) (he' : IsResiduePairing c' B hB sA' θ' ρ' e')
    (hθ : IsFormsMap θ) (hθ' : IsFormsMap θ') (h : U₀' ⊓ U₁' ≤ (X ◁ q).left ⁻¹ᵁ (U₀ ⊓ U₁))
    (happ : ∀ a, algebraMap Γ((X ⊗ S).left, U₀ ⊓ U₁) Γ((X ⊗ S').left, U₀' ⊓ U₁') a =
      (X ◁ q).left.appLE _ _ h a)
    (hρ : ∀ ω, ρ' (KaehlerDifferential.map A A' Γ((X ⊗ S).left, U₀ ⊓ U₁)
      Γ((X ⊗ S').left, U₀' ⊓ U₁') ω) = algebraMap A A' (ρ ω))
    (m : MapOver (X ◁ q) P' P)
    (s : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c'.derivative sA' V').hom.app (op ⊤)).hom)
    (hs : (show Γ(P'.associatedBundle V', ⊤) from s'.1) =
      pullSection m V' (show Γ(P.associatedBundle V', ⊤) from s.1))
    (x : Γ(formsModule P V, U₀ ⊓ U₁)) (μ : Γ(formsModule P' V, U₀' ⊓ U₁'))
    (hμ : formValue V μ = ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map
      (homOfLE (preimage_firstFst_le h)).op
        (pullSection (neighbourhoodMap q m) V (formValue V x))) :
    e' s' (Submodule.Quotient.mk μ) = algebraMap A A' (e s (Submodule.Quotient.mk x)) := by
  obtain ⟨ψ, hψ⟩ := hθ.exists_pairingMap B hB (V := V)
    ((P.associatedBundle V').presheaf.map (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op
      (show Γ(P.associatedBundle V', ⊤) from s.1))
  obtain ⟨ψ', hψ'⟩ := hθ'.exists_pairingMap B hB (V := V)
    ((P'.associatedBundle V').presheaf.map (homOfLE (le_top : U₀' ⊓ U₁' ≤ ⊤)).op
      (show Γ(P'.associatedBundle V', ⊤) from s'.1))
  rw [he s x (ψ x) (hψ x), he' s' μ (ψ' μ) (hψ' μ)]
  refine hθ.residue_pullback B hB m (neighbourhoodMap q m) (neighbourhoodMap_ofPullback m) h happ
    hθ' hρ _ x μ hμ (ψ x) (hψ x) (ψ' μ) ((hψ' μ).trans ?_)
  refine congrArg (fun z => formPairing B hB _ z μ) ?_
  rw [hs, pullSection_map, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

end AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
