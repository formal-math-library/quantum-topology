import Canon.ClassicalLanglands.SquareRootDet.Proofs.BunInduced
import Canon.Lemmas.LanglandsStatement.DetLine.Existence
import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionCharacter
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SmoothDimension
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.LanglandsStatement.Whittaker.RootLine

/-!
# The clauses of the vacuum coefficient about bundles

The determinant line and `ρ(ω)` exist, and over `Bun_{N,ρ(ω)}` there are the character, the
dimension and the square root of the determinant line.

## Main results

* `LanglandsStatement.exists_vacuum_bundles`, `LanglandsStatement.exists_vacuum_root`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands HopfAlgebra DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    {θ : C.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)

include hθ in
omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The determinant line and `ρ(ω)` exist. -/
theorem exists_vacuum_bundles :
    (∃ L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))),
        IsDetLine L) ∧
      ∃ F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C,
        IsRhoTorsor P.toBorelTorus θ F :=
  ⟨exists_isDetLine H C, exists_isRhoTorsor P.toBorelTorus hθ⟩

include hθ in
/-- The character, the dimension and the root of the determinant line exist over
`Bun_{N,ρ(ω)}`. -/
theorem exists_vacuum_root (hG : HopfAlgebra.IsReductive k H)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom))
    {L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    {F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C}
    (hL : IsDetLine L) (hF : IsRhoTorsor P.toBorelTorus θ F) :
    let N := bunUnipotentStack P.toBorelTorus C F
    let p : N.toBasedCategory ⥤ᵇ
        (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).toBasedCategory :=
      bunUnipotentToBunGroup P.toBorelTorus C F
    let R : (Spec (CommRingCat.of k)).Modules :=
      (P.toBorelTorus.radicalDet C θ).obj (Bun.ofTorsor F)
    (∃ χ, IsExtensionCharacter P F χ) ∧
      (∃ d : ℤ, (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := C)
        (F := F)).IsSmoothOfDimension d) ∧
      ∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
        (∃ τ : V ≃+ Γ(R, ⊤), ∀ (r : k) (v : V),
          τ (r • v) = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r) • τ v) ∧
        Nonempty (StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
          (L.pullback p)) := by
  intro N p R
  obtain ⟨-, hlb, -, -, hsq⟩ :=
    squareRoot_determinant_bunInduced hG P.toBorelTorus C θ hθ hθω
  have : R.IsQuasicoherent := (P.toBorelTorus.radicalDet C θ).isQuasicoherent _
  exact ⟨exists_isExtensionCharacter hG P θ hθω F hF,
    exists_isSmoothOfDimension_bunFixedTorus hG P.toBorelTorus C F,
    exists_constant_root_detLine (P := P.toBorelTorus) hL (hlb.isLocallyFree (Bun.ofTorsor F))
      (hsq F)⟩

end LanglandsStatement

end
