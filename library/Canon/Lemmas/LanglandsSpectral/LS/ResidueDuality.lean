import Canon.ClassicalLanglands.CoadjointComodule
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPairing
import Canon.Lemmas.LanglandsSpectral.LS.DeRhamAtPointCharts
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ChartHypercohomology
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.CurveDuality
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.PairingNatural

/-!
# The residue duality of local systems over fields

For a curve with two charts and a perfect invariant form on `V'` and `V`, the horizontal sections
of the bundle of `V'` of a local system over a field are the dual of the forms on the overlap with
values in the bundle of `V` modulo the relations of the charts.  One residue on the curve gives
these dualities for all torsors with connection over fields.

## Main definitions

* `LanglandsSpectral.overlapForms`, `LanglandsSpectral.overlapRelations`.
* `LanglandsSpectral.IsInverseImageForm`.

## Main results

* `LanglandsSpectral.exists_residueDuality_of_isField`.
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

variable (C : TwoChartCover X.hom) (V : FDComod.{u, u} k H)

/-- The scalars on an open of a scheme over a ring. -/
abbrev baseScalars {K : Type u} [CommRing K] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K))
    (U : Y.Opens) : K →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ Y.presheaf.map (homOfLE le_top).op).hom

/-- The forms on the overlap of two charts with values in an associated bundle of a local
system, as a module over the ring of the local system. -/
abbrev overlapForms (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    ModuleCat.{u} (CommRingCat.of A.toBunPoint.algebra) :=
  ((scalars (X := X) (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)).obj
    (formsModule A.toBunPoint.torsor V)).obj.obj (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))

/-- The forms on the overlap that come from a chart or are covariant derivatives. -/
abbrev overlapRelations (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    Submodule (CommRingCat.of A.toBunPoint.algebra) (overlapForms C V A) :=
  A.connection.chartRelations (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V
    (chartPreimage A C.U₀) (chartPreimage A C.U₁)

variable {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- The preimages of an open correspond under the map of parameters of a morphism of bundles. -/
theorem preimage_fst_le_whiskerLeft {S S' : Over (Spec (CommRingCat.of k))} (q : S' ⟶ S)
    (U : X.left.Opens) :
    (CartesianMonoidalCategory.fst X S').left ⁻¹ᵁ U ≤
      (X ◁ q).left ⁻¹ᵁ (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, whiskerLeft_fst]

/-- A section of a sheaf of modules over the constants as a section of the sheaf of modules. -/
abbrev sectionsOf {S : Over (Spec (CommRingCat.of k))} {A : CommRingCat.{u}} {sA : S.left ⟶ Spec A}
    {M : (X ⊗ S).left.Modules} {U : (X ⊗ S).left.Opens}
    (s : ((scalars (X := X) sA).obj M).obj.obj (op U)) : Γ(M, U) := s

/-- A form `μ` on the overlap for the target of a morphism of local systems is the inverse image
of the form `x` for the source. -/
def IsInverseImageForm (m : A ⟶ A') (x : overlapForms C V A) (μ : overlapForms C V A') : Prop :=
  formValue (P := A'.toBunPoint.torsor) V
      (sectionsOf (S := (algSpec (CommRingCat.of k)).obj (op A'.toBunPoint.algebra))
        (A := CommRingCat.of A'.toBunPoint.algebra) (sA := 𝟙 _)
        (M := formsModule A'.toBunPoint.torsor V) μ) =
    ((A'.toBunPoint.torsor.pullback (firstFst X ▷ _)).associatedBundle V).presheaf.map
      (homOfLE (preimage_firstFst_le (q := (algSpec (CommRingCat.of k)).map m.toBunHom.map.op)
        (preimage_fst_le_whiskerLeft _ (C.U₀ ⊓ C.U₁)))).op
      (pullSection (neighbourhoodMap _ m.toBunHom.torsor) V
        (formValue (P := A.toBunPoint.torsor) V
          (sectionsOf (S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))
        (A := CommRingCat.of A.toBunPoint.algebra) (sA := 𝟙 _)
        (M := formsModule A.toBunPoint.torsor V) x)))

/-- Every form has an inverse image. -/
theorem exists_isInverseImageForm (m : A ⟶ A') (x : overlapForms C V A) :
    ∃ μ, IsInverseImageForm C V m x μ :=
  exists_pullbackForm (q := (algSpec (CommRingCat.of k)).map m.toBunHom.map.op)
    (W := chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁) (W' := chartPreimage A' C.U₀ ⊓ chartPreimage
        A' C.U₁)
    (h := preimage_fst_le_whiskerLeft _ (C.U₀ ⊓ C.U₁)) (m := m.toBunHom.torsor) x

variable {V} {V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

/-- Linear dualities of the horizontal sections and the forms on an overlap modulo relations. -/
@[reducible] def ResidueEquiv {S : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)} (c : P.ConnectionAlongFst)
    {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A) (W₀ W₁ : (X ⊗ S).left.Opens) : Type u :=
  LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom ≃ₗ[A] Module.Dual A
    (((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (W₀ ⊓ W₁)) ⧸
      c.chartRelations sA V W₀ W₁)

/-- A duality on the sections killed by the derivative as one on those killed by the covariant
derivative. -/
def covariantKerEquiv {S : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)} (c : P.ConnectionAlongFst)
    {A : CommRingCat.{u}} {sA : S.left ⟶ Spec A} {W₀ W₁ : (X ⊗ S).left.Opens}
    (e : ResidueEquiv (V := V) (V' := V') c sA W₀ W₁) :
    LinearMap.ker ((c.covariantDerivative sA V').hom.app (op ⊤)).hom ≃ₗ[A] Module.Dual A
      (((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (W₀ ⊓ W₁)) ⧸
        c.chartRelations sA V W₀ W₁) :=
  (LinearEquiv.ofEq _ _ (c.ker_derivative sA ⊤).symm).trans e

/-- A duality of the sections killed by the derivative of a local system, as one of its horizontal
sections. -/
def sectionsResidueEquiv {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (e : ResidueEquiv (V := V) (V' := V') A.connection
      (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) (chartPreimage A C.U₀)
          (chartPreimage A C.U₁)) :
    A.horizontalSections V' ≃ₗ[A.toBunPoint.algebra]
      Module.Dual (CommRingCat.of A.toBunPoint.algebra)
        (overlapForms C V A ⧸ overlapRelations C V A) :=
  covariantKerEquiv _ e

/-- The scheme `S` over the curve's field with the map `sA` is the spectrum of `K` with the
identity. -/
abbrev IsSpecBase (K : Type u) [CommRing K] [Algebra k K] (S : Over (Spec (CommRingCat.of k)))
    (sA : S.left ⟶ Spec (CommRingCat.of K)) : Prop :=
  (⟨S, sA⟩ : Σ S : Over (Spec (CommRingCat.of k)), S.left ⟶ Spec (CommRingCat.of K)) =
    ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))), 𝟙 _⟩

/-- A residue duality of a torsor with connection over a ring, with the values `F` of a residue
on the curve. -/
def IsResidueDuality {K : Type u} [CommRing K] [Algebra k K]
    {S : Over (Spec (CommRingCat.of k))} {sA : S.left ⟶ Spec (CommRingCat.of K)}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    (c : P.ConnectionAlongFst) (f : (X ⊗ S).left ⟶ Spec (CommRingCat.of K))
    (F : Γ(X.left, C.U₀ ⊓ C.U₁) → Γ(X.left, C.U₀ ⊓ C.U₁) → k)
    (e : ResidueEquiv (V := V) (V' := V') c sA
      ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀)
      ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁)) : Prop :=
  let U := (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀ ⊓
    (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁
  letI := (baseScalars f U).toAlgebra
  ∃ (θ : Ω[Γ((X ⊗ S).left, U)⁄K] →+
      Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U))
    (ρ : Ω[Γ((X ⊗ S).left, U)⁄K] →ₗ[K] K), IsFormsMap θ ∧
    (∀ a b : Γ(X.left, C.U₀ ⊓ C.U₁),
      ρ ((show Γ((X ⊗ S).left, U) from (CartesianMonoidalCategory.fst X S).left.app _ a) •
        D K Γ((X ⊗ S).left, U) ((CartesianMonoidalCategory.fst X S).left.app _ b)) =
      algebraMap k K (F a b)) ∧
    IsResiduePairing (A := CommRingCat.of K) c B hB sA
      (W₀ := (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀)
      (W₁ := (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁) θ ρ e

variable {X : Over (Spec (CommRingCat.of k))} (C : TwoChartCover X.hom)
  [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] in
/-- A torsor with connection over a field has a residue duality. -/
theorem exists_residueDuality_field (hperf : Function.Bijective B) {R : ChartDuality
      (mulUnit k (coordUnit C.toTwoChartCurve)) C.toTwoChartCurve.i₀.toLinearMap
      C.toTwoChartCurve.i₁.toLinearMap (kaehlerMap C.toTwoChartCurve.i₀)
      (kaehlerMap C.toTwoChartCurve.i₁)}
    (hR : ∀ a w, R.B a w = R.B 1 (a • w)) (hexact : ∀ a, R.B 1 (D k C.toTwoChartCurve.A a) = 0)
    {K : Type u} [Field K] [Algebra k K]
    {S : Over (Spec (CommRingCat.of k))} {sA : S.left ⟶ Spec (CommRingCat.of K)}
    (hS : IsSpecBase K S sA) {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    (c : P.ConnectionAlongFst) {f : (X ⊗ S).left ⟶ Spec (CommRingCat.of K)}
    (hf : f = (CartesianMonoidalCategory.snd X S).left ≫ sA) :
    ∃ e, IsResidueDuality C B hB (sA := sA) c f
      (fun a b => R.B a (D k C.toTwoChartCurve.A b)) e := by
  have hS₀ : (⟨S, sA⟩ : Σ S : Over (Spec (CommRingCat.of k)), S.left ⟶ Spec (CommRingCat.of K)) =
      ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))), 𝟙 _⟩ := hS
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hS₀
  cases h
  rw [Category.comp_id] at hf
  subst hf
  obtain ⟨θ, ρ, hθ, hρ, e, he⟩ := exists_horizontalEquivDual B hB hperf C R hR hexact c
  exact ⟨e, θ, ρ, hθ, hρ, he⟩

omit [CharZero k] in
/-- A torsor with connection over a ring that is a field has a residue duality. -/
theorem exists_residueDuality_of_isField (hperf : Function.Bijective B) {R : ChartDuality
      (mulUnit k (coordUnit C.toTwoChartCurve)) C.toTwoChartCurve.i₀.toLinearMap
      C.toTwoChartCurve.i₁.toLinearMap (kaehlerMap C.toTwoChartCurve.i₀)
      (kaehlerMap C.toTwoChartCurve.i₁)}
    (hR : ∀ a w, R.B a w = R.B 1 (a • w)) (hexact : ∀ a, R.B 1 (D k C.toTwoChartCurve.A a) = 0)
    {K : Type u} [CommRing K] (hK : IsField K) [Algebra k K]
    {S : Over (Spec (CommRingCat.of k))} {sA : S.left ⟶ Spec (CommRingCat.of K)}
    (hS : IsSpecBase K S sA) {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    (c : P.ConnectionAlongFst) {f : (X ⊗ S).left ⟶ Spec (CommRingCat.of K)}
    (hf : f = (CartesianMonoidalCategory.snd X S).left ≫ sA) :
    ∃ e, IsResidueDuality C B hB (sA := sA) c f
      (fun a b => R.B a (D k C.toTwoChartCurve.A b)) e := by
  obtain ⟨F₀, rfl⟩ : ∃ F₀ : Field K, F₀.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  exact exists_residueDuality_field B hB C hperf hR hexact hS c hf

end LanglandsSpectral

end
