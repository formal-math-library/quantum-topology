import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.PullbackTerms
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.CurveCohomology
import Canon.Lemmas.LanglandsTheory.DetRatio.LineValues
import Canon.Lemmas.FurtherNotions.SemistableBundles.CurveExtension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.DetLineWeight

/-!
# Automorphisms of bundles on the determinant line

An automorphism of a bundle on a smooth projective curve acts on the determinant line by its
determinant on `H⁰` of the adjoint bundle divided by that on `H¹`.

## Main definitions

* `LanglandsStatement.adjointEnd`: the endomorphism of the adjoint bundle.
* `LanglandsStatement.adjointDet`: its determinants on cohomology.

## Main results

* `LanglandsStatement.adjointDet_smul_map_eq`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.DetCohomology
open ClassicalLanglands HopfAlgebra LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor.Bundles

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsStatement

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

section Point

variable (P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k k)))

/-- The point of the stack that a bundle gives. -/
abbrev bundlePoint : BunPoint X (hopfGroup k H) :=
  ⟨.of k k, P⟩

variable {P} (φ : bundlePoint P ⟶ bundlePoint P)

/-- An automorphism of a bundle is over the identity of the point. -/
theorem map_eq_id : φ.map = 𝟙 _ :=
  CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _)

/-- An automorphism of a bundle is over the identity of the curve. -/
theorem whisker_left_eq_id : (X ◁ (algSpec (CommRingCat.of k)).map φ.map.op).left = 𝟙 _ := by
  rw [map_eq_id, op_id, CategoryTheory.Functor.map_id, whiskerLeft_id, Over.id_left]

variable [Algebra.FiniteType k H]

/-- The endomorphism of the adjoint bundle that an automorphism of a bundle gives. -/
def adjointEnd : P.adjointBundle ⟶ P.adjointBundle :=
  SchemeTorsor.bundleComparison φ.torsor (adjointComodule k H) ≫
    (Scheme.Modules.pushforwardCongr (whisker_left_eq_id φ)).hom.app _ ≫
      (Scheme.Modules.pushforwardId _).hom.app _

/-- The determinant of an automorphism of a bundle on the cohomology of the adjoint bundle. -/
def adjointDet (i : ℤ) : k :=
  letI := HasDerivedCategory.standard (X ⊗ testScheme (.of k k)).left.Modules
  letI := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  LinearMap.det ((Scheme.Modules.cohomologyFunctor (A := .of k)
    (snd X (testScheme (.of k k))).left i).map (adjointEnd φ)).hom

omit [Algebra.FiniteType k H] in
/-- The product of a non-empty open with the point is non-empty. -/
theorem nonempty_box {U : X.left.Opens} (hU : Nonempty U) :
    Nonempty (box X.hom (testScheme (.of k k)) U ⊤) := by
  have : IsIso (testScheme (.of k k)).hom := by
    rw [show (testScheme (.of k k)).hom = 𝟙 (Spec (.of k)) from Spec.map_id _]
    exact IsIso.id _
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, rfl⟩ := (inferInstance : Surjective
    (pullback.fst X.hom (testScheme (.of k k)).hom)).surj x
  exact ⟨⟨y, hx, trivial⟩⟩

/-- Constants act on sections over a product as functions on the point. -/
theorem baseToSections_smul_eq (U : X.left.Opens) (c : k)
    (m : Γ(pointBundle (bundlePoint P), box X.hom (testScheme (.of k k)) U ⊤)) :
    (show Γ(Total X.hom (testScheme (.of k k)), box X.hom (testScheme (.of k k)) U ⊤) from
      Scheme.Modules.baseToSections (A := .of k) (snd X (testScheme (.of k k))).left _ c) • m =
        (show Γ((testScheme (.of k k)).left, ⊤) from
          openParam (.of k k) (wholeOpen (.of k k)) c) • m := by
  refine Eq.trans (congrArg (fun r : Γ(Total X.hom (testScheme (.of k k)),
    box X.hom (testScheme (.of k k)) U ⊤) ↦ r • m) ?_) (act_eq_smul _ m)
  rw [Scheme.Modules.baseToSections_eq_appLE]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE (snd X (testScheme (.of k k))).left
    (box_le_preimage U ⊤) (homOfLE le_top).op)
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)).symm

end Point

variable [Algebra.FinitePresentation k H] {a b : BunPoint X (hopfGroup k H)}

/-- The differences of restrictions commute with maps of points. -/
theorem pairDiff_boxMap (φ : a ⟶ b) (U₀ U₁ : X.left.Opens)
    (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) U₀ ⊤) ×
      Γ(pointBundle a, box X.hom (testScheme a.algebra) U₁ ⊤)) :
    pairDiff (pointBundle b) ⊤ U₀ U₁ (boxMap φ U₀ s.1, boxMap φ U₁ s.2) =
      boxMap φ (U₀ ⊓ U₁) (pairDiff (pointBundle a) ⊤ U₀ U₁ s) := by
  have h₀ : resBox inf_le_left (boxMap φ U₀ s.1) =
      boxMap φ (U₀ ⊓ U₁) (resBox (inf_le_left : U₀ ⊓ U₁ ≤ U₀) s.1) :=
    (res_comparisonHom_le φ.torsor _ _ (box_mono inf_le_left le_rfl) s.1).trans
      (comparisonHom_res φ.torsor _ _ (box_mono inf_le_left le_rfl) s.1).symm
  have h₁ : resBox inf_le_right (boxMap φ U₁ s.2) =
      boxMap φ (U₀ ⊓ U₁) (resBox (inf_le_right : U₀ ⊓ U₁ ≤ U₁) s.2) :=
    (res_comparisonHom_le φ.torsor _ _ (box_mono inf_le_right le_rfl) s.2).trans
      (comparisonHom_res φ.torsor _ _ (box_mono inf_le_right le_rfl) s.2).symm
  exact (congrArg₂ (fun x y => x - y) h₁ h₀).trans (map_sub (boxMap φ (U₀ ⊓ U₁)) _ _).symm

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)

include hL in
/-- An automorphism of a bundle acts on the determinant line by the quotient of its determinants on
the cohomology of the complex of two charts. -/
theorem smul_map_eq_of_cohomologyOver {U₀ U₁ : X.left.affineOpens} (hU : U₀.1 ⊔ U₁.1 = ⊤)
    {φ : a ⟶ a} (hφ : φ.map = 𝟙 _) {K W₀ W₁ : Type*} [CommRing K] [AddCommGroup W₀] [Module K W₀]
    [AddCommGroup W₁] [Module K W₁] {θ : K →+* Γ((testScheme a.algebra).left, ⊤)}
    (hθ : Function.Bijective θ)
    (h : _root_.DetCohomology.CohomologyOver θ (pairDiff (pointBundle a) ⊤ U₀.1 U₁.1) W₀ W₁)
    {n₀ n₁ : ℕ} (b₀ : Module.Basis (Fin n₀) K W₀) (b₁ : Module.Basis (Fin n₁) K W₁)
    {f₀ : Module.End K W₀}
    (hf₀ : ∀ w, (boxMap φ U₀.1 (h.ι w).1, boxMap φ U₁.1 (h.ι w).2) = h.ι (f₀ w))
    {f₁ : Module.End K W₁} (hf₁ : ∀ m, h.π (boxMap φ (U₀.1 ⊓ U₁.1) m) = f₁ (h.π m))
    {r₀ r₁ : a.algebra} (h₀ : openParam a.algebra (wholeOpen a.algebra) r₀ = θ (LinearMap.det f₀))
    (h₁ : openParam a.algebra (wholeOpen a.algebra) r₁ = θ (LinearMap.det f₁)) (x : L.module a) :
    (show a.algebra from r₁) • L.map φ x = (show a.algebra from r₀) • x := by
  have hη : pointRingHom φ = RingHom.id _ := RingHom.ext fun y => by
    obtain ⟨r, rfl⟩ := (bijective_openParam a.algebra).2 y
    exact (pointRingHom_openParam φ r).trans
      (congrArg (fun f : a.algebra ⟶ a.algebra => openParam a.algebra (wholeOpen _) (f.hom r)) hφ)
  have : IsSeparated (terminal.from X.left) := by
    rw [Subsingleton.elim (terminal.from X.left) (X.hom ≫ terminal.from _)]
    infer_instance
  have hW : IsAffineOpen (U₀.1 ⊓ U₁.1) := U₀.2.inf U₁.2
  have hV := isBaseChangeMap_boxMap φ ⟨_, hW⟩
  have hp : (pointRingHom φ).IsBaseChangeMap ((boxMap φ U₀.1).prodMap (boxMap φ U₁.1)) :=
    (isBaseChangeMap_boxMap φ U₀).prodMap (isBaseChangeMap_boxMap φ U₁)
  have := projective_box_sections (Bun.isVectorBundle_associatedBundle (bunFamily a)
    (adjointComodule k H)) hW (wholeOpen a.algebra).2
  obtain ⟨D⟩ := exists_detEval (U₀ := U₀) (U₁ := U₁) hL hU
  have hD := D.eval_map φ (wholeOpen _) (wholeOpen _) le_top hp hV (pairDiff_boxMap φ U₀.1 U₁.1)
  obtain ⟨r, hr⟩ := h.exists_value hθ hη hp hV (pairDiff_boxMap φ U₀.1 U₁.1) b₀ b₁ hf₀ hf₁
  exact injective_eval D a r ((eval_smul_apply D a r r₁ _).trans
    ((congrArg (· * _) h₁).trans ((hr _ _ (hD r x)).trans ((congrArg (· * _) h₀).symm.trans
      (eval_smul_apply D a r r₀ x).symm))))

variable (X) in
/-- A curve is covered by two affine opens that meet. -/
theorem exists_affineOpens_sup : ∃ U₀ U₁ : X.left.affineOpens, U₀.1 ⊔ U₁.1 = ⊤ ∧
    Nonempty (U₀.1 ⊓ U₁.1 : X.left.Opens) := by
  have := CurveBridge.isIntegral X.hom
  let _ := AlgebraicSet.functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  obtain ⟨t, ht⟩ := CurveField.exists_transcendental (k := k) (K := X.left.functionField)
  obtain ⟨C, -⟩ := Picard.exists_twoChartCover X.hom ht
  exact ⟨⟨C.U₀, C.isAffineOpen₀⟩, ⟨C.U₁, C.isAffineOpen₁⟩, C.sup_eq_top, C.nonempty_inf⟩

include hL in
/-- **Automorphisms on the determinant line.** An automorphism of a bundle acts on the determinant
line by its determinant on `H⁰` of the adjoint bundle divided by that on `H¹`. -/
theorem adjointDet_smul_map_eq {P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k k))}
    (φ : bundlePoint P ⟶ bundlePoint P) (x : L.module (bundlePoint P)) :
    (show (bundlePoint P).algebra from adjointDet φ 1) • L.map φ x =
      (show (bundlePoint P).algebra from adjointDet φ 0) • x := by
  let f : Total X.hom (testScheme (.of k k)) ⟶ Spec (.of k) := (snd X (testScheme (.of k k))).left
  have hf : IsSmoothProjectiveCurve f :=
    FurtherNotions.SemistableBundles.isSmoothProjectiveCurve_snd X (testScheme (.of k k)).hom
  let _ : HasDerivedCategory (Total X.hom (testScheme (.of k k))).Modules :=
    HasDerivedCategory.standard (X ⊗ testScheme (.of k k)).left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have hM := Bun.isVectorBundle_associatedBundle (bunFamily (bundlePoint P)) (adjointComodule k H)
  obtain ⟨U₀, U₁, hU, hne⟩ := exists_affineOpens_sup X
  obtain ⟨h, hh⟩ := exists_cohomologyOver (f := f) (U₀ := U₀.1) (U₁ := U₁.1) hM
    baseToSections_smul_eq (isAffineOpen_box U₀.2 (wholeOpen (.of k k)).2)
    (isAffineOpen_box U₁.2 (wholeOpen (.of k k)).2) hU (nonempty_box hne)
  have := CurveBridge.isIntegral f
  have : IsLocallyNoetherian (Total X.hom (testScheme (.of k k))) :=
    LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace (Total X.hom (testScheme (.of k k))) :=
    QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian (Total X.hom (testScheme (.of k k))) := ⟨⟩
  obtain ⟨h₀, h₁⟩ := CurveBridge.finite_cohomologyModule f
    (CurveBridge.hasFrames_of_isVectorBundle hM)
  refine smul_map_eq_of_cohomologyOver hL hU (map_eq_id φ) (bijective_openParam _) h
    (Module.finBasis k _) (Module.finBasis k _)
    (f₀ := ((Scheme.Modules.cohomologyFunctor f 0).map (adjointEnd φ)).hom) ?_
    (f₁ := ((Scheme.Modules.cohomologyFunctor f 1).map (adjointEnd φ)).hom) ?_ ?_ ?_ x
  · exact fun w ↦ ((hh (adjointEnd φ)).1 w).symm
  · exact (hh (adjointEnd φ)).2
  · rfl
  · rfl

end LanglandsStatement

end
