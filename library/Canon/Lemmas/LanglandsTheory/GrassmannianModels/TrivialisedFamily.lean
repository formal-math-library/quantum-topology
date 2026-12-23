import Canon.Lemmas.LanglandsTheory.GrassmannianModels.RegularTorsor
import Canon.Lemmas.LanglandsTheory.PointsDescend.DiscFamily

/-!
# Families of torsors on a disc with a trivialised member descend with the trivialisation

Finitely many torsors on a disc with maps to one torsor on the punctured disc, one of them with a
section, come from a finitely generated subalgebra together with the section: that one descends as
the trivial torsor, and the others as its modifications.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.2.6 and Section 3.1.

## Main results

* `LanglandsTheory.GrassmannianModels.exists_trivialised_family_descend`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral WithConv LanglandsTheory.PointsDescend
open RightComodule (IsNormalizedIntegral)

namespace LanglandsTheory.GrassmannianModels

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

omit [Algebra.Smooth k H] in
/-- A torsor on the disc with a section descends, as the trivial one, with the section. -/
theorem exists_trivial_descended {A : Type u} [CommRing A] [Algebra k A] {I : Type u} [Fintype I]
    {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)} {S₀ : Subalgebra k A}
    {x₀ : I → ((Spec (.of S₀)).asOver (Spec (.of k)) ⟶ X)}
    (hy₀ : ∀ i, y i = algHomEquivSpec S₀.val ≫ x₀ i) (U : AffineTorsor k H (discRing y))
    (s' : U.A →ₐ[k] discRing y) (hs' : ∀ b, s' (algebraMap (discRing y) U.A b) = b) :
    ∃ (T : AffineTorsor k H (discRing x₀)) (G₀ : AffineTorsor.Hom (discHom hy₀) T U)
      (σ : T.A →ₐ[k] discRing x₀), (∀ b, σ (algebraMap (discRing x₀) T.A b) = b) ∧
        ∀ a, s' (G₀.toAlgHom a) = discHom hy₀ (σ a) := by
  obtain ⟨φ₀, hφ₀⟩ := exists_trivialisation_of_section U s' hs'
  let F := (regularTorsor k H).baseChangeHom (Algebra.ofId k (discRing x₀))
  obtain ⟨G₀, hG₀, -⟩ := F.existsUnique_extend (χ := discHom hy₀)
    (χ' := Algebra.ofId k (discRing y)) (fun b => ((discHom hy₀).commutes b).symm) φ₀
  obtain ⟨σ, ⟨hσ, hσb⟩, -⟩ := F.existsUnique_algHom
    ((1 : WithConv (H →ₐ[k] discRing x₀)).ofConv) (AlgHom.id k _) fun c =>
      ((1 : WithConv (H →ₐ[k] discRing x₀)).ofConv.commutes c).trans
        ((AlgHom.id k _).commutes c).symm
  refine ⟨_, G₀, σ, DFunLike.congr_fun hσb, fun a => DFunLike.congr_fun
    (F.algHom_ext (h := s'.comp G₀.toAlgHom) (h' := (discHom hy₀).comp σ) (fun z => ?_)
      fun b => ?_) a⟩
  · show s' (G₀.toAlgHom (F.toAlgHom z)) = discHom hy₀ (σ (F.toAlgHom z))
    rw [show σ (F.toAlgHom z) = _ from DFunLike.congr_fun hσ z,
      show G₀.toAlgHom (F.toAlgHom z) = φ₀.toAlgHom z from DFunLike.congr_fun hG₀ z]
    refine (DFunLike.congr_fun hφ₀ z).trans ?_
    simp [AlgHom.convOne_apply]
  · exact ((congrArg s' (G₀.map_algebraMap b)).trans (hs' _)).trans
      (congrArg (discHom hy₀) (DFunLike.congr_fun hσb b)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Torsors on a disc that agree on the punctured disc descend with a section of one of
them.** -/
theorem exists_trivialised_family_descend {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {D' : PuncturedDiscData X} (hD' : D'.punctured = ∅) {I : Type u} [Fintype I]
    {y : I → (testScheme D'.algebra ⟶ X)} (hy' : Function.Injective y)
    (hmem' : ∀ i, y i ∈ D'.points) (hall' : ∀ q ∈ D'.points, ∃ i, y i = q)
    {S₀ : Subalgebra k D'.algebra} (hS₀ : S₀.FG) {x₀ : I → (testScheme (subAlg S₀) ⟶ X)}
    (hy₀ : ∀ i, y i = testHom (subVal S₀) ≫ x₀ i) {W : Type*} [Finite W] (w₀ : W)
    {T' : W → AffineTorsor k H (discFunctions D')}
    {TK' : AffineTorsor k H (discFunctions (punctureAll D'))}
    (f' : ∀ w, AffineTorsor.Hom (discFunctionsMap (toPunctureAll D')) (T' w) TK')
    (s' : (T' w₀).A →ₐ[k] discFunctions D')
    (hs' : ∀ b, s' (algebraMap (discFunctions D') (T' w₀).A b) = b) :
    ∃ (S : Subalgebra k D'.algebra) (h : S₀ ≤ S), S.FG ∧
      ∀ (p p₀ : Finset (testScheme (subAlg S) ⟶ X)) (hp : p₀ ⊆ p), p₀ = ∅ →
      (∀ i, testHom (subIncl h) ≫ x₀ i ∈ p) → (∀ q ∈ p, ∃ i, testHom (subIncl h) ≫ x₀ i = q) →
      ∀ (φ : (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X) ⟶ D'), φ.map = subVal S →
      ∀ (φK : punctureAll (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X) ⟶ punctureAll D'),
        φK.map = subVal S →
        ∃ (T : W → AffineTorsor k H (discFunctions (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X)))
          (TK : AffineTorsor k H
            (discFunctions (punctureAll (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X))))
          (f : ∀ w, AffineTorsor.Hom (discFunctionsMap (toPunctureAll _)) (T w) TK)
          (g : ∀ w, AffineTorsor.Hom (discFunctionsMap φ) (T w) (T' w))
          (gK : AffineTorsor.Hom (discFunctionsMap φK) TK TK'),
          (∀ w a, gK.toAlgHom ((f w).toAlgHom a) = (f' w).toAlgHom ((g w).toAlgHom a)) ∧
          ∃ s : (T w₀).A →ₐ[k] discFunctions (⟨subAlg S, p, p₀, hp⟩ : PuncturedDiscData X),
            (∀ b, s (algebraMap _ (T w₀).A b) = b) ∧
              ∀ a, s' ((g w₀).toAlgHom a) = discFunctionsMap φ (s a) := by
  obtain ⟨χ', χK', hχ', hK', hsq', hχe'⟩ :=
    exists_discFunctions_iso hD' hy' hmem' hall'
  let e' := AlgEquiv.ofBijective χ' hχ'
  obtain ⟨s'', ⟨hs₁, hs₀⟩, -⟩ := ((T' w₀).baseChangeHom e'.toAlgHom).existsUnique_algHom
    (e'.toAlgHom.comp s') (AlgHom.id k _) fun b => congrArg e' (hs' b)
  obtain ⟨T, G₀, σ, hσ, hσs⟩ := exists_trivial_descended hy₀ _ s'' (DFunLike.congr_fun hs₀)
  obtain ⟨S, h, hS, hfam⟩ := exists_disc_family_descend_of_torsor hμ hy' hmem'
    hχ' hK' hsq' hχe' hS₀ hy₀ w₀ f' T G₀
  refine ⟨S, h, hS, fun p p₀ hp hp₀ hmem hall φ hφ φK hφK => ?_⟩
  obtain ⟨T, TK, f, g, gK, hg, hsec⟩ := hfam p p₀ hp hp₀ hmem hall φ hφ φK hφK
  exact ⟨T, TK, f, g, gK, hg,
    hsec σ s' s'' hσ hs' (DFunLike.congr_fun hs₀) (DFunLike.congr_fun hs₁) hσs⟩

end LanglandsTheory.GrassmannianModels
