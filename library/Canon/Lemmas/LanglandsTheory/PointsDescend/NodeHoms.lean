import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.LanglandsTheory.PointsDescend.RangeDescend
import Canon.Lemmas.LanglandsTheory.PointsDescend.NodeDiscAffine
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint
import Canon.LanglandsStatement.SatakeFunctor.DiscSections

/-!
# Torsors on discs of nodes as affine torsors

The affine scheme of the functions on a punctured disc is its own affine restriction, so torsors
on discs and their restrictions are affine torsors over the functions and their maps.  A map of
affine torsors over a subalgebra is obtained from one over the algebra as soon as the functions
descend.

## Main definitions

* `LanglandsTheory.PointsDescend.discPoint`: the affine scheme of the functions on a disc.
* `LanglandsTheory.PointsDescend.Describes`: a map of affine torsors describes one of torsors.

## Main results

* `LanglandsTheory.PointsDescend.exists_describes`, `LanglandsTheory.PointsDescend.exists_described`
* `LanglandsTheory.PointsDescend.exists_hom_of_changes`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

namespace LanglandsTheory.PointsDescend

/-- **Restrictions descend**: a map between torsors over larger bases whose sources come from
smaller ones comes from a map of these. -/
theorem exists_hom_of_changes {k H B₁ B₂ K B₁' B₂' K' : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing B₁] [Algebra k B₁] [CommRing B₂] [Algebra k B₂] [CommRing K]
    [Algebra k K] [CommRing B₁'] [Algebra k B₁'] [CommRing B₂'] [Algebra k B₂'] [CommRing K']
    [Algebra k K']
    {w₁ : B₁ →ₐ[k] K} {w₂ : B₂ →ₐ[k] K} {ψ : B₁ →ₐ[k] B₂} {w₁' : B₁' →ₐ[k] K'}
    {w₂' : B₂' →ₐ[k] K'} {ψ' : B₁' →ₐ[k] B₂'} {φ₁ : B₁ →ₐ[k] B₁'} {φ₂ : B₂ →ₐ[k] B₂'}
    {φK : K →ₐ[k] K'} (hw : Function.Injective w₂) (hw' : Function.Injective w₂')
    (hψ : ∀ b, w₁ b = w₂ (ψ b)) (hsq : ∀ b, φK (w₂ b) = w₂' (φ₂ b))
    (hpull : ∀ κ, φK κ ∈ w₂'.range → κ ∈ w₂.range)
    {T₁ : AffineTorsor k H B₁} {T₂ : AffineTorsor k H B₂} {TK : AffineTorsor k H K}
    {T₁' : AffineTorsor k H B₁'} {T₂' : AffineTorsor k H B₂'} {TK' : AffineTorsor k H K'}
    (f₁ : AffineTorsor.Hom w₁ T₁ TK) (f₂ : AffineTorsor.Hom w₂ T₂ TK)
    (f₁' : AffineTorsor.Hom w₁' T₁' TK') (f₂' : AffineTorsor.Hom w₂' T₂' TK')
    (m₁ : AffineTorsor.Hom φ₁ T₁ T₁') (m₂ : AffineTorsor.Hom φ₂ T₂ T₂')
    (gK : AffineTorsor.Hom φK TK TK') (ρ : AffineTorsor.Hom ψ' T₁' T₂')
    (h₁ : ∀ a, gK.toAlgHom (f₁.toAlgHom a) = f₁'.toAlgHom (m₁.toAlgHom a))
    (h₂ : ∀ a, gK.toAlgHom (f₂.toAlgHom a) = f₂'.toAlgHom (m₂.toAlgHom a))
    (hρ : ∀ a, f₂'.toAlgHom (ρ.toAlgHom a) = f₁'.toAlgHom a) :
    ∃ u : AffineTorsor.Hom ψ T₁ T₂, (∀ a, f₂.toAlgHom (u.toAlgHom a) = f₁.toAlgHom a) ∧
      ∀ a, m₂.toAlgHom (u.toAlgHom a) = ρ.toAlgHom (m₁.toAlgHom a) := by
  obtain ⟨u, hu⟩ := f₂.exists_hom_of_mem_range (ψ := ψ) hw f₁ hψ fun a =>
    f₂.mem_range_of_changes hsq hpull f₂' m₂ gK h₂
      ⟨ρ.toAlgHom (m₁.toAlgHom a), (hρ _).trans (h₁ a).symm⟩
  refine ⟨u, hu, fun a => f₂'.injective_of_injective hw' ?_⟩
  rw [← h₂, hu, h₁, hρ]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The affine scheme of the functions on a punctured disc. -/
abbrev discPoint (D : PuncturedDiscData X) :
    (Spec (.of (discFunctions D))).asOver (Spec (.of k)) ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj D) :=
  𝟙 (testScheme (PuncturedDiscData.functionsFunctor.obj D))

instance (D : PuncturedDiscData X) : IsIso (discPoint D) :=
  inferInstanceAs (IsIso (𝟙 (testScheme (PuncturedDiscData.functionsFunctor.obj D))))

/-- Restriction of functions lies over the map of discs. -/
theorem discPoint_comp {D D' : PuncturedDiscData X} (f : D ⟶ D') :
    algHomEquivSpec (discFunctionsMap f) ≫ discPoint D = discPoint D' ≫ functionsTestHom X f :=
  (Category.comp_id _).trans (Category.id_comp _).symm

variable {D D' D'' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  {P'' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D''))}
  {r : AffineRestriction P (discPoint D)} {r' : AffineRestriction P' (discPoint D')}
  {r'' : AffineRestriction P'' (discPoint D'')} {f : D ⟶ D'} {g : D' ⟶ D''}

/-- A map of affine restrictions describes a map of torsors. -/
def Describes (φ : AffineTorsor.Hom (discFunctionsMap f) r.torsor r'.torsor)
    (m : P'.tot ⟶ P.tot) : Prop :=
  algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point ≫ m

variable (r r') in
/-- Every map of torsors is described by one of affine torsors. -/
theorem exists_describes (e : MapOver (functionsTestHom X f) P' P) :
    ∃ φ : AffineTorsor.Hom (discFunctionsMap f) r.torsor r'.torsor, Describes φ e.hom :=
  r.exists_hom r' e (discPoint_comp f)

/-- Every map of affine torsors describes one of torsors. -/
theorem exists_described (φ : AffineTorsor.Hom (discFunctionsMap f) r.torsor r'.torsor) :
    ∃ e : MapOver (functionsTestHom X f) P' P, Describes φ e.hom :=
  r.exists_mapOver r' φ (discPoint_comp f)

/-- A torsor on a disc with affine restriction a given torsor. -/
theorem exists_torsor_eq [Algebra.FinitePresentation k H]
    (T : AffineTorsor k H (discFunctions D)) :
    ∃ (Q : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D)))
      (s : AffineRestriction Q (discPoint D)), s.torsor = T :=
  exists_affineRestriction_torsor_eq T

/-- Maps of torsors described by the same map of algebras are equal. -/
theorem Describes.hom_eq {φ φ' : AffineTorsor.Hom (discFunctionsMap f) r.torsor r'.torsor}
    {m m' : P'.tot ⟶ P.tot} (h : Describes φ m) (h' : Describes φ' m')
    (e : φ.toAlgHom = φ'.toAlgHom) : m = m' := by
  have := r'.isIso_point
  exact (cancel_epi r'.point).1 (h.symm.trans ((congrArg (algHomEquivSpec · ≫ r.point) e).trans h'))

/-- A map of torsors is described by one map of affine torsors alone. -/
theorem Describes.unique {φ φ' : AffineTorsor.Hom (discFunctionsMap f) r.torsor r'.torsor}
    {m : P'.tot ⟶ P.tot} (h : Describes φ m) (h' : Describes φ' m) : φ = φ' :=
  r.hom_ext r' (h.trans h'.symm)

/-- Described maps compose. -/
theorem Describes.comp {φ : AffineTorsor.Hom (discFunctionsMap f) r.torsor r'.torsor}
    {ψ : AffineTorsor.Hom (discFunctionsMap g) r'.torsor r''.torsor}
    {m : P'.tot ⟶ P.tot} {m' : P''.tot ⟶ P'.tot} (h : Describes φ m) (h' : Describes ψ m')
    {h₀ : D ⟶ D''} (hχ : ∀ b, discFunctionsMap h₀ b = discFunctionsMap g (discFunctionsMap f b)) :
    Describes (ψ.comp φ (χ := discFunctionsMap h₀) hχ) (m' ≫ m) := by
  show algHomEquivSpec (ψ.toAlgHom.comp φ.toAlgHom) ≫ r.point = r''.point ≫ m' ≫ m
  rw [algHomEquivSpec_comp, Category.assoc, show algHomEquivSpec φ.toAlgHom ≫ r.point = _ from h,
    ← Category.assoc, show algHomEquivSpec ψ.toAlgHom ≫ r'.point = _ from h', Category.assoc]

/-- A map described by the identity is the identity. -/
theorem Describes.eq_id {f : D ⟶ D} {φ : AffineTorsor.Hom (discFunctionsMap f) r.torsor r.torsor}
    {m : P.tot ⟶ P.tot} (h : Describes φ m) (e : φ.toAlgHom = AlgHom.id k r.torsor.A) :
    m = 𝟙 _ := by
  have := r.isIso_point
  refine (cancel_epi r.point).1 (h.symm.trans ?_)
  rw [e, algHomEquivSpec_id, Category.id_comp, Category.comp_id]

end LanglandsTheory.PointsDescend
