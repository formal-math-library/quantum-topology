import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.BoundedPresentation
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationClosed

/-!
# The modifications of a bundle form an ind-projective space

For a group with a faithful representation and a normalised integral, the classes of
modifications of a torsor on `X_R` off the graphs of a tuple of `R`-points are ind-projective over
`Spec R`.  These are the fibres of the map `h'` of the Hecke stack.

## Main result

* `LanglandsStatement.isIndProjectiveOnAlgebras_modificationClassesProj`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra RightComodule BeilinsonDrinfeldGrassmannian
open ClassicalLanglands
open Grassmannian (extendSubmodule)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  (x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X))
  (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k))))
  {n : ℕ} {c : Fin n → Fin n → H}

/-- **The classes of modifications of a torsor are ind-projective over the parameters.** -/
theorem isIndProjectiveOnAlgebras_modificationClassesProj (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) :
    IsIndProjectiveOnAlgebras (k := CommRingCat.of k)
      (F := modificationClasses x P) (modificationClassesProj x P) := by
  have := (discTorsor x P (AlgHom.id k R)).isTorsor.projective_equivariantRows hc
  have := (discTorsor x P (AlgHom.id k R)).isTorsor.finite_equivariantRows hc
  have : Module.Projective (discRing (paramTuple x (AlgHom.id k R)))
      ((discTorsor x P (AlgHom.id k R)).rows c) := ‹_›
  have : Module.Finite (discRing (paramTuple x (AlgHom.id k R)))
      ((discTorsor x P (AlgHom.id k R)).rows c) := ‹_›
  choose ι hι z hz using fun m : ℕ =>
    (isBandIdeal_discKer (paramTuple x (AlgHom.id k R))).exists_spanning
      (E := (discTorsor x P (AlgHom.id k R)).rows c) (2 * m)
  refine isIndProjective_of_coordinates (modificationClassesProj x P) ι
    (fun m A a N => ∃ M, (⟦M⟧ : (modificationClasses x P).obj A) = a ∧ M.IsCoords (z m) m N)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro m A B g _ N ⟨M, rfl, hM⟩
    let _ := g.hom.toRingHom.toAlgebra
    have : IsScalarTower k A B := .of_algebraMap_eq fun r => (g.hom.commutes r).symm
    exact ⟨M.push g.hom, rfl, hM.map hc (hz m)
      (show Modification.IsPush (IsScalarTower.toAlgHom k A B) M (M.push g.hom) from
        (show IsScalarTower.toAlgHom k A B = g.hom from AlgHom.ext fun _ => rfl) ▸
          M.isPush_push g.hom)⟩
  · rintro m A _ N ⟨M, -, hM⟩
    exact hM.isModificationCoords.projective_quotient (isBandIdeal_discKer _) hc
      (exists_sub_discFrame_mem hc (hz m) M.map)
  · intro m A y N hN
    obtain ⟨𝔞, h⟩ := Modification.exists_ideal_isCoords hc htop hμ (hz m) A
      (algHomEquivSpec.symm y) N
    refine ⟨𝔞, fun B g => ?_⟩
    let _ := g.hom.toRingHom.toAlgebra
    have : IsScalarTower k A B := .of_algebraMap_eq fun r => (g.hom.commutes r).symm
    have hy : algHomEquivSpec (g.hom.comp (algHomEquivSpec.symm y)) =
        ((Scheme.schemePoints (CommRingCat.of k)).obj _).map g y := by
      refine (algHomEquivSpec_comp g.hom (algHomEquivSpec.symm y)).trans ?_
      refine (congrArg (algHomEquivSpec g.hom ≫ ·) (Equiv.apply_symm_apply _ y)).trans ?_
      exact congrArg (· ≫ y) (Over.OverMorphism.ext rfl)
    refine Iff.trans ?_ (h B (g.hom.comp (algHomEquivSpec.symm y))
      (AlgHom.ext fun _ => rfl))
    constructor
    · rintro ⟨_, he, M, rfl, hM⟩
      exact ⟨M, algHomEquivSpec.injective (he.trans hy.symm), hM⟩
    · rintro ⟨M, hM, hM'⟩
      exact ⟨⟦M⟧, (congrArg algHomEquivSpec hM).trans hy, M, rfl, hM'⟩
  · rintro m A _ _ N ⟨M, rfl, hM⟩ ⟨M', rfl, hM'⟩ hp
    exact Quotient.sound (hM.isPush hc htop (hz m)
      (algHomEquivSpec.injective (congrArg ULift.down hp)) hM')
  · rintro m A _ N N' ⟨M, rfl, hM⟩ ⟨M', h', hM'⟩
    exact hM.unique hc (Modification.IsPush.symm (Quotient.exact h')) hM'
  · rintro m m' A _ N hm ⟨M, rfl, hM⟩
    obtain ⟨N', hN'⟩ := hM.mono hm (z m')
    exact ⟨N', M, rfl, hN'⟩
  · intro A a
    induction a using Quotient.inductionOn with
    | _ M =>
      obtain ⟨m, hm⟩ := Modification.exists_isCoords (c := c) hc M
      obtain ⟨N, hN⟩ := hm m (ι m) (z m) le_rfl
      exact ⟨m, N, M, rfl, hN⟩

end LanglandsStatement
