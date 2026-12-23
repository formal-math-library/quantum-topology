import Canon.Lemmas.LanglandsSpectral.LS.Closed.ResidueOverAlgebra
import Canon.Lemmas.LanglandsSpectral.LS.CurveResidue

/-!
# Functionals over an algebra lift the dualities of the residue on the curve

The residue on the curve gives dualities over every algebra, which restrict at points with values
in fields to the dualities of local systems over fields.  So a functional on the forms on the
overlap modulo relations over an algebra is a horizontal section with the prescribed values there.

## Main results

* `LanglandsSpectral.exists_localSystemDuality_lift`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
open ClassicalLanglands.DetCohomology.Trace ClassicalLanglands.Picard

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  {H : Type u} [CommRing H] [HopfAlgebra k H] {V V' : FDComod.{u, u} k H}
  (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  (hperf : Function.Bijective B)

-- Unifying the two dualities over a general ring and a field is slow.
set_option maxHeartbeats 1000000 in
omit [CharZero k] [IsAlgClosed k] in
/-- Dualities of one residue on the curve have the same values on inverse images. -/
theorem sectionsResidueEquiv_pullback
    {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {F : Γ(X.left, C.U₀ ⊓ C.U₁) → Γ(X.left, C.U₀ ⊓ C.U₁) → k}
    (e : ResidueEquiv (V := V) (V' := V') A.connection (A := CommRingCat.of A.toBunPoint.algebra)
      (𝟙 _) (chartPreimage A C.U₀) (chartPreimage A C.U₁))
    (e' : ResidueEquiv (V := V) (V' := V') A'.connection
      (A := CommRingCat.of A'.toBunPoint.algebra) (𝟙 _) (chartPreimage A' C.U₀)
      (chartPreimage A' C.U₁))
    (he : IsResidueDuality C B hB (K := A.toBunPoint.algebra)
      (S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)) (sA := 𝟙 _) A.connection
      ((CartesianMonoidalCategory.snd X _).left ≫ 𝟙 _) F e)
    (he' : IsResidueDuality C B hB (K := A'.toBunPoint.algebra)
      (S := (algSpec (CommRingCat.of k)).obj (op A'.toBunPoint.algebra)) (sA := 𝟙 _) A'.connection
      ((CartesianMonoidalCategory.snd X _).left ≫ 𝟙 _) F e')
    (m : A ⟶ A') (s : A.horizontalSections V') (s' : A'.horizontalSections V')
    (hs : LocalSystemPoint.pullbackSection m V' s.1 = s'.1) (x : overlapForms C V A)
    (μ : overlapForms C V A') (hμ : IsInverseImageForm C V m x μ) :
    sectionsResidueEquiv C e' s' (Submodule.Quotient.mk μ) =
      m.toBunHom.map.hom (sectionsResidueEquiv C e s (Submodule.Quotient.mk x)) :=
  pullback_residueDuality C B hB m.toBunHom.map.hom
    (S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))
    (S' := (algSpec (CommRingCat.of k)).obj (op A'.toBunPoint.algebra))
    (sA := 𝟙 _) (sA' := 𝟙 _) rfl rfl rfl rfl
    (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t) he he'
    (q := (algSpec (CommRingCat.of k)).map m.toBunHom.map.op)
    ((Category.comp_id _).trans (Category.id_comp _).symm) m.toBunHom.torsor _ _ hs.symm x μ hμ

/-- **A functional over an algebra lifts the dualities of the residue at the points in fields.** -/
theorem exists_localSystemDuality_lift
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    (g : Module.Dual (CommRingCat.of A.toBunPoint.algebra)
      (overlapForms C V A ⧸ overlapRelations C V A)) :
    ∃ s : A.horizontalSections V',
      ∀ {A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (m : A ⟶ A')
        (hA' : IsField A'.toBunPoint.algebra) (s' : A'.horizontalSections V'),
        LocalSystemPoint.pullbackSection m V' s.1 = s'.1 →
          ∀ x μ, IsInverseImageForm C V m x μ →
            localSystemDuality C B hB hperf A' hA' s' (Submodule.Quotient.mk μ) =
              m.toBunHom.map.hom (g (Submodule.Quotient.mk x)) := by
  have hd := (exists_functionDuality C.toTwoChartCurve).choose_spec
  refine (exists_residueDuality_algebra C B hB hperf hd.1 hd.2
    (S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)) (sA := 𝟙 _) rfl
    A.connection rfl).elim fun e he => ?_
  refine ⟨(sectionsResidueEquiv C e).symm g, fun {A'} m hA' s' hs x μ hμ => ?_⟩
  refine Eq.trans ?_ (congrArg m.toBunHom.map.hom (LinearMap.congr_fun
    ((sectionsResidueEquiv C e).apply_symm_apply g) _))
  unfold localSystemDuality
  have h := sectionsResidueEquiv_pullback C B hB e (residueEquiv C B hB hperf hA'
      (S := (algSpec (CommRingCat.of k)).obj (op A'.toBunPoint.algebra)) (sA := 𝟙 _) rfl
      A'.connection) he (isResidueDuality_residueEquiv C B hB hperf hA'
      (S := (algSpec (CommRingCat.of k)).obj (op A'.toBunPoint.algebra)) (sA := 𝟙 _) rfl
      A'.connection) m _ s' hs x μ hμ
  with_reducible exact h

end LanglandsSpectral

end
