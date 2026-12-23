/-
The tensor product with a flat bundle as a morphism of moduli spaces.
-/
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.FurtherProofs.TwistedModuli.FlatPairs
import Canon.Lemmas.FurtherProofs.TwistedModuli.Proofs.FlatImages
import Canon.Lemmas.FurtherProofs.TwistedModuli.Tensor
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.SpecialUnitaryModuli

/-!
# The tensor product with a flat bundle

The moduli space of semistable bundles is the space of classes of representations.  The map of these
spaces that combines a representation with a fixed one by a homomorphism of groups, for instance by
the tensor product, is a morphism of schemes.

## Main results

* `TwistedModuli.exists_hom_of_image`: maps of stacks give maps of moduli spaces.
* `TwistedModuli.exists_hom_combineModuli`: the combination with a representation is a morphism.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands StatementNotions FlatConnection ComplementaryLemmas UnitaryBundles HopfAlgebra
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn LaszloRoute FurtherTheory.Faithful
open FurtherProofs.CompactFactors FurtherProofs.LaszloSection
open ClassicalLanglands.BunG (TwoChartTorsor Model nonempty_model)
open ClassicalLanglands.Picard (TwoChartCover)
open CurveField.Complex StackVerlinde.Bridge
open scoped Manifold ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace TwistedModuli

/-- **A map of stacks of bundles gives a map of the schemes** that corepresent them. -/
theorem exists_hom_of_image {B : Scheme.{u}} {C G G' : Over B} [GrpObj G] [GrpObj G']
    {P : ObjectProperty (Bun C G)} {P' : ObjectProperty (Bun C G')}
    {c : Cocone (P.ι ⋙ Bun.toBase)} (hc : IsColimit c) (c' : Cocone (P'.ι ⋙ Bun.toBase))
    {F : ∀ a : Bun C G, SchemeTorsor G' (C ⊗ a.base)}
    (hF : ∀ {a b : Bun C G} (u : a ⟶ b), ∃ v : Bun.image F a ⟶ Bun.image F b, v.base = u.base)
    (hP : ∀ a, P a → P' (Bun.image F a)) :
    ∃ m : c.pt ⟶ c'.pt, ∀ a : P.FullSubcategory,
      c.ι.app a ≫ m = c'.ι.app ⟨Bun.image F a.obj, hP _ a.property⟩ := by
  let s : Cocone (P.ι ⋙ Bun.toBase) :=
    { pt := c'.pt
      ι :=
        { app := fun a => c'.ι.app ⟨Bun.image F a.obj, hP _ a.property⟩
          naturality := fun a b u => by
            obtain ⟨v, hv⟩ := hF u.hom
            have h := c'.w (j := ⟨Bun.image F b.obj, hP _ b.property⟩)
              (j' := ⟨Bun.image F a.obj, hP _ a.property⟩) (ObjectProperty.homMk v)
            refine Eq.trans ?_ (h.trans (Category.comp_id _).symm)
            exact congrArg (· ≫ c'.ι.app ⟨Bun.image F b.obj, hP _ b.property⟩) hv.symm } }
  exact ⟨hc.desc s, hc.fac s⟩

variable {g a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {d : ℕ}

attribute [local instance] Published.Links.SpecialUnitary.chartedSpace
  Published.Links.SpecialUnitary.lieGroup

/-- **The combination with a fixed representation `κ` is a morphism of moduli spaces**, for every
homomorphism `f` from a product of special unitary groups to a third one. -/
theorem exists_hom_combineModuli (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    {y : Surface (RationalFunctions X)}
    (hy : ∀ x : Surface (RationalFunctions X), (closedPoint x : X.left) ∈ C.U₀ ↔ x ≠ y)
    {S : Scheme.SemistableModuli X a} {S' : Scheme.SemistableModuli X c}
    {Φ : analyticPoints S.space.pt ≃ₜ SpecialUnitaryModuli g a 0}
    {Φ' : analyticPoints S'.space.pt ≃ₜ SpecialUnitaryModuli g c 0}
    (hΦ : ∀ (ρ : Rep g a) (T : TwoChartTorsor (SpecialLinearFunctions ℂ a) C.toTwoChartCurve ℂ)
      (M : Model T), U.IsFlatAt (unitaryPoint a) (surfaceHom ρ) T (AlgHom.id ℂ ℂ) →
        ∃ hM : semistableFamilies X a M.obj, ∀ p : analyticPoints S.space.pt,
          p.1 = (S.space.ι.app ⟨M.obj, hM⟩).left → Φ p = ρ.toModuli)
    (hΦ' : ∀ (ρ : Rep g c) (T : TwoChartTorsor (SpecialLinearFunctions ℂ c) C.toTwoChartCurve ℂ)
      (M : Model T), U.IsFlatAt (unitaryPoint c) (surfaceHom ρ) T (AlgHom.id ℂ ℂ) →
        ∃ hM : semistableFamilies X c M.obj, ∀ p : analyticPoints S'.space.pt,
          p.1 = (S'.space.ι.app ⟨M.obj, hM⟩).left → Φ' p = ρ.toModuli)
    {f : Matrix.specialUnitaryGroup (Fin a) ℂ × Matrix.specialUnitaryGroup (Fin b) ℂ →*
      Matrix.specialUnitaryGroup (Fin c) ℂ} (hf : Continuous f)
    (hz : f (specialUnitaryCentre a 0, specialUnitaryCentre b 0) = specialUnitaryCentre c 0)
    (κ : Rep g b) :
    ∃ m : S.space.pt ⟶ S'.space.pt, ∀ p : analyticPoints S.space.pt,
      Φ' (FurtherTheory.AnalyticPoints.map m p) = combineModuli hz κ (Φ p) := by
  have (n : ℕ) : CompactSpace (Matrix.specialUnitaryGroup (Fin n) ℂ) := compactSpace_su
  have (n : ℕ) : IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin n) ℂ) := isTopologicalGroup_su
  have (n : ℕ) := Gauge.simplyConnectedSpace_specialUnitaryGroup n
  have (n : ℕ) : LieGroup 𝓘(ℝ, suAlgebra n) (minSmoothness ℝ 3)
      (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
    LieGroup.of_le (n := ∞) (by simpa using ENat.LEInfty.out (m := 3))
  have hss (n : ℕ) [NeZero n] : semistableFamilies X n = Bun.HasSemistableAdjoint := by
    obtain ⟨_, hred⟩ := isReductive_of_isComplexification (suAlgebra n)
      (isComplexification_unitaryPoint (N := n))
    exact Bun.isSemistable_eq_hasSemistableAdjoint hred X
  have hκ (ρ : Rep g a) : f.comp ((surfaceHom ρ).prod (surfaceHom κ)) =
      surfaceHom (combine hz κ ρ) := by
    refine PresentedGroup.ext fun x => ?_
    change f (surfaceHom ρ (PresentedGroup.of x), surfaceHom κ (PresentedGroup.of x)) = _
    rw [surfaceHom_of, surfaceHom_of, surfaceHom_of]
    rfl
  -- the map of stacks
  obtain ⟨F, hF, hF'⟩ := exists_family_of_isFlatAt (U := U) hg hh
    (isComplexification_unitaryPoint (N := a)) (isComplexification_unitaryPoint (N := b))
    (isComplexification_unitaryPoint (N := c)) hf (surfaceHom κ)
  have hflat (ρ : Rep g a) (T : TwoChartTorsor (SpecialLinearFunctions ℂ a) C.toTwoChartCurve ℂ)
      (M : Model T) (hT : U.IsFlatAt (unitaryPoint a) (surfaceHom ρ) T (AlgHom.id ℂ ℂ)) :
      ∃ hM : semistableFamilies X c (Bun.image F M.obj), ∀ p : analyticPoints S'.space.pt,
        p.1 = (S'.space.ι.app ⟨Bun.image F M.obj, hM⟩).left →
          Φ' p = Rep.toModuli (combine hz κ ρ) := by
    obtain ⟨T', hT'⟩ := exists_isFlatAt U hg hh (isComplexification_unitaryPoint (N := c))
      (surfaceHom (combine hz κ ρ))
    obtain ⟨M'⟩ := nonempty_model T'
    obtain ⟨hM', h⟩ := hΦ' _ T' M' hT'
    obtain ⟨i⟩ := hF' M M' hT (hκ ρ ▸ hT')
    have hM : semistableFamilies X c (Bun.image F M.obj) := by
      rw [hss] at hM' ⊢
      exact .of_hom i.inv hM'
    refine ⟨hM, fun p hp => h p (hp.trans (congrArg Over.Hom.left ?_))⟩
    obtain ⟨hk⟩ := nonempty_isTerminal ℂ
    have h₁ := S'.space.w (j := ⟨Bun.image F M.obj, hM⟩) (j' := ⟨M'.obj, hM'⟩)
      (ObjectProperty.homMk i.hom)
    refine Eq.trans ?_ h₁
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ S'.space.ι.app ⟨Bun.image F M.obj, hM⟩)
      (hk.hom_ext (𝟙 _) i.hom.base))
  obtain ⟨D, -, -, hD, -⟩ := exists_setting_of_injective (E := suAlgebra c) hg hh hU
    (isComplexification_unitaryPoint (N := c)) (w := MonoidHom.id _) continuous_id
    Function.injective_id
  have hP (q) (hq : semistableFamilies X a q) : semistableFamilies X c (Bun.image F q) := by
    rw [hss] at hq ⊢
    refine hasSemistableAdjoint_of_isFlatAt (E := suAlgebra a) hg hh hU hy
      isComplexification_unitaryPoint (w := MonoidHom.id _) continuous_id Function.injective_id hD
      hF (fun ρ T M hT => ?_) hq
    obtain ⟨ρ, rfl⟩ := surjective_surfaceHom ρ
    obtain ⟨hM, -⟩ := hflat ρ T M hT
    rwa [hss] at hM
  -- the morphism and its values
  obtain ⟨m, hm⟩ := exists_hom_of_image S.isModuliSpace.nonempty_isColimit.some S'.space hF hP
  refine ⟨m, fun p => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Rep g a, ρ.toModuli = Φ p := Quotient.exists_rep _
  obtain ⟨T, hT⟩ := exists_isFlatAt U hg hh (isComplexification_unitaryPoint (N := a))
    (surfaceHom ρ)
  obtain ⟨M⟩ := nonempty_model T
  obtain ⟨hM, h₁⟩ := hΦ ρ T M hT
  obtain ⟨hM', h₂⟩ := hflat ρ T M hT
  let q : analyticPoints S.space.pt := ⟨(S.space.ι.app ⟨M.obj, hM⟩).left, Over.w _⟩
  obtain rfl : q = p := Φ.injective ((h₁ q rfl).trans hρ)
  rw [← hρ]
  exact h₂ _ (congrArg Over.Hom.left (hm ⟨M.obj, hM⟩))

end TwistedModuli
