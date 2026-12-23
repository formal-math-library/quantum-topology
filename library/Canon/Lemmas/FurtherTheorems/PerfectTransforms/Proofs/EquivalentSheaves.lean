import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulTransport
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.InducedPostcomposition
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.LinearSectionsMaps

/-!
# Linear functors over a part that determines the sheaves

Let restriction of sheaves from a family `T` of points to a family `T'` over it be an equivalence.
Then linear functors to sheaves on `T`, as sections over `T`, are given by the restriction of these
sections to `T'`.

## Main results

* `FurtherTheorems.PerfectTransforms.isFullyFaithful_linearSections_comp`
* `FurtherTheorems.PerfectTransforms.isEquivalence_comp_restriction`
-/

universe w' u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace FurtherTheorems.PerfectTransforms

variable {A E S K M T T' : SSet.{u}} {q : E ⟶ S ⊗ NFin.{u}} {v : K ⟶ S}
  {τ : T ⟶ K} {w : T ⟶ S} {r : M ⟶ sheaves q v} {a : M ⟶ A} {F : A ⟶ sheaves q w}
  (h : IsRestrictedAction τ r a F) [Quasicategory S] [Quasicategory (S ⊗ NFin.{u})]
  [Quasicategory K]
  (hq : IsCoCartesianFamily q) {pA : A ⟶ NDelta.{u} 1} (hpA : IsDeltaMonoidal 1 pA)
  (hF : IsMonoidalFunctor pA (sheavesProj q w) F) (ha : IsCoCartesianFibration (a ≫ pA))
  {σ : T' ⟶ T} (hσ : InfinityCat.IsEquivalence (restrictSheaves q w σ))

include hpA hF ha hσ

/-- **Linear functors to sheaves on `T` are faithfully given over `T'`** if sheaves on `T'` are
sheaves on `T`. -/
theorem isFullyFaithful_linearSections_comp {P}
    (hP : P = fun G => ∃ hG : IsLinearFunctor pA a
      (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) G,
        PreservesSmallColimits.{w'} hG.underlying)
    {Z : SSet.{u}} {i : sectionsOver (functorFamilyProj q v r) (σ ≫ τ) ⟶ Z}
    (hi : InfinityCat.IsEquivalence i) :
    InfinityCat.IsFullyFaithful (linearSections h pA P hq.1 ≫ restriction _ σ rfl ≫ i) := by
  subst hP
  have hw : IsDeltaMonoidal 1 (sheavesProj q w) := by
    have := hq.isSymmetricMonoidal_sections w
    exact isDeltaMonoidal_associativeMonoidal _
  have hw' : IsDeltaMonoidal 1 (sheavesProj q (σ ≫ w)) := by
    have := hq.isSymmetricMonoidal_sections (σ ≫ w)
    exact isDeltaMonoidal_associativeMonoidal _
  obtain ⟨ψ, c, hψ, hc, hcψ⟩ := IsMonoidalFunctor.exists_isInducedModuleMap_isEquivalence.{w'}
    hpA hw hw' hF (isMonoidalFunctor_restrictSheaves hq.1 σ) hσ rfl ha
  have e := comp_linearSections_of_pullback h hq.1 (h.comp_restrictSheaves σ) (σ := σ) rfl
    (P := fun G => ∃ hG : IsLinearFunctor pA a _ G, PreservesSmallColimits.{w'} hG.underlying)
    (P' := fun G => ∃ hG : IsLinearFunctor pA a _ G, PreservesSmallColimits.{w'} hG.underlying)
    (whiskerLeft_moduleValues (whiskerLeft_restrictSheaves_sheafValues q w σ) hψ.2) (s := 𝟙 _)
    (s' := c) (by rw [Category.id_comp]; exact hcψ)
  rw [Category.id_comp] at e
  rw [← Category.assoc, ← e]
  obtain ⟨h₁, h₂, -⟩ := id hc
  obtain ⟨h₃, h₄, -⟩ := id hi
  refine @isFullyFaithful_comp_of_quasicategory _ _ _ h₁ h₃ h₄ _ _ ?_ hi.isFullyFaithful
  refine @isFullyFaithful_comp_of_quasicategory _ _ _ h₁ h₂ h₃ _ _ hc.isFullyFaithful ?_
  exact (@isFullyFaithful_iff_isHomEquivalence _ _ h₂ h₃ _).2
    (isFullInclusion_linearSections (h.comp_restrictSheaves σ) _ _ hq.1).isHomEquivalence

/-- **The linear functors to sheaves on `T` are the sections over `T'` of the family of linear
functors** if sheaves on `T'` are sheaves on `T`. -/
theorem isEquivalence_comp_restriction
    (ha' : ∀ e : M _⦋1⦌, IsCoCartesianEdge (a ≫ pA) e → IsCoCartesianEdge pA (a.app _ e))
    {P : (M ⟶ leftModuleOfFunctor (sheavesProj q w) F) → Prop}
    (hP : ∀ G, IsLinearFunctor pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) G → P G)
    {Θ : (linearFunctorsOn pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) P : SSet.{u}) ⟶
      sectionsOver ((InfinityCat.fullSubcomplex _ (linearObjects q v r)).ι ≫
        functorFamilyProj q v r) τ}
    (hΘ : (T ◁ Θ ≫ MarkedPair.sectionFamily _ (fst T Δ[0] ≫ τ)
        (stdSimplex.obj₀Equiv.symm 0)) ≫ (InfinityCat.fullSubcomplex _ (linearObjects q v r)).ι =
      T ◁ linearSections h pA P hq.1 ≫ MarkedPair.sectionFamily _ (fst T Δ[0] ≫ τ)
        (stdSimplex.obj₀Equiv.symm 0)) :
    InfinityCat.IsEquivalence (Θ ≫ restriction _ σ rfl) := by
  have hw : IsDeltaMonoidal 1 (sheavesProj q w) := by
    have := hq.isSymmetricMonoidal_sections w
    exact isDeltaMonoidal_associativeMonoidal _
  have hw' : IsDeltaMonoidal 1 (sheavesProj q (σ ≫ w)) := by
    have := hq.isSymmetricMonoidal_sections (σ ≫ w)
    exact isDeltaMonoidal_associativeMonoidal _
  have hσm := isMonoidalFunctor_restrictSheaves (w := w) hq.1 σ
  have hF' : IsMonoidalFunctor pA (sheavesProj q (σ ≫ w)) (F ≫ restrictSheaves q w σ) :=
    ⟨hF.comp_proj hσm, fun e he => hσm.2 _ (hF.2 e he)⟩
  obtain ⟨ψ, hψl, hψ, hψe⟩ := IsMonoidalFunctor.exists_isInducedModuleMap_underlying hpA hw hw' hF
    hσm hσ rfl
  obtain ⟨G, hG, H, K, -, ⟨H₀, H₁, hH, hHi⟩, K₀, K₁, hK, hKi⟩ := hψl.exists_linear_inverse
    (hF.isLeftTensored_module hpA hw) (hF'.isLeftTensored_module hpA hw') hψe
  have hJ := isEquivalence_linearPostcomposition (P := P) (P' := fun _ => True)
    (hF.isLeftTensored_module hpA hw) (hF'.isLeftTensored_module hpA hw') ha hψl hG
    (fun _ _ _ => trivial) (fun L hL _ => hP _ (hL.comp hG)) H H₀ H₁ hH (fun e => hHi e.1) K K₀ K₁
    hK fun e => hKi e.1
  obtain ⟨Θ', hΘ'i, hΘ'⟩ := exists_isIso_linearSections (h.comp_restrictSheaves σ) pA
    (fun _ => True) hq.1 hpA.isCoCartesianFibration hF' ha' fun _ _ => trivial
  have e := comp_linearSections_of_pullback h hq.1 (h.comp_restrictSheaves σ) (σ := σ) rfl
    (P := P) (P' := fun _ => True)
    (whiskerLeft_moduleValues (whiskerLeft_restrictSheaves_sheafValues q w σ) hψ.2) (s := 𝟙 _)
    (s' := linearPostcomposition hψl fun _ _ _ => trivial) (Category.id_comp _).symm
  have e' := comp_eq_comp_restriction hΘ (σ := σ) rfl hΘ' e
  rw [Category.id_comp] at e'
  have := hJ.2.1
  exact e' ▸ hJ.comp (isEquivalence_of_isIso Θ')

end FurtherTheorems.PerfectTransforms

end
