import Canon.InfinityCat.EquivalentFunctors
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Assembly
import Canon.Lemmas.InfinityCat.LeftStraighten.StepA
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemsToNerve
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Left fibrations and functors on an equivalent infinity-category

Left fibrations over `C` are the functors from `C` to spaces, and so the functors to spaces from
any infinity-category `D` with an equivalence to `C`.

## Main results

* `FurtherTheory.PrestackYoneda.isEquivalence_leftFibrationPullback`: pullback of left fibrations
  along an equivalence is an equivalence.
* `FurtherTheory.PrestackYoneda.exists_straightening_along`: functors on `D` to spaces are left
  fibrations over `C`, with the values as fibres.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityFoundations CobordismGeneral.Localisation InfinityCat.LeftStraighten

namespace FurtherTheory.PrestackYoneda

/-- Functors from a small simplicial set to spaces are left fibrations over it, naturally and with
the values as fibres. -/
theorem exists_straightening :
    ∃ Φ : ∀ S : SSet.{u},
        (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj SSet.infinityCategoryOfSpaces.{u} ⟶
          leftFibrationCategory S,
      (∀ S : SSet.{u}, InfinityCat.IsEquivalence (Φ S)) ∧
      (∀ (S T : SSet.{u}) (f : T ⟶ S),
        SSet.NatEquiv
          ((MonoidalClosed.pre (SSet.uliftFunctor.{u + 1, u}.map f)).app
              SSet.infinityCategoryOfSpaces.{u} ≫ Φ T)
          (Φ S ≫ leftFibrationPullback f)) ∧
      ∀ (S : SSet.{u}) (s : S _⦋0⦌),
        SSet.NatEquiv (Φ S ≫ leftFibrationFibre s)
          (lift (SSet.const (ULift.up s)) (𝟙 _) ≫
            (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj S)).app
              SSet.infinityCategoryOfSpaces.{u}) := by
  obtain ⟨Φ, h₁, h₂, -, h₃⟩ := exists_straightening_of_spans leftSystemsToFunctors
    leftSystemsToNerve trivialFibrations_leftSystemsToFunctors trivialFibrations_leftSystemsToNerve
    (fun f => leftSystemsBaseChange f) (fun f => leftSystemsBaseChange_toFunctors f)
    (fun f => leftSystemsBaseChange_toNerve f)
  exact ⟨Φ, h₁, h₂, h₃⟩

variable {C D : SSet.{u}} {E : D ⟶ C}

/-- Pullback of left fibrations along an equivalence is an equivalence. -/
theorem isEquivalence_leftFibrationPullback (hE : InfinityCat.IsEquivalence E) :
    InfinityCat.IsEquivalence (leftFibrationPullback E) := by
  have : SSet.infinityCategoryOfSpaces.{u}.Quasicategory :=
    SSet.quasicategory_infinityCategoryOfSpaces
  have : (leftFibrationCategory D).Quasicategory := SSet.LFib.quasicategory_nerve D
  obtain ⟨Φ, hΦ, hnat, -⟩ := exists_straightening.{u}
  have hE' := InfinityCat.CatTransfer.isEquivalence_uliftMap.{u, u + 1} hE
  exact (hΦ C).of_comp_left (((InfinityCat.CatTransfer.isEquivalence_pre hE' _).comp
    (hΦ D)).of_areNaturallyEquivalent
      (InfinityCat.areNaturallyEquivalent_iff_natEquiv.2 (hnat C D E)))

/-- Functors to spaces on an infinity-category equivalent to `C` are left fibrations over `C`, with
the values as fibres. -/
theorem exists_straightening_along (hE : InfinityCat.IsEquivalence E) :
    ∃ Φ : (ihom (SSet.uliftFunctor.{u + 1, u}.obj D)).obj SSet.infinityCategoryOfSpaces.{u} ⟶
        leftFibrationCategory C,
      InfinityCat.IsEquivalence Φ ∧ ∀ d : D _⦋0⦌,
        InfinityCat.AreEquivalentFunctors (Φ ≫ leftFibrationFibre (E.app _ d))
          (lift (SSet.const (ULift.up d)) (𝟙 _) ≫
            (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj D)).app
              SSet.infinityCategoryOfSpaces.{u}) := by
  have : SSet.infinityCategoryOfSpaces.{u}.Quasicategory :=
    SSet.quasicategory_infinityCategoryOfSpaces
  obtain ⟨Φ, hΦ, -, hfib⟩ := exists_straightening.{u}
  obtain ⟨h₁, h₂, R', h, h'⟩ := InfinityCat.CatTransfer.isEquivalence_pre
    (InfinityCat.CatTransfer.isEquivalence_uliftMap.{u, u + 1} hE) SSet.infinityCategoryOfSpaces.{u}
  refine ⟨R' ≫ Φ C, ?_, fun d => ?_⟩
  · exact InfinityCat.IsEquivalence.comp ⟨h₂, h₁, _, h'.symm, h.symm⟩ (hΦ C)
  · have h₃ := natEquiv_comp_left R' (hfib C (E.app _ d))
    have h₄ := natEquiv_comp_right (InfinityCat.areNaturallyEquivalent_iff_natEquiv.1 h')
      (lift (SSet.const (ULift.up d)) (𝟙 _) ≫
        (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj D)).app SSet.infinityCategoryOfSpaces.{u})
    have h₅ : (pre (SSet.uliftFunctor.{u + 1, u}.map E)).app SSet.infinityCategoryOfSpaces.{u} ≫
        lift (SSet.const (ULift.up d)) (𝟙 _) ≫
          (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj D)).app SSet.infinityCategoryOfSpaces.{u} =
        lift (SSet.const (ULift.up (E.app _ d))) (𝟙 _) ≫
          (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj C)).app SSet.infinityCategoryOfSpaces.{u} :=
      pre_app_comp_lift_const_ev _ _ _
    rw [Category.assoc, h₅] at h₄
    exact natEquiv_trans h₃ h₄

end FurtherTheory.PrestackYoneda
