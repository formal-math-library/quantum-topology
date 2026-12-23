import Canon.HigherCat.HomotopyRightKan
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.LoopingCellIso
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# Coherent transformations into the interval

Homotopy coherent transformations into the constant diagram of the interval, or of the point, form
a contractible space, so the interval and the point agree on derived right Kan extensions although
the interval is not a Kan complex.

## Main results

* `FurtherTheory.isWeakEquivalence_toUnit_coherentNat`
* `FurtherTheory.isWeakEquivalence_toUnit_coherentNat_unit`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat MonoidalCategory
open CartesianMonoidalCategory

noncomputable section

namespace FurtherTheory

variable {D : Type} [SmallCategory D] (F : D ⥤ SSet.{0})

/-- The maximum of a family with values in the interval and a path of times. -/
def raise {K : SSet.{0}} (t : K ⟶ Δ[1])
    (φ : CoherentFamily F ((Functor.const D).obj Δ[1]) K) :
    CoherentFamily F ((Functor.const D).obj Δ[1]) K :=
  fun n σ => lift (φ n σ) (snd _ _ ≫ snd _ _ ≫ t) ≫ intervalMax

/-- The maximum of a coherent family is coherent. -/
theorem isCoherent_raise {K : SSet.{0}} (t : K ⟶ Δ[1])
    {φ : CoherentFamily F ((Functor.const D).obj Δ[1]) K} (h : φ.IsCoherent) :
    (raise F t φ).IsCoherent := by
  intro k n θ σ
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact congrArg (fun a => intervalMax.app m (a, t.app m x.2.2))
    (ConcreteCategory.congr_hom (congrArg (fun a => NatTrans.app a m) (h k n θ σ)) x)

/-- The contraction of the transformations into the interval onto the end `1`. -/
def intervalContraction : Δ[1] ⊗ coherentNat F ((Functor.const D).obj Δ[1]) ⟶
    coherentNat F ((Functor.const D).obj Δ[1]) where
  app Δ := ↾fun p =>
    ⟨raise F (SSet.yonedaEquiv.symm p.1) p.2.1, isCoherent_raise F _ p.2.2⟩
  naturality Δ Δ' f := by
    ext p
    refine Subtype.ext (funext fun n => funext fun σ => ?_)
    refine (congrArg (fun t => lift
        (_ ◁ (_ ◁ SSet.stdSimplex.map f.unop) ≫ p.2.1 n σ) (snd _ _ ≫ snd _ _ ≫ t) ≫ intervalMax)
      (SSet.yonedaEquiv_symm_naturality_left f.unop p.1).symm).trans ?_
    exact NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => rfl)

/-- Transformations into the interval form a contractible space. -/
theorem isWeakEquivalence_toUnit_coherentNat :
    IsWeakEquivalence (toUnit (coherentNat F ((Functor.const D).obj (Δ[1] : SSet.{0})))) := by
  refine isWeakEquivalence_toUnit_of_homotopy (intervalContraction F) (coherentNat.ofNatTrans
    { app := fun _ => SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) }) ?_ ?_
  all_goals
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext
      (funext fun n => funext fun σ => ?_))
  · refine (congrArg (fun t => lift (φ.1 n σ) (snd _ _ ≫ snd _ _ ≫ t) ≫ intervalMax)
      (show SSet.yonedaEquiv.symm _ =
          SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) from
        SSet.yonedaEquiv.symm_apply_eq.2 rfl)).trans ?_
    rw [SSet.comp_const, SSet.comp_const]
    exact (congrArg (· ≫ intervalMax) ((comp_lift _ _ _).trans (congrArg₂ lift (Category.comp_id _)
      (SSet.comp_const _ _))).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (φ.1 n σ ≫ ·) lift_id_const_zero_intervalMax).trans (Category.comp_id _)))
  · refine (congrArg (fun t => lift (φ.1 n σ) (snd _ _ ≫ snd _ _ ≫ t) ≫ intervalMax)
      (show SSet.yonedaEquiv.symm _ =
          SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) from
        SSet.yonedaEquiv.symm_apply_eq.2 rfl)).trans ?_
    rw [SSet.comp_const, SSet.comp_const]
    exact (congrArg (· ≫ intervalMax) ((comp_lift _ _ _).trans (congrArg₂ lift (Category.comp_id _)
      (SSet.comp_const _ _))).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (φ.1 n σ ≫ ·) lift_id_const_one_intervalMax).trans (SSet.comp_const _ _)))

/-- Transformations into the point form a point. -/
theorem isWeakEquivalence_toUnit_coherentNat_unit (F : D ⥤ SSet.{0}) :
    IsWeakEquivalence (toUnit (coherentNat F ((Functor.const D).obj (𝟙_ SSet.{0})))) := by
  have : ∀ m, IsIso ((toUnit (coherentNat F ((Functor.const D).obj (𝟙_ SSet.{0})))).app m) :=
    fun m => (isIso_iff_bijective _).2 ⟨fun φ ψ _ => Subtype.ext (funext fun n => funext fun σ =>
      toUnit_unique _ _), fun x => ⟨⟨fun n σ => toUnit _, fun k n θ σ => toUnit_unique _ _⟩, rfl⟩⟩
  have := NatIso.isIso_of_isIso_app (toUnit (coherentNat F ((Functor.const D).obj (𝟙_ SSet.{0}))))
  exact isWeakEquivalence_of_isIso _

end FurtherTheory

end
