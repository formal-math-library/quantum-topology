import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# A module maps to the marked sets and to the algebra by an inner fibration

The fibre product of the marked sets and the algebra over pointed finite sets lies in their
product by an inner fibration, as an inner horn of a nerve has at most one filler; so the pair of
the two maps of a module is an inner fibration.

## Main results

* `InfinityCat.IsCommutativeModule.innerFibration_lift`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- The map of a module to the marked sets and the algebra is an inner fibration. -/
theorem IsCommutativeModule.innerFibration_lift (h : IsCommutativeModule q s r) :
    InnerFibration (lift s r) := by
  have := h.isIsofibration.2.2.1
  rw [innerFibration_iff]
  intro A B ι hι
  obtain @⟨n, i, h0, hn⟩ := id hι
  constructor
  intro σ τ sq
  have hb : (τ ≫ snd _ _) ≫ q = (τ ≫ fst _ _) ≫ NMarked.collapse := by
    refine hom_ext_of_subcomplex (Y := nerve FinPtd.{u}) _ (horn.spineId i h0 hn) rfl ?_
    have h₁ : Λ[n + 2, i].ι ≫ τ ≫ snd _ _ = σ ≫ r :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) sq.w.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (σ ≫ ·) (lift_snd s r))))
    have h₂ : Λ[n + 2, i].ι ≫ τ ≫ fst _ _ = σ ≫ s :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) sq.w.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (σ ≫ ·) (lift_fst s r))))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) h.comp_eq).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ NMarked.collapse) h₂.symm).trans
          (Category.assoc _ _ _))))))
  let τ' : Δ[n + 2] ⟶ pullback q (NMarked.collapse.{u} (ι := Unit)) :=
    pullback.lift (τ ≫ snd _ _) (τ ≫ fst _ _) hb
  have sq' : CommSq σ Λ[n + 2, i].ι (pullback.lift r s h.comp_eq) τ' := ⟨by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, τ', ← sq.w_assoc, lift_snd]
    · simp only [Category.assoc, pullback.lift_snd, τ', ← sq.w_assoc, lift_fst]⟩
  have := ((innerFibration_iff _).1 inferInstance _ hι).sq_hasLift sq'
  refine ⟨⟨⟨sq'.lift, sq'.fac_left, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩⟩⟩
  · have := congrArg (· ≫ pullback.snd _ _) sq'.fac_right
    simpa only [Category.assoc, pullback.lift_snd, lift_fst, τ'] using this
  · have := congrArg (· ≫ pullback.fst _ _) sq'.fac_right
    simpa only [Category.assoc, pullback.lift_fst, lift_snd, τ'] using this

end InfinityCat
