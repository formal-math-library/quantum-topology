import Canon.Lemmas.InfinityCat.ColimitIso

/-!
# Colimits of pairs

A cocone of pairs is a colimit if both of its components are.

## Main results

* `FoundationalLemmas.isColimitCocone_lift`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace FoundationalLemmas

open InfinityCat

variable {K C D : SSet.{u}}

/-- A cocone in a product of two factors is a colimit cocone when both components are. -/
theorem isColimitCocone_lift {ha : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} {hb : K ⊗ Δ[1] ⟶ D} {y : D _⦋0⦌}
    (hA : IsColimitCocone ha x) (hB : IsColimitCocone hb y) :
    IsColimitCocone (lift ha hb) (x, y) := by
  have hx : ι₁ ≫ lift ha hb = SSet.const (((x, y) : (C ⊗ D) _⦋0⦌)) := by
    rw [comp_lift, hA.1, hB.1]
    ext <;> rfl
  refine ⟨hx, fun n σ hσ => ?_⟩
  let P := altSlice.postcomp (fst C D) (Category.assoc ι₀ (lift ha hb) (fst C D))
  let Q := altSlice.postcomp (snd C D) (Category.assoc ι₀ (lift ha hb) (snd C D))
  have hA' : IsColimitCocone (lift ha hb ≫ fst C D) x := by rwa [lift_fst]
  have hB' : IsColimitCocone (lift ha hb ≫ snd C D) y := by rwa [lift_snd]
  obtain ⟨τ, hτ⟩ := hA'.2 n (σ ≫ P)
    ((congrArg (P.app _) hσ).trans (altSlice.postcomp_app_coconeVertex _ _ _ hx _))
  obtain ⟨ρ, hρ⟩ := hB'.2 n (σ ≫ Q)
    ((congrArg (Q.app _) hσ).trans (altSlice.postcomp_app_coconeVertex _ _ _ hx _))
  let s := SSet.yonedaEquiv τ
  let r := SSet.yonedaEquiv ρ
  let t : (altSlice (ι₀ ≫ lift ha hb)) _⦋n + 1⦌ :=
    ⟨(lift s.1.1 r.1.1, lift s.1.2 r.1.2),
      CartesianMonoidalCategory.hom_ext _ _
        (by simp only [Category.assoc, lift_fst]
            exact s.2.1.trans (by simp only [lift_fst]))
        (by simp only [Category.assoc, lift_snd]
            exact r.2.1.trans (by simp only [lift_snd])),
      CartesianMonoidalCategory.hom_ext _ _
        (by simp only [Category.assoc, lift_fst]; exact s.2.2)
        (by simp only [Category.assoc, lift_snd]; exact r.2.2)⟩
  have hP : SSet.yonedaEquiv.symm t ≫ P = τ := SSet.yonedaEquiv.injective <| by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext (lift_fst _ _) (lift_fst _ _))
  have hQ : SSet.yonedaEquiv.symm t ≫ Q = ρ := SSet.yonedaEquiv.injective <| by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext (lift_snd _ _) (lift_snd _ _))
  refine ⟨SSet.yonedaEquiv.symm t, ?_⟩
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
  have kP : (∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm t) ≫ P = σ ≫ P := by rw [Category.assoc, hP, hτ]
  have kQ : (∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm t) ≫ Q = σ ≫ Q := by rw [Category.assoc, hQ, hρ]
  refine Prod.ext ?_ ?_ <;> refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ altSlice _ => (φ.app m z).1.1) kP
  · exact congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ altSlice _ => (φ.app m z).1.1) kQ
  · exact congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ altSlice _ => (φ.app m z).1.2) kP
  · exact congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ altSlice _ => (φ.app m z).1.2) kQ

end FoundationalLemmas
