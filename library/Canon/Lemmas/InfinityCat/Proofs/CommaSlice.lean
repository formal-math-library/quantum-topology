import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.CommaCylinder

/-!
# The comma object over a vertex as a pullback of a fat slice

An arrow `G d ⟶ x` is an object of the fat slice over `x` with projection `G d`, so the comma
object of a map `G` and a vertex `x` is the pullback along `G` of the projection of that slice.

## Main results

* `InfinityCat.exists_isPullback_comma_altSliceOver`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits SSet

namespace InfinityCat

/-- The comma object of a map `G` over a vertex `x` is the pullback along `G` of the fat slice
over that vertex. -/
theorem exists_isPullback_comma_altSliceOver {D Y : SSet.{u}} (G : D ⟶ Y) (x : Y _⦋0⦌) :
    ∃ b : comma G (SSet.const (X := (Δ[0] : SSet.{u})) x) ⟶
        altSliceOver (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Y),
      IsPullback (comma.toProd G (SSet.const (X := (Δ[0] : SSet.{u})) x) ≫ fst D Δ[0]) b G
        (altSliceOver.forget _) := by
  let M := comma G (SSet.const (X := (Δ[0] : SSet.{u})) x)
  let a : M ⟶ D := comma.toProd _ _ ≫ fst D Δ[0]
  let E : (M ⊗ Δ[0]) ⊗ Δ[1] ⟶ Y := fst M Δ[0] ▷ Δ[1] ≫ commaCylinder (𝟙 M)
  have hE₀ : ι₀ ≫ E = fst M Δ[0] ≫ a ≫ G := by
    rw [ι₀_comp_assoc, ι₀_commaCylinder, Category.id_comp]
    rfl
  have hE₁ : ι₁ ≫ E = snd M Δ[0] ≫ SSet.const x := by
    rw [ι₁_comp_assoc, ι₁_commaCylinder, comp_const, comp_const, comp_const, comp_const]
    exact (comp_const _ _).symm
  let b := altSliceOver.lift E (a ≫ G) hE₀ hE₁
  have hb : (b ▷ Δ[0]) ▷ Δ[1] ≫ altSliceOver.eval _ = E := altSliceOver.lift_eval _ _ _ _
  have hbf : b ≫ altSliceOver.forget _ = a ≫ G := altSliceOver.lift_forget _ _ _ _
  have hcyl : ∀ {T : SSet.{u}} (m : T ⟶ M),
      ((m ≫ b) ▷ Δ[0]) ▷ Δ[1] ≫ altSliceOver.eval _ = fst T Δ[0] ▷ Δ[1] ≫ commaCylinder m := by
    intro T m
    have e : commaCylinder m = m ▷ Δ[1] ≫ commaCylinder (𝟙 M) := by
      rw [← commaCylinder_comp, Category.comp_id]
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, hb, e]
    simp only [E, ← comp_whiskerRight_assoc, whiskerRight_fst]
  let s : ∀ T : SSet.{u}, T ⟶ T ⊗ Δ[0] := fun T ↦
    lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T)
  have hs : ∀ T : SSet.{u}, fst T Δ[0] ≫ s T = 𝟙 _ := fun T ↦
    CartesianMonoidalCategory.hom_ext _ _ (by simp [s]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hex : ∀ c : PullbackCone G (altSliceOver.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Y)),
      ∃ l : c.pt ⟶ M, commaCylinder l =
          s c.pt ▷ Δ[1] ≫ (c.snd ▷ Δ[0]) ▷ Δ[1] ≫ altSliceOver.eval _ ∧
        l ≫ comma.toProd _ _ = lift c.fst (stdSimplex.isTerminalObj₀.from c.pt) := fun c ↦ by
    refine exists_commaCylinder_eq _ _ ?_ ?_
    · rw [ι₀_comp_assoc, ι₀_comp_assoc, altSliceOver.ι₀_eval]
      simp [s, c.condition]
    · rw [ι₁_comp_assoc, ι₁_comp_assoc, altSliceOver.ι₁_eval]
      simp [s]
  choose l hl₁ hl₂ using hex
  refine ⟨b, ⟨hbf.symm⟩, ⟨PullbackCone.IsLimit.mk _ l (fun c ↦ ?_) (fun c ↦ ?_)
    fun c m h₁ h₂ ↦ ?_⟩⟩
  · rw [← Category.assoc, hl₂, lift_fst]
  · refine altSliceOver.hom_ext ?_ ?_
    · rw [hcyl, hl₁, ← comp_whiskerRight_assoc, hs, id_whiskerRight, Category.id_comp]
    · rw [Category.assoc, hbf]
      change l c ≫ (comma.toProd _ _ ≫ fst _ _) ≫ G = _
      rw [← Category.assoc, ← Category.assoc, hl₂, lift_fst]
      exact c.condition
  · refine comma_hom_ext ?_ ?_
    · rw [hl₁, ← h₂, hcyl, ← comp_whiskerRight_assoc, lift_fst, id_whiskerRight, Category.id_comp]
    · rw [hl₂]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [lift_fst, Category.assoc]
      exact h₁

end InfinityCat
