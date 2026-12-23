import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.CommaCylinder

/-!
# The comma object under a vertex as a pullback of a fat slice

An arrow `x ⟶ G d` is an object of the fat slice under `x` with projection `G d`, so the comma
object of a vertex `x` and a map `G` is the pullback along `G` of the projection of that slice.

## Main results

* `InfinityCat.exists_isPullback_comma_altSlice`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits SSet

namespace InfinityCat

/-- The comma object of a vertex `x` and a map `G` is the pullback along `G` of the fat slice
under that vertex. -/
theorem exists_isPullback_comma_altSlice {D Y : SSet.{u}} (x : Y _⦋0⦌) (G : D ⟶ Y) :
    ∃ b : comma (SSet.const (X := (Δ[0] : SSet.{u})) x) G ⟶
        altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Y),
      IsPullback b (comma.toProd (SSet.const (X := (Δ[0] : SSet.{u})) x) G ≫ snd Δ[0] D)
        (altSlice.forget _) G := by
  let M := comma (SSet.const (X := (Δ[0] : SSet.{u})) x) G
  let a : M ⟶ D := comma.toProd _ _ ≫ snd Δ[0] D
  let E : (Δ[0] ⊗ M) ⊗ Δ[1] ⟶ Y := snd Δ[0] M ▷ Δ[1] ≫ commaCylinder (𝟙 M)
  have hE₀ : ι₀ ≫ E = fst Δ[0] M ≫ SSet.const x := by
    rw [ι₀_comp_assoc, ι₀_commaCylinder, comp_const, comp_const, comp_const, comp_const, comp_const]
  have hE₁ : ι₁ ≫ E = snd Δ[0] M ≫ a ≫ G := by
    rw [ι₁_comp_assoc, ι₁_commaCylinder, Category.id_comp]
    rfl
  let b := altSlice.lift E (a ≫ G) hE₀ hE₁
  have hbf : b ≫ altSlice.forget _ = a ≫ G := altSlice.lift_forget' _ _ _ _
  have hcyl : ∀ {T : SSet.{u}} (m : T ⟶ M),
      ((m ≫ b) ▷ Δ[1]) ≫ altSlice.cylinder x = commaCylinder m := by
    intro T m
    have hb : (b ▷ Δ[1]) ≫ altSlice.cylinder x = commaCylinder (𝟙 M) := by
      refine (altSlice.lift_cylinder _ _ hE₀ hE₁).trans ?_
      rw [← comp_whiskerRight_assoc, lift_snd, id_whiskerRight, Category.id_comp]
    rw [comp_whiskerRight, Category.assoc, hb, ← commaCylinder_comp, Category.comp_id]
  have hex : ∀ c : PullbackCone (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Y)) G,
      ∃ l : c.pt ⟶ M, commaCylinder l = (c.fst ▷ Δ[1]) ≫ altSlice.cylinder x ∧
        l ≫ comma.toProd _ _ = lift (stdSimplex.isTerminalObj₀.from c.pt) c.snd := fun c ↦ by
    refine exists_commaCylinder_eq _ _ ?_ ?_
    · rw [ι₀_comp_assoc, altSlice.ι₀_cylinder, comp_const, comp_const, comp_const]
    · rw [ι₁_comp_assoc, altSlice.ι₁_cylinder, lift_snd_assoc, c.condition]
  choose l hl₁ hl₂ using hex
  refine ⟨b, ⟨hbf⟩, ⟨PullbackCone.IsLimit.mk _ l (fun c ↦ ?_) (fun c ↦ ?_)
    fun c m h₁ h₂ ↦ ?_⟩⟩
  · refine altSlice.hom_ext_cylinder ((hcyl _).trans (hl₁ c)) ?_
    rw [Category.assoc, hbf]
    change l c ≫ (comma.toProd _ _ ≫ snd _ _) ≫ G = _
    rw [← Category.assoc, ← Category.assoc, hl₂, lift_snd]
    exact c.condition.symm
  · rw [← Category.assoc, hl₂, lift_snd]
  · refine comma_hom_ext ?_ ?_
    · rw [hl₁, ← h₁, hcyl]
    · rw [hl₂]
      refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      rw [lift_snd, Category.assoc]
      exact h₂

end InfinityCat
