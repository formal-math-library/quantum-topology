import Canon.Lemmas.InfinityCat.Filtered.CylinderSolvable

/-!
# A family of left fibrations with constant end

For a cylinder of diagrams `h` whose end `1` is constant at `x` and a map `p : Y ⟶ S`, the end `1`
of the pullback of `p` along `h` is the fibre over `x` times the index.

## Main definitions

* `SSet.Eventual.constEnd`: the inclusion of the fibre times the index.

## Main results

* `SSet.Eventual.isPullback_constEnd`: it is the end `1`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

namespace SSet.Eventual

variable {Y S K : SSet.{u}} (p : Y ⟶ S) {c : (Δ[0] : SSet.{u}) ⟶ S}
  {h₀ : ((Δ[0] : SSet.{u}) ⊗ K) ⊗ Δ[1] ⟶ S}

/-- The fibre over the apex times the index, inside the family. -/
noncomputable def constEnd (hc : ι₁ ≫ h₀ = fst _ _ ≫ c) :
    pullback p c ⊗ K ⟶ pullback p h₀ :=
  pullback.lift (fst _ _ ≫ pullback.fst p c) (pullback.snd p c ▷ K ≫ ι₁) (by
    rw [Category.assoc, Category.assoc, hc, pullback.condition, whiskerRight_fst_assoc])

/-- The inclusion of the end lies over the fibre. -/
@[reassoc]
theorem constEnd_fst (hc : ι₁ ≫ h₀ = fst _ _ ≫ c) :
    constEnd p hc ≫ pullback.fst p h₀ = fst _ _ ≫ pullback.fst p c :=
  pullback.lift_fst _ _ _

/-- The fibre over the apex times the index is the end `1` of the family. -/
theorem isPullback_constEnd (hc : ι₁ ≫ h₀ = fst _ _ ≫ c) :
    IsPullback (constEnd p hc) (pullback.snd p c ▷ K) (pullback.snd p h₀) ι₁ := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p h₀)
  rw [constEnd_fst, hc]
  have h₁ : IsPullback (fst (pullback p c) K) (pullback.snd p c ▷ K) (pullback.snd p c)
      (fst (Δ[0] : SSet.{u}) K) :=
    { w := (whiskerRight_fst _ _).symm
      isLimit' := ⟨PullbackCone.IsLimit.mk _ (fun a => lift a.fst (a.snd ≫ snd _ _))
        (fun a => lift_fst _ _)
        (fun a => by
          apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp)
        (fun a m h₁ h₂ => by
          apply CartesianMonoidalCategory.hom_ext
          · simp [← h₁]
          · simp [← h₂])⟩ }
  exact h₁.paste_horiz (IsPullback.of_hasPullback p c)

end SSet.Eventual
