import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.InfinityCat.Filtered.Prism

/-!
# Left fibrations with contractible fibres

A left fibration all of whose fibres fill boundaries of simplices lifts against every monomorphism:
problems over vertices propagate to all finite pairs by the cell induction for lifting problems
over a point, and a solution of a homotopic problem gives one of the problem itself, as homotopies
over a constant homotopy of the base lift from the end `1`.

## Main results

* `SSet.leftFibrations.rlp_monomorphisms_of_fibres`: the statement.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open MorphismProperty SSet.modelCategoryQuillen

namespace SSet.leftFibrations

variable {X T : SSet.{u}} {q : X ⟶ T}

/-- A map with a solvable lifting problem over a point has a solution of the problem itself. -/
theorem exists_lift_of_solvable (hq : leftFibrations q) {M N : SSet.{u}} {i : M ⟶ N} [Mono i]
    {v : N ⟶ T} {k : (Δ[0] : SSet.{u}) _⦋0⦌} {y : M ⟶ X}
    (h : Eventual.Solvable (lift q (SSet.const (stdSimplex.obj₀Equiv.symm 0))) i v k y) :
    ∃ w : N ⟶ X, i ≫ w = y ∧ w ≫ q = v := by
  induction h with
  | base w hw => exact ⟨w, rfl, by simpa using congrArg (· ≫ fst _ _) hw⟩
  | step e H hH h₀ _ ih =>
    obtain ⟨w, hw, hwq⟩ := ih
    have hH' : H ≫ q = fst _ _ ≫ i ≫ v := by simpa using congrArg (· ≫ fst _ _) hH
    obtain ⟨L, hL, hLu, -⟩ := hq.exists_homotopy_lift_one_of_const i v H w hH' hwq hw
    refine ⟨ι₀ ≫ L, ?_, by rw [Category.assoc, hL, ι₀_fst_assoc]⟩
    rw [← h₀, ← hLu, ← Category.assoc, ← ι₀_comp, Category.assoc]

/-- In a left fibration whose fibres fill boundaries, maps into a fibre extend along
monomorphisms. -/
theorem exists_extension_fibre
    (hf : ∀ (t : T _⦋0⦌) (n : ℕ) (u : (∂Δ[n] : SSet.{u}) ⟶ X), u ≫ q = SSet.const t →
      ∃ w : Δ[n] ⟶ X, ∂Δ[n].ι ≫ w = u ∧ w ≫ q = SSet.const t)
    {M N : SSet.{u}} (i : M ⟶ N) [Mono i] (t : T _⦋0⦌) (y : M ⟶ X) (hy : y ≫ q = SSet.const t) :
    ∃ w : N ⟶ X, i ≫ w = y ∧ w ≫ q = SSet.const t := by
  let c : (Δ[0] : SSet.{u}) ⟶ T := SSet.const t
  have hc : ∀ {Z : SSet.{u}} (g : Z ⟶ Δ[0]), g ≫ c = SSet.const t := fun g ↦ comp_const g t
  have hmono : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd q c) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {top bot} sq ↦ ?_⟩
    obtain ⟨w, hw, hwq⟩ := hf t n (top ≫ pullback.fst q c)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, hc])
    exact ⟨⟨⟨pullback.lift w bot (hwq.trans (hc bot).symm),
      pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hw])
        (by rw [Category.assoc, pullback.lift_snd, sq.w]), pullback.lift_snd _ _ _⟩⟩⟩
  have := hmono i (MorphismProperty.monomorphisms.infer_property i)
  let pt : ∀ Z : SSet.{u}, Z ⟶ Δ[0] := fun Z ↦ SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have sq : CommSq (pullback.lift y (pt M) (hy.trans (hc _).symm)) i (pullback.snd q c) (pt N) :=
    ⟨by rw [pullback.lift_snd, comp_const]⟩
  refine ⟨sq.lift ≫ pullback.fst q c, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hc]

/-- A left fibration whose fibres are contractible is a trivial fibration. -/
theorem rlp_monomorphisms_of_fibres (hq : leftFibrations q)
    (hf : ∀ (t : T _⦋0⦌) (n : ℕ) (u : (∂Δ[n] : SSet.{u}) ⟶ X), u ≫ q = SSet.const t →
      ∃ w : Δ[n] ⟶ X, ∂Δ[n].ι ≫ w = u ∧ w ≫ q = SSet.const t) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let q' : X ⟶ T ⊗ Δ[0] := lift q (SSet.const z)
  have hz : ∀ {Z : SSet.{u}} (f g : Z ⟶ Δ[0]), f = g := fun f g ↦
    hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ stdSimplex.objEquiv.injective
      (SimplexCategory.isTerminalZero.hom_ext _ _)
  have hq' : leftFibrations q' := fun A B j hj ↦ ⟨fun {top bot} sq ↦ by
    have := hq j hj
    have sq' : CommSq top j q (bot ≫ fst _ _) := ⟨by
      simpa [q'] using congrArg (· ≫ fst _ _) sq.w⟩
    exact ⟨⟨⟨sq'.lift, sq'.fac_left, CartesianMonoidalCategory.hom_ext _ _
      (by simp [q']) (hz _ _)⟩⟩⟩⟩
  have hq'S : Eventual.FibrewiseSolvable q' := by
    intro b M N _ i _ k y hy
    obtain ⟨w, hw, hwq⟩ := exists_extension_fibre hf i b y
      (by simpa [q'] using congrArg (· ≫ fst _ _) hy)
    subst hw
    exact .base w (CartesianMonoidalCategory.hom_ext _ _ (by simpa [q'] using hwq) (hz _ _))
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {top bot} sq ↦ ?_⟩
  obtain ⟨w, hw, hwq⟩ := hq.exists_lift_of_solvable (hq'S.solvable hq' (i := ∂Δ[n].ι) (v := bot)
    (k := z) (u := top) (CartesianMonoidalCategory.hom_ext _ _ (by simpa [q'] using sq.w) (hz _ _)))
  exact ⟨⟨⟨w, hw, hwq⟩⟩⟩

end SSet.leftFibrations
