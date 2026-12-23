/-
Windows with free classes of maps, and local moves as lifts.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockExtension
import Canon.Lemmas.FoamCategories.Kirby.LocalMoveClasses
import Canon.Lemmas.FoamCategories.Kirby.TowerBlocks
import Canon.Lemmas.FoamCategories.Kirby.Windows.Lift

/-!
# Free windows

Over a field, two nonzero maps of a window with free classes agree up to a unit.  The lifts of
nonzero maps of windows of three stages are the local moves.

## Main results

* `FoamCat.HasFreeHom.eqUpToUnit`: nonzero maps of a free window.
* `FoamCat.IsLift.isStageMove`, `FoamCat.IsStageMove.exists_isLift`: local moves as lifts.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

/-- **In a free window two nonzero maps agree up to a unit.** -/
theorem HasFreeHom.eqUpToUnit {k : Type} [Field k] {a b : ℕ}
    {X Y : (⟨a⟩ : TangleBicat k) ⟶ ⟨b⟩} (h : HasFreeHom (k := k) X Y) {f g : X ⟶ Y}
    (hf : f ≠ 0) (hg : g ≠ 0) : EqUpToUnit k f g := by
  obtain ⟨D, hs, -⟩ := h
  obtain ⟨r, hr⟩ := hs f
  obtain ⟨s, hs'⟩ := hs g
  have hr0 : r ≠ 0 := fun h0 => hf (hr.trans (by rw [h0, zero_smul]))
  have hs0 : s ≠ 0 := fun h0 => hg (hs'.trans (by rw [h0, zero_smul]))
  refine ⟨Units.mk0 (r / s) (div_ne_zero hr0 hs0), hr.trans ?_⟩
  have := (smul_smul (r / s) s D).trans (by rw [div_mul_cancel₀ r hs0])
  exact this.symm.trans (congrArg ((r / s) • ·) hs'.symm)

variable {k : Type} [CommRing k] {n m c b pos : ℕ} {S S' : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- **The lift of a nonzero map of three stages is a local move.** -/
theorem IsLift.isStageMove {x y z x' y' z' : TowerStage} {hB : towerAfter m [x, y, z] = c}
    {hB' : towerAfter m [x', y', z'] = c}
    {g : towerArrow k m [x, y, z] hB ⟶ towerArrow k m [x', y', z'] hB'} (h : IsLift pos g f)
    (hg : g ≠ 0) : IsStageMove pos S S' hS hS' f := by
  obtain ⟨pre, post, rfl, hpost, eS, eS', hl, rfl⟩ := h
  subst hB
  obtain ⟨g, rfl⟩ := toHtpy.map_surjective g
  obtain ⟨α, hn, hp⟩ := exists_rebracketing (k := k)
  obtain rfl := StackRebracketing.eq_stackRebracketing hn hp
  have h₁ : towerAfter (towerAfter n pre) (x :: y :: z :: post) = b := towerAfter_window rfl hpost
  have h₁' : towerAfter (towerAfter n pre) (x' :: y' :: z' :: post) = b :=
    towerAfter_window hB' hpost
  refine ⟨pre, post, x, y, z, x', y', z', eS, eS', hB', h₁'.trans h₁.symm,
    (eS' ▸ hS').trans (eS ▸ hS).symm, stackRebracketing k, g, hl, hn, hp,
    ⟨fun H => hg ((HomotopyCategory.eq_of_homotopy _ _ H).trans (toHtpy.map_zero _ _))⟩, ?_⟩
  refine congrArg₂ (· ≫ ·) (eqToHom_towerObj eS hS _).symm
    (congrArg₂ (· ≫ ·) ?_ (eqToHom_towerObj eS'.symm _ hS').symm)
  refine Eq.symm ((blockClass_whiskerBelow pre (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) _ _
    h₁ h₁' (eS ▸ hS) (eS' ▸ hS') _).trans (congrArg (extendBelow pre rfl h₁ h₁' _ _) ?_))
  refine (blockClass_whiskerThree hB' g post rfl hB' hpost h₁ h₁' _).trans ?_
  exact congrArg (extendAbove (B := [x, y, z]) (B' := [x', y', z']) post rfl hB' hpost h₁ h₁')
    (congrArg toHtpy.map (castTopMap_rfl hB' g))

/-- **A local move is the lift of a nonzero map of three stages.** -/
theorem IsStageMove.exists_isLift (h : IsStageMove pos S S' hS hS' f) :
    ∃ (x y z x' y' z' : TowerStage) (m c : ℕ) (hB : towerAfter m [x, y, z] = c)
      (hB' : towerAfter m [x', y', z'] = c)
      (g : towerArrow k m [x, y, z] hB ⟶ towerArrow k m [x', y', z'] hB'),
      g ≠ 0 ∧ IsLift pos g f := by
  obtain ⟨pre, post, x, y, z, x', y', z', c, eS, eS', hB, hB', hpost, h₁, h₁', g, hl, hg, hf⟩ :=
    h.eq_extend
  exact ⟨x, y, z, x', y', z', _, c, hB, hB', g, hg, pre, post, rfl, hpost, eS, eS', hl, hf⟩

end FoamCat

end
