/-
The values of the Kirby tangles in the class of a diagram.
-/
import Canon.Lemmas.Kirby.DiskValue.Juxtapose
import Canon.Lemmas.Kirby.DiskValue.RowValue

/-!
# The value of the Kirby tangles of a diagram

A diagram of a Kirby tangle is put together from elementary pieces.  So is a Kirby tangle in the
cube in its class, and the value of this one is the morphism of the diagram.

## Main results

* `Kirby.CubeTangle.exists_hasClass_hasVal`: the statement above.
-/

open CategoryTheory MonoidalCategory Set FurtherNotions FurtherNotions.KirbyHandles FurtherNotions.KirbyPlug
open FurtherNotions.KirbyHandles.Undotted

universe w

noncomputable section

namespace Kirby.CubeTangle

open DiskValue Ends

attribute [local instance] KirbyValue.rightRigidCategory KirbyTangleCat.strandPairing

variable {E : Enlargement.{w} kirbyRings} {X Y X' Y' : Finset ℝ} {a b : ℕ} {D : KirbyDiagram a b}

/-- The ends of a Kirby tangle may be moved to other places. -/
theorem exists_hasVal_of_card_eq {K : CubeTangle X Y} (h : HasClass D K)
    (hv : HasVal E K.toKirbyTangle.toFramedTangleB K.disks (KirbyTangleCat.homMk D))
    (hX : X'.card = a) (hY : Y'.card = b) (hX' : ∀ x ∈ X', x ∈ Ioo (0 : ℝ) 1)
    (hY' : ∀ y ∈ Y', y ∈ Ioo (0 : ℝ) 1) : ∃ K' : CubeTangle X' Y', HasClass D K' ∧
      HasVal E K'.toKirbyTangle.toFramedTangleB K'.disks (KirbyTangleCat.homMk D) := by
  obtain ⟨S, hS⟩ := exists_isPlain (𝟙 (bundle a)) hX h.card_eq.1 hX' K.bottom.mem_Ioo
  obtain ⟨S', hS'⟩ := exists_isPlain (𝟙 (bundle b)) h.card_eq.2 hY K.top.mem_Ioo hY'
  obtain ⟨L, hL⟩ := exists_isStack S K
  obtain ⟨M, hM⟩ := exists_isStack L S'
  refine ⟨M, (related_id_comp D).hasClass_iff.1 ((related_comp_id _).hasClass_iff.1
    (((hasClass_of_isPlain (w := .id a) hS).stack h hL).stack
      (hasClass_of_isPlain (w := .id b) hS') hM)), ?_⟩
  have e : (𝟙 _ ≫ KirbyTangleCat.homMk D) ≫ 𝟙 _ = KirbyTangleCat.homMk D := by simp
  rw [← e]
  exact hM.hasVal (hL.hasVal (hS.hasVal E) hv) (hS'.hasVal E)

/-- **Every diagram has a Kirby tangle in its class, with any ends, whose value is the morphism of
the diagram.** -/
theorem exists_hasClass_hasVal (E : Enlargement.{w} kirbyRings) (D : KirbyDiagram a b)
    (hX : X.card = a) (hY : Y.card = b) (hX' : ∀ x ∈ X, x ∈ Ioo (0 : ℝ) 1)
    (hY' : ∀ y ∈ Y, y ∈ Ioo (0 : ℝ) 1) : ∃ K : CubeTangle X Y, HasClass D K ∧
      HasVal E K.toKirbyTangle.toFramedTangleB K.disks (KirbyTangleCat.homMk D) := by
  suffices h : ∃ (X' Y' : Finset ℝ) (K : CubeTangle X' Y'), HasClass D K ∧
      HasVal E K.toKirbyTangle.toFramedTangleB K.disks (KirbyTangleCat.homMk D) by
    obtain ⟨_, _, K, h, hv⟩ := h
    exact exists_hasVal_of_card_eq h hv hX hY hX' hY'
  clear hX hY hX' hY'
  have plain : ∀ {a b : ℕ} (w : PROB.Word Turn a b), ∃ (X' Y' : Finset ℝ) (K : CubeTangle X' Y'),
      HasClass (diagram w) K ∧ HasVal E K.toKirbyTangle.toFramedTangleB K.disks
        (KirbyTangleCat.homMk (diagram w)) := fun {a b} w => by
    obtain ⟨K, hK⟩ := exists_isPlain (PROB.Presented.homMk w : bundle a ⟶ bundle b)
      (card_standard a) (card_standard b) (standard a).mem_Ioo (standard b).mem_Ioo
    exact ⟨_, _, K, hasClass_of_isPlain hK, hK.hasVal E⟩
  induction D with
  | id a => exact plain (.id a)
  | comp f g hf hg =>
    obtain ⟨_, Z, K₁, h₁, v₁⟩ := hf
    obtain ⟨_, _, K₂, h₂, v₂⟩ := hg
    obtain ⟨K₃, h₃, v₃⟩ := exists_hasVal_of_card_eq h₂ v₂ h₁.card_eq.2 h₂.card_eq.2
      K₁.top.mem_Ioo K₂.top.mem_Ioo
    obtain ⟨K, hK⟩ := exists_isStack K₁ K₃
    exact ⟨_, _, K, h₁.stack h₃ hK, hK.hasVal v₁ v₃⟩
  | tensor f g hf hg =>
    obtain ⟨_, _, K₁, h₁, v₁⟩ := hf
    obtain ⟨_, _, K₂, h₂, v₂⟩ := hg
    obtain ⟨K, hK⟩ := exists_isHalves K₁ K₂ (fun _ => mem_endHalves) fun _ => mem_endHalves
    exact ⟨_, _, K, h₁.halves h₂ hK, hK.hasVal v₁ v₂⟩
  | crossing a b => exact plain (.braid a b)
  | crossingInv a b => exact plain (.braidInv a b)
  | cup => exact plain (.op .cup)
  | cap => exact plain (.op .cap)
  | ring n =>
    obtain ⟨K, x, r, z, hK, hr⟩ := exists_isRow_endPoints n
    have h : ∀ {m : ℕ}, (endPoints n).card = m → HasVal E K.toKirbyTangle.toFramedTangleB K.disks
        (KirbyTangleCat.homMk (.ring m)) := by
      rintro _ rfl
      exact hK.hasVal hr E
    exact ⟨_, _, K, hasClass_ring hK hr (card_standard n), h (card_standard n)⟩

end Kirby.CubeTangle

end
