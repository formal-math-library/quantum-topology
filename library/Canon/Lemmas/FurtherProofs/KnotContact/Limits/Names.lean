/-
The cylinders of a setting of compactness may have other names.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Realised

/-!
# Names of cylinders

A part of the cylinders of a setting of compactness, under other names, has the same discs.  So the
discs of the lower end of a cobordism, which are discs of its own setting, are discs of that of the
cobordism.

## Main results

* `KnotContact.DiscKind.IsRealised.relabel`
-/

open Set

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι ι' : Type} {T : Target}
  {L : Set Phase} {R : ℝ} {V : Cylinders ι} {V' : Cylinders ι'} {j : ι → ι'}

/-- Discs of a setting do not depend on the names of the cylinders. -/
theorem Compactness.isEndDisc_relabel_iff
    (hV : ∀ i, V'.map (j i) = V.map i ∧ V'.action (j i) = V.action i) {k : Type*} {b : k → ℝ}
    {c : ι} {e : k → ι} {u : ℂ → Phase} :
    IsEndDisc T L R V' b (j c) (fun i => j (e i)) u ↔ IsEndDisc T L R V b c e u := by
  constructor
  · rintro ⟨hb, Z, e', hZ, he, hu⟩
    have h1 : ∀ a ∈ Z, e' a = j (Function.extend b e (fun _ => c) a) := fun a ha => by
      obtain ⟨i, rfl⟩ := hZ.symm.subset ha
      rw [he, hb.extend_apply]
    exact ⟨hb, Z, Function.extend b e fun _ => c, hZ, hb.extend_apply _ _, {
      hu with
      top := (hV c).1 ▸ hu.top
      top_action := (hV c).2 ▸ hu.top_action
      ends := fun a ha => by
        rw [← (hV _).1, ← h1 a ha]
        exact hu.ends a ha
      ends_action := fun a ha => by
        rw [← (hV _).2, ← h1 a ha]
        exact hu.ends_action a ha }⟩
  · rintro ⟨hb, Z, e', hZ, he, hu⟩
    exact ⟨hb, Z, fun a => j (e' a), hZ, fun i => congrArg j (he i), {
      hu with
      top := (hV c).1.symm ▸ hu.top
      top_action := (hV c).2.symm ▸ hu.top_action
      ends := fun a ha => (hV (e' a)).1.symm ▸ hu.ends a ha
      ends_action := fun a ha => (hV (e' a)).2.symm ▸ hu.ends_action a ha }⟩

/-- A kind of discs of a setting remains one when the cylinders get other names. -/
theorem DiscKind.IsRealised.relabel {X Y : Type} {𝒟 : DiscKind X Y} {back : HalfMap → HalfMap}
    {F : ι → S.FramedChord} {κ : ℤ →+ ℤ} {x : X → ι} {y : Y → ι}
    (h : 𝒟.IsRealised back T L R V F κ x y) (hj : Function.Injective j)
    (hV : ∀ i, V'.map (j i) = V.map i ∧ V'.action (j i) = V.action i) {F' : ι' → S.FramedChord}
    (hF : ∀ i, F' (j i) = F i) :
    𝒟.IsRealised back T L R V' F' κ (fun a => j (x a)) fun b => j (y b) where
  injective := ⟨hj.comp h.injective.1, hj.comp h.injective.2⟩
  action_pos := ⟨fun a => (hV _).2 ▸ h.action_pos.1 a, fun b => (hV _).2 ▸ h.action_pos.2 b⟩
  hasScalings := h.hasScalings
  back_move := h.back_move
  exists_isEndDisc D := by
    simp only [isEndDisc_relabel_iff hV, hF]
    exact h.exists_isEndDisc D
  exists_disc hb hu := h.exists_disc hb ((isEndDisc_relabel_iff hV).1 hu)
  eq_zero_or := h.eq_zero_or.imp_right fun h {_ _ _ _ _} hu => h ((isEndDisc_relabel_iff hV).1 hu)

end KnotContact

end
