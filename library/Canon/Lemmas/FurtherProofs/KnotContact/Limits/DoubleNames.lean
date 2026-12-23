/-
The cylinders of discs with two positive punctures may have other names.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Names

/-!
# Names of cylinders of discs with two positive punctures

A part of the cylinders of a setting of compactness, under other names, has the same discs with two
positive ends, if the exchange of the ends of the cylinders has the same names.

## Main results

* `KnotContact.DiscKind.IsRealisedDouble.relabel`
-/

open Set

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι ι' : Type} {T : Target}
  {L : Set Phase} {R : ℝ} {V : Cylinders ι} {V' : Cylinders ι'} {j : ι → ι'}

/-- Names of a list and of its last element. -/
private theorem snoc_map (j : ι → ι') {k : ℕ} (e : Fin k → ι) (e' : ι) :
    (Fin.snoc (fun i => j (e i)) (j e') : Fin (k + 1) → ι') =
      fun i => j ((Fin.snoc e e' : Fin (k + 1) → ι) i) :=
  (Fin.comp_snoc j e e').symm

/-- Discs with two positive ends do not depend on the names of the cylinders. -/
theorem Compactness.isDoubleDisc_relabel_iff
    (hV : ∀ i, V'.map (j i) = V.map i ∧ V'.action (j i) = V.action i) {k : ℕ} {b : Fin k → ℝ}
    {b' : ℝ} {c e' : ι} {e : Fin k → ι} {u : ℂ → Phase} :
    IsDoubleDisc K p T L R V' b b' (j c) (fun i => j (e i)) (j e') u ↔
      IsDoubleDisc K p T L R V b b' c e e' u := by
  rw [IsDoubleDisc, IsDoubleDisc, snoc_map, isEndDisc_relabel_iff hV]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => ⟨(hV _).2 ▸ h.action_neg, fun i hi => (hV _).2 ▸ h.action_pos i hi, h.right, h.left⟩,
      fun h => ⟨(hV _).2.symm ▸ h.action_neg, fun i hi => (hV _).2.symm ▸ h.action_pos i hi,
        h.right, h.left⟩⟩

/-- A kind of discs of a setting with two positive ends remains one when the cylinders get other
names. -/
theorem DiscKind.IsRealisedDouble.relabel {X Y : Type} {𝒟 : DiscKind (X × X) Y}
    {second : 𝒟.Disc → ℝ} {back : HalfMap → HalfMap} {F : ι → S.FramedChord} {flip : ι → ι}
    {x : X → ι} {y : Y → ι} (h : 𝒟.IsRealisedDouble second back T L R V F flip x y)
    (hj : Function.Injective j)
    (hV : ∀ i, V'.map (j i) = V.map i ∧ V'.action (j i) = V.action i) {F' : ι' → S.FramedChord}
    (hF : ∀ i, F' (j i) = F i) {flip' : ι' → ι'} (hf : ∀ i, flip' (j i) = j (flip i)) :
    𝒟.IsRealisedDouble second back T L R V' F' flip' (fun a => j (x a)) fun b => j (y b) where
  injective := ⟨hj.comp h.injective.1, hj.comp h.injective.2⟩
  action_pos := ⟨fun a => (hV _).2 ▸ h.action_pos.1 a, fun b => (hV _).2 ▸ h.action_pos.2 b⟩
  hasScalings := h.hasScalings
  back_move := h.back_move
  top_ne := h.top_ne
  exists_isDoubleDisc D := by
    obtain ⟨u, hu, h1, h2⟩ := h.exists_isDoubleDisc D
    refine ⟨u, hu, ?_, ?_⟩
    · rw [hf]
      exact (isDoubleDisc_relabel_iff hV).2 h1
    · simp only [hf, snoc_map, hF]
      exact h2
  exists_disc hu := h.exists_disc ((isDoubleDisc_relabel_iff hV).1 (hf _ ▸ hu))

end KnotContact

end
