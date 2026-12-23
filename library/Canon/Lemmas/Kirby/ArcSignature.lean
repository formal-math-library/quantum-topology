/-
The framing of an open arc does not count in the signature, whichever boundary the arc ends on.
-/
import Canon.Kirby.HandlebodySignature
import Canon.Lemmas.Kirby.IdentityCharges
import Canon.Lemmas.Kirby.SignatureBoundary

/-!
# Curled arcs at one boundary

The 2-handlebody of a single arc with both ends on the same boundary has no second homology, so a
curl on the arc does not count: the signature is zero.

## Main results

* `AdditionalLemmas.HandlebodySignature.signature_curledBottomArc`
* `AdditionalLemmas.HandlebodySignature.signature_curledTopArc`
-/

noncomputable section

namespace AdditionalLemmas.HandlebodySignature

open Kirby Kirby.KirbyDiagram Kirby.HandlebodyCat

/-- If all charges of the closed components have value zero, the signature is zero. -/
theorem signature_eq_zero_of_charges {a b : ℕ} (D : KirbyDiagram a b)
    (h : ∀ N G, charges (outerProduct N) D (columns (a := a) fun _ _ => 0)
      (columns (a := b) fun _ _ => 0) G → G = 0) : D.signature = 0 := by
  rw [signature_eq_of_exists_iff D (0 : LinearMap.BilinForm ℝ ℝ) ⊥ fun N P => ?_]
  · exact sub_eq_zero.2 (congrArg (fun B => (posIndex B ⊥ : ℤ)) (by ext; simp))
  constructor
  · rintro ⟨G, hG, hP⟩
    obtain rfl := h N G hG
    exact ⟨0, fun _ => rfl, by convert hP; ext; rfl⟩
  · rintro ⟨z, -, hP⟩
    exact ⟨0, (charges_iff_exists _ _ _ _).2 ⟨0, fun _ => Submodule.zero_mem _,
      congrArg columns (funext fun _ => (map_zero _).symm),
      congrArg columns (funext fun _ => (map_zero _).symm), by ext; simp⟩,
      by convert hP; ext; rfl⟩

/-- An arc with both ends on the source, curled once, has signature zero. -/
theorem signature_curledBottomArc (p : Bool) :
    signature (ofDiagram (g := 1) (h := 0)
      (((bundleKink p 1).tensor (KirbyDiagram.id 1)).comp cap)) = 0 := by
  rw [signature_ofTangle (D := (idDiagram 1).comp
    ((((bundleKink p 1).tensor (KirbyDiagram.id 1)).comp cap).comp (idDiagram 0))) rfl]
  refine signature_eq_zero_of_charges _ fun N G => ?_
  rw [show (columns fun (_ : Fin N) (_ : Fin (2 * 1)) => (0 : ℝ)) = [0, 0] by simp [columns]; rfl]
  rintro ⟨Z, _, _, rfl, h, _, _, _, rfl, ⟨_, _, _, rfl, ⟨P, Q, P', Q', _, _, e, rfl, rfl, hk, -, -,
    rfl⟩, -, -, rfl⟩, -, -, rfl⟩
  obtain ⟨a, ea, rfl, rfl⟩ := (charges_idDiagram_one _ _ _ _).1 h
  obtain ⟨hP, -, rfl⟩ := (charges_bundleKink _ p 1 _ _ _).1 hk
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hP
  simp only [List.cons.injEq, List.cons_append] at e ea
  obtain rfl : q = 0 := e.1.symm.trans ea.1.symm
  simp

/-- An arc with both ends on the target, curled once, has signature zero. -/
theorem signature_curledTopArc (p : Bool) :
    signature (ofDiagram (g := 0) (h := 1)
      (cup.comp ((bundleKink p 1).tensor (KirbyDiagram.id 1)))) = 0 := by
  rw [signature_ofTangle (D := (idDiagram 0).comp
    ((cup.comp ((bundleKink p 1).tensor (KirbyDiagram.id 1))).comp (idDiagram 1))) rfl]
  refine signature_eq_zero_of_charges _ fun N G => ?_
  rw [show (columns fun (_ : Fin N) (_ : Fin (2 * 1)) => (0 : ℝ)) = [0, 0] by simp [columns]; rfl]
  rintro ⟨_, _, _, rfl, ⟨-, -, rfl⟩, Z, _, _, rfl, ⟨_, _, _, rfl, ⟨-, -, rfl⟩, P, Q, P', Q', _, _, -,
    e, rfl, hk, -, -, rfl⟩, h⟩
  obtain ⟨a, rfl, ea, rfl⟩ := (charges_idDiagram_one _ _ _ _).1 h
  obtain ⟨hP, rfl, rfl⟩ := (charges_bundleKink _ p 1 _ _ _).1 hk
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hP
  simp only [List.cons.injEq, List.cons_append] at e ea
  obtain rfl : q = 0 := e.1.symm.trans ea.1.symm
  simp

end AdditionalLemmas.HandlebodySignature

end
