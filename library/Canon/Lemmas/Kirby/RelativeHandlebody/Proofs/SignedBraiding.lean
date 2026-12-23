import Canon.Lemmas.Kirby.ArcSignature
import Canon.Lemmas.Kirby.TradeCalculus
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.Functor

/-!
# The braiding of cobordisms with signatures

## Main results

* `Kirby.HandlebodyCat.signature_braiding_hom`: the crossing of two bundles of handles has signature
  zero.
* `Kirby.signedBoundaryFunctor_map_eq_braiding_iff`: the braiding of cobordisms with signatures is
  the braiding of cobordisms with the signature zero.
-/

open CategoryTheory MonoidalCategory

namespace Kirby

open HandlebodyCat KirbyDiagram KirbyTangleCat

/-- Charges pass the identity diagram with value zero. -/
theorem KirbyDiagram.eq_zero_of_charges_idDiagram {V S : Type*} [AddCommGroup V] [AddCommGroup S]
    (β : V →+ V →+ S) {g : ℕ} {X Y : List V} {s : S} (h : charges β (idDiagram g) X Y s) :
    s = 0 := by
  induction g generalizing X Y s with
  | zero => exact h.2.2
  | succ g ih =>
    obtain ⟨_, X', _, Y', _, s', -, -, rfl, h, h'⟩ := h
    obtain ⟨-, -, -, rfl⟩ := (charges_idDiagram_one β X' Y' s').1
      ⟨[], X', [], Y', 0, s', rfl, rfl, (zero_add _).symm, ⟨rfl, rfl, rfl⟩, h'⟩
    rw [ih h, add_zero]

/-- The crossing of two bundles of handles has signature zero. -/
theorem HandlebodyCat.signature_braiding_hom (X Y : HandlebodyCat) :
    signature (β_ X Y).hom = 0 := by
  have hD : tangle (β_ X Y).hom = homMk ((idDiagram (X.genus + Y.genus)).comp
      ((strands (Nat.mul_add 2 X.genus Y.genus)).comp ((crossing (2 * X.genus) (2 * Y.genus)).comp
        (strands (Nat.mul_add 2 Y.genus X.genus).symm)))) := by
    simp only [homMk_comp, homMk_strands]
    rfl
  rw [signature_ofTangle hD]
  refine AdditionalLemmas.HandlebodySignature.signature_eq_zero_of_charges _ fun N G h => ?_
  obtain ⟨Z, s, s', rfl, h, h'⟩ := h
  rw [charges_strands_comp, charges_comp_strands] at h'
  obtain ⟨u, v, -, -, -, hv, rfl⟩ := h'
  have h₀ : ∀ x ∈ u, x = 0 := fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hv ▸ List.mem_append_right v hx)
    rfl
  rw [eq_zero_of_charges_idDiagram _ h, List.sum_eq_zero h₀, map_zero]
  simp

/-- **The braiding of cobordisms with signatures** is the pair of the braiding of cobordisms and the
integer zero: a 2-handlebody represents it if and only if its front boundary is the braiding of
cobordisms and its signature is zero. -/
theorem signedBoundaryFunctor_map_eq_braiding_iff {X Y : HandlebodyCat} (W : X ⊗ Y ⟶ Y ⊗ X) :
    signedBoundaryFunctor.map W = (signedCobordismBraided.braiding (signedBoundaryFunctor.obj X)
        (signedBoundaryFunctor.obj Y)).hom ↔
      boundaryFunctor.map W = (β_ (boundaryFunctor.obj X) (boundaryFunctor.obj Y)).hom ∧
        signature W = 0 := by
  rw [← signature_braiding_hom X Y]
  refine (signedBoundaryFunctor_map_eq_iff W (β_ X Y).hom).trans
    (and_congr_left' ((boundaryFunctor_map_eq_iff W (β_ X Y).hom).symm.trans ?_))
  exact Iff.of_eq (congrArg (boundaryFunctor.map W = ·) (tangleCobordism_map_braiding X Y))

end Kirby
