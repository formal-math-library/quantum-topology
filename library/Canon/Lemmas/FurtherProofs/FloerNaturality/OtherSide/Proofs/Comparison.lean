/-
Functors of steps compared by isomorphisms.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.Functor

/-!
# Functors of steps compared by isomorphisms

When the values of two functors of steps at every side are isomorphic, in a way that the steps
respect, the loops of the one are trivial if those of the other are.

## Main results

* `FurtherProofs.FloerNaturality.isSimpleOff_of_iso`: loops at a side.
* `FurtherProofs.FloerNaturality.isSimpleOffLower_of_iso`: loops off a copy of the lower part.
-/

open CategoryTheory FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S S' : SideFunctor X C}
  {P : BasedSide X → Prop} {K : Set X.carrier}

section

variable (η : ∀ U, S.obj U ≅ S'.obj U)
  (hc : ∀ {U V} (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' U.carrier = V.carrier),
      S.carry d hd h ≪≫ η V = η U ≪≫ S'.carry d hd h)
  (hb : ∀ {U V} {ψ : OpenPartialHomeomorph X.carrier E3} {φ : S.obj U ≅ S.obj V},
    IsBendIn ψ U.carrier V.carrier → S.IsBend ψ φ →
      ∃ φ', S'.IsBend ψ φ' ∧ φ ≪≫ η V = η U ≪≫ φ')
include hc hb

/-- Composites of steps correspond. -/
theorem exists_isCompositeOff_of_iso {U V : BasedSide X} {φ : S.obj U ≅ S.obj V}
    (hφ : S.IsCompositeOff P K φ) :
    ∃ φ', S'.IsCompositeOff P K φ' ∧ φ ≪≫ η V = η U ≪≫ φ' := by
  induction hφ with
  | refl U hU => exact ⟨_, .refl U hU, by simp⟩
  | carry d hd hU hV h hK => exact ⟨_, .carry d hd hU hV h hK, hc d hd h⟩
  | bend hU hV hψ hw hK hφ =>
    obtain ⟨φ', hφ', h⟩ := hb hψ hφ
    exact ⟨φ', .bend hU hV hψ hw hK hφ', h⟩
  | @symm U V φ _ ih =>
    obtain ⟨φ', hφ', h⟩ := ih
    refine ⟨φ'.symm, hφ'.symm, Iso.ext ((Iso.inv_comp_eq φ).2 ?_)⟩
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.eq_comp_inv]
    exact (congrArg Iso.hom h).symm
  | @trans U V W φ ψ _ _ ih ih' =>
    obtain ⟨φ', hφ', h⟩ := ih
    obtain ⟨ψ', hψ', h'⟩ := ih'
    refine ⟨φ' ≪≫ ψ', hφ'.trans hψ', ?_⟩
    rw [Iso.trans_assoc, h', ← Iso.trans_assoc, h, Iso.trans_assoc]

/-- **Loops are trivial** when the corresponding ones are. -/
theorem isSimpleOff_of_iso {U : BasedSide X} (h : S'.IsSimpleOff P K U) : S.IsSimpleOff P K U :=
  fun φ hφ => by
    obtain ⟨φ', hφ', e⟩ := exists_isCompositeOff_of_iso η hc hb hφ
    rw [h φ' hφ', Iso.trans_refl] at e
    rw [← Iso.trans_refl φ, ← Iso.self_symm_id (η U), ← Iso.trans_assoc, e]

/-- Loops off a parallel copy of the lower part of a splitting are trivial when the corresponding
ones are. -/
theorem isSimpleOffLower_of_iso (h : IsSimpleOffLower S') : IsSimpleOffLower S :=
  fun _ _ _ _ hf ha hs haw hfw hle hU =>
    isSimpleOff_of_iso η hc hb (h hf ha hs haw hfw hle hU)

end

end FurtherProofs.FloerNaturality
