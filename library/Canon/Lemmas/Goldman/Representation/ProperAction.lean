/-
The free and proper action modulo the centre as an action in Mathlib's sense.
-/
import Canon.Goldman.RepresentationSpace
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Free and proper actions on spaces of representations

`Goldman.ActsFreelyProperlyModCenter U` says that `G ⧸ Z(G)` acts on the set `U` of representations
by conjugation, with trivial stabilisers and properly in the sense of Mathlib's `ProperSMul`.

## Main results

* `Goldman.actsFreelyProperlyModCenter_iff`
-/

open Subgroup

namespace Goldman

variable {π G : Type*} [Group π] [Group G] [TopologicalSpace G]

attribute [local instance] homTopology in
/-- **A free and proper action.**  `ActsFreelyProperlyModCenter U` holds exactly when the
conjugations are an action of `G ⧸ Z(G)` on `U` that has trivial stabilisers and is proper. -/
theorem actsFreelyProperlyModCenter_iff (U : Set (π →* G)) :
    ActsFreelyProperlyModCenter U ↔ ∃ _ : MulAction (G ⧸ center G) U,
      (∀ (g : G) (φ : U), ((g : G ⧸ center G) • φ).1 = (MulAut.conj g).toMonoidHom.comp φ.1) ∧
        (∀ φ : U, MulAction.stabilizer (G ⧸ center G) φ = ⊥) ∧ ProperSMul (G ⧸ center G) U := by
  constructor
  · rintro ⟨h, hfree, hproper⟩
    let a : MulAction (G ⧸ center G) U :=
      { smul q φ := ⟨conjModCenter q φ.1, h q φ.1 φ.2⟩
        one_smul φ := Subtype.ext (MonoidHom.ext fun t => by
          change 1 * φ.1 t * 1⁻¹ = φ.1 t
          simp)
        mul_smul q r φ := by
          induction q using QuotientGroup.induction_on with | H g => ?_
          induction r using QuotientGroup.induction_on with | H k => ?_
          refine Subtype.ext (MonoidHom.ext fun t => ?_)
          change g * k * φ.1 t * (g * k)⁻¹ = g * (k * φ.1 t * k⁻¹) * g⁻¹
          group }
    refine ⟨a, fun g φ => rfl, fun φ => (Subgroup.eq_bot_iff_forall _).2 fun q hq => ?_, ?_⟩
    · induction q using QuotientGroup.induction_on with | H g => ?_
      exact (QuotientGroup.eq_one_iff g).2 (hfree g φ.1 φ.2 (congrArg Subtype.val hq))
    · let _ := homTopology π G
      exact ⟨hproper⟩
  · rintro ⟨a, ha, hfree, hproper⟩
    have hc (q : G ⧸ center G) (φ : U) : (q • φ).1 = conjModCenter q φ.1 := by
      induction q using QuotientGroup.induction_on with | H g => exact ha g φ
    refine ⟨fun q φ hφ => hc q ⟨φ, hφ⟩ ▸ (q • (⟨φ, hφ⟩ : U)).2, fun g φ hφ e => ?_, ?_⟩
    · refine (QuotientGroup.eq_one_iff g).1 ((Subgroup.eq_bot_iff_forall _).1 (hfree ⟨φ, hφ⟩) _ ?_)
      exact Subtype.ext ((ha g ⟨φ, hφ⟩).trans e)
    · let _ := homTopology π G
      have e := hproper.isProperMap_smul_pair
      refine (congrArg IsProperMap (funext fun x => ?_)).mp e
      exact Prod.ext (Subtype.ext (hc x.1 x.2)) rfl

end Goldman
