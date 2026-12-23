import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Joined
import Canon.Published2.Concordance

/-!
# Members joined by a family and concordance

The proofs on the cobordism category call two members of a class of families joined when a family
over the interval takes them as its values at the ends.  The families over smooth manifolds are a
presheaf, and two members are joined exactly if they are concordant elements of it.

## Main results

* `Published2.Links.Concordance.isJoined_iff`
-/

open CategoryTheory Opposite CobordismProgram.Submanifolds CobordismProgram.Delooping Set

open scoped unitInterval

noncomputable section

namespace Published2.Links.Concordance

variable {M : Type} (G : FamilyClass M)

/-- The presheaf of the families over smooth manifolds. -/
def families : Concordance.Baseᵒᵖ ⥤ Type where
  obj X := {w : X.unop.obj.M → M // G.IsMember w}
  map φ := ↾fun w => ⟨w.1 ∘ φ.unop.1, G.comp w.2 ⟨φ.unop.1, φ.unop.2.continuous⟩⟩

/-- **Joined members are concordant.**  For all members of every class of families and for every
nonempty manifold, for instance a point: a family over the interval joins the members exactly if
both are families over the manifold, as constant functions, and these are concordant. -/
theorem isJoined_iff (X : Concordance.Base) [Nonempty X.obj.M] (μ ν : M) : IsJoined G μ ν ↔
    ∃ (hμ : G.IsMember fun _ : X.obj.M => μ) (hν : G.IsMember fun _ : X.obj.M => ν),
      Concordance.IsConcordant (families G) (X := X) ⟨_, hμ⟩ ⟨_, hν⟩ := by
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩
    let r : C(X.obj.M × ℝ, I) := ⟨fun p => projIcc 0 1 zero_le_one (2 * p.2 - 1 / 2), by fun_prop⟩
    refine ⟨G.comp hw (.const _ 0), G.comp hw (.const _ 1), ⟨w ∘ r, G.comp hw r⟩,
      ⟨⟨{p | p.2 < 1 / 4}, isOpen_lt continuous_snd continuous_const⟩, fun p (hp : p.2 ≤ 0) => ?_,
        Subtype.ext (funext fun p => congrArg w (projIcc_of_le_left zero_le_one ?_))⟩,
      ⟨{p | 3 / 4 < p.2}, isOpen_lt continuous_const continuous_snd⟩, fun p (hp : 1 ≤ p.2) => ?_,
        Subtype.ext (funext fun p => congrArg w (projIcc_of_right_le zero_le_one ?_))⟩
    · exact show p.2 < 1 / 4 by linarith
    · exact show 2 * p.1.2 - 1 / 2 ≤ 0 by linarith [show p.1.2 < 1 / 4 from p.2]
    · exact show 3 / 4 < p.2 by linarith
    · exact show 1 ≤ 2 * p.1.2 - 1 / 2 by linarith [show 3 / 4 < p.1.2 from p.2]
  · rintro ⟨hμ, hν, s, ⟨U, hU, h₀⟩, V, hV, h₁⟩
    obtain ⟨x⟩ := ‹Nonempty X.obj.M›
    refine ⟨fun t => s.1 (x, t), G.comp s.2 ⟨fun t : I => (x, (t : ℝ)), by fun_prop⟩, ?_, ?_⟩
    · exact congrFun (congrArg Subtype.val h₀) ⟨(x, 0), hU (show (0 : ℝ) ≤ 0 from le_rfl)⟩
    · exact congrFun (congrArg Subtype.val h₁) ⟨(x, 1), hV (show (1 : ℝ) ≤ 1 from le_rfl)⟩

end Published2.Links.Concordance
