/-
Two sums over all ways to lift the legs of a Jacobi diagram, and the linear maps they define.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Lift
import Canon.Published2.JacobiCabling.Cabling

/-!
# Lifting legs to other sites

For a partial map from new sites to the sites of a Jacobi diagram, the sum of lifts
`SkeinStructure.LoopExpansion.liftSum` is `Published2.JacobiCabling.liftSum`, for every diagram.
The linear map `SkeinStructure.LoopExpansion.liftSites`, which is defined when every old site is an
interval or a colour without link relations, is then `Published2.JacobiCabling.cabling`.

## Main statements

* `Published2.Links.JacobiCabling.liftDiagram_eq`: the lifted diagrams agree.
* `Published2.Links.JacobiCabling.liftSum_eq`: the sums of lifts agree.
* `Published2.Links.JacobiCabling.liftSites_eq`: the linear maps agree.
-/

noncomputable section

namespace Published2.Links.JacobiCabling

open _root_.Jacobi SkeinStructure.LoopExpansion

variable {S T : Type}

/-- A map sends every leg to a site over its own site in one sense exactly when it does in the
other. -/
theorem isSiteLift_iff {f : T → Option S} {D : TangleDiagram S} {g : D.L → T} :
    IsSiteLift f D g ↔ ∀ l, l ∈ Published2.JacobiCabling.legsUnder D f (g l) := by
  constructor
  · intro h l
    obtain ⟨s, hs⟩ := D.legs_cover l
    rw [Published2.JacobiCabling.legsUnder, h s l hs]
    exact hs
  · intro h s l hl
    have h1 := h l
    rw [Published2.JacobiCabling.legsUnder] at h1
    cases hf : f (g l) with
    | none =>
      rw [hf] at h1
      exact absurd h1 List.not_mem_nil
    | some s' =>
      rw [hf] at h1
      by_contra hne
      exact D.legs_disjoint s' s (fun e => hne (congrArg some e)) h1 hl

variable [DecidableEq T]

/-- The diagram with its legs lifted by `g` is the same in both senses. -/
theorem liftDiagram_eq (f : T → Option S) (D : TangleDiagram S) (g : D.L → T)
    (h : IsSiteLift f D g) :
    liftDiagram f D g h = Published2.JacobiCabling.lifting D f g (isSiteLift_iff.1 h) :=
  rfl

variable (R : Type*) [CommRing R] [Fintype T]

/-- The two sums of all lifts of a diagram are equal. -/
theorem liftSum_eq (ν : T → SiteKind) (f : T → Option S) (D : TangleDiagram S) :
    liftSum R ν f D = Published2.JacobiCabling.liftSum R ν f D := by
  rw [liftSum, Published2.JacobiCabling.liftSum, ← Fintype.sum_subtype_add_sum_subtype
    fun g : D.L → T => ∀ l, l ∈ Published2.JacobiCabling.legsUnder D f (g l)]
  exact (congrArg₂ (· + ·) (Finset.sum_congr rfl fun g _ => dif_pos (isSiteLift_iff.2 g.2))
    (Finset.sum_eq_zero fun g _ => dif_neg (mt isSiteLift_iff.1 g.2))).trans (add_zero _)

/-- The two linear maps that lift the legs are equal. -/
theorem liftSites_eq [DecidableEq S] {κ : S → SiteKind} {ν : T → SiteKind} {f : T → Option S}
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (hf : ∀ t s, f t = some s → ν t = κ s) :
    liftSites R κ ν f hκ hf = Published2.JacobiCabling.cabling R f hf :=
  TangleSpace.hom_ext fun D => (liftSites_of R hκ hf D).trans
    ((liftSum_eq R ν f D).trans (TangleSpace.lift_of _ _ _ _ _ _ D).symm)

end Published2.Links.JacobiCabling
