import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Structure.Bound
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Structure.PowerRoots

/-!
# The quotient of a generated bialgebra by the central part of the group

When a family and its group generate a bialgebra, the central part of the group is central.  In
a quotient sending it to one an element of its span becomes the counit of the element.

## Main statements

* `SkewFamily.commute_of_mem_centralPart`: centrality.
* `SkewFamily.map_eq_counit_of_mem_groupSpan`: the central part becomes scalar.
-/

noncomputable section

namespace GarsideBaxter.FiniteGeneration.Pointed.SkewFamily

variable {k A Γ ι : Type*} [Field k] [Ring A] [Bialgebra k A] [CommGroup Γ]
  (F : SkewFamily k A Γ ι)

/-- If the family generates, the central part of the group is central. -/
theorem commute_of_mem_centralPart (hgen : F.generatedSpan = ⊤) {a : Γ} (ha : a ∈ F.centralPart)
    (y : A) : Commute (F.group a) y := by
  have hy : y ∈ F.generatedSpan := hgen ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨u, b⟩, rfl⟩ := hy
    exact F.commute_lift_of_mem_centralPart (F.group_mem_groupSpan ha) u b
  | zero => exact Commute.zero_right _
  | add y z _ _ hy hz => exact hy.add_right hz
  | smul r y _ hy => exact hy.smul_right r

variable {Q : Type*} [Ring Q] [Algebra k Q] (π : A →ₐ[k] Q)

/-- A map sending the central part of the group to one sends its span to the counit. -/
theorem map_eq_counit_of_mem_groupSpan (hπ : ∀ a ∈ F.centralPart, π (F.group a) = 1) {y : A}
    (hy : y ∈ F.groupSpan F.centralPart) :
    π y = algebraMap k Q (Coalgebra.counit y) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    rw [hπ a ha, (F.isGroupLikeElem a).counit_eq_one, map_one]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [hy, Algebra.smul_def]

end GarsideBaxter.FiniteGeneration.Pointed.SkewFamily

end
