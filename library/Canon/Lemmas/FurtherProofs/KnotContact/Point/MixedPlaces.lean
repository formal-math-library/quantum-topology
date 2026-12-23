/-
Where strips between neighbouring mixed chords of a thin knot lie.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.LinkCopies
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.RoomStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Reversed

/-!
# Places of mixed strips

A strip between chords that join the centre and the places of one strand in neighbouring slices has
its boundary over the centre and near the room between the two slices.  For chords from the knot
this follows from the case of chords to the knot, as the strip may be read backwards.

## Main result

* `KnotContact.Thin.IsSliced.eventually_isOver_strip`
-/

open Filter Set Topology
open scoped ComplexConjugate

noncomputable section

namespace KnotContact

/-- A chord has its ends over a set if it has them there backwards. -/
private theorem LinkChord.isOver_of_reverse {K : SpaceKnot} {p : Space} {U : Set Space}
    {c : LinkChord K p} (h : c.reverse.IsOver U) : c.IsOver U :=
  ⟨congrArg Prod.fst c.finish_reverse ▸ h.2, h.1⟩

/-- The boundary of a disc lies over a set if it does backwards. -/
private theorem LinkDisc.isOver_of_reverse {K : SpaceKnot} {p : Space} {U : Set Space}
    {J : Phase → Phase →L[ℝ] Phase} {D : LinkDisc K p J} {hD : D.IsDifferentialShape}
    (h : (D.reverse hD).IsOver U) : D.IsOver U where
  top := LinkChord.isOver_of_reverse h.top
  chord i := i.rev_rev ▸ LinkChord.isOver_of_reverse (h.chord i.rev)
  boundary s hs := by
    have h1 : (D.toFun (-conj ((-s : ℝ) : ℂ))).1 ∈ U :=
      h.boundary (-s) fun i h2 => hs i.rev (neg_injective h2)
    simpa using h1

namespace Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- **The boundaries of strips between neighbouring mixed chords** lie over the centre and near the
room between the two slices, on one strand, for structures near the quadric.  The knot `K` may be
the thin knot `K₀` with another parametrisation. -/
theorem IsSliced.eventually_isOver_strip (hm : 0 < m) (h : IsSliced m ρ r z)
    (hρ : ∀ i j, ρ.SameCycle i j) (hr : ∀ i, IsWave m (r i))
    (hz : ∀ i j t, Real.sin (2 * m * t) = 0 → z i t + z j (t + Real.pi) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K₀ : SpaceKnot, IsKnot r z ε K₀ → ∀ K : SpaceKnot,
      conormalCone K = conormalCone K₀ →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ l, IsCylindrical (J l)) →
      ∀ᶠ l in atTop, ∀ D : LinkDisc K 0 (J l), D.IsDifferentialShape → D.arity = 1 →
        ∀ (i : Fin n) (θ θ' : ℝ), |θ' - θ| = Real.pi / (2 * m) →
        (D.top.IsToKnot ∧ D.top.finish.1 = point r z ε i θ ∧
            ∀ j, (D.chord j).IsToKnot ∧ (D.chord j).finish.1 = point r z ε i θ') ∨
          (D.top.IsFromKnot ∧ D.top.start.1 = point r z ε i θ ∧
            ∀ j, (D.chord j).IsFromKnot ∧ (D.chord j).start.1 = point r z ε i θ') →
        D.IsOver ({0} ∪ point r z ε i '' Ioo (min θ θ' - δ) (max θ θ' + δ)) := by
  filter_upwards [h.eventually_strip_mem hm hρ hr hz hδ] with ε hε K₀ hK₀ K hK J hJ hJc
  -- Chords to the knot.
  have key {J : ℕ → Phase → Phase →L[ℝ] Phase} (hJ : StructureTendsto 3 J modelStructure)
      (hJc : ∀ l, IsCylindrical (J l)) : ∀ᶠ l in atTop, ∀ D : LinkDisc K 0 (J l),
        D.IsDifferentialShape → D.arity = 1 → ∀ (i : Fin n) (θ θ' : ℝ),
        |θ' - θ| = Real.pi / (2 * m) → D.top.IsToKnot → D.top.finish.1 = point r z ε i θ →
        (∀ j, (D.chord j).IsToKnot ∧ (D.chord j).finish.1 = point r z ε i θ') →
        D.IsOver ({0} ∪ point r z ε i '' Ioo (min θ θ' - δ) (max θ θ' + δ)) := by
    filter_upwards [hε K₀ hK₀ J hJ hJc] with l hl D hD hk i θ θ' hθ hb hb' ha
    rw [← hK] at hl
    have hd := D.isDisc
    obtain ⟨k, x, _, s, u, b, a, _, _, _, _, _, _, _, _⟩ := D
    obtain rfl : k = 1 := hk
    obtain rfl : s = fun _ => false := funext hD
    obtain ⟨x, rfl⟩ : ∃ t, x = fun _ => t := ⟨x 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
    obtain ⟨a, rfl⟩ : ∃ c, a = fun _ => c := ⟨a 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
    refine ⟨⟨.inl hb.1.1, .inr ⟨θ, ⟨?_, ?_⟩, hb'.symm⟩⟩, fun j =>
      ⟨.inl (ha j).1.1.1, .inr ⟨θ', ⟨?_, ?_⟩, (ha j).2.symm⟩⟩, fun y hy =>
      hl x u (.ofLinkChord b) (.ofLinkChord a) hd hb.1.1 (ha 0).1.1.1 i θ θ' hb'.symm
        (ha 0).2.symm hθ y (hy 0)⟩
    all_goals grind
  have hJ' := hJ.reverse
  rw [modelStructure, reverseStructure_quadricStructure] at hJ'
  filter_upwards [key hJ hJc, key hJ' fun l => (hJc l).reverse] with l h1 h2 D hD hk i θ θ' hθ
  rintro (⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩)
  · exact h1 D hD hk i θ θ' hθ h3 h4 h5
  · exact LinkDisc.isOver_of_reverse <| h2 (D.reverse hD) (fun j => hD j.rev) hk i θ θ' hθ
      h3.reverse ((congrArg Prod.fst D.top.finish_reverse).trans h4) fun j =>
        ⟨(h5 j.rev).1.reverse,
          (congrArg Prod.fst (D.chord j.rev).finish_reverse).trans (h5 j.rev).2⟩

end Thin

end KnotContact

end
