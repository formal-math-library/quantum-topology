/-
Counts of discs of links over the common part of two knots.
-/
import Canon.KnotContact.Enhanced
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.LinkCopies

/-!
# Counts of discs of links over the common part of two knots

If two knots agree over a part of space, then the discs of their links over this part are counted
alike.

## Main results

* `KnotContact.IsSignedCount.carry`: a count for one knot gives one for the other.
-/

noncomputable section

namespace KnotContact

variable {U : Set Space} {K K' : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- **Discs of links over the common part of two knots are counted alike.**  A disc of the first
link with the word `v` has the word `g v` in the second one, and its sign changes by `χ v`. -/
theorem IsSignedCount.carry (h : AgreesOver U K K') (h' : AgreesOver U K' K)
    {cap cocap : LinkChord K p → EndOperator} {cap' cocap' : LinkChord K' p → EndOperator}
    {P : LinkDisc K p J → Prop} {P' : LinkDisc K' p J → Prop} (hU : ∀ D, P D → D.IsOver U)
    (hU' : ∀ D, P' D → D.IsOver U) (hP : ∀ D (hD : D.IsOver U), P' (D.carry h hD) ↔ P D)
    {V V' A A' : Type} [AddCommGroup A] [AddCommGroup A'] {W : LinkDisc K p J → V → Prop}
    {W' : LinkDisc K' p J → V' → Prop} {f : V → A} {f' : V' → A'} (φ : A →+ A') (g : V → V')
    (χ : V → ℤˣ) (hW : ∀ D (hD : D.IsOver U), P D → ∀ σ v, D.HasSign cap cocap σ → W D v →
      (D.carry h hD).HasSign cap' cocap' (χ v * σ) ∧ W' (D.carry h hD) (g v) ∧
        f' (g v) = (χ v : ℤ) • φ (f v))
    {x : A} (hx : IsSignedCount cap cocap P W f x) :
    IsSignedCount cap' cocap' P' W' f' (φ x) := by
  obtain ⟨n, D, σ, v, h1, h2, h3, rfl⟩ := hx
  have hO (i) := hU _ (h1 i).1
  have hw (i) := hW _ (hO i) (h1 i).1 _ _ (h1 i).2.1 (h1 i).2.2
  refine ⟨n, fun i => (D i).carry h (hO i), fun i => χ (v i) * σ i, fun i => g (v i),
    fun i => ⟨(hP _ _).2 (h1 i).1, (hw i).1, (hw i).2.1⟩,
    fun i j hij => h2 i j (((D i).isSame_carry h (hO i) (D j) (hO j)).1 hij), fun E hE => ?_, ?_⟩
  · have hE' := E.isOver_carry h' (hU' E hE)
    have hPE := (hP (E.carry h' (hU' E hE)) hE').1 hE
    obtain ⟨i, hi, hσ, hv⟩ := h3 _ hPE
    obtain ⟨h4, h5, -⟩ := hW _ hE' hPE _ _ hσ hv
    exact ⟨i, ((D i).isSame_carry h (hO i) _ hE').2 hi, h4, h5⟩
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, (hw i).2.2, smul_smul]
    congr 1
    push_cast
    rw [mul_right_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end KnotContact

end
