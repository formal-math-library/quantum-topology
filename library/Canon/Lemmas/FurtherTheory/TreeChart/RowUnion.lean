/-
The vertically framed link of drawn links side by side.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.VerticalUnion

/-!
# The link of a row

The vertically framed link of a row of drawn links is the union of their framed links.

## Main results

* `FurtherTheory.TreeChart.tangents_framing_of_isRow`: the framed link of a row.
-/

open Set Knot GlFoam FoamCat Lasagna

noncomputable section

namespace FurtherTheory.TreeChart

/-- Two neighbours in a row are side by side. -/
theorem isPair_of_isRow {n : ℕ} {X : Fin n → DrawnLink} {Y : Fin (n + 1) → DrawnLink}
    (h : IsRow X Y) (i : Fin n) : IsPair (Y i.castSucc) (X i) (Y i.succ) :=
  ⟨(h.2 i).1, (h.2 i).2.1, (h.2 i).2.2.1, (h.2 i).2.2.2⟩

/-- The beginning of a row is a row. -/
theorem isRow_castSucc {n : ℕ} {X : Fin (n + 1) → DrawnLink} {Y : Fin (n + 2) → DrawnLink}
    (h : IsRow X Y) : IsRow (fun i : Fin n => X i.castSucc) fun j => Y j.castSucc :=
  ⟨h.1, fun i => h.2 i.castSucc⟩

/-- The framed link of a row is the union of the framed links in it. -/
theorem tangents_framing_of_isRow : ∀ {n : ℕ} {X : Fin n → DrawnLink} {Y : Fin (n + 1) → DrawnLink}
    (_ : IsRow X Y) {L : Fin n → SphereLink} {M : SphereLink}
    (_ : ∀ i, IsVerticalLink (L i) (X i).link) (_ : IsVerticalLink M (Y (Fin.last n)).link),
    M.tangents = ⋃ i, (L i).tangents ∧ M.framing = ⋃ i, (L i).framing
  | 0, X, Y, h, L, M, hL, hM => by
    have h0 : IsEmpty (Fin (Y (Fin.last 0)).numComponents) := by
      rw [show (Y (Fin.last 0)).numComponents = 0 from h.1]
      infer_instance
    rw [hM.1, hM.2, iUnion_of_empty, iUnion_of_empty]
    exact ⟨eq_empty_of_forall_notMem fun v hv => h0.elim hv.choose,
      eq_empty_of_forall_notMem fun v hv => h0.elim hv.choose⟩
  | n + 1, X, Y, h, L, M, hL, hM => by
    obtain ⟨M', hM'⟩ := exists_isVerticalLink (Y (Fin.last n).castSucc)
    obtain ⟨h1, h2⟩ := (isPair_of_isRow h (Fin.last n)).tangents_framing hM' (hL _) hM
    obtain ⟨h3, h4⟩ := tangents_framing_of_isRow (isRow_castSucc h) (L := fun i => L i.castSucc)
      (fun i => hL _) hM'
    rw [h1, h2, h3, h4]
    have hu : ∀ {α : Type} (s : Fin (n + 1) → Set α),
        (⋃ i : Fin n, s i.castSucc) ∪ s (Fin.last n) = ⋃ i, s i := fun s => by
      ext x
      simp [Fin.exists_fin_succ', or_comm]
    exact ⟨hu fun i => (L i).tangents, hu fun i => (L i).framing⟩

end FurtherTheory.TreeChart

end
