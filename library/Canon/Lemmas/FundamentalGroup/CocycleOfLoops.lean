/-
The cocycle of a multiplicative function on the loops at one point.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# The cocycle of a function on loops

A function on the loops of a set at one point that is multiplicative and invariant under
homotopies inside the set is, when every point of the set can be joined to this point inside it,
the restriction of a cocycle on the paths of the set.

## Main result

* `VanKampen.exists_isCocycleOn_of_loops`: the statement above.
-/

open Set

namespace VanKampen

variable {E : Type*} [TopologicalSpace E] {H : Type*} [Group H]

/-- A multiplicative homotopy invariant function on the loops of `X` at `o` is the restriction
of a cocycle on the paths inside `X`, if every point of `X` is joined to `o` inside `X`. -/
theorem exists_isCocycleOn_of_loops {X : Set E} {o : E} (ho : o ∈ X)
    (hj : ∀ x ∈ X, JoinedIn X o x) (F : Path o o → H)
    (hmul : ∀ q r : Path o o, (∀ t, q t ∈ X) → (∀ t, r t ∈ X) → F (q.trans r) = F q * F r)
    (hhom : ∀ (q r : Path o o) (hq : ∀ t, q t ∈ X) (hr : ∀ t, r t ∈ X),
      (q.subtypeMk hq).Homotopic (r.subtypeMk hr) → F q = F r) :
    ∃ Φ : ∀ a b : E, Path a b → H, IsCocycleOn X Φ ∧
      ∀ q : Path o o, (∀ t, q t ∈ X) → Φ _ _ q = F q := by
  classical
  have hex : ∀ x : E, x ∈ X → ∃ c : Path o x,
      (∀ t, c t ∈ X) ∧ ∀ h : x = o, c = (Path.refl o).cast rfl h := by
    intro x hx
    by_cases h : x = o
    · exact ⟨(Path.refl o).cast rfl h, fun _ => ho, fun _ => rfl⟩
    · exact ⟨(hj x hx).somePath, (hj x hx).somePath_mem, fun h' => absurd h' h⟩
  choose c hc hco using hex
  let Φ : ∀ a b : E, Path a b → H := fun a b p => if h : a ∈ X ∧ b ∈ X then
    F ((c a h.1).trans (p.trans (c b h.2).symm)) else 1
  have hΦ : ∀ {a b : E} (p : Path a b), (∀ t, p t ∈ X) → ∀ (ha : a ∈ X) (hb : b ∈ X),
      Φ _ _ p = F ((c a ha).trans (p.trans (c b hb).symm)) :=
    fun p _ ha hb => dif_pos ⟨ha, hb⟩
  have hmem : ∀ {a b : E} (p : Path a b), (∀ t, p t ∈ X) → ∀ (ha : a ∈ X) (hb : b ∈ X) t,
      ((c a ha).trans (p.trans (c b hb).symm)) t ∈ X := fun p hp ha hb =>
    Path.trans_mem (hc _ ha) (Path.trans_mem hp (Path.symm_mem (hc _ hb)))
  refine ⟨Φ, ⟨fun {a b d} p q hp hq => ?_, fun {a b} p q hp hq h => ?_⟩, fun q hq => ?_⟩
  · have ha : a ∈ X := by simpa using hp 0
    have hb : b ∈ X := by simpa using hp 1
    have hd : d ∈ X := by simpa using hq 1
    rw [hΦ _ (Path.trans_mem hp hq) ha hd, hΦ p hp ha hb, hΦ q hq hb hd,
      ← hmul _ _ (hmem p hp ha hb) (hmem q hq hb hd)]
    refine hhom _ _ (hmem _ (Path.trans_mem hp hq) ha hd)
      (Path.trans_mem (hmem p hp ha hb) (hmem q hq hb hd)) ?_
    exact Path.Homotopic.of_forall_eq
      (p' := ((c a ha).subtypeMk (hc a ha)).trans (((p.subtypeMk hp).trans (q.subtypeMk hq)).trans
        ((c d hd).subtypeMk (hc d hd)).symm))
      (q' := (((c a ha).subtypeMk (hc a ha)).trans ((p.subtypeMk hp).trans
        ((c b hb).subtypeMk (hc b hb)).symm)).trans (((c b hb).subtypeMk (hc b hb)).trans
          ((q.subtypeMk hq).trans ((c d hd).subtypeMk (hc d hd)).symm)))
      (fun t => Subtype.ext (by simp [Path.trans_apply]; split_ifs <;> rfl))
      (fun t => Subtype.ext (by simp [Path.trans_apply]; split_ifs <;> rfl))
      (Path.Homotopic.conj_trans _ _ _ _ _)
  · have ha : a ∈ X := by simpa using hp 0
    have hb : b ∈ X := by simpa using hp 1
    rw [hΦ p hp ha hb, hΦ q hq ha hb]
    refine hhom _ _ (hmem p hp ha hb) (hmem q hq ha hb) ?_
    exact Path.Homotopic.of_forall_eq
      (p' := ((c a ha).subtypeMk (hc a ha)).trans ((p.subtypeMk hp).trans
        ((c b hb).subtypeMk (hc b hb)).symm))
      (q' := ((c a ha).subtypeMk (hc a ha)).trans ((q.subtypeMk hq).trans
        ((c b hb).subtypeMk (hc b hb)).symm))
      (fun t => Subtype.ext (by simp [Path.trans_apply]; split_ifs <;> rfl))
      (fun t => Subtype.ext (by simp [Path.trans_apply]; split_ifs <;> rfl))
      ((Path.Homotopic.refl _).hcomp (h.hcomp (Path.Homotopic.refl _)))
  · rw [hΦ q hq ho ho, hco o ho rfl]
    refine hhom _ _ (Path.trans_mem (fun _ => ho) (Path.trans_mem hq fun _ => ho)) hq ?_
    exact Path.Homotopic.of_forall_eq
      (p' := (Path.refl (⟨o, ho⟩ : X)).trans
        ((q.subtypeMk hq).trans (Path.refl (⟨o, ho⟩ : X)).symm))
      (q' := q.subtypeMk hq)
      (fun t => Subtype.ext (by
        change ((Path.refl o).trans (q.trans (Path.refl o).symm)) t = _
        simp [Path.trans_apply]; split_ifs <;> rfl)) (fun t => rfl)
      (Path.Homotopic.refl_conj _)

end VanKampen
