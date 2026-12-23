/-
The closed walk around an inner edge of a system of tetrahedra.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteUnion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells
import Mathlib.Data.List.Iterate
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Walks around an edge

The tetrahedra around an edge that is not on the rim follow each other: one leaves a tetrahedron by
the second of its two faces at the edge and enters the next. Every walk comes back to its first
face, and it enters no tetrahedron twice when the tetrahedra are embedded.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.cellFace`: the faces of a singular tetrahedron.
* `FurtherTheorems.GeneralisedOrbifolds.IsWalk`: tetrahedra that follow each other around an edge.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isWalk`: the closed walk around an edge.
-/

open Function Set DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}

/-- The face of a singular tetrahedron opposite the vertex `j`. -/
def cellFace (c : C(stdSimplex ℝ (Fin 4), W)) (j : Fin 4) (w : stdSimplex ℝ (Fin 3)) : W :=
  c (stdSimplex.map j.succAbove w)

/-- The tetrahedra of a system are distinct. -/
theorem injective_cell : Injective T.cell := fun t t' h => by
  have hc : ∀ i, (centre : stdSimplex ℝ (Fin 4)) i ≠ 0 := fun i => by
    show (1 / 4 : ℝ) ≠ 0
    norm_num
  rcases T.cell_injective t t' centre centre (by simp [hc]) (by rw [h]) with h | ⟨j, -, -, hj, -⟩
  exacts [h.1, absurd hj (hc j)]

/-- **A walk around an edge** through the tetrahedra in `L`, one after the other. It begins at the
face `g`, whose vertex off the edge has the place `k`, and ends at `g'`, where this is the last. -/
def IsWalk (g' : stdSimplex ℝ (Fin 3) → W) :
    List C(stdSimplex ℝ (Fin 4), W) → (stdSimplex ℝ (Fin 3) → W) → Fin 3 → Prop
  | [], g, k => g = g' ∧ k = 2
  | c :: L, g, k => ∃ (l m : Fin 4) (k' : Fin 3), l.succAbove k = m ∧ m.succAbove k' = l ∧
      cellFace c l = g ∧ IsWalk g' L (cellFace c m) k'

theorem cellFace_cellCentre (c : C(stdSimplex ℝ (Fin 4), W)) (l : Fin 4) {K : Finset (Fin 3)}
    (hK : K.Nonempty) :
    cellFace c l (cellCentre K) = c (cellCentre (K.map (Fin.succAboveEmb l))) := by
  rw [← map_cellCentre _ hK]
  rfl

/-- The middle of the edge that two faces of a tetrahedron have in common. -/
theorem cellFace_middle (c : C(stdSimplex ℝ (Fin 4), W)) {l m : Fin 4} {k : Fin 3}
    (h : l.succAbove k = m) : cellFace c l (cellCentre {k}ᶜ) = c (cellCentre {l, m}ᶜ) := by
  have hne : ∀ k : Fin 3, ({k}ᶜ : Finset (Fin 3)).Nonempty := by decide
  rw [cellFace_cellCentre c l (hne k)]
  congr 2
  revert h
  revert l m k
  decide

/-- All faces of a walk have the edge in common. -/
theorem IsWalk.middle_eq {g' : stdSimplex ℝ (Fin 3) → W} {L : List C(stdSimplex ℝ (Fin 4), W)} :
    ∀ {g : stdSimplex ℝ (Fin 3) → W} {k : Fin 3}, IsWalk g' L g k →
      g (cellCentre {k}ᶜ) = g' (cellCentre {2}ᶜ) := by
  induction L with
  | nil =>
    rintro g k ⟨rfl, rfl⟩
    rfl
  | cons c L ih =>
    rintro g k ⟨l, m, k', hm, hl, rfl, hw⟩
    rw [← ih hw, cellFace_middle c hm, cellFace_middle c hl, Finset.pair_comm]

/-- **The tetrahedra around an edge off the rim** follow each other in a closed walk. -/
theorem exists_isWalk (hB : IsClosed B) (hinj : ∀ t, Injective (T.cell t))
    (a : Fin T.card × Fin 4) (ha : faceMapping T a (cellCentre {2}ᶜ) ∉ B) :
    ∃ (m : Fin 4) (k : Fin 3) (L : List C(stdSimplex ℝ (Fin 4), W)), a.2.succAbove 2 = m ∧
      m.succAbove k = a.2 ∧ (T.cell a.1 :: L).Nodup ∧ (∀ c ∈ L, c ∈ range T.cell) ∧
        IsWalk (faceMapping T a) L (cellFace (T.cell a.1) m) k := by
  classical
  set P := faceMapping T a (cellCentre {2}ᶜ) with hP
  -- the faces at the edge, with the place of the vertex off the edge
  let X := {s : (Fin T.card × Fin 4) × Fin 3 // faceMapping T s.1 (cellCentre {s.2}ᶜ) = P}
  let tet : X → Fin T.card := fun s => s.1.1.1
  let enter : X → Fin 4 := fun s => s.1.1.2
  let leave : X → Fin 4 := fun s => (enter s).succAbove s.1.2
  have hmid : ∀ s : X, T.cell (tet s) (cellCentre {enter s, leave s}ᶜ) = P := fun s => by
    rw [← cellFace_middle (T.cell (tet s)) (l := enter s) (m := leave s) rfl]
    exact s.2
  have hstep : ∀ s : X, ∃ s' : X, T.mate (tet s, leave s) = some s'.1.1 ∧
      (leave s).succAbove s'.1.2 = enter s := fun s => by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := enter s) (y := leave s)
      (Fin.succAbove_ne _ _).symm
    have hk' : faceMapping T (tet s, leave s) (cellCentre {k}ᶜ) = P := by
      rw [← hmid s, Finset.pair_comm]
      exact cellFace_middle (T.cell (tet s)) hk
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 fun h =>
      ha (hk' ▸ T.free_face_mem hB h (cellCentre {k}ᶜ))
    exact ⟨⟨(b, k), (T.cell_face _ _ hb _).symm.trans hk'⟩, hb, hk⟩
  choose next hmate hplace using hstep
  have hnext : Injective next := fun s r e => by
    have e₁ := T.mate_symm _ _ (hmate s)
    rw [e] at e₁
    have e₂ := Option.some.inj (e₁.symm.trans (T.mate_symm _ _ (hmate r)))
    obtain ⟨h₁, h₂ : leave s = leave r⟩ := Prod.ext_iff.1 e₂
    have h₃ : enter s = enter r := by rw [← hplace s, ← hplace r, h₂, e]
    refine Subtype.ext (Prod.ext (Prod.ext h₁ h₃) (Fin.succAbove_right_injective (p := enter s) ?_))
    exact h₂.trans (by rw [h₃])
  -- no walk enters a tetrahedron again from the other side
  let Rev : X → X → Prop := fun s s' => tet s = tet s' ∧ leave s = enter s' ∧ leave s' = enter s
  have hrev : ∀ d s, ¬Rev s (next^[d] s) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro s h
      match d with
      | 0 => exact Fin.succAbove_ne _ _ h.2.1
      | 1 => exact T.mate_ne _ ((hmate s).trans (congrArg some (Prod.ext h.1.symm h.2.1.symm)))
      | d + 2 =>
        refine ih d (by omega) (next s) ?_
        rw [iterate_succ_apply', iterate_succ_apply] at h
        obtain ⟨h₁, h₂, h₃⟩ := h
        generalize next^[d] (next s) = r at h₁ h₂ h₃ ⊢
        have e : (tet s, leave s) = (next r).1.1 := Prod.ext h₁ h₂
        obtain ⟨t₀, t₁⟩ := Prod.ext_iff.1 (Option.some.inj ((hmate s).symm.trans
          ((congrArg T.mate e).trans (T.mate_symm _ _ (hmate r)))))
        have t₂ : (next s).1.2 = (next r).1.2 :=
          Fin.succAbove_right_injective (p := leave s) ((hplace s).trans (h₂ ▸ h₃.symm))
        refine ⟨t₀, ?_, t₁.symm⟩
        show (enter (next s)).succAbove (next s).1.2 = enter r
        rw [show enter (next s) = leave r from t₁, t₂, hplace r]
  have hsame : ∀ s s' : X, tet s = tet s' → s = s' ∨ Rev s s' := fun s s' h => by
    have hne : ∀ l m : Fin 4, ({l, m}ᶜ : Finset (Fin 4)).Nonempty := by decide
    have e := compl_injective (cellCentre_injective (hne _ _) (hne _ _)
      (hinj (tet s) ((hmid s).trans (h ▸ hmid s').symm)))
    have key : ∀ (l l' : Fin 4) (k k' : Fin 3),
        ({l, l.succAbove k} : Finset (Fin 4)) = {l', l'.succAbove k'} →
          l = l' ∧ k = k' ∨ l.succAbove k = l' ∧ l'.succAbove k' = l := by decide
    rcases key _ _ _ _ e with ⟨h₁, h₂⟩ | h'
    exacts [Or.inl (Subtype.ext (Prod.ext (Prod.ext h h₁) h₂)), Or.inr ⟨h, h'⟩]
  let s₀ : X := ⟨(a, 2), rfl⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (minimalPeriod_pos_of_mem_periodicPts (hnext.mem_periodicPts s₀)).ne'
  have hwalk : ∀ j s, next^[j] s = s₀ → IsWalk (faceMapping T a)
      ((List.iterate next s j).map fun s => T.cell (tet s)) (faceMapping T s.1.1) s.1.2 := by
    intro j
    induction j with
    | zero =>
      rintro s rfl
      exact ⟨rfl, rfl⟩
    | succ j ih =>
      intro s hs
      refine ⟨enter s, leave s, (next s).1.2, rfl, hplace s, rfl, ?_⟩
      rw [show cellFace (T.cell (tet s)) (leave s) = faceMapping T (next s).1.1 from
        funext fun w => T.cell_face _ _ (hmate s) w]
      exact ih (next s) hs
  refine ⟨leave s₀, (next s₀).1.2, (List.iterate next (next s₀) n).map fun s => T.cell (tet s),
    rfl, hplace s₀, ?_, fun c hc => ?_, ?_⟩
  · show ((List.iterate next s₀ (n + 1)).map fun s => T.cell (tet s)).Nodup
    rw [← List.range_map_iterate, List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    suffices key : ∀ i j, i ≤ j → j < n + 1 → T.cell (tet (next^[i] s₀)) =
        T.cell (tet (next^[j] s₀)) → i = j from fun i hi j hj e => by
      rw [List.mem_range] at hi hj
      exact (le_total i j).elim (fun h => key i j h hj e) fun h => (key j i h hi e.symm).symm
    intro i j hij hj e
    rcases hsame _ _ (injective_cell e) with h | h
    · exact iterate_injOn_Iio_minimalPeriod (f := next) (x := s₀)
        (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hij
      rw [iterate_add_apply] at h
      exact absurd h (hrev d _)
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hc
    exact mem_range_self _
  · rw [show cellFace (T.cell a.1) (leave s₀) = faceMapping T (next s₀).1.1 from
      funext fun w => T.cell_face _ _ (hmate s₀) w]
    refine hwalk n (next s₀) ?_
    rw [← iterate_succ_apply, ← hn]
    exact iterate_minimalPeriod

end FurtherTheorems.GeneralisedOrbifolds

end
