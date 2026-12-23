/-
The two normal forms of a generic triple of flags.
-/
import Canon.Lemmas.FockGoncharov.Atlas.RationalChart
import Canon.Lemmas.Links2.FlagTriangle.Coordinates
import Canon.Published2.FlagTriangle

/-!
# Standard triples of flags

The proofs and the official definitions each have a normal form of the generic triples of flags with
given vertex coordinates.  The matrices are different, but the flags are carried to each other by
exactly one projective transformation.

## Main statements

* `Published2.Links.FlagTriangle.exists_smul_standardFrames`: every generic triple is a translate of
  an official standard triple.
* `Published2.Links.FlagTriangle.existsUnique_smul_standardFrames`: the normal forms agree.
-/

open FockGoncharov hiding standardFrames
open HigherTeichmuller Matrix Published2.FlagTriangle
open scoped MatrixGroups

namespace Published2.Links.FlagTriangle

variable {K : Type*} [Field K] {n : ℕ}

/-- The official standard triples are generic. -/
theorem isGenericTriple_standardFrames (X : ℕ → ℕ → ℕ → Kˣ) :
    IsGenericTriple fun i => (standardFrames (n := n) X i : Flag K (n + 1)) :=
  isGenericTriple_snake _

/-- The vertex functions of an official standard triple are the given coordinates. -/
theorem vertexCoordinate_standardFrames (X : ℕ → ℕ → ℕ → Kˣ) (v : TripleIndex (n + 1)) :
    vertexCoordinate (fun i => (standardFrames (n := n) X i : Flag K (n + 1))) v.1 =
      X (v.1 0 - 1) (v.1 1 - 1) (v.1 2 - 1) := by
  obtain ⟨v, hv⟩ := v
  rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hv
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (hv.2 0)
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (hv.2 1)
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (hv.2 2)
  obtain rfl : v = ![a + 1, b + 1, c + 1] := by
    funext i
    fin_cases i
    exacts [ha, hb, hc]
  have h : a + b + c + 2 = n := by omega
  exact vertexCoordinate_snake (fun a b c => X a c b) h

/-- The vertex functions of a generic triple do not vanish. -/
theorem vertexCoordinate_ne_zero {S : Fin 3 → Flag K n} (hS : IsGenericTriple S)
    (v : TripleIndex n) : vertexCoordinate S v.1 ≠ 0 := by
  obtain ⟨v, hv⟩ := v
  rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hv
  choose g hg using fun i => QuotientGroup.mk_surjective (S i)
  obtain rfl : S = fun i => (g i : Flag K n) := funext fun i => (hg i).symm
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (hv.2 0)
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (hv.2 1)
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (hv.2 2)
  rw [vertexCoordinate_eq_frameVertexRatio g v hv.1 hv.2, ha, hb, hc]
  exact frameVertexRatio_ne_zero ((isGenericFrames_iff g).2 hS) a b c (by omega)

/-- Every generic triple of flags is a translate of an official standard triple. -/
theorem exists_smul_standardFrames {S : Fin 3 → Flag K (n + 1)} (hS : IsGenericTriple S) :
    ∃ (X : ℕ → ℕ → ℕ → Kˣ) (g : ProjGenLinGroup (Fin (n + 1)) K),
      S = fun i => g • (standardFrames (n := n) X i : Flag K (n + 1)) := by
  classical
  set X : ℕ → ℕ → ℕ → Kˣ := fun a b c =>
    if h : ∃ v : TripleIndex (n + 1), v.1 = ![a + 1, b + 1, c + 1] then
      Units.mk0 _ (vertexCoordinate_ne_zero hS h.choose) else 1
  have hX : ∀ v : TripleIndex (n + 1), vertexCoordinate
      (fun i => (standardFrames (n := n) X i : Flag K (n + 1))) v.1 = vertexCoordinate S v.1 := by
    intro v
    have hv : v.1 = ![v.1 0 - 1 + 1, v.1 1 - 1 + 1, v.1 2 - 1 + 1] := by
      have h := (Finset.mem_filter.1 v.2).2
      funext i
      fin_cases i
      exacts [(Nat.succ_pred (h 0)).symm, (Nat.succ_pred (h 1)).symm, (Nat.succ_pred (h 2)).symm]
    have h : ∃ w : TripleIndex (n + 1), w.1 = ![v.1 0 - 1 + 1, v.1 1 - 1 + 1, v.1 2 - 1 + 1] :=
      ⟨v, hv⟩
    rw [vertexCoordinate_standardFrames]
    simp only [X]
    rw [dif_pos h, Units.val_mk0, h.choose_spec, ← hv]
  obtain ⟨g, hg⟩ := exists_smul_eq_of_vertexCoordinate_eq (isGenericTriple_standardFrames X) hS hX
  exact ⟨X, g, funext fun i => (hg i).symm⟩

/-- **Standard triples.** At a point `x` of the torus the frames of the face `f` give the flags of
the official standard triple with the coordinates of this face, up to exactly one projective
transformation. -/
theorem existsUnique_smul_standardFrames {F E : Type*} {x : ChartIndex F E (n + 1) → K}
    (hx : ∀ i, x i ≠ 0) (f : F) {X : ℕ → ℕ → ℕ → Kˣ}
    (hX : ∀ v : TripleIndex (n + 1), X (v.1 0 - 1) (v.1 1 - 1) (v.1 2 - 1) = x (.inl (f, v))) :
    ∃! g : ProjGenLinGroup (Fin (n + 1)) K, ∀ i,
      g • (standardFrames (n := n) X i : Flag K (n + 1)) =
        FockGoncharov.standardFrames hx f i := by
  have hS := isGenericTriple_standardFrames (n := n) X
  obtain ⟨g, hg⟩ := exists_smul_eq_of_vertexCoordinate_eq hS
    ((isGenericFrames_iff _).1 (isGenericFrames_tableFrames _)) fun v =>
      (vertexCoordinate_standardFrames X v).trans ((hX v).trans (vertexCoordinate_tableFrames
        (r := fun a => x (.inl (f, a))) (fun _ => hx _) v).symm)
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have h := projFrame_smul hS g n.succ_pos
  have h' := projFrame_smul hS g' n.succ_pos
  rw [funext hg] at h
  rw [funext hg'] at h'
  exact mul_left_cancel (h'.trans h.symm)

end Published2.Links.FlagTriangle
