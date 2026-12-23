/-
The resolution of a folded closed braid word.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.DataExist
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.ClosedBraids
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.PlaitDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.WordClass
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Words

/-!
# Folded closed braid words

The symplectic Khovanov cohomology of a braid word is the Floer cohomology of two submanifolds over
more points, one of them with a resolution of all crossings.

## Main results

* `SymplecticKhovanov.exists_foldedWord`
-/

open Set Function EmbeddedKahler SeidelSmith Braid
open FurtherTheory.SymplecticKhovanov SymplecticKhovanov.ArcWord
open scoped Matrix.Norms.Frobenius
open HeegaardFloer (CoherentOrientation)

noncomputable section

namespace SymplecticKhovanov

section Radius

variable {m N : ℕ} {K : GradedSubmanifold m} {L : (Fin N → Bool) → GradedSubmanifold m}
  {V : Set (PlaneSpace (Slice m) N)} {θ : PlaneSpace (Slice m) N → ℝ} {r : ℝ}

/-- The parts over the edges of the cube are resolutions at one distance. -/
theorem IsResolution.exists_radius {E : (Fin N → Bool) → Fin N → GradedSubmanifold m}
    (h : IsResolution (fibre m fun l => (symmetricPoints m l : ℂ)) (fibreVolume m) K.carrier
      K.grading (fun S => (L S).carrier) (fun S => (L S).grading) V θ r)
    (he : ∀ S k, HasResolution (E S k) (fun t => L (update S k (t 0))) (edgeSet r V S k)) :
    ∃ ρ, IsResolution (fibre m fun l => (symmetricPoints m l : ℂ)) (fibreVolume m) K.carrier
        K.grading (fun S => (L S).carrier) (fun S => (L S).grading) V θ ρ ∧
      ∀ S k, ∃ θ', IsResolution (fibre m fun l => (symmetricPoints m l : ℂ)) (fibreVolume m)
        (E S k).carrier (E S k).grading (fun t => (L (update S k (t 0))).carrier)
        (fun t => (L (update S k (t 0))).grading) (edgeSet ρ V S k) θ' ρ := by
  choose _ θ' r' he using he
  obtain ⟨b, hb⟩ := (finite_range fun p : (Fin N → Bool) × Fin N => r' p.1 p.2).bddAbove
  refine ⟨max r b, h.mono (le_max_left _ _), fun S k => ⟨θ' S k, ?_⟩⟩
  rw [h.edgeSet_eq (le_max_left r b)]
  exact (he S k).mono ((hb ⟨(S, k), rfl⟩).trans (le_max_right _ _))

end Radius

variable (F : Type) [Field F] {n : ℕ}

/-- **The resolution of a folded closed braid word.**  The word has data whose Floer cohomology is
that of `B` and `K`.  The submanifold `K` has a resolution with the parts `L S` over the vertices of
the cube and `E S k` over its edges, and these and `B` are made of small arcs and one crossing. -/
theorem exists_foldedWord (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool)) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (B K : GradedSubmanifold m)
      (L : (Fin w.length → Bool) → GradedSubmanifold m)
      (E : (Fin w.length → Bool) → Fin w.length → GradedSubmanifold m) (V : _) (θ : _) (r : ℝ),
      IsResolution (fibre m fun l => (symmetricPoints m l : ℂ)) (fibreVolume m) K.carrier
        K.grading (fun S => (L S).carrier) (fun S => (L S).grading) V θ r ∧ HasEvenFunction V ∧
      (∀ S k, ∃ θ', IsResolution (fibre m fun l => (symmetricPoints m l : ℂ)) (fibreVolume m)
        (E S k).carrier (E S k).grading (fun t => (L (update S k (t 0))).carrier)
        (fun t => (L (update S k (t 0))).grading) (edgeSet r V S k) θ' r) ∧
      m = (upper (nest n 0) w).length ∧
      B.toClass hm = ((plaitCalculus F).arcs (upper (nest (n - 1) 1) w) arcPlait).1 ∧
      (∀ S, (L S).toClass hm =
        ((plaitCalculus F).arcs (lower (nest (n - 1) 1) (resolve w S)) arcPlait).1) ∧
      (∀ S k, (E S k).toClass hm = ((plaitCalculus F).arcs (lower [] ((resolve w S).drop (k + 1)))
        ((plaitCalculus F).twist (2 * n - (w.get k).1) (w.get k).2 ((plaitCalculus F).arcs
          (nest (n - (w.get k).1) n ++ lower (nest (n - 1) 1) ((resolve w S).take k))
            arcPlait))).1) ∧
      ∃ D : InvariantData n (BraidGroup.mk n (FreeGroup.mk w)),
        ∀ (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) k,
        Module.Finite F (D.floer.cohomologyOver F o (k + n)) ∧
        Module.finrank F (D.floer.cohomologyOver F o (k + n)) =
          rankClass F (B.toClass hm) (K.toClass hm) k := by
  obtain ⟨D, hD⟩ := exists_invariantData hn (strictMono_symmetricPoints n) (sum_symmetricPoints n)
    (BraidGroup.mk n (FreeGroup.mk w))
  obtain ⟨A, B, hA, hAB, hrank⟩ := exists_carries_of_data hn D hD
  obtain ⟨s, hs⟩ := exists_toClass_of_isNested hn (exists_isNested le_rfl).choose_spec hA
  have hplait : IsPlait ((A.shift s).toClass hn) := .nested hn hA
  obtain ⟨m, K, L, V, θ, r, hres, hev, hK, hL, hE⟩ :=
    exists_isResolution_word hn (by omega) hplait w
  choose E hE hE' using hE
  obtain ⟨r, hres, hE⟩ := hres.exists_radius hE
  have hm : 1 ≤ m := hn.trans hK.le
  let P := plaitCalculus F
  let X : {X // IsPlait X} := ⟨(A.shift s).toClass hn, hplait⟩
  have harcs (u : List ℕ) (X : {X // IsPlait X}) : (P.arcs u X).1 = u.foldr cupClass X.1 := by
    induction u with
    | nil => rfl
    | cons i u ih => exact congrArg (cupClass i) ih
  have hX (u : List ℕ) : P.arcs u X = P.arcs (u ++ nest (n - 1) 1) arcPlait := Subtype.ext (by
    rw [harcs, harcs, List.foldr_append]
    exact congrArg (fun X => u.foldr cupClass X) hs)
  have hLX S : (L S).toClass hm = (P.arcs (lower (nest (n - 1) 1) (resolve w S)) arcPlait).1 := by
    have h1 := (hL S).steps_eq F hn hplait
    rw [P.steps_inl] at h1
    rw [← List.nil_append (nest (n - 1) 1), lower_append, ← hX]
    exact (congrArg Subtype.val h1).symm
  have hEX S k : (E S k).toClass hm = (P.arcs (lower [] ((resolve w S).drop (k + 1)))
      (P.twist (2 * n - (w.get k).1) (w.get k).2 (P.arcs (nest (n - (w.get k).1) n ++
        lower (nest (n - 1) 1) ((resolve w S).take k)) arcPlait))).1 := by
    have h1 := (hE' S k).steps_eq F hn hplait
    have h2 (Y : {X // IsPlait X}) : P.steps (letter (w.get k) none) Y =
        P.twist (2 * n - (w.get k).1) (w.get k).2 (P.arcs (nest (n - (w.get k).1) n) Y) :=
      congrArg (P.twist _ _) (P.steps_inl _ Y)
    rw [P.steps_append, P.steps_append, P.steps_inl, P.steps_inl, h2] at h1
    rw [← List.nil_append (nest (n - 1) 1), lower_append, ← List.append_assoc, ← hX,
      show P.arcs (_ ++ _) X = _ from List.foldr_append]
    exact (congrArg Subtype.val h1).symm
  have hsize (S : (closureDiagram w).State) : m = (upper (nest (n - 1) 1) w).length + 1 := by
    have h1 : m = P.size _ := congrArg sizeClass (hLX S)
    rw [h1, P.size_arcs, length_lower, length_upper, length_upper, map_fst_resolve, add_comm]
    rfl
  replace hsize := hsize fun _ => false
  obtain ⟨m', hm', T, hT⟩ := exists_toClass_eq (P.arcs (upper (nest (n - 1) 1) w) arcPlait).1
  obtain rfl : m' = m := by
    have h1 : m' = P.size _ := congrArg sizeClass hT
    rw [h1, P.size_arcs, hsize, add_comm]
    rfl
  refine ⟨m', hm, T, K, L, E, V, θ, r, hres, hev, hE, ?_, hT, hLX, hEX, D, fun o k => ?_⟩
  · rw [hsize, length_upper, length_upper, length_nest, length_nest]
    omega
  refine ⟨(hrank F o k).1, (hrank F o k).2.symm.trans ?_⟩
  have h1 := (sameMarked_shift hn A B s).sameFloer hn hn contDiff_id (mapsTo_id _) F
  rw [← sub_self (n : ℤ)] at h1
  have h2 : P.pairing X (P.twists w X) = P.pairing _ _ :=
    P.pairing_twists rfl (show n ≤ 2 * n by omega)
  rw [hX, ← upper_append, List.nil_append, hK.steps_eq F hn hplait] at h2
  have h3 : P.pairing X (P.twists w X) = rankClass F (A.toClass hn) (B.toClass hn) := by
    rw [← h1.rankClass_eq hn hn, ← (hAB.shift s).twists_eq F hn hplait]
    rfl
  rw [← h3, h2, hT]
  rfl

end SymplecticKhovanov
