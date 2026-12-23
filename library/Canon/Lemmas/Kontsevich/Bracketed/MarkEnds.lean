/-
Marks on the top line and on the bottom line of a q-tangle diagram.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GlueJoin
import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder
import Canon.Lemmas.Kontsevich.Bracketed.MarkLevels

/-!
# Marks on the top line and on the bottom line

When every string of a q-tangle diagram begins on the top line, marks there are chords to the strand
`*` above the value of the diagram. When every string ends on the bottom line, marks there are
chords to `*` below this value.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.markValue_top`: the value of marks on the top line.
* `FiniteTypeFoundations.QTangleDecomposition.markValue_bottom`: the value of marks on the bottom
  line.
-/

open StrandChord StrandChord.Diagram Jacobi Jacobi.Forest

noncomputable section

namespace FiniteTypeFoundations

/-- The chord between two strands is the edge between them. -/
theorem chordsToJacobi_of_chord {R : Type*} {X : Type} [CommRing R] [DecidableEq X]
    (closed : X → Bool) {a b : X} (h : a ≠ b) :
    chordsToJacobi R closed (ChordAlgebra.of R X (chord a b)) =
      TangleSpace.of R (skeletonKinds closed) (SmallDiagram.strandChord a b) := by
  let key : Fin 2 → X × ℕ := ![(a, 0), (b, 0)]
  have hkey : Function.Injective key := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [key, eq_comm]
  have hT : Raw.IsValid ({s((a, 0), (b, 0))} : Finset (Sym2 (X × ℕ))) :=
    Raw.isValid_singleton fun e => h (Prod.mk.inj e).1
  have hiso := chordTangle_ofRaw_iso (τ := Equiv.swap (0 : Fin 2) 1) (Equiv.swap_apply_self _ _)
    (by decide) hkey hT (by
      intro i
      fin_cases i <;> simp [key, Sym2.eq_swap]) (by
      intro z hz
      rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]) (skeletonKinds closed)
  rw [chordsToJacobi_of, chord_eq_ofRaw h, TangleSpace.of_iso hiso]
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := SmallDiagram.strandChord a b)
    (E := placedTangle key (Equiv.swap (0 : Fin 2) 1) _ _) (Equiv.equivOfIsEmpty Empty (Fin 0))
    (Equiv.refl (Fin 2)) ?_ ?_)
  · rintro (⟨v, _⟩ | i)
    · exact v.elim
    · rfl
  · intro x
    refine SiteKind.SameLegs.of_eq _ ?_
    have hl : sortByHeight key x =
        (if x = a then [(0 : Fin 2)] else []) ++ (if x = b then [1] else []) := by
      refine eq_of_increasing (pairwise_sortByHeight hkey x) ?_ fun i => ?_
      · rcases eq_or_ne x a with rfl | ha
        · simp [h]
        · rcases eq_or_ne x b with rfl | hb <;> simp [*]
      · rw [mem_sortByHeight]
        fin_cases i <;> simp [key, eq_comm]
    exact hl.trans (List.map_id _).symm

/-- The Jacobi diagram of a chord diagram on the strings, with the strand `*` without end points
beside it. -/
theorem chordsToJacobi_glue_inl {R : Type*} [CommRing R] {m : ℕ} (a : ChordAlgebra R (Fin m)) :
    chordsToJacobi R (fun _ => false) (ChordAlgebra.glue R
        (fun x : Fin m => ((Sum.inl x : Fin m ⊕ Unit), 0)) (fun _ => false) a) =
      emb R m (chordsToJacobi R (fun _ => false) a) := by
  refine chordsToJacobi_glue (closed := fun _ : Fin m ⊕ Unit => false)
    (fun x y h => Sum.inl_injective (Prod.mk.inj h).1) (isJoining_inlPieces m) ?_ ?_ R a
  · rintro (x | x) y hy
    · exact congrArg Sum.inl (List.mem_singleton.mp hy)
    · cases hy
  · rintro (x | x)
    · exact ⟨[x], SiteKind.SameLegs.of_eq _ rfl, List.pairwise_singleton _ _⟩
    · exact ⟨[], SiteKind.SameLegs.of_eq _ rfl, .nil⟩

namespace QTangleDecomposition

variable {K : Type*} [CommRing K] {m : ℕ} {D : QTangleDecomposition (Fin m)}

/-- The chord from a short strand directed downwards to `*` gives the chord from its string to
`*`. -/
theorem starGlue_chord {s : D.Strand} (hu : D.isUp s.1 = false) :
    D.starGlue (.of K _ (chord (.inl s) (.inr ()))) = strutClass K m (D.piece s).1 := by
  have hp := starPlace_injective D.piece_injective (f := fun _ : Unit => 0) fun _ _ _ => rfl
  refine (congrArg (chordsToJacobi K fun _ => false) (ChordAlgebra.glue_of_chord hp
    (r := D.starTurn) (i := .inl s) (j := .inr ()) Sum.inl_ne_inr ?_)).trans
      (chordsToJacobi_of_chord _ Sum.inl_ne_inr)
  simp [starTurn, hu]

/-- The chord from a short strand to `*` has its end points on these two. -/
theorem chord_mem_supportedOn (s : D.Strand) :
    ChordAlgebra.of K _ (chord (.inl s) (.inr ())) ∈
      ChordAlgebra.supportedOn K {t : D.Strand ⊕ Unit | t = .inl s ∨ t = .inr ()} := by
  refine ChordAlgebra.of_mem_supportedOn fun a ha => ?_
  rw [count_chord Sum.inl_ne_inr] at ha
  by_contra h
  exact ha (if_neg h)

/-- Chords to `*` from the first short strands of the strings, above a chord diagram, stay above
it. -/
theorem starGlue_starChords_mul {e : Fin m → D.Strand} (h0 : ∀ x, D.piece (e x) = (x, 0))
    (hu : ∀ x, D.isUp (e x).1 = false) (w : FreeAlgebra K (Fin m))
    (y : ChordAlgebra K (D.Strand ⊕ Unit)) :
    D.starGlue (starChords K D.Strand ()
        (FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (e x)) w) * y) =
      TangleSpace.stack K (starKinds m) (starKinds_free m) (Jacobi.Forest.top K m w)
        (D.starGlue y) := by
  have hp := starPlace_injective D.piece_injective (f := fun _ : Unit => 0) fun _ _ _ => rfl
  rw [← topEnd_apply]
  induction w using FreeAlgebra.induction generalizing y with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, map_smul,
      Module.algebraMap_end_apply]
  | grade1 x =>
    rw [FreeAlgebra.lift_ι_apply, starChords, FreeAlgebra.lift_ι_apply, topEnd,
      FreeAlgebra.lift_ι_apply, ← congrArg (strutClass K m) (congrArg Prod.fst (h0 x)),
      ← starGlue_chord (hu x)]
    refine (congrArg (chordsToJacobi K fun _ => false) (ChordAlgebra.glue_mul_of_first_turned hp
      (r := D.starTurn) ?_ (chord_mem_supportedOn (e x)) y)).trans (chordsToJacobi_mul K _ _ _)
    rintro _ (rfl | rfl)
    · refine ⟨by simp [starTurn, hu], ?_⟩
      rintro (s | s) hs h
      · have h1 : (D.piece s).1 = x := (Sum.inl_injective h).trans (congrArg Prod.fst (h0 x))
        have h2 : (D.piece s).2 ≠ 0 := fun h2 =>
          hs (congrArg Sum.inl (D.piece_injective ((Prod.ext h1 h2).trans (h0 x).symm)))
        change (D.piece (e x)).2 < (D.piece s).2
        rw [h0]
        exact Nat.pos_of_ne_zero h2
      · cases h
    · refine ⟨rfl, ?_⟩
      rintro (s | s) hs h
      · cases h
      · exact absurd rfl hs
  | mul a b ha hb =>
    rw [map_mul (FreeAlgebra.lift K _), map_mul (starChords K _ _), map_mul (topEnd K m), mul_assoc,
      ha, hb, Module.End.mul_apply]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, add_mul, map_add, ha, hb, LinearMap.add_apply]

/-- Chords to `*` from the last short strands of the strings, below a chord diagram, stay below
it. -/
theorem starGlue_mul_starChords {e : Fin m → D.Strand} (h0 : ∀ x, (D.piece (e x)).1 = x)
    (hlast : ∀ s, (D.piece s).2 ≤ (D.piece (e (D.piece s).1)).2)
    (hu : ∀ x, D.isUp (e x).1 = false) (w : FreeAlgebra K (Fin m))
    (y : ChordAlgebra K (D.Strand ⊕ Unit)) :
    D.starGlue (y * starChords K D.Strand ()
        (FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (e x)) w)) =
      TangleSpace.stack K (starKinds m) (starKinds_free m) (D.starGlue y)
        (Jacobi.Forest.top K m w) := by
  have hp := starPlace_injective D.piece_injective (f := fun _ : Unit => 0) fun _ _ _ => rfl
  induction w using FreeAlgebra.induction generalizing y with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, top_one, TangleSpace.stack_empty_right]
  | grade1 x =>
    rw [FreeAlgebra.lift_ι_apply, starChords, FreeAlgebra.lift_ι_apply, top_ι,
      ← congrArg (strutClass K m) (h0 x), ← starGlue_chord (hu x)]
    refine (congrArg (chordsToJacobi K fun _ => false) (ChordAlgebra.glue_mul_of_last_turned hp
      (r := D.starTurn) ?_ y (chord_mem_supportedOn (e x)))).trans (chordsToJacobi_mul K _ _ _)
    rintro _ (rfl | rfl)
    · refine ⟨by simp [starTurn, hu], ?_⟩
      rintro (s | s) hs h
      · have h1 : (D.piece s).1 = x := (Sum.inl_injective h).trans (h0 x)
        have h2 := hlast s
        rw [h1] at h2
        refine lt_of_le_of_ne h2 fun h2 => hs (congrArg Sum.inl (D.piece_injective ?_))
        exact Prod.ext (h1.trans (h0 x).symm) h2
      · cases h
    · refine ⟨rfl, ?_⟩
      rintro (s | s) hs h
      · cases h
      · exact absurd rfl hs
  | mul a b ha hb =>
    rw [map_mul (FreeAlgebra.lift K _), map_mul (starChords K _ _), ← mul_assoc, hb, ha, top_mul,
      TangleSpace.stack_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, mul_add, map_add, ha, hb, map_add]

variable [Algebra ℚ K]

/-- The values of all levels, put together beside `*`. -/
theorem starGlue_coeff_starLevels (Φ : CompletedChordAlgebra K (Fin 3)) (d : ℕ) :
    D.starGlue (PowerSeries.coeff d (D.starLevels Φ)) =
      emb K m ((completedChordsToJacobi K (fun _ : Fin m => false) (D.compositeValue Φ)).1 d) := by
  have hp := starPlace_injective D.piece_injective (f := fun _ : Unit => 0) fun _ _ _ => rfl
  rw [starLevels, coe_pull_inl, PowerSeries.coeff_map, completedChordsToJacobi_apply,
    compositeValue, CompletedChordAlgebra.component_glue, ← chordsToJacobi_glue_inl]
  exact congrArg (chordsToJacobi K fun _ => false) ((ChordAlgebra.glue_relabel Sum.inl_injective hp
    D.starTurn _).trans (ChordAlgebra.glue_glue K D.piece_injective
      (fun x y h => Sum.inl_injective (Prod.mk.inj h).1) _ (fun _ => false)
      (hp.comp Sum.inl_injective) (fun _ => rfl)
      (fun s t h hlt => Or.inr ⟨Sum.inl_injective h, hlt⟩)
      (fun _ => (Bool.xor_false _).symm) _).symm)

/-- The value of marks on the top line, when the string `x` enters the picture there at the place
`r x`, directed downwards. -/
theorem markValue_top {Φ : CompletedChordAlgebra K (Fin 3)} {r : Fin m → ℕ}
    (h : ∀ x, (D.walk x).head? = some (0, r x)) (hu : ∀ x, D.isUp (0, r x) = false)
    (u : PowerSeries (FreeAlgebra K (Fin m))) (d : ℕ) :
    D.markValue Φ (PowerSeries.map (FreeAlgebra.lift K fun x : Fin m =>
        D.letter K 0 (r x)).toRingHom u) d =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        TangleSpace.stack K (starKinds m) (starKinds_free m)
          (Jacobi.Forest.top K m (PowerSeries.coeff p.1 u))
          (emb K m ((completedChordsToJacobi K (fun _ : Fin m => false)
            (D.compositeValue Φ)).1 p.2)) := by
  have hm : ∀ x, (0, r x) ∈ D.walk x := fun x => List.mem_of_mem_head? (h x)
  let e : Fin m → D.Strand := fun x => ⟨(0, r x), (D.walk_nodup x).2 _ (hm x)⟩
  have h0 : ∀ x, D.piece (e x) = (x, 0) := fun x => by
    have hx : D.componentOf (e x) = x := (D.componentOf_eq_iff _ _).mpr (hm x)
    refine Prod.ext hx ?_
    obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp (h x)
    change (D.walk (D.componentOf (e x))).idxOf (0, r x) = 0
    rw [hx, hl, List.idxOf_cons_self]
  have he : (fun x => D.letter K 0 (r x)) = fun x => FreeAlgebra.ι K (e x) :=
    funext fun x => dif_pos (e x).2
  rw [he, markValue, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← starGlue_coeff_starLevels]
  exact starGlue_starChords_mul h0 hu _ _

/-- The value of marks on the bottom line, when the string `x` leaves the picture there at the
place `r x`, directed downwards. -/
theorem markValue_bottom {Φ : CompletedChordAlgebra K (Fin 3)} {r : Fin m → ℕ}
    (h : ∀ x, (D.walk x).getLast? = some (D.levels.length, r x))
    (hu : ∀ x, D.isUp (D.levels.length, r x) = false)
    (u : PowerSeries (FreeAlgebra K (Fin m))) (d : ℕ) :
    D.markValue Φ (PowerSeries.map (FreeAlgebra.lift K fun x : Fin m =>
        D.letter K D.levels.length (r x)).toRingHom u) d =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        TangleSpace.stack K (starKinds m) (starKinds_free m)
          (emb K m ((completedChordsToJacobi K (fun _ : Fin m => false)
            (D.compositeValue Φ)).1 p.2)) (Jacobi.Forest.top K m (PowerSeries.coeff p.1 u)) := by
  have hm : ∀ x, (D.levels.length, r x) ∈ D.walk x := fun x => List.mem_of_mem_getLast? (h x)
  let e : Fin m → D.Strand := fun x => ⟨(D.levels.length, r x), (D.walk_nodup x).2 _ (hm x)⟩
  have h0 : ∀ x, (D.piece (e x)).1 = x := fun x => (D.componentOf_eq_iff _ _).mpr (hm x)
  have hinj : Function.Injective e := fun x y hxy => by rw [← h0 x, hxy, h0]
  have hlast : ∀ s, (D.piece s).2 ≤ (D.piece (e (D.piece s).1)).2 := by
    intro s
    set x := (D.piece s).1 with hx
    have hs : s.1 ∈ D.walk x := (D.componentOf_eq_iff _ _).mp rfl
    change (D.walk x).idxOf s.1 ≤ (D.walk (D.piece (e x)).1).idxOf (e x).1
    rw [h0]
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp (h x)
    have hn := (D.walk_nodup x).1
    have hlt := List.idxOf_lt_length_of_mem hs
    rw [hl] at hlt hn ⊢
    rw [List.idxOf_append_of_notMem (fun h => List.disjoint_of_nodup_append hn h
      List.mem_cons_self), List.idxOf_cons_self]
    rw [List.length_append] at hlt
    simpa using Nat.le_of_lt_succ hlt
  have he : (fun x => D.letter K D.levels.length (r x)) = fun x => FreeAlgebra.ι K (e x) :=
    funext fun x => dif_pos (e x).2
  have hcomm : Commute (D.starLevels Φ) (PowerSeries.map (starChords K D.Strand ()).toRingHom
      (PowerSeries.map (FreeAlgebra.lift K fun x => FreeAlgebra.ι K (e x)).toRingHom u)) := by
    rw [starLevels_eq_prod]
    exact semiconjBy_prod_ofFn (g := fun _ => PowerSeries.map (starChords K D.Strand ()).toRingHom
      (PowerSeries.map (FreeAlgebra.lift K fun x => FreeAlgebra.ι K (e x)).toRingHom u))
      fun k => D.commute_starLevel Φ k hinj (fun _ => k.2.ne') u
  rw [he, markValue]
  change D.starGlue (PowerSeries.coeff d (PowerSeries.map (starChords K D.Strand ()).toRingHom _ *
    _)) = _
  rw [← hcomm.eq, PowerSeries.coeff_mul, map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← starGlue_coeff_starLevels]
  exact starGlue_mul_starChords h0 hlast hu _ _

end QTangleDecomposition

end FiniteTypeFoundations

end
