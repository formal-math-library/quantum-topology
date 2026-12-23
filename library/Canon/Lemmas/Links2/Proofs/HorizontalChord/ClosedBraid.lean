/-
The closing of series of horizontal chord diagrams on the strands of a braid.
-/
import Canon.Lemmas.Links2.Proofs.ChordDiagram.ClosingRename
import Canon.Lemmas.Links2.Proofs.HorizontalChord.BraidValue
import Canon.Lemmas.Links2.Proofs.HorizontalChord.Closure
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Trace
import Canon.Published2.ClosedBraid.Closing

/-!
# Closing a series on the strands of a braid

The proofs close a series of horizontal chord diagrams on the strands of a braid to a series of
unframed chord diagrams on a circle, if the strands of the closed braid form one circle.  Between
the braid and the maxima and minima of the closing stand series that move the brackets, made of an
associator.  Officially series of all chord diagrams are closed, to any number of circles, and the
diagrams are framed.

## Main results

* `Published2.Links.HorizontalChord.unframedSeriesEquiv_closingSeries`: the closing of the proofs is
  the official one, followed by the projection to unframed diagrams.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open StrandChord StrandChord.CompletedChordAlgebra Canon.FiniteType
open Canon.HorizontalChordAlgebra (strandMapSeries)
open Canon.FiniteType.StrandBlocks
open Canon.FiniteType.StrandLoop (braidStrand returnStrand ofClosure)
open StrandPlacement (placeSeries)

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- Series of horizontal chord diagrams among the series of all chord diagrams. -/
theorem toCompletedChordAlgebra_eq
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R m)) :
    HorizontalChords.toCompletedChordAlgebra R m (seriesEquiv R m x) = seriesToDiagrams R x := by
  refine GradedCompletion.ext fun d => ?_
  rw [HorizontalChords.toCompletedChordAlgebra, GradedCompletion.component_map, seriesEquiv,
    Completion.component_equiv, component_seriesToDiagrams]
  refine DFunLike.congr_fun (f := (HorizontalChords.toChordAlgebra R m).comp
    (ChordDiagram.horizontalEquiv R m).toAlgHom) (g := toDiagrams R)
    (Canon.HorizontalChordAlgebra.algHom_ext fun i j => ?_) _
  by_cases h : i = j
  · rw [h, Canon.chord_self, map_zero, map_zero]
  · rw [toDiagrams_chord R h]
    exact (congrArg _ (ChordDiagram.horizontalEquiv_chord R h)).trans
      (_root_.ChordDiagram.HorizontalAlgebra.liftFamily_chord _ _ _ _ i j h)

/-- The strands of a closed braid, numbered. -/
abbrev numbering (n : ℕ) : ClosedBraid.Strand n ↪ Fin (n + n) := finSumFinEquiv.toEmbedding

/-- A permutation with one cycle returns to a place after all others. -/
theorem minimalPeriod_inv {π : Equiv.Perm (Fin n)} (hπ : ∀ i j, π.SameCycle i j) (j : Fin n) :
    Function.minimalPeriod ⇑π⁻¹ j = n := by
  have hc : π⁻¹.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    Equiv.Perm.IsCycleOn.inv ⟨by simp, fun i _ k _ => hπ i k⟩
  have h : ∀ m, (π⁻¹ ^ m) j = j ↔ n ∣ m := fun m =>
    (hc.pow_apply_eq (Finset.mem_univ j)).trans (by rw [Finset.card_univ, Fintype.card_fin])
  refine Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd ?_) ((h _).1 ?_)
  · exact (congrFun (Equiv.Perm.coe_pow π⁻¹ n) j).symm.trans ((h n).2 dvd_rfl)
  · exact (congrFun (Equiv.Perm.coe_pow π⁻¹ _) j).trans (Function.isPeriodicPt_minimalPeriod _ _)

/-- The loop of a closed braid whose strands form one circle. -/
theorem closingPattern_ofClosure {π : Equiv.Perm (Fin n)} (hπ : ∀ i j, π.SameCycle i j) (j : Fin n)
    (hb : ∀ i, ∃! c : Fin 1, π.SameCycle ((fun _ => j) c) i) (c : Fin 1) :
    (closingPattern (ofClosure π hπ j)).walk c =
      ((ClosedBraid.pattern π (fun _ => j) hb).walk c).map (Prod.map (numbering n) id) := by
  change ((ofClosure π hπ j).strands.map fun s => (s, (ofClosure π hπ j).isUp s)) =
    (ClosedBraid.strandsAlong π (ClosedBraid.cycle π⁻¹ j)).map _
  rw [StrandLoop.strands_ofClosure_eq_flatMap, ClosedBraid.strandsAlong, ClosedBraid.cycle,
    minimalPeriod_inv hπ, List.flatMap_map, List.flatMap_map, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun k _ => ?_
  rw [show (⇑π⁻¹)^[k] j = StrandLoop.visit π j k from (congrFun (Equiv.Perm.coe_pow π⁻¹ k) j).symm]
  simp [-Fin.natAdd_eq_addNat]

/-- Naming strands of the closed braid again. -/
theorem placeSeries_pull {ι : Type*} [DecidableEq ι] (f : ClosedBraid.Strand n → Option ι)
    (x : CompletedChordAlgebra R ι) :
    placeSeries R (numbering n) (pull R f x) = pull R (fun a => f (finSumFinEquiv.symm a)) x := by
  rw [StrandPlacement.placeSeries_eq_pull R (f := fun a => some (finSumFinEquiv.symm a))
    fun i a => by rw [Option.some.injEq, Equiv.symm_apply_eq, eq_comm]; rfl]
  exact pull_pull R _ _ x

/-- A series on the strands of the braid, with the returning strands beside it. -/
theorem seriesToDiagrams_beside
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R n)) :
    seriesToDiagrams R (beside x) =
      placeSeries R (numbering n)
        (placeSeries R Function.Embedding.inl (seriesToDiagrams R x)) := by
  rw [beside, seriesToDiagrams_strandMapSeries,
    StrandPlacement.placeSeries_eq_pull R (e := Function.Embedding.inl)
      (f := Sum.elim some fun _ => none) ?_, placeSeries_pull]
  · refine congrArg (fun f => pull R f _) (funext fun a => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
      simp [besideMap, -Fin.natAdd_eq_addNat]
  · rintro i (a | a) <;> simp [eq_comm]

variable [Algebra ℚ R] {Φ : Canon.FreeSeries R (Fin 2)}

/-- The moves of brackets under the maxima. -/
theorem seriesToDiagrams_topSeries (hΦ : IsDrinfeldSeries Φ) :
    seriesToDiagrams R (topSeries (n := n) Φ) =
      placeSeries R (numbering n) (ClosedBraid.underMaxima (associator hΦ) n).val := by
  have h : ∀ i : Fin n, seriesToDiagrams R (capAssoc Φ i) = placeSeries R (numbering n)
      (StrandCabling.cabling R (ClosedBraid.words i) (associator hΦ).val) := fun i => by
    rw [capAssoc, seriesToDiagrams_assoc hΦ, StrandCabling.cabling, placeSeries_pull]
    refine congrArg (fun f => pull R f _) (funext fun a => ?_)
    have hi := i.2
    refine Fin.addCases (fun k => ?_) (fun k => ?_) a
    · have hk := k.2
      simp only [blockMap, ClosedBraid.words, braidStrand_mem_braidBlock, Finset.mem_Iio,
        Finset.mem_singleton,
        finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Fin.ext_iff, Fin.lt_def, Fin.val_castAdd,
        Fin.val_natAdd]
      split_ifs <;> first | rfl | omega
    · simp only [blockMap, ClosedBraid.words, returnStrand_notMem_braidBlock, if_false,
        Finset.mem_singleton,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Fin.ext_iff, Fin.val_castAdd,
        Fin.val_natAdd]
      split_ifs <;> first | rfl | omega
  have hl : ∀ l : List (Fin n), (l.map fun i => seriesToDiagrams R (capAssoc Φ i)).prod =
      placeSeries R (numbering n) (l.map fun i => Units.map
        (StrandCabling.cabling R (ClosedBraid.words i)).toMonoidHom (associator hΦ)).prod.val := by
    intro l
    induction l with
    | nil => exact (map_one _).symm
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, Units.val_mul, map_mul,
        h]
      rfl
  rw [topSeries, map_list_prod, List.map_map]
  refine Eq.trans ?_ (hl _)
  cases n with
  | zero => rfl
  | succ n =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.tail_cons, Function.comp_apply,
      capAssoc, show Finset.Iio (0 : Fin (n + 1)) = ∅ from Finset.Iio_bot]
    exact (congrArg (· * _) ((congrArg _ (assoc_empty_left hΦ)).trans (map_one _))).trans
      (one_mul _)

/-- The moves of brackets over the minima undo those under the maxima. -/
theorem topSeries_mul_bottomSeries (hΦ : IsDrinfeldSeries Φ) :
    topSeries (n := n) Φ * bottomSeries Φ = 1 := by
  have h : ∀ i : Fin n, capAssoc Φ i * cupAssoc Φ i = 1 := fun i => by
    refine assoc_mul_rev hΦ ?_ ?_ ?_
    · simp
    · simp [-Fin.natAdd_eq_addNat]
    · exact Finset.disjoint_singleton.2 (braidStrand_ne_returnStrand i i)
  have hl : ∀ l : List (Fin n),
      (l.map (capAssoc Φ)).prod * (l.reverse.map (cupAssoc Φ)).prod = 1 := fun l => by
    induction l with
    | nil => exact one_mul _
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, mul_assoc, ← mul_assoc _ _ (cupAssoc Φ i), ih,
        one_mul, h]
  exact hl _

/-- The moves of brackets over the minima, with the strands of the braid renamed. -/
theorem seriesToDiagrams_relabel_bottomSeries (hΦ : IsDrinfeldSeries Φ) (π : Equiv.Perm (Fin n)) :
    seriesToDiagrams R (relabel (besidePerm π) (bottomSeries Φ)) =
      placeSeries R (numbering n) (permute R (π.sumCongr 1)
        (ClosedBraid.underMaxima (associator hΦ) n)⁻¹.val) := by
  have h : seriesToDiagrams R (bottomSeries (n := n) Φ) =
      placeSeries R (numbering n) (ClosedBraid.underMaxima (associator hΦ) n)⁻¹.val := by
    have h1 := congrArg (seriesToDiagrams R) (topSeries_mul_bottomSeries (n := n) hΦ)
    rw [map_mul, map_one, seriesToDiagrams_topSeries hΦ] at h1
    calc _ = placeSeries R (numbering n) ((ClosedBraid.underMaxima (associator hΦ) n)⁻¹.val *
          (ClosedBraid.underMaxima (associator hΦ) n).val) * seriesToDiagrams R _ := by
            rw [Units.inv_mul, map_one, one_mul]
      _ = _ := by rw [map_mul, mul_assoc, h1, mul_one]
  rw [relabel, seriesToDiagrams_strandMapSeries, h, permute, placeSeries_pull,
    StrandPlacement.placeSeries_eq_pull R (f := fun a => some (finSumFinEquiv.symm a))
      fun i a => by rw [Option.some.injEq, Equiv.symm_apply_eq, eq_comm]; rfl]
  exact (pull_pull R _ _ _).trans (congrArg (fun f => pull R f _) (funext fun a =>
    congrArg some (finSumFinEquiv.symm_apply_apply ((π.sumCongr 1).symm (finSumFinEquiv.symm a)))))

/-- **Closing a series on the strands of a braid**: for a Drinfeld series `Φ` and a permutation with
one cycle, the closing of the proofs is the official closing map with the value of `Φ` on three
strands, followed by the projection to unframed diagrams. -/
theorem unframedSeriesEquiv_closingSeries (hΦ : IsDrinfeldSeries Φ) {π : Equiv.Perm (Fin n)}
    {j : Fin n} (hb : ∀ i, ∃! c : Fin 1, π.SameCycle ((fun _ => j) c) i)
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R n)) :
    CircleAlgebra.unframedSeriesEquiv R (closingSeries Φ π x) =
      ChordSeries.unframeSeries R 1 (ClosedBraid.closing (associator hΦ) π (fun _ => j) hb
        (HorizontalChords.toCompletedChordAlgebra R n (seriesEquiv R n x))) := by
  have hj : ∀ i, π.SameCycle j i := fun i => (hb i).exists.choose_spec
  have hπ : ∀ i k, π.SameCycle i k := fun i k => (hj i).symm.trans (hj k)
  rw [closingSeries_eq hπ j, unframedSeriesEquiv_glueSeries, toCompletedChordAlgebra_eq,
    toCompletedChordAlgebra_eq, map_mul (seriesToDiagrams R), map_mul (seriesToDiagrams R),
    seriesToDiagrams_topSeries hΦ,
    seriesToDiagrams_beside, seriesToDiagrams_relabel_bottomSeries hΦ, ← map_mul, ← map_mul,
    ChordClosure.closureSeries_placeSeries _ (closingPattern_ofClosure hπ j hb)]
  rfl

end Published2.Links.HorizontalChord

end
