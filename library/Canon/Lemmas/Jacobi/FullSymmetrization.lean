import Canon.Jacobi.FullSymmetrization
import Canon.Jacobi.FullOpenAlgebra
import Canon.Lemmas.Jacobi.FullOpenExamples
import Canon.Lemmas.Jacobi.SupportDiagrams

/-!
# Values of the symmetrization map on all open Jacobi diagrams

The symmetrization of the class of a graph is the average of the chord diagrams of all orders of
its legs; a graph without legs is placed beside the skeleton, and the strut becomes the chord.
The symmetrization keeps the degree, and its part without univalent vertices is the part without
legs of the open diagram. The empty graph, the strut and the theta graph, placed on one skeleton
component, are the empty chord diagram, the diagram with one chord and the theta graph beside the
skeleton.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

variable {k : Type*}

section ring

variable [CommRing k] {closed : Unit → Bool}

/-- The degree of a placed graph is half the number of its vertices. -/
theorem degree_placed {n m : ℕ} (D : Diagram (Fin n) (Fin m)) :
    (placed D).degree = (n + m) / 2 := by
  change (Fintype.card (Fin n) + Fintype.card (Fin m)) / 2 = _
  rw [Fintype.card_fin, Fintype.card_fin]

/-- The empty graph placed on the skeleton is the empty chord diagram. -/
theorem of_placed_nil :
    SupportSpace.of k closed (placed (Diagram.nil (Fin 0) (Fin 0))) =
      SupportSpace.of k closed (ListedDiagram.empty Unit) := by
  refine (SupportSpace.of_iso (D := placed (Diagram.nil (Fin 0) (Fin 0)))
    (E := ListedDiagram.empty Unit)
    ⟨finZeroEquiv, finZeroEquiv, Diagram.ext fun x => ?_, fun x => ?_⟩).symm
  · rcases x with ⟨v, _⟩ | l
    · exact v.elim
    · exact l.elim
  · change if closed x then ([] : List Empty).IsRotated ((List.finRange 0).map finZeroEquiv)
      else ([] : List Empty) = (List.finRange 0).map finZeroEquiv
    rw [List.finRange_zero, List.map_nil]
    split_ifs
    · exact List.IsRotated.refl _
    · rfl

/-- The theta graph placed beside the skeleton is the chord diagram without univalent vertices
on the theta graph. -/
theorem of_placed_theta :
    SupportSpace.of k closed (placed OpenGraph.theta) =
      SupportSpace.of k closed (ListedDiagram.ofClosed Unit Diagram.theta) := by
  refine (SupportSpace.of_iso (D := placed OpenGraph.theta)
    (E := ListedDiagram.ofClosed Unit Diagram.theta)
    ⟨Equiv.refl (Fin 2), finZeroEquiv, ?_, fun x => ?_⟩).symm
  · change Diagram.theta = (Diagram.theta.relabelLegs finZeroEquiv.symm).map
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.refl (Fin 3))) finZeroEquiv)
    rw [Diagram.relabelLegs, Diagram.map_map]
    have : (Diagram.legEquiv (Fin 2) finZeroEquiv.symm).trans
        (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.refl (Fin 3)))
          finZeroEquiv) = Equiv.refl _ := by
      ext x; rcases x with ⟨v, i⟩ | l
      · rfl
      · exact l.elim
    rw [this, Diagram.map_refl]
  · change if closed x then ([] : List Empty).IsRotated ((List.finRange 0).map finZeroEquiv)
      else ([] : List Empty) = (List.finRange 0).map finZeroEquiv
    rw [List.finRange_zero, List.map_nil]
    split_ifs
    · exact List.IsRotated.refl _
    · rfl

/-- The strut placed on the skeleton is the chord diagram with one chord. -/
theorem of_placed_strut :
    SupportSpace.of k closed (placed OpenGraph.strut) =
      SupportSpace.of k closed (ListedDiagram.manyChords 1) := by
  refine (SupportSpace.of_iso (D := placed OpenGraph.strut) (E := ListedDiagram.manyChords 1)
    ⟨finZeroEquiv, finTwoEquiv.trans (Equiv.uniqueProd Bool (Fin 1)).symm,
      Diagram.ext fun x => ?_, fun x => ?_⟩).symm
  · rcases x with ⟨v, _⟩ | ⟨i, b⟩
    · exact v.elim
    · revert i b; decide
  · have h : (ListedDiagram.manyChords 1).legs x = ((placed OpenGraph.strut).legs x).map
        (finTwoEquiv.trans (Equiv.uniqueProd Bool (Fin 1)).symm) := by
      change ((List.finRange 1).map (fun i => (i, false)) ++
        (List.finRange 1).map (fun i => (i, true)) : List (Fin 1 × Bool)) =
          (List.finRange 2).map (finTwoEquiv.trans (Equiv.uniqueProd Bool (Fin 1)).symm)
      decide
    rw [h]
    split_ifs
    · exact List.IsRotated.refl _
    · rfl

end ring

variable [Field k] [CharZero k] {closed : Unit → Bool}

/-- The symmetrization of the class of a graph with `m` legs is the average over the `m!`
renamings of the legs of the chord diagrams with the legs in the order of their names. -/
theorem symmetrization_of (n m : ℕ) (D : Diagram (Fin n) (Fin m)) :
    symmetrization k closed (of k n m D) = (m.factorial : k)⁻¹ •
      ∑ σ : Equiv.Perm (Fin m), SupportSpace.of k closed (placed (D.relabelLegs σ)) := by
  rw [symmetrization, liftSpace_of, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.comp_apply, Space.relabelLegs_of, place_of]

/-- A graph without legs is placed beside the skeleton. -/
theorem symmetrization_of_zero (n : ℕ) (D : Diagram (Fin n) (Fin 0)) :
    symmetrization k closed (of k n 0 D) = SupportSpace.of k closed (placed D) := by
  rw [symmetrization_of, Fintype.sum_subsingleton _ (Equiv.refl _), Diagram.relabelLegs_refl,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]

/-- The symmetrization of the strut is the chord. -/
theorem symmetrization_strut :
    symmetrization k closed (of k 0 2 OpenGraph.strut) =
      SupportSpace.of k closed (placed OpenGraph.strut) := by
  have h : ∀ σ : Equiv.Perm (Fin 2), OpenGraph.strut.relabelLegs σ = OpenGraph.strut := by
    intro σ
    refine Diagram.ext fun x => ?_
    rcases x with ⟨v, _⟩ | l
    · exact v.elim0
    · revert σ l; decide
  rw [symmetrization_of]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 2)

/-- The symmetrization map keeps the degree. -/
theorem symmetrization_mem_degreePart {d : ℕ} {x : FullOpenSpace k} (hx : x ∈ degreePart k d) :
    symmetrization k closed x ∈ SupportSpace.degreePart k closed d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, m, D, hD, rfl⟩ := hx
    rw [symmetrization_of]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => ?_)
    have h := SupportSpace.of_mem_degreePart (k := k) (closed := closed)
      (placed (D.relabelLegs σ))
    rwa [degree_placed, hD, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at h
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The part without univalent vertices of the symmetrization of an open diagram is its part
without legs. -/
theorem toClosed_symmetrization (x : FullOpenSpace k) :
    SupportSpace.toClosed (symmetrization k closed x) = closedPart k x := by
  induction x using induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof n m D =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [symmetrization_of_zero, SupportSpace.toClosed_of,
        SupportSpace.closedClass_eq _ (inferInstanceAs (IsEmpty (Fin 0))), ← ofNamed_of,
        closedPart_ofNamed_zero, Space.relabelLegs_of]
      change Diagram.cls k (D.relabelLegs (Equiv.equivEmpty (Fin 0))) = _
      rw [Diagram.cls_fin, Subsingleton.elim (Equiv.equivEmpty (Fin 0)) finZeroEquiv]
    · rw [symmetrization_of, map_smul, map_sum, ← ofNamed_of,
        closedPart_ofNamed_of_ne hm.ne']
      have h : ∀ σ : Equiv.Perm (Fin m), SupportSpace.toClosed
          (SupportSpace.of k closed (placed (D.relabelLegs σ))) = 0 := fun σ => by
        rw [SupportSpace.toClosed_of]
        exact SupportSpace.closedClass_eq_zero _ (⟨0, hm⟩ : Fin m)
      simp only [h, Finset.sum_const_zero, smul_zero]

/-- The symmetrization of a graph without trivalent vertices is an average of chord diagrams:
the linear form that is `1` on every chord diagram without trivalent vertices, and `0` on the
other diagrams, takes the value `1` on it. -/
theorem chordIndicator_symmetrization_of {n m : ℕ} (hn : n = 0) (D : Diagram (Fin n) (Fin m)) :
    SupportSpace.chordIndicator (k := k) (closed := closed) (fun _ => True)
      (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ => Iff.rfl)
      (symmetrization k closed (of k n m D)) = 1 := by
  subst hn
  rw [symmetrization_of, map_smul, map_sum]
  have h : ∀ σ : Equiv.Perm (Fin m), SupportSpace.chordIndicator (k := k) (closed := closed)
      (fun _ => True) (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ => Iff.rfl)
      (SupportSpace.of k closed (placed (D.relabelLegs σ))) = 1 := fun σ => by
    rw [SupportSpace.chordIndicator_of, if_pos ⟨inferInstanceAs (IsEmpty (Fin 0)), trivial⟩]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- The same for the class of a graph without trivalent vertices on any finite sets. -/
theorem chordIndicator_symmetrization_cls {V L : Type*} [Fintype V] [Fintype L] [IsEmpty V]
    (D : Diagram V L) :
    SupportSpace.chordIndicator (k := k) (closed := closed) (fun _ => True)
      (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ => Iff.rfl)
      (symmetrization k closed (cls k D)) = 1 :=
  chordIndicator_symmetrization_of Fintype.card_eq_zero _

end FullOpenSpace

end Jacobi

end
