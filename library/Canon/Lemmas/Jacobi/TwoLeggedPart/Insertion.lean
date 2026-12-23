/-
A series with one leg on each of two strands is the insertion of a two-legged series.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.Bridge
import Canon.Lemmas.Jacobi.SplitSumValues

/-!
# Series with one leg on each of two strands

A symmetric series of chord diagrams on two strands whose term of degree one is the chord and
whose higher terms are, as Jacobi diagrams, combinations of connected diagrams with one leg on
each strand is the insertion of a two-legged series of open diagrams, the strut in degree one
(`Jacobi.exists_isTwoLegged_isInsertion`).
-/

noncomputable section

namespace Jacobi

open StrandChord TangleSpace TangleDiagram FiniteTypeFoundations GradedCompletion

variable (k : Type*) [Field k] [CharZero k]

/-- The span of the connected diagrams of degree `d` with one leg on each of two strands. -/
def oneLegEachPart (d : ℕ) :
    Submodule k (TangleSpace k (skeletonKinds fun _ : Fin 2 => false)) :=
  Submodule.span k {x | ∃ D : TangleDiagram (Fin 2), D.graph.Connected ∧
    (∀ j, (D.legs j).length = 1) ∧ D.degree = d ∧ x = of k _ D}

variable {k}

/-- A diagram with its legs on one free colour, in some order. -/
def toOpen (D : TangleDiagram (Fin 2)) : TangleDiagram Unit where
  V := D.V
  L := D.L
  graph := D.graph
  legs _ := (Finset.univ : Finset D.L).toList
  legs_nodup _ := Finset.nodup_toList _
  legs_disjoint s t h := absurd (Subsingleton.elim s t) h
  legs_cover l := ⟨(), Finset.mem_toList.mpr (Finset.mem_univ l)⟩
  linked_leg := D.linked_leg

/-- The two strands exchanged. -/
def strandSwap : Fin 2 ↪ Fin (2 * 1) :=
  (Equiv.swap (0 : Fin 2) 1).toEmbedding

/-- One leg on each strand, forgotten and placed again, is the average with the exchanged
strands. -/
theorem placeLegs_toOpen (D : TangleDiagram (Fin 2)) (hD : ∀ j, (D.legs j).length = 1) :
    placeLegs (skeletonKinds fun _ : Fin 2 => false)
        (FiniteTypeFoundations.chordTangle (StrandChord.Diagram.chord (0 : Fin 2) 1))
        (of k _ (toOpen D)) =
      (2 : k)⁻¹ • (of k (skeletonKinds fun _ : Fin 2 => false) D +
        joinSpace k (isJoining_pair strandSwap) (of k _ D)) := by
  set C := FiniteTypeFoundations.chordTangle (StrandChord.Diagram.chord (0 : Fin 2) 1)
  obtain ⟨x, hx⟩ : ∃ x : Fin 2 ≃ C.L, ∀ j, C.legs j = [x j] := exists_legs_chord
  choose u hu using fun j => List.length_eq_one_iff.mp (hD j)
  have hmem : ∀ j l, l ∈ D.legs j ↔ l = u j := fun j l => by rw [hu]; exact List.mem_singleton
  have hbij : Function.Bijective u := by
    refine ⟨fun i j hij => ?_, fun l => ?_⟩
    · by_contra h
      exact D.legs_disjoint i j h ((hmem i _).mpr rfl) ((hmem j _).mpr hij)
    · obtain ⟨j, hj⟩ := D.legs_cover l
      exact ⟨j, ((hmem j l).mp hj).symm⟩
  set U := Equiv.ofBijective u hbij
  have hcard : Fintype.card C.L = 2 := by rw [← Fintype.card_congr x, Fintype.card_fin]
  have hperm : ∀ π : Equiv.Perm (Fin 2),
      ofGraph (skeletonKinds fun _ : Fin 2 => false) C
          (Space.relabelLegs k ((U.symm.trans π).trans x) (D.graph.cls k)) =
        joinSpace k (isJoining_pair (n := 1) π.toEmbedding) (of k _ D) := by
    intro π
    set g := (U.symm.trans π).trans x with hg
    have hG : (D.graph.relabelLegs g).LegLinked :=
      Jacobi.Diagram.LegLinked.relabelLegs D.linked_leg g
    rw [← Jacobi.Diagram.cls_relabelLegs, ofGraph_cls _ C _ hG, joinSpace_of]
    refine of_iso (Iso.of_pair (Equiv.refl _) g (fun a => ?_) fun p =>
      SiteKind.SameLegs.of_eq _ ?_)
    · exact Jacobi.Diagram.map_pair_apply _ D.graph a
    · refine (List.Perm.eq_of_length_le_one ((List.perm_ext_iff_of_nodup (C.legs_nodup p)
        (((D.join _ (isJoining_pair (n := 1) π.toEmbedding).toIsCutting).legs_nodup p).map
          g.injective)).mpr fun m => ?_).symm (le_of_eq (by rw [hx]; rfl))).symm
      refine Iff.trans ?_ List.mem_map.symm
      rw [hx, List.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨u (π.symm p), List.mem_flatMap.mpr ⟨π.symm p,
          mem_embedPieces.mpr (π.apply_symm_apply p), (hmem _ _).mpr rfl⟩, ?_⟩
        show x (π (U.symm (u (π.symm p)))) = x p
        rw [show U.symm (u (π.symm p)) = π.symm p from U.symm_apply_apply _, π.apply_symm_apply]
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨j, hj, hjl⟩ := List.mem_flatMap.mp hl
        obtain rfl := (hmem j l).mp hjl
        have hj' : π j = p := mem_embedPieces.mp hj
        show x (π (U.symm (u j))) = x p
        rw [show U.symm (u j) = j from U.symm_apply_apply _, hj']
  have hone : joinSpace k (isJoining_pair (n := 1) (1 : Equiv.Perm (Fin 2)).toEmbedding)
      (of k (skeletonKinds fun _ : Fin 2 => false) D) = of k _ D := by
    rw [joinSpace_of]
    refine of_iso ⟨Equiv.refl D.V, Equiv.refl D.L, Diagram.eq_map_sumCongr_refl _, fun p =>
      SiteKind.SameLegs.of_eq _ ?_⟩
    refine Eq.trans ?_ (List.map_id _).symm
    show (embedPieces _ p).flatMap D.legs = D.legs p
    rw [show embedPieces ((1 : Equiv.Perm (Fin 2)).toEmbedding : Fin 2 → Fin (2 * 1)) p = [p] from
      List.Perm.eq_of_length_le_one ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        (List.nodup_singleton _)).mpr fun j =>
          mem_embedPieces.trans (Iff.trans Iff.rfl List.mem_singleton.symm))
        le_rfl,
      List.flatMap_singleton]
  rw [placeLegs_of, hcard, Nat.factorial_two, Nat.cast_two]
  congr 1
  refine (Fintype.sum_equiv (Equiv.equivCongr U.symm x.symm) _
      (fun π : Equiv.Perm (Fin 2) => joinSpace k (isJoining_pair (n := 1) π.toEmbedding) (of k _ D))
      fun g => ?_).trans ?_
  swap
  · rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide), hone]
    rfl
  · refine Eq.trans ?_ (hperm _)
    congr 3
    ext l
    simp [Equiv.equivCongr]

variable {a : CompletedChordAlgebra k (Fin 2)}

omit [CharZero k] in
/-- Exchanging the strands of a symmetric series does nothing. -/
theorem joinSpace_strandSwap_component (hsym : CompletedChordAlgebra.pull k ![some 1, some 0] a = a)
    (d : ℕ) :
    joinSpace k (isJoining_pair strandSwap) (chordsToJacobi k (fun _ : Fin 2 => false)
        (component (ChordAlgebra.degreePart k (Fin 2)) d a)) =
      chordsToJacobi k (fun _ : Fin 2 => false)
        (component (ChordAlgebra.degreePart k (Fin 2)) d a) := by
  have h := chordsToJacobi_pull_pair (n := 1) (e := strandSwap)
    (component (ChordAlgebra.degreePart k (Fin 2)) d a)
  rw [← h, ← CompletedChordAlgebra.component_pull,
    show pairOn (strandSwap 0) (strandSwap 1) = (![some 1, some 0] : Fin 2 → Option (Fin 2)) from
      funext (by decide), hsym]

/-- **A series with one leg on each strand is an insertion.** -/
theorem exists_isTwoLegged_isInsertion
    (h0 : component (ChordAlgebra.degreePart k (Fin 2)) 0 a = 0)
    (h1 : component (ChordAlgebra.degreePart k (Fin 2)) 1 a =
      ChordAlgebra.of k (Fin 2) (StrandChord.Diagram.chord 0 1))
    (hsym : CompletedChordAlgebra.pull k ![some 1, some 0] a = a)
    (hlegs : ∀ d, 2 ≤ d → chordsToJacobi k (fun _ : Fin 2 => false)
      (component (ChordAlgebra.degreePart k (Fin 2)) d a) ∈ oneLegEachPart k d) :
    ∃ β : GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)),
      IsTwoLegged k β ∧ component _ 1 β = of k _ SmallDiagram.strut ∧ IsInsertion k β a := by
  set κ := skeletonKinds fun _ : Fin 2 => false
  set C := FiniteTypeFoundations.chordTangle (StrandChord.Diagram.chord (0 : Fin 2) 1)
  let W (d : ℕ) : Submodule k (OpenSpace k) := Submodule.span k
    {x | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ Fintype.card D.L = 2 ∧ D.degree = d ∧
      x = of k (fun _ : Unit => SiteKind.asterisk) D}
  have hW : ∀ {d y}, y ∈ W d → y ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) d :=
    fun {d y} hy => Submodule.span_le.mpr
      (by rintro z ⟨D, -, -, hd, hz⟩; exact Submodule.subset_span ⟨D, hd, hz⟩) hy
  have hpre : ∀ {d} {x : TangleSpace k κ}, x ∈ oneLegEachPart k d →
      ∃ y ∈ W d, placeLegs κ C y = (2 : k)⁻¹ • (x + joinSpace k (isJoining_pair strandSwap) x) := by
    intro d x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hc, hl, hd, rfl⟩ := hx
      refine ⟨_, Submodule.subset_span ⟨toOpen D, hc, ?_, hd, rfl⟩, placeLegs_toOpen D hl⟩
      rw [show Fintype.card (toOpen D).L = Fintype.card D.L from rfl, ← sum_numLegs_eq_card D]
      simp [TangleDiagram.numLegs, hl]
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨y, hy, ey⟩ := hu
      obtain ⟨z, hz, ez⟩ := hv
      exact ⟨y + z, Submodule.add_mem _ hy hz, by
        rw [map_add, ey, ez, map_add, ← smul_add, add_add_add_comm]⟩
    | smul r u _ hu =>
      obtain ⟨y, hy, ey⟩ := hu
      exact ⟨r • y, Submodule.smul_mem _ r hy, by
        rw [map_smul, ey, map_smul, ← smul_add, smul_comm]⟩
  have key : ∀ d, 2 ≤ d → ∃ y ∈ W d, placeLegs κ C y = chordsToJacobi k (fun _ : Fin 2 => false)
      (component (ChordAlgebra.degreePart k (Fin 2)) d a) := fun d hd => by
    obtain ⟨y, hy, ey⟩ := hpre (hlegs d hd)
    refine ⟨y, hy, ey.trans ?_⟩
    rw [joinSpace_strandSwap_component hsym, ← two_smul k, inv_smul_smul₀ (two_ne_zero' k)]
  choose y hy ey using key
  have hs : (of k _ SmallDiagram.strut : OpenSpace k) ∈ W 1 :=
    Submodule.subset_span ⟨SmallDiagram.strut, SmallDiagram.connected_strut, rfl, rfl, rfl⟩
  let f (d : ℕ) : TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) d :=
    if h : 2 ≤ d then ⟨y d h, hW (hy d h)⟩
    else if h' : d = 1 then h' ▸ ⟨_, hW hs⟩ else 0
  refine ⟨GradedCompletion.mk _ f, fun d => ?_, ?_, fun d => ?_⟩
  · rw [GradedCompletion.component_mk]
    match d with
    | 0 => exact Submodule.zero_mem _
    | 1 => exact hs
    | d + 2 => simp only [f, dif_pos (Nat.le_add_left 2 d)]; exact hy _ _
  · rw [GradedCompletion.component_mk]; rfl
  · rw [GradedCompletion.component_mk]
    match d with
    | 0 => exact (congrArg _ h0).trans ((map_zero _).trans (map_zero _).symm)
    | 1 =>
      rw [h1, chordsToJacobi_of]
      have : IsEmpty C.V := inferInstanceAs (IsEmpty (Fin 0))
      obtain ⟨x, -⟩ := exists_legs_chord
      exact (placeLegs_strut κ C ((Fintype.card_congr x).symm.trans (Fintype.card_fin 2))).symm
    | d + 2 =>
      simp only [f, dif_pos (Nat.le_add_left 2 d)]
      exact (ey (d + 2) _).symm

end Jacobi

end
