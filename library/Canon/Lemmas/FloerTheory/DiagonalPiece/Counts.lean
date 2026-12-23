/-
Local conditions, turns and bigon corners in the reflected code.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Generators
import Canon.Lemmas.FloerTheory.DiagonalPiece.Regions

/-!
# Counts in the reflected code

The local conditions on a domain of the new code are those on its old part and those on its cells
in the piece.  Its turns are the old ones and those in the piece, and its bigon corners are the
old ones.

## Main statements

* `FloerTheory.DiagonalPiece.isLocal_joinRegion`: the local conditions.
* `FloerTheory.DiagonalPiece.card_turns_joinRegion`,
  `FloerTheory.DiagonalPiece.card_bigonCorners_joinRegion`: the counts.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CodeGluing HeegaardFloer
  FloerAnalysis.CodeDarts

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ S₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2}
  {T : Finset (Fin 4 × Fin 4)} {x y : Finset (Fin m)} {π π' : Path}

/-- The corners at an old crossing. -/
theorem cornerCount_old {p : Fin m} (hp : p ≠ p₀) :
    cornerCount (joinRegion p₀ S₀ T) (oldPoint p) = cornerCount S₀ p := by
  unfold cornerCount
  refine Finset.card_bij (fun j _ => -j) (fun j hj => ?_) (fun _ _ _ _ h => neg_injective h)
    fun j hj => ⟨-j, ?_, neg_neg j⟩
  · simpa [mem_joinRegion_old hp] using hj
  · simpa [mem_joinRegion_old hp] using hj

/-- The corners at a crossing of the piece. -/
theorem cornerCount_new (q : Path) :
    cornerCount (joinRegion p₀ S₀ T) (newPoint q) = (cornersAt T q).card := by
  refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
  exact mem_joinRegion_new q j

/-- The conditions at an old crossing with three or opposite corners carry over. -/
theorem opposite_old_iff {p : Fin m} (hp : p ≠ p₀) :
    (∀ j, (oldPoint p, j) ∈ joinRegion p₀ S₀ T → (oldPoint p, j + 2) ∈ joinRegion p₀ S₀ T →
        (oldPoint p, j + 1) ∈ joinRegion p₀ S₀ T ∨ (oldPoint p, j + 3) ∈ joinRegion p₀ S₀ T) ↔
      ∀ j, (p, j) ∈ S₀ → (p, j + 2) ∈ S₀ → (p, j + 1) ∈ S₀ ∨ (p, j + 3) ∈ S₀ := by
  have key : ∀ P : Finset (ZMod 4),
      (∀ j, -j ∈ P → -(j + 2) ∈ P → -(j + 1) ∈ P ∨ -(j + 3) ∈ P) ↔
        ∀ j, j ∈ P → j + 2 ∈ P → j + 1 ∈ P ∨ j + 3 ∈ P := by decide
  simp only [mem_joinRegion_old hp]
  simpa using key (Finset.univ.filter fun j => (p, j) ∈ S₀)

/-- **The local conditions split.** -/
theorem isLocal_joinRegion (hx : p₀ ∉ x) (hy : p₀ ∉ y) :
    IsLocal (oldPoint p₀) (joinRegion p₀ S₀ T) (capGenerator x π) (capGenerator y π') ↔
      IsLocal p₀ S₀ x y ∧ IsThin T ∧ IsBounded T π π' := by
  have hold : ∀ {p : Fin m}, p ≠ p₀ → oldPoint p ≠ oldPoint p₀ :=
    fun hp => oldPoint_injective.ne hp
  have hnew : ∀ q : Path, newPoint q ≠ oldPoint p₀ := fun q => (oldPoint_ne_newPoint _ _).symm
  have e1 : -(1 : ZMod 4) = 3 := by decide
  have e2 : -(2 : ZMod 4) = 2 := by decide
  have e3 : -(3 : ZMod 4) = 1 := by decide
  constructor
  · intro h
    refine ⟨⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p j hp => ?_⟩,
      fun q => ⟨?_, fun j hj hj2 => ?_⟩, fun q => ⟨?_, fun hq => ?_⟩⟩
    · have := (jump_form _ _ _ _).2 (h.domain _ (hold hp))
      simp only [mem_joinRegion_old hp, oldPoint_mem_capGenerator, neg_zero, e1, e2, e3] at this
      exact (jump_form _ _ _ _).1 (by linarith)
    · rw [← cornerCount_old (T := T) hp]
      exact h.three _ (hold hp)
    · have hne : p ≠ p₀ := fun e => (Finset.mem_union.1 (e ▸ hp)).elim hx hy
      rw [← cornerCount_old (T := T) hne]
      exact h.empty _ (by simpa [oldPoint_mem_capGenerator] using hp)
    · exact (opposite_old_iff hp).1 (fun i => h.opposite _ i (hold hp)) j
    · rw [← cornerCount_new (p₀ := p₀) (S₀ := S₀)]
      exact h.three _ (hnew q)
    · simpa [cornersAt, mem_joinRegion_new] using h.opposite (newPoint q) j (hnew q)
        (by simpa [cornersAt, mem_joinRegion_new] using hj)
        (by simpa [cornersAt, mem_joinRegion_new] using hj2)
    · have := (jump_form _ _ _ _).2 (h.domain _ (hnew q))
      simpa [mem_joinRegion_new, newPoint_mem_capGenerator] using this
    · rw [← cornerCount_new (p₀ := p₀) (S₀ := S₀)]
      exact h.empty _ (by simpa [newPoint_mem_capGenerator] using hq)
  · rintro ⟨h, hthin, hbd⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z j hz => ?_⟩ <;>
      rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · have hp : p ≠ p₀ := fun e => hz (congrArg oldPoint e)
      rw [← jump_form]
      have := (jump_form _ _ _ _).2 (h.domain p hp)
      simp only [mem_joinRegion_old hp, oldPoint_mem_capGenerator, neg_zero, e1, e2, e3]
      linarith
    · rw [← jump_form]
      simpa [mem_joinRegion_new, newPoint_mem_capGenerator] using (hbd q).1
    · have hp : p ≠ p₀ := fun e => hz (congrArg oldPoint e)
      rw [cornerCount_old hp]
      exact h.three p hp
    · rw [cornerCount_new]
      exact (hthin q).1
    · have hpm : p ∈ x ∪ y := by simpa [oldPoint_mem_capGenerator] using hz
      have hp : p ≠ p₀ := fun e => (Finset.mem_union.1 (e ▸ hpm)).elim hx hy
      rw [cornerCount_old hp]
      exact h.empty p hpm
    · rw [cornerCount_new]
      exact (hbd q).2 (by simpa [newPoint_mem_capGenerator] using hz)
    · have hp : p ≠ p₀ := fun e => hz (congrArg oldPoint e)
      exact (opposite_old_iff hp).2 (fun i => h.opposite p i hp) j
    · simpa [cornersAt, mem_joinRegion_new] using (hthin q).2 j

/-- **The turns add up.** -/
theorem card_turns_joinRegion :
    (turns (oldPoint p₀) (joinRegion p₀ S₀ T)).card =
      (turns p₀ S₀).card + (pieceTurns T).card := by
  have h : turns (oldPoint p₀) (joinRegion p₀ S₀ T) =
      (turns p₀ S₀).image oldPoint ∪ (pieceTurns T).image newPoint := by
    ext z
    rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · by_cases hp : p = p₀
      · subst hp
        simp [turns, oldPoint_injective.eq_iff, (oldPoint_ne_newPoint _ _).symm]
      · simp [turns, oldPoint_injective.eq_iff, hp, cornerCount_old hp,
          (oldPoint_ne_newPoint _ _).symm]
    · simp [turns, pieceTurns, newPoint_injective.eq_iff, oldPoint_ne_newPoint, cornerCount_new,
        (oldPoint_ne_newPoint _ _).symm]
  rw [h, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ oldPoint_injective,
    Finset.card_image_of_injective _ newPoint_injective]
  simp [Finset.disjoint_left, (oldPoint_ne_newPoint _ _).symm]

/-- Reflection keeps the bigon corners. -/
theorem bigon_reflectCorner_iff (h : IsLoopCode p₀ edge₀ low₀ P₀) {c : Fin m × ZMod 4}
    (hc : c ∉ P₀) :
    faceNext (edge p₀ edge₀) (faceNext (edge p₀ edge₀) (reflectCorner p₀ c)) = reflectCorner p₀ c ↔
      faceNext edge₀ (faceNext edge₀ c) = c := by
  rw [faceNext_faceNext_eq_iff (edge_edge h.edge_edge), faceNext_faceNext_eq_iff h.edge_edge]
  by_cases hmeet : p₀ ∈ (faceOf edge₀ c).image Prod.fst
  · obtain ⟨⟨q, i⟩, hqi, rfl⟩ := Finset.mem_image.1 hmeet
    have hi : (q, i) ∉ P₀ := mt (h.mem_iff_of_mem_faceOf hqi).1 hc
    obtain ⟨u, -, hcard, -⟩ := exists_square h hi
    rw [faceOf_eq_of_mem (edge_edge h.edge_edge) (reflectCorner_mem_square h hi hqi), hcard,
      (h.faceOf_filter hc hqi).1]
    omega
  · rw [(card_faceOf_reflectCorner h.edge_edge c hmeet).1]

/-- **The bigon corners are the old ones.** -/
theorem card_bigonCorners_joinRegion (h : IsLoopCode p₀ edge₀ low₀ P₀)
    (hS₀ : IsFaceUnion edge₀ P₀ S₀) (hT : ∀ c ∈ T, ¬IsOuterCell c)
    (hl : sideLabels T = pointLabels p₀ S₀) :
    (bigonCorners (edge p₀ edge₀) (joinRegion p₀ S₀ T)).card =
      (bigonCorners edge₀ S₀).card := by
  have hee := edge_edge (p₀ := p₀) h.edge_edge
  have hS := isFaceUnion_joinRegion h hS₀ hT hl
  have himage : bigonCorners (edge p₀ edge₀) (joinRegion p₀ S₀ T) =
      (bigonCorners edge₀ S₀).image (reflectCorner p₀) := by
    ext ⟨z, j⟩
    simp only [bigonCorners, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hd, hb⟩
      rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · by_cases hp : p = p₀
        · subst hp
          obtain ⟨t, -, hcard, -⟩ := exists_triangle (p₀ := p) h.edge_edge
            (mt (mem_marked_extra j).2 (hS.2 _ hd))
          rw [faceNext_faceNext_eq_iff hee, hcard] at hb
          omega
        · have e : (oldPoint p, j) = reflectCorner p₀ (p, -j) := by
            rw [reflectCorner_old hp, neg_neg]
          rw [e] at hd hb ⊢
          have hd₀ := (mem_joinRegion_reflectCorner hl _).1 hd
          exact ⟨_, ⟨hd₀, (bigon_reflectCorner_iff h (hS₀.2 _ hd₀)).1 hb⟩, rfl⟩
      · rw [faceNext_faceNext_eq_iff hee] at hb
        rcases newPoint_face_cases h (hS.2 _ hd) with ⟨i, hi, hm⟩ | ⟨i, hi, hm⟩ | ⟨hcard, -⟩
        · obtain ⟨t, -, hcard, -⟩ := exists_triangle (p₀ := p₀) h.edge_edge hi
          rw [faceOf_eq_of_mem hee hm, hcard] at hb
          omega
        · obtain ⟨u, -, hcard, -⟩ := exists_square h hi
          rw [faceOf_eq_of_mem hee hm, hcard] at hb
          omega
        · omega
    · rintro ⟨c, ⟨hc, hb⟩, e⟩
      rw [← e]
      exact ⟨(mem_joinRegion_reflectCorner hl c).2 hc,
        (bigon_reflectCorner_iff h (hS₀.2 _ hc)).2 hb⟩
  rw [himage, Finset.card_image_of_injective _ reflectCorner_injective]

end FloerTheory.DiagonalPiece
