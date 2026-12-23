/-
The generators of the reflected code.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Loop
import Canon.Lemmas.BorderedFloer.CodeGluing.Generators

/-!
# Generators of the reflected code

A generator of the reflected and capped code consists of a generator of the old code and one
crossing of the piece, whose row is on the loop that the old generator leaves free.  So the
generators are the basis of the free module of the dual structure.

## Main definitions

* `FloerTheory.DiagonalPiece.capGenerator`: a generator with a crossing of the piece.

## Main statements

* `FloerTheory.DiagonalPiece.isBorderedGenerator_capGenerator`,
  `FloerTheory.DiagonalPiece.exists_capGenerator`: the two directions.
* `FloerTheory.DiagonalPiece.generatorIdem_capGenerator`: the idempotent.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CurveClassification
  BorderedFloer.CodeGluing

variable {m g : ℕ} {p₀ : Fin m} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}
  {x : Finset (Fin m)} {q : Path}

/-- A generator of the old code with a crossing of the piece. -/
def capGenerator (x : Finset (Fin m)) (q : Path) : Finset (Fin (m + 8)) :=
  insert (newPoint q) (x.image oldPoint)

/-- The old crossings of a capped generator. -/
theorem oldPoint_mem_capGenerator (p : Fin m) : oldPoint p ∈ capGenerator x q ↔ p ∈ x := by
  simp [capGenerator, oldPoint_ne_newPoint, oldPoint_injective.mem_finset_image]

/-- The crossing of the piece in a capped generator. -/
theorem newPoint_mem_capGenerator (q' : Path) : newPoint q' ∈ capGenerator x q ↔ q' = q := by
  simp [capGenerator, oldPoint_ne_newPoint, newPoint_injective.eq_iff]

/-- The parts of a capped generator are unique. -/
theorem capGenerator_inj {x' : Finset (Fin m)} {q' : Path} :
    capGenerator x q = capGenerator x' q' ↔ x = x' ∧ q = q' := by
  refine ⟨fun h => ⟨Finset.ext fun p => ?_, ?_⟩, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  · rw [← oldPoint_mem_capGenerator (q := q), h, oldPoint_mem_capGenerator]
  · rw [← newPoint_mem_capGenerator (x := x'), ← h, newPoint_mem_capGenerator]

/-- A count in a capped generator. -/
theorem card_filter_capGenerator (K : Fin (m + 8) → Prop) [DecidablePred K] :
    ((capGenerator x q).filter K).card =
      (x.filter fun p => K (oldPoint p)).card + if K (newPoint q) then 1 else 0 := by
  rw [capGenerator, Finset.filter_insert, Finset.filter_image]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp [oldPoint_ne_newPoint]),
      Finset.card_image_of_injective _ oldPoint_injective]
  · rw [Finset.card_image_of_injective _ oldPoint_injective, add_zero]

/-- The loop of a side names its idempotent. -/
theorem loopOfSide_eq_zero_iff : ∀ k : Fin 4, loopOfSide k = 0 ↔ sideIdem k = 0 := by decide

/-- The row that completes an old generator. -/
theorem loop_count : ∀ (t : Fin 2) (i : ZMod 2) (k : Fin 4),
    ((if (t = 0) ↔ i = 0 then 1 else 0) + if loopOfSide k = t then 1 else 0) = 1 ↔
      i + 1 = sideIdem k := by decide

/-- **A generator with a crossing in the right row is a generator.** -/
theorem isBorderedGenerator_capGenerator (hx : IsBorderedGenerator p₀ low₀ up₀ x)
    (hq : generatorIdem low₀ x + 1 = q.start) :
    IsBorderedGenerator (oldPoint p₀) (low up₀) (up low₀) (capGenerator x q) := by
  refine isBorderedGenerator_of_fibres (mt (oldPoint_mem_capGenerator p₀).1 hx.1) (fun j => ?_)
    fun i => ?_
  · obtain ⟨i | t, rfl⟩ := circleIndex.surjective j
    · rw [card_filter_capGenerator]
      simpa [up, oldPoint, newPoint] using hx.2.2.1 i
    · rw [card_filter_capGenerator]
      simp only [up, oldPoint, newPoint, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        circleIndex.apply_eq_iff_eq, Sum.inr.injEq, card_filter_loop hx]
      exact (loop_count t _ q.1.1).2 hq
  · rw [card_filter_capGenerator]
    simpa [low, oldPoint, newPoint] using hx.2.1 i

/-- The idempotent of a capped generator is the end of its crossing in the piece. -/
theorem generatorIdem_capGenerator :
    generatorIdem (low up₀) (capGenerator x q) = q.stop := by
  have h : (∃ p ∈ capGenerator x q, low up₀ p = Sum.inr 0) ↔ sideIdem q.1.2 = 0 := by
    rw [← loopOfSide_eq_zero_iff]
    refine ⟨fun ⟨z, hz, h⟩ => ?_, fun h => ⟨newPoint q, (newPoint_mem_capGenerator q).2 rfl, ?_⟩⟩
    · rcases point_cases z with ⟨p, rfl⟩ | ⟨q', rfl⟩
      · simp [low, oldPoint] at h
      · obtain rfl := (newPoint_mem_capGenerator q').1 hz
        simpa [low, newPoint] using h
    · simpa [low, newPoint] using h
  rw [generatorIdem]
  simp only [h]
  have : ∀ k : Fin 4, (if sideIdem k = 0 then (0 : ZMod 2) else 1) = sideIdem k := by decide
  exact this _

/-- **Every generator of the new code is a capped one.** -/
theorem exists_capGenerator {y : Finset (Fin (m + 8))}
    (hy : IsBorderedGenerator (oldPoint p₀) (low up₀) (up low₀) y) :
    ∃ x q, IsBorderedGenerator p₀ low₀ up₀ x ∧ generatorIdem low₀ x + 1 = q.start ∧
      capGenerator x q = y := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hy.2.2.2
  obtain ⟨hzy, s, hs⟩ := Finset.mem_filter.1 (hz ▸ Finset.mem_singleton_self z)
  rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · simp [low, oldPoint] at hs
  set x := Finset.univ.filter fun p => oldPoint p ∈ y with hxdef
  have hy' : capGenerator x q = y := by
    ext r
    rcases point_cases r with ⟨p, rfl⟩ | ⟨q', rfl⟩
    · simp [oldPoint_mem_capGenerator, hxdef]
    · rw [newPoint_mem_capGenerator]
      refine ⟨fun e => e ▸ hzy, fun h => ?_⟩
      have hm : newPoint q' ∈ y.filter fun z => ∃ s, low up₀ z = Sum.inr s :=
        Finset.mem_filter.2 ⟨h, loopOfSide q'.1.2, by simp [low, newPoint]⟩
      rw [hz, Finset.mem_singleton] at hm
      exact newPoint_injective hm
  rw [← hy'] at hy
  have hx : IsBorderedGenerator p₀ low₀ up₀ x := by
    refine isBorderedGenerator_of_fibres (mt (oldPoint_mem_capGenerator p₀).2 hy.1) (fun j => ?_)
      fun i => ?_
    · have := hy.2.2.1 j
      rw [card_filter_capGenerator] at this
      simpa [low, oldPoint, newPoint] using this
    · have := hy.2.1 (circleIndex (Sum.inl i))
      rw [card_filter_capGenerator] at this
      simpa [up, oldPoint, newPoint] using this
  refine ⟨x, q, hx, ?_, hy'⟩
  have := hy.2.1 (circleIndex (Sum.inr 0))
  rw [card_filter_capGenerator] at this
  simp only [up, oldPoint, newPoint, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    circleIndex.apply_eq_iff_eq, Sum.inr.injEq, card_filter_loop hx] at this
  exact (loop_count 0 _ q.1.1).1 (by simpa using this)

end FloerTheory.DiagonalPiece
