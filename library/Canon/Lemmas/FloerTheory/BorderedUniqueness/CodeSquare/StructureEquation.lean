/-
The structure equation of a bordered code with whole circles and connected complements.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Homology
import Canon.Lemmas.BorderedFloer.CodeGluing.TwoLabels
import Canon.Lemmas.BorderedFloer.CurveTwist.Parts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Closed
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.PeripheralFaces

/-!
# The structure equation

A generator of the code closed by the peripheral circle is a generator of the bordered code with a
side in its idempotent.  The coefficient of the structure matrix from side `k` to side `l` is then
a count of polygons of the closed code, so the structure equation is the vanishing of the square
of the closed differential.

## Main statements

* `FloerTheory.BorderedUniqueness.typeDMatrix_mul_self`: the structure matrix squares to zero.
* `FloerTheory.BorderedUniqueness.exists_typeD_of_isCircleCode`: the code has a type D structure.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing BorderedFloer.CurveTwist
  BorderedFloer.CurveClassification BorderedFloer.CurvePairing

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- The labelled counts of the peripheral code between two sides. -/
theorem labelCount_side (k l : Fin 4) :
    let c := fun J => labelCount (0 : Fin 5) Peripheral.edge Peripheral.marked J
      (Peripheral.side k).1 (Peripheral.side l).1
    c ∅ = 0 ∧ c {1} = (Peripheral.coeff k l).1 0 1 ∧ c {2} = (Peripheral.coeff k l).1 1 2 ∧
      c {3} = (Peripheral.coeff k l).1 2 3 ∧ c {1, 2, 3} = (Peripheral.coeff k l).1 0 3 ∧
      (sideIdem k = 0 → c {1, 2} = 0) ∧ (sideIdem k = 1 → c {2, 3} = 0) := by
  intro c
  obtain ⟨e₀, e₁, e₂, e₃, e₁₂₃, e₁₂, e₂₃⟩ :=
    block_eq_labelCount Peripheral.isLoopCode (Peripheral.side k) (Peripheral.side l)
  simp only [block, Matrix.add_apply, Matrix.map_apply, Peripheral.typeDMatrix_eq,
    Peripheral.generatorIdem_side] at e₀ e₁ e₂ e₃ e₁₂₃ e₁₂ e₂₃
  have z : ∀ k l : Fin 4, (Peripheral.coeff k l).1 0 0 + (Peripheral.coeff k l).1 1 1 = 0 ∧
      (Peripheral.coeff k l).1 0 2 = 0 ∧ (Peripheral.coeff k l).1 1 3 = 0 := by decide +kernel
  obtain ⟨z₀, z₁₂, z₂₃⟩ := z k l
  exact ⟨e₀.symm.trans z₀, e₁.symm, e₂.symm, e₃.symm, e₁₂₃.symm,
    fun h => (e₁₂ h).symm.trans z₁₂, fun h => (e₂₃ h).symm.trans z₂₃⟩

/-- A generator with a side in its idempotent, in the closed code. -/
noncomputable def closeGenerator (p₀ : Fin m) (x : Finset (Fin m)) (k : Fin 4) :
    Finset (Fin (Fintype.card (CloseVertex p₀))) :=
  joinGenerator (closeVertex p₀) x (Peripheral.side k).1

/-- The Reeb elements of one label or three between two sides, against the peripheral
coefficients. -/
theorem coeff_eq : ∀ q : Fin 4 × Fin 4,
    (TorusAlgebra.ρ {1}).1 q.1 q.2 = (Peripheral.coeff q.1 q.2).1 2 3 ∧
      (TorusAlgebra.ρ {2}).1 q.1 q.2 = (Peripheral.coeff q.1 q.2).1 1 2 ∧
      (TorusAlgebra.ρ {3}).1 q.1 q.2 = (Peripheral.coeff q.1 q.2).1 0 1 ∧
      (TorusAlgebra.ρ {1, 2, 3}).1 q.1 q.2 = (Peripheral.coeff q.1 q.2).1 0 3 := by
  decide +kernel

/-- The sides where the unit and the Reeb elements of two labels have coefficients. -/
theorem rho_apply : ∀ q : Fin 4 × Fin 4,
    (TorusAlgebra.ρ ∅).1 q.1 q.2 = (if q.1 = q.2 then 1 else 0) ∧
      ((TorusAlgebra.ρ {1, 2}).1 q.1 q.2 = 0 ∨ sideIdem q.1 = 0) ∧
      ((TorusAlgebra.ρ {2, 3}).1 q.1 q.2 = 0 ∨ sideIdem q.1 = 1) := by
  decide +kernel

/-- The labelled counts of two-label sets vanish in the idempotent that the labels leave. -/
theorem labelCount_two (h : IsLoopCode p₀ edge low P) {x y : Finset (Fin m)}
    (hx : IsBorderedGenerator p₀ low up x) (hy : IsBorderedGenerator p₀ low up y) :
    (generatorIdem low x = 0 → labelCount p₀ edge P {1, 2} x y = 0) ∧
      (generatorIdem low x = 1 → labelCount p₀ edge P {2, 3} x y = 0) := by
  refine ⟨fun hi => ?_, fun hi => ?_⟩ <;> by_contra hne <;>
    rcases idem_of_labelCount_ne_zero h hx hy hne with ⟨-, e⟩ | ⟨w, -⟩ | ⟨w, -⟩
  · exact hne ((congrArg (labelCount p₀ edge P · x y)
      (by decide : ({1, 2} : Finset (ZMod 4)) = {1, 1 + 1})).trans <|
      labelCount_two_labels h hx hy (i := 0) (by decide) hi (e.symm.trans hi))
  · revert w; decide
  · revert w; decide
  · exact hne ((congrArg (labelCount p₀ edge P · x y)
      (by decide : ({2, 3} : Finset (ZMod 4)) = {2, 2 + 1})).trans <|
      labelCount_two_labels h hx hy (i := 1) (by decide) hi (e.symm.trans hi))
  · revert w; decide
  · revert w; decide

/-- **A coefficient of the structure matrix is a count of the closed code.** -/
theorem block_eq_polygonCount (h : IsLoopCode p₀ edge low P) {k l : Fin 4}
    (x y : BorderedGenerators p₀ low up) (hk : sideIdem k = generatorIdem low x.1)
    (hl : sideIdem l = generatorIdem low y.1) :
    block (typeDMatrix p₀ edge low up P) k l x y =
      (polygonCount (closeEdge p₀ edge) (closeMarked p₀ edge P) (closeGenerator p₀ x.1 k)
        (closeGenerator p₀ y.1 l) : ZMod 2) := by
  classical
  rw [closeGenerator, closeGenerator, (isGluedCode_close h).natCast_polygonCount h
    Peripheral.isLoopCode x.2 y.2 (Peripheral.side k).2 (Peripheral.side l).2,
    block_typeDMatrix h.edge_edge h.faceNext_mem, if_pos ⟨hk, hl⟩]
  obtain ⟨p₀', p₁, p₂, p₃, p₁₂₃, p₁₂, p₂₃⟩ := labelCount_side k l
  dsimp only at p₀' p₁ p₂ p₃ p₁₂₃ p₁₂ p₂₃
  obtain ⟨c₁, c₂, c₃, c₁₂₃⟩ := coeff_eq (k, l)
  obtain ⟨c₀, c₁₂, c₂₃⟩ := rho_apply (k, l)
  dsimp only at c₁ c₂ c₃ c₁₂₃ c₀ c₁₂ c₂₃
  obtain ⟨w₁₂, w₂₃⟩ := labelCount_two h x.2 y.2
  rw [p₀', ite_self, add_zero]
  have hsplit : (univ : Finset (Finset (ZMod 4))) =
      insert ∅ (univ.filter fun J : Finset (ZMod 4) => J ≠ ∅) := by decide
  rw [hsplit, Finset.sum_insert (by simp)]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun J hJ => ?_)
  · rw [c₀, ite_mul, one_mul, zero_mul]
    exact if_congr ⟨fun e => congrArg (fun j => (Peripheral.side j).1) e,
      fun e => Peripheral.side_bijective.1 (Subtype.ext e)⟩ rfl rfl
  · by_cases hc : labelCount p₀ edge P J x.1 y.1 = 0
    · simp [hc]
    rw [mul_comm]
    refine congrArg _ ?_
    have hJ' : J ≠ ∅ := (Finset.mem_filter.1 hJ).2
    have e₁ : ({1} : Finset (ZMod 4)).image Neg.neg = {3} := by decide
    have e₂ : ({2} : Finset (ZMod 4)).image Neg.neg = {2} := by decide
    have e₃ : ({3} : Finset (ZMod 4)).image Neg.neg = {1} := by decide
    have e₁₂₃ : ({1, 2, 3} : Finset (ZMod 4)).image Neg.neg = {1, 2, 3} := by decide
    have e₁₂ : ({1, 2} : Finset (ZMod 4)).image Neg.neg = {2, 3} := by decide
    have e₂₃ : ({2, 3} : Finset (ZMod 4)).image Neg.neg = {1, 2} := by decide
    rcases idem_of_labelCount_ne_zero h x.2 y.2 hc with
      ⟨rfl | rfl | rfl, -⟩ | ⟨rfl | rfl | rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd rfl hJ'
    · -- here the idempotent is the one where the labels count
      have hi : sideIdem k = 1 := by
        rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) (sideIdem k) with hi | hi
        · exact absurd (w₁₂ (hk.symm.trans hi)) hc
        · exact hi
      rw [e₁₂, p₂₃ hi]
      exact c₁₂.resolve_right fun w => absurd (w.symm.trans hi) (by decide)
    · have hi : sideIdem k = 0 := by
        rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) (sideIdem k) with hi | hi
        · exact hi
        · exact absurd (w₂₃ (hk.symm.trans hi)) hc
      rw [e₂₃, p₁₂ hi]
      exact c₂₃.resolve_right fun w => absurd (w.symm.trans hi) (by decide)
    · rw [e₁, p₃, c₁]
    · rw [e₃, p₁, c₃]
    · rw [e₁₂₃, p₁₂₃, c₁₂₃]
    · rw [e₂, p₂, c₂]

/-- A nonzero coefficient joins generators in the idempotents of its sides. -/
theorem idem_of_block_ne_zero (h : IsLoopCode p₀ edge low P) {k l : Fin 4}
    {x y : BorderedGenerators p₀ low up}
    (hb : block (typeDMatrix p₀ edge low up P) k l x y ≠ 0) :
    sideIdem k = generatorIdem low x.1 ∧ sideIdem l = generatorIdem low y.1 := by
  rw [block_typeDMatrix h.edge_edge h.faceNext_mem] at hb
  by_contra hn
  exact hb (if_neg hn)

/-- **The coefficients of the square vanish.** -/
theorem block_mul_self (h : IsCircleCode p₀ edge low up P) (k l : Fin 4)
    (x z : BorderedGenerators p₀ low up) :
    block (typeDMatrix p₀ edge low up P * typeDMatrix p₀ edge low up P) k l x z = 0 := by
  classical
  set D := typeDMatrix p₀ edge low up P with hD
  rw [block_mul, Matrix.sum_apply]
  simp only [Matrix.mul_apply]
  by_cases hkl : sideIdem k = generatorIdem low x.1 ∧ sideIdem l = generatorIdem low z.1
  swap
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun y _ => ?_
    by_contra hne
    exact hkl ⟨(idem_of_block_ne_zero h.toIsLoopCode (left_ne_zero_of_mul hne)).1,
      (idem_of_block_ne_zero h.toIsLoopCode (right_ne_zero_of_mul hne)).2⟩
  have H := isGluedCode_close (up := up) h.toIsLoopCode
  have hgen : ∀ (w : BorderedGenerators p₀ low up) (j : Fin 4),
      sideIdem j = generatorIdem low w.1 →
        IsGenerator (closeCirc p₀ low up) (closeGenerator p₀ w.1 j) := fun w j hj =>
    H.isGenerator_joinGenerator w.2 (Peripheral.side j).2
      (hj.symm.trans (Peripheral.generatorIdem_side j).symm)
  have heven := ZMod.natCast_eq_zero_iff_even.2
    (even_sum_polygonCount (isNiceClosedCode_close h) (hgen x k hkl.1) (hgen z l hkl.2))
  push_cast at heven
  rw [← heven, ← Fintype.sum_prod_type', ← Finset.sum_filter_of_ne
    (p := fun q : Fin 4 × BorderedGenerators p₀ low up => sideIdem q.1 = generatorIdem low q.2.1)]
  · refine Finset.sum_bij
      (fun q hq => ⟨closeGenerator p₀ q.2.1 q.1, hgen q.2 q.1 (Finset.mem_filter.1 hq).2⟩)
      (fun q _ => Finset.mem_univ _) (fun q _ q' _ e => ?_) (fun w _ => ?_) fun q hq => ?_
    · have e' : closeGenerator p₀ q.2.1 q.1 = closeGenerator p₀ q'.2.1 q'.1 :=
        congrArg Subtype.val e
      have a := congrArg (firstPart (closeVertex p₀)) e'
      have b := congrArg (firstPart ((Equiv.sumComm _ _).trans (closeVertex p₀))) e'
      simp only [closeGenerator, firstPart_joinGenerator q.2.2.1,
        firstPart_joinGenerator q'.2.2.1] at a
      simp only [closeGenerator, secondPart_joinGenerator (Peripheral.side q.1).2.1,
        secondPart_joinGenerator (Peripheral.side q'.1).2.1] at b
      exact Prod.ext (Peripheral.side_bijective.1 (Subtype.ext b)) (Subtype.ext a)
    · obtain ⟨hg₁, hg₂, hid⟩ := H.isBorderedGenerator_firstPart w.2
      obtain ⟨j, hj⟩ := Peripheral.side_bijective.2 ⟨_, hg₂⟩
      have hj' := congrArg Subtype.val hj
      simp only at hj'
      refine ⟨(j, ⟨_, hg₁⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Subtype.ext ?_⟩
      · show sideIdem j = _
        rw [hid, ← hj', Peripheral.generatorIdem_side]
      · show joinGenerator _ _ (Peripheral.side j).1 = _
        rw [hj', joinGenerator_parts]
    · have hq' := (Finset.mem_filter.1 hq).2
      rw [hD, block_eq_polygonCount h.toIsLoopCode x q.2 hkl.1 hq',
        block_eq_polygonCount h.toIsLoopCode q.2 z hq' hkl.2]
  · intro q _ hq
    exact (idem_of_block_ne_zero h.toIsLoopCode (left_ne_zero_of_mul hq)).2

end FloerTheory.BorderedUniqueness.CodeSquare

namespace FloerTheory.BorderedUniqueness

open BorderedFloer BorderedFloer.CurveTwist CodeSquare

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- **The structure matrix of a circle code squares to zero.** -/
theorem typeDMatrix_mul_self (h : IsCircleCode p₀ edge low up P) :
    typeDMatrix p₀ edge low up P * typeDMatrix p₀ edge low up P = 0 := by
  refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (ext x z; rw [block_mul_self h]; rfl)

/-- **A circle code has a type D structure, read off by its structure matrix.** -/
theorem exists_typeD_of_isCircleCode (h : IsCircleCode p₀ edge low up P) :
    ∃ N : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x},
      (∀ x, N.idem x = generatorIdem low x.1) ∧ N.δ = typeDMatrix p₀ edge low up P := by
  refine ⟨{ idem := fun x => generatorIdem low x.1
            δ := typeDMatrix p₀ edge low up P
            idem_mul_δ_mul_idem := fun x y => ?_
            δ_mul_δ := typeDMatrix_mul_self h }, fun _ => rfl, rfl⟩
  have key : ∀ i : ZMod 2, TorusAlgebra.ι i * TorusAlgebra.ι i = TorusAlgebra.ι i := by
    decide +kernel
  simp only [typeDMatrix, ← mul_assoc, key]
  simp only [mul_assoc, key]

end FloerTheory.BorderedUniqueness
