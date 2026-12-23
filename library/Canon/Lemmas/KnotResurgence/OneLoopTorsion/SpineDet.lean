/-
The determinant on the faces of the spine.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CycleBlock
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.LoopFlux
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.TetDet

/-!
# The Neumann–Zagier determinant on the spine

The chains on the edges of the spine have the vectors of a flux on the cusps.  In the integral
frame the boundaries of the discs, the loops and preimages of the standard vectors of the
tetrahedra form a triangular matrix: a block of translations on each cusp and the gluing rows,
scaled, in the triangles.  So the squared determinant of these chains is that of the scaled
gluing matrix divided by the squared parity index of the omitted edges.

## Main definitions

* `TuraevViro.GluedTetrahedra.Decoration.spineFlux`: the fluxes of these chains.

## Main results

* `TuraevViro.GluedTetrahedra.Decoration.sqDet_spine`: the determinant.
-/

noncomputable section

open Finset Equiv Matrix Hyperbolic Hyperbolic.Spinor

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {ι : Type} [Fintype ι]
  [DecidableEq ι]

namespace Decoration

variable (D : T.Decoration)

open Classical in
/-- The fluxes of the boundaries of the discs, of the loops and of preimages of vectors. -/
def spineFlux (F : T.CuspFrame) (L : ι → T.CuspLoop)
    (φ : T.Tet × Fin 3 → T.Tet → Fin 4 → Fin 4 → ℂ) :
    F.FreeVertex ⊕ (T.Edge ⊕ (ι ⊕ T.Tet × Fin 3)) → T.Tet → Fin 4 → Fin 4 → ℂ
  | .inl v => -T.boundaryFlux (Pi.single v.1 1)
  | .inr (.inl e) => D.edgeFlux (Pi.single e 1)
  | .inr (.inr (.inl k)) => T.complexFlux (loopFlux (L k))
  | .inr (.inr (.inr p)) => φ p

open Classical in
/-- The fluxes after the omitted edges are replaced by the ends on the cusps. -/
def keptFlux (F : T.CuspFrame) (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop)
    (φ : T.Tet × Fin 3 → T.Tet → Fin 4 → Fin 4 → ℂ) :
    F.FreeVertex ⊕ ((T.Cusp ⊕ ι) ⊕ ({i // i ∉ Set.range r} ⊕ T.Tet × Fin 3)) →
      T.Tet → Fin 4 → Fin 4 → ℂ
  | .inl v => -T.boundaryFlux (Pi.single v.1 1)
  | .inr (.inl (.inl h)) => D.edgeFlux fun x => (T.cuspIncidence h x : ℂ)
  | .inr (.inl (.inr k)) => T.complexFlux (loopFlux (L k))
  | .inr (.inr (.inl i)) => D.edgeFlux (Pi.single (e i.1) 1)
  | .inr (.inr (.inr p)) => φ p

open Classical in
/-- The replacement multiplies the squared determinant by that of the omitted incidences. -/
theorem sqDet_keptFlux (F : T.CuspFrame) (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet)
    (L : ι → T.CuspLoop) (c : ι ≃ T.Cusp) (φ : T.Tet × Fin 3 → T.Tet → Fin 4 → Fin 4 → ℂ)
    (hcard : Fintype.card T.SideIndex =
      Fintype.card (F.FreeVertex ⊕ (T.Edge ⊕ (ι ⊕ T.Tet × Fin 3)))) :
    (Matrix.of fun x j => T.sideCoords (D.keptFlux F e r L φ j) x).sqDet =
      (Matrix.of fun x j => T.sideCoords (D.spineFlux F L φ j) x).sqDet *
        (Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℂ)).sqDet := by
  let K := {i // i ∉ Set.range r}
  let σ : T.Edge ⊕ (F.FreeVertex ⊕ (ι ⊕ T.Tet × Fin 3)) ≃
      F.FreeVertex ⊕ (T.Edge ⊕ (ι ⊕ T.Tet × Fin 3)) :=
    ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumComm _ _).sumCongr (Equiv.refl _))).trans
      (Equiv.sumAssoc _ _ _)
  let τ : (T.Cusp ⊕ K) ⊕ (F.FreeVertex ⊕ (ι ⊕ T.Tet × Fin 3)) →
      F.FreeVertex ⊕ ((T.Cusp ⊕ ι) ⊕ (K ⊕ T.Tet × Fin 3)) :=
    Sum.elim (Sum.elim (fun h => .inr (.inl (.inl h))) fun i => .inr (.inr (.inl i)))
      (Sum.elim Sum.inl (Sum.elim (fun k => .inr (.inl (.inr k))) fun p => .inr (.inr (.inr p))))
  have hτ : Function.Bijective τ := by
    constructor
    · rintro ((h | i) | (v | k | p)) ((h' | i') | (v' | k' | p')) he <;> simp [τ] at he ⊢ <;>
        exact he
    · rintro (v | (h | k) | i | p)
      exacts [⟨.inr (.inl v), rfl⟩, ⟨.inl (.inl h), rfl⟩, ⟨.inr (.inr (.inl k)), rfl⟩,
        ⟨.inl (.inr i), rfl⟩, ⟨.inr (.inr (.inr p)), rfl⟩]
  let g : ι ⊕ K → T.Edge := Sum.elim (fun k => e (r k)) fun i => e i.1
  have hg : Function.Bijective g := by
    constructor
    · rintro (k | i) (k' | i') he <;> simp [g] at he ⊢
      · exact he
      · exact i'.2 ⟨k, he⟩
      · exact i.2 ⟨k', he.symm⟩
      · exact Subtype.ext he
    · intro x
      by_cases hx : e.symm x ∈ Set.range r
      · obtain ⟨k, hk⟩ := hx
        exact ⟨.inl k, by simp [g, hk]⟩
      · exact ⟨.inr ⟨_, hx⟩, by simp [g]⟩
  let S : Matrix T.Edge (T.Cusp ⊕ K) ℂ := Matrix.of fun x =>
    Sum.elim (fun h => (T.cuspIncidence h x : ℂ)) fun i => if x = e i.1 then 1 else 0
  have hS : S.sqDet = (Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℂ)).sqDet := by
    rw [← sqDet_submatrix S (Equiv.ofBijective g hg) (c.sumCongr (Equiv.refl K)), sqDet_eq_sq]
    let low : Matrix K ι ℂ := Matrix.of fun i k => (T.cuspIncidence (c k) (e i.1) : ℂ)
    have e1 : S.submatrix (Equiv.ofBijective g hg) (c.sumCongr (Equiv.refl K)) = fromBlocks
        ((Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℂ)).submatrix id c) 0 low 1 := by
      ext (k | i) (k' | i') <;> simp [S, g, low, Matrix.one_apply]
      · exact fun he => i'.2 ⟨k, he⟩
      · exact if_congr Subtype.ext_iff.symm rfl rfl
    rw [e1, det_fromBlocks_zero₁₂, det_one, mul_one, ← sqDet_eq_sq]
    exact sqDet_submatrix _ (Equiv.refl ι) c
  let K1 := (Matrix.of fun x j => T.sideCoords (D.spineFlux F L φ j) x).submatrix id σ
  have hC : (Matrix.of fun x j => T.sideCoords (D.keptFlux F e r L φ j) x).submatrix id
      (Equiv.ofBijective τ hτ) = K1 * fromBlocks S 0 0 1 := by
    have hlin : ∀ (k : T.Edge → ℂ) (y : T.SideIndex), T.sideCoords (D.edgeFlux k) y =
        ∑ x, T.sideCoords (D.edgeFlux (Pi.single x 1)) y * k x := by
      intro k y
      simp only [sideCoords, edgeFlux, sum_mul, mul_assoc]
      rw [sum_comm]
      refine sum_congr rfl fun π _ => ?_
      rw [← mul_sum]
      refine congrArg (D.sideLen _ _ _ _ * ·) ?_
      simp [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Pi.single_apply]
    ext y ((h | i) | x)
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [τ, K1, σ, S, keptFlux, spineFlux, hlin fun x => (T.cuspIncidence h x : ℂ)]
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [τ, K1, σ, S, keptFlux, spineFlux]
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      rcases x with v | k | p <;>
        simp [τ, K1, σ, keptFlux, spineFlux, Matrix.one_apply]
  have hK : Fintype.card T.Edge = Fintype.card (T.Cusp ⊕ K) := by
    rw [← Fintype.card_of_bijective hg, Fintype.card_sum, Fintype.card_sum, Fintype.card_congr c]
  rw [← sqDet_submatrix _ (Equiv.refl _) (Equiv.ofBijective τ hτ)]
  refine (congrArg Matrix.sqDet hC).trans ?_
  rw [sqDet_mul _ _ (by rw [hcard, Fintype.card_congr σ]) (by simp [hK]),
    sqDet_fromBlocks_zero₂₁ _ _ _ hK rfl, hS, sqDet_eq_sq, det_one, one_pow, mul_one]
  exact congrArg (· * _) (sqDet_submatrix _ (Equiv.refl _) σ)

omit [Fintype ι] [DecidableEq ι] in
/-- Every kept column is a flux. -/
theorem isFlux_keptFlux (hT : T.IsOrientedIdeal) (F : T.CuspFrame) (e : T.Tet ≃ T.Edge)
    (r : ι ↪ T.Tet) (L : ι → T.CuspLoop) (φ : T.Tet × Fin 3 → T.Tet → Fin 4 → Fin 4 → ℂ)
    (hself : ∀ p t a, φ p t a a = 0)
    (hglue : ∀ p t a b, a ≠ b →
      φ p (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -φ p t a b)
    (j : F.FreeVertex ⊕ ((T.Cusp ⊕ ι) ⊕ ({i // i ∉ Set.range r} ⊕ T.Tet × Fin 3))) :
    (∀ t a, D.keptFlux F e r L φ j t a a = 0) ∧ ∀ t a b, a ≠ b →
      D.keptFlux F e r L φ j (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 =
        -D.keptFlux F e r L φ j t a b := by
  rcases j with v | (h | k) | i | p
  · exact ⟨fun t a => by simp [keptFlux, boundaryFlux_self], fun t a b hab => by
      simp [keptFlux, (isCuspCycle_boundaryFlux hT _).glue t a b hab]⟩
  · simp only [keptFlux]
    exact ⟨fun t a => D.edgeFlux_self _ t a, fun t a b hab => D.edgeFlux_glue hT _ t hab⟩
  · simp only [keptFlux]
    have := (isCuspCycle_of_mem (loopFlux_mem_cuspCycles (L k))).map
    exact ⟨this.apply_self, this.glue⟩
  · simp only [keptFlux]
    exact ⟨fun t a => D.edgeFlux_self _ t a, fun t a b hab => D.edgeFlux_glue hT _ t hab⟩
  · exact ⟨hself p, hglue p⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The sums of the cycles among the kept columns are zero. -/
theorem sum_keptFlux_cycle (F : T.CuspFrame) (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet)
    (L : ι → T.CuspLoop) (φ : T.Tet × Fin 3 → T.Tet → Fin 4 → Fin 4 → ℂ) (j : T.Cusp ⊕ ι)
    (t : T.Tet) (a : Fin 4) : ∑ b, D.keptFlux F e r L φ (.inr (.inl j)) t a b = 0 := by
  classical
  rcases j with h | k
  · simp only [keptFlux, D.edgeFlux_cuspIncidence]
    by_cases ha : T.cuspAt t a = h <;> simp [ha, ← mul_sum, D.sum_sideVec]
  · simp only [keptFlux]
    exact (isCuspCycle_of_mem (loopFlux_mem_cuspCycles (L k))).map.sum_eq_zero t a

omit [Fintype ι] [DecidableEq ι] in
/-- The cycles among the kept columns lie on their cusps. -/
theorem keptFlux_cycle_off (F : T.CuspFrame) (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet)
    (L : ι → T.CuspLoop) (c : ι ≃ T.Cusp)
    (hc : ∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k)
    (φ : T.Tet × Fin 3 → T.Tet → Fin 4 → Fin 4 → ℂ) (j : T.Cusp ⊕ ι)
    (t : T.Tet) (a : Fin 4) (ha : T.cuspAt t a ≠ Sum.elim id c j) (b : Fin 4) :
    D.keptFlux F e r L φ (.inr (.inl j)) t a b = 0 := by
  classical
  rcases j with h | k
  · simp only [keptFlux, D.edgeFlux_cuspIncidence]
    exact if_neg ha
  · simp only [keptFlux]
    show ((loopFlux (L k) t a b : ℤ) : ℂ) = 0
    rw [eq_zero_of_mem_cuspCycles (loopFlux_mem_cuspCycles (L k)) (t := t) (a := a)
        (by rw [hc k]; exact ha) b,
      Int.cast_zero]

open Classical in
/-- The block of the cycles: the doubled translations. -/
theorem sqDet_cycleBlock (hT : T.IsTorusCusped) (F : T.CuspFrame) (e : T.Tet ≃ T.Edge)
    (r : ι ↪ T.Tet) (L : ι → T.CuspLoop) (c : ι ≃ T.Cusp)
    (hc : ∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k)
    (φ : T.Tet × Fin 3 → T.Tet → Fin 4 → Fin 4 → ℂ) (co : T.Cusp ⊕ ι → F.Index → ℂ)
    (hco : ∀ j t a b, D.keptFlux F e r L φ (.inr (.inl j)) t a b =
      ∑ i, co j i * (F.flux i t a b : ℂ)) :
    (Matrix.of fun x j => co j (.inr (.inl x))).sqDet =
      ∏ k, (2 * T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k)))) ^ 2 := by
  set H : Matrix (T.Cusp × Bool) (T.Cusp ⊕ ι) ℂ := Matrix.of fun x j => co j (.inr (.inl x))
  let rows : T.Cusp × Fin 2 ≃ T.Cusp × Bool := (Equiv.refl _).prodCongr finTwoEquiv
  let cols : T.Cusp × Fin 2 → T.Cusp ⊕ ι := fun x => ![.inl x.1, .inr (c.symm x.1)] x.2
  have hcols : Function.Bijective cols := by
    constructor
    · rintro ⟨h, s⟩ ⟨h', s'⟩ he
      fin_cases s <;> fin_cases s' <;> simp [cols] at he ⊢ <;> exact he
    · rintro (h | k)
      exacts [⟨(h, 0), rfl⟩, ⟨(c k, 1), by simp [cols]⟩]
  let m : T.Cusp → Matrix (Fin 2) (Fin 2) ℂ := fun h =>
    Matrix.of fun s s' => H (h, finTwoEquiv s) (cols (h, s'))
  have e2 : H.submatrix rows (Equiv.ofBijective cols hcols) =
      (blockDiagonal m).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨h, s⟩ ⟨h', s'⟩
    by_cases hh : h = h'
    · subst hh
      simp [rows, m, blockDiagonal_apply]
    · simp only [submatrix_apply, blockDiagonal_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
        if_neg hh]
      refine F.coord_eq_zero hT (D.sum_keptFlux_cycle F e r L φ (cols (h', s'))) (hco _)
        (h := h') hh
        (fun t a ha => D.keptFlux_cycle_off F e r L c hc φ _ t a ?_) _
      fin_cases s' <;> simpa [cols] using ha
  rw [← sqDet_submatrix H rows (Equiv.ofBijective cols hcols), e2, sqDet_submatrix, sqDet_eq_sq,
    det_blockDiagonal, ← prod_pow, ← Equiv.prod_comp c]
  refine prod_congr rfl fun k _ => ?_
  have hψ := (isCuspCycle_of_mem (loopFlux_mem_cuspCycles (L k))).map
  have h2 := F.det_coords hT hψ (D.sum_keptFlux_cycle F e r L φ (.inl (c k))) (hco (.inl (c k)))
    (d := co (.inr k)) (fun t a b => hco (.inr k) t a b) (h := c k)
    fun t a ha b => D.keptFlux_cycle_off F e r L c hc φ (.inr k) t a ha b
  have hp : T.cuspPairing (D.edgeFlux fun x => (T.cuspIncidence (c k) x : ℂ))
      (T.complexFlux (loopFlux (L k))) =
      2 * T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k))) := by
    rw [← cuspPairing_smul_left, ← sub_eq_zero, sub_eq_add_neg, ← neg_one_mul,
      ← cuspPairing_smul_left, ← cuspPairing_add_left]
    refine cuspPairing_eq_zero_of_disjoint fun t a => ?_
    by_cases ha : T.cuspAt t a = c k
    · refine Or.inl fun b => ?_
      simp [D.edgeFlux_cuspIncidence, ha]
    · exact Or.inr fun b => D.keptFlux_cycle_off F e r L c hc φ (.inr k) t a ha b
  rw [show D.keptFlux F e r L φ (.inr (.inl (.inl (c k)))) =
    D.edgeFlux (fun x => (T.cuspIncidence (c k) x : ℂ)) from rfl, hp] at h2
  rw [← h2, det_fin_two]
  refine congrArg (· ^ 2) ?_
  simp [m, H, cols, show (finTwoEquiv : Fin 2 → Bool) 0 = false from rfl,
    show (finTwoEquiv : Fin 2 → Bool) 1 = true from rfl]
  ring

open Classical in
/-- The block of the triangles: the gluing rows times the relations. -/
theorem sqDet_triangleBlock (hT : T.IsTorusCusped) (F : T.CuspFrame) (e : T.Tet ≃ T.Edge)
    (r : ι ↪ T.Tet) (L : ι → T.CuspLoop) (c : ι ≃ T.Cusp)
    (hc : ∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k)
    (φ : T.Tet × Fin 3 → T.Tet → Fin 4 → Fin 4 → ℂ) (hself : ∀ p t a, φ p t a a = 0)
    (hglue : ∀ p t a b, a ≠ b →
      φ p (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -φ p t a b)
    (hB : Fintype.card F.FreeTriangle =
      Fintype.card ({i // i ∉ Set.range r} ⊕ T.Tet × Fin 3)) :
    (Matrix.of fun (y : F.FreeTriangle) j =>
        ∑ b, D.keptFlux F e r L φ (.inr (.inr j)) y.1.1 y.1.2 b).sqDet *
        ∏ k, (2 * T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k)))) ^ 2 =
      (Matrix.of fun (x : T.Tet × Fin 4) j => Sum.elim (fun p => ∑ b, φ p x.1 x.2 b)
        (fun i => D.relCoeff x.1 x.2 * D.scaledMatrix e r L i x.1) j).sqDet := by
  let K := {i // i ∉ Set.range r}
  have hroot := F.card_freeTriangle
  set B : Matrix F.FreeTriangle (K ⊕ T.Tet × Fin 3) ℂ := Matrix.of fun y j =>
    ∑ b, D.keptFlux F e r L φ (.inr (.inr j)) y.1.1 y.1.2 b
  let Full : Matrix (T.Tet × Fin 4) (T.Tet × Fin 3 ⊕ T.Tet) ℂ :=
    Matrix.of fun x j => Sum.elim (fun p => ∑ b, φ p x.1 x.2 b)
      (fun i => D.relCoeff x.1 x.2 * D.scaledMatrix e r L i x.1) j
  let perm : (K ⊕ T.Tet × Fin 3) ⊕ ι → T.Tet × Fin 3 ⊕ T.Tet :=
    Sum.elim (Sum.elim (fun i => .inr i.1) Sum.inl) fun k => .inr (r k)
  have hperm : Function.Bijective perm := by
    constructor
    · rintro ((i | p) | k) ((i' | p') | k') he <;> simp [perm] at he ⊢
      · exact Subtype.ext he
      · exact i.2 ⟨k', he.symm⟩
      · exact he
      · exact i'.2 ⟨k, he⟩
      · exact he
    · rintro (p | i)
      · exact ⟨.inl (.inr p), rfl⟩
      · by_cases hi : i ∈ Set.range r
        · obtain ⟨k, rfl⟩ := hi
          exact ⟨.inr k, rfl⟩
        · exact ⟨.inl (.inl ⟨i, hi⟩), rfl⟩
  let E : Matrix (F.FreeTriangle ⊕ T.Cusp) (T.Tet × Fin 4) ℂ := Matrix.of fun y x =>
    Sum.elim (fun y => if x = y.1 then 1 else 0)
      (fun h => if T.cuspAt x.1 x.2 = h then 1 else 0) y
  have hsums : ∀ (j : K ⊕ T.Tet × Fin 3) (x : T.Tet × Fin 4),
      Full x (perm (.inl j)) = ∑ b, D.keptFlux F e r L φ (.inr (.inr j)) x.1 x.2 b := by
    rintro (i | p) x
    · simp only [keptFlux, D.sum_edgeFlux_single]
      simp [Full, perm, scaledMatrix, gluingMatrix,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => i.2 ⟨k, hk⟩ : ¬∃ k, r k = i.1)]
    · rfl
  have hEF : E * Full.submatrix id (Equiv.ofBijective perm hperm) =
      fromBlocks B (Matrix.of fun y k => Full y.1 (.inr (r k))) 0
        (Matrix.of fun h k => if c k = h
          then -2 * T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k))) else 0) := by
    ext (y | h) (j | k)
    · simp [Matrix.mul_apply, E, B, hsums]
    · simp [Matrix.mul_apply, E, perm]
    · have hf := D.isFlux_keptFlux hT.1 F e r L φ hself hglue (.inr (.inr j))
      obtain ⟨d, hd⟩ := F.exists_coords hT hf.1 hf.2
      have h1 := F.sum_cusp hT hd h
      simp only [Matrix.mul_apply, E, Matrix.of_apply, Sum.elim_inr, submatrix_apply, id_eq,
        Equiv.ofBijective_apply, hsums, ite_mul, one_mul, zero_mul, fromBlocks_apply₂₁,
        Matrix.zero_apply]
      rw [← sum_filter]
      exact h1
    · have h1 := D.sum_loopRow (L k) h
      rw [hc k] at h1
      simp only [Matrix.mul_apply, E, Matrix.of_apply, Sum.elim_inr, submatrix_apply, id_eq,
        Equiv.ofBijective_apply, perm, Full, scaledMatrix, gluingMatrix, ite_mul, one_mul,
        zero_mul, fromBlocks_apply₂₂, r.injective.extend_apply, Fintype.sum_prod_type]
      exact h1
  have hcardE : Fintype.card (F.FreeTriangle ⊕ T.Cusp) = Fintype.card (T.Tet × Fin 4) := by
    rw [Fintype.card_sum, hroot, Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hE : E.sqDet = 1 := by
    let g : F.FreeTriangle ⊕ T.Cusp → T.Tet × Fin 4 := Sum.elim Subtype.val F.root
    have hg : Function.Bijective g := by
      refine (Fintype.bijective_iff_injective_and_card g).2 ⟨?_, hcardE⟩
      rintro (y | h) (y' | h') he <;> simp [g] at he ⊢
      · exact Subtype.ext he
      · exact y.2 (by rw [he, F.cuspAt_root])
      · exact y'.2 (by rw [← he, F.cuspAt_root])
      · rw [← F.cuspAt_root h, he, F.cuspAt_root]
    let low : Matrix T.Cusp F.FreeTriangle ℂ :=
      Matrix.of fun h y => if T.cuspAt y.1.1 y.1.2 = h then 1 else 0
    have e2 : E.submatrix (Equiv.refl _) (Equiv.ofBijective g hg) = fromBlocks 1 0 low 1 := by
      ext (y | h) (y' | h') <;>
        simp [E, g, low, Matrix.one_apply, Subtype.ext_iff, F.cuspAt_root, eq_comm]
      intro he
      exact y.2 (by rw [he, F.cuspAt_root])
    rw [← sqDet_submatrix E (Equiv.refl _) (Equiv.ofBijective g hg), e2, sqDet_eq_sq,
      det_fromBlocks_zero₁₂]
    simp
  have hdiag : (Matrix.of fun h k => if c k = h
      then -2 * T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k))) else 0).sqDet =
      ∏ k, (2 * T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k)))) ^ 2 := by
    rw [← sqDet_submatrix _ c (Equiv.refl ι), sqDet_eq_sq]
    have e2 : ((Matrix.of fun h k => if c k = h
        then -2 * T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k))) else 0).submatrix c
          (Equiv.refl ι)) = diagonal fun k =>
            -2 * T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k))) := by
      ext k k'
      by_cases hk : k = k'
      · simp [hk]
      · simp [hk, Ne.symm hk]
    rw [e2, det_diagonal, ← prod_pow]
    exact prod_congr rfl fun k _ => by ring
  have h3 := congrArg Matrix.sqDet hEF
  rw [sqDet_mul _ _ hcardE (by
      rw [← hcardE, Fintype.card_sum, Fintype.card_sum, hB, Fintype.card_congr c]),
    sqDet_fromBlocks_zero₂₁ _ _ _ hB (Fintype.card_congr c).symm, hE, one_mul, hdiag] at h3
  rw [← h3]
  exact sqDet_submatrix Full (Equiv.refl _) (Equiv.ofBijective perm hperm)

open Classical in
/-- **The determinant in the sides**: the kept fluxes give the gluing rows times the relations,
with preimages of vectors. -/
theorem sqDet_keptFlux_eq (hT : T.IsTorusCusped) (F : T.CuspFrame) (e : T.Tet ≃ T.Edge)
    (r : ι ↪ T.Tet) (L : ι → T.CuspLoop) (c : ι ≃ T.Cusp)
    (hc : ∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k)
    (φ : T.Tet × Fin 3 → T.Tet → Fin 4 → Fin 4 → ℂ) (hself : ∀ p t a, φ p t a a = 0)
    (hglue : ∀ p t a b, a ≠ b →
      φ p (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -φ p t a b) :
    (Matrix.of fun x j => T.sideCoords (D.keptFlux F e r L φ j) x).sqDet =
      (Matrix.of fun (x : T.Tet × Fin 4) j => Sum.elim (fun p => ∑ b, φ p x.1 x.2 b)
        (fun i => D.relCoeff x.1 x.2 * D.scaledMatrix e r L i x.1) j).sqDet := by
  let K := {i // i ∉ Set.range r}
  have hflux := D.isFlux_keptFlux hT.1 F e r L φ hself hglue
  -- coordinates in the frame
  choose co₀ hco₀ using fun j => F.exists_coords hT (hflux j).1 (hflux j).2
  let co : _ → F.Index → ℂ := Sum.elim (fun v => -Pi.single (Sum.inl v) 1) fun j => co₀ (.inr j)
  have hco : ∀ j t a b, D.keptFlux F e r L φ j t a b = ∑ i, co j i * (F.flux i t a b : ℂ) := by
    rintro (v | j) t a b
    · simp only [co, Sum.elim_inl, Pi.neg_apply, neg_mul, sum_neg_distrib, Pi.single_apply,
        ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, keptFlux]
      exact congrArg Neg.neg
        (congrFun (congrFun (congrFun (F.complexFlux_flux_inl v).symm t) a) b)
    · exact hco₀ (.inr j) t a b
  let W : Matrix F.Index (F.FreeVertex ⊕ ((T.Cusp ⊕ ι) ⊕ (K ⊕ T.Tet × Fin 3))) ℂ :=
    Matrix.of fun i j => co j i
  have hUW : (Matrix.of fun x j => T.sideCoords (D.keptFlux F e r L φ j) x) =
      F.matrix.map (Int.castRingHom ℂ) * W := by
    ext x j
    rw [Matrix.mul_apply]
    exact (hco j _ _ _).trans (sum_congr rfl fun i _ => mul_comm _ _)
  let H : Matrix (T.Cusp × Bool) (T.Cusp ⊕ ι) ℂ :=
    Matrix.of fun x j => co₀ (.inr (.inl j)) (.inr (.inl x))
  let B : Matrix F.FreeTriangle (K ⊕ T.Tet × Fin 3) ℂ := Matrix.of fun y j =>
    ∑ b, D.keptFlux F e r L φ (.inr (.inr j)) y.1.1 y.1.2 b
  let X : Matrix F.FreeVertex ((T.Cusp ⊕ ι) ⊕ (K ⊕ T.Tet × Fin 3)) ℂ :=
    Matrix.of fun v j => co₀ (.inr j) (.inl v)
  let X' : Matrix (T.Cusp × Bool) (K ⊕ T.Tet × Fin 3) ℂ :=
    Matrix.of fun x j => co₀ (.inr (.inr j)) (.inr (.inl x))
  have hW : W = fromBlocks (-1) X 0 (fromBlocks H X' 0 B) := by
    ext (v | x | y) (v' | j | j')
    · simp [W, co, Matrix.one_apply, Pi.single_apply]
    · rfl
    · rfl
    · simp [W, co]
    · rfl
    · rfl
    · simp [W, co]
    · exact (F.triangle_coord hT (hco₀ (.inr (.inl j))) y).trans
        (D.sum_keptFlux_cycle F e r L φ j _ _)
    · exact F.triangle_coord hT (hco₀ (.inr (.inr j'))) y
  have hH : Fintype.card (T.Cusp × Bool) = Fintype.card (T.Cusp ⊕ ι) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_congr c]
    ring
  have hK : Fintype.card K + Fintype.card ι = Fintype.card T.Tet := by
    have e2 : Fintype.card {i // ¬i ∉ Set.range r} = Fintype.card ι := Fintype.card_congr
      ((Equiv.subtypeEquivRight fun i => not_not).trans (Equiv.ofInjective r r.injective).symm)
    rw [← e2, ← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl _)]
  have hroot := F.card_freeTriangle
  have hB : Fintype.card F.FreeTriangle = Fintype.card (K ⊕ T.Tet × Fin 3) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_congr c] at *
    omega
  have hidx : Fintype.card F.Index =
      Fintype.card (F.FreeVertex ⊕ ((T.Cusp ⊕ ι) ⊕ (K ⊕ T.Tet × Fin 3))) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum (α := F.FreeVertex),
      Fintype.card_sum (α := T.Cusp ⊕ ι), hH, hB]
  rw [hUW, sqDet_mul _ _ (F.card_index hT) hidx, sqDet_map, F.sqDet_matrix hT, map_one, one_mul,
    hW, sqDet_fromBlocks_zero₂₁ _ _ _ rfl (by simp [hH, hB]),
    sqDet_fromBlocks_zero₂₁ _ _ _ hH hB, sqDet_eq_sq, det_neg, det_one, mul_one, ← pow_mul,
    Even.neg_one_pow (even_two.mul_left _), one_mul,
    D.sqDet_cycleBlock hT F e r L c hc φ (fun j => co₀ (.inr (.inl j))) (fun j => hco₀ _),
    mul_comm, D.sqDet_triangleBlock hT F e r L c hc φ hself hglue hB]

open Classical in
/-- **The Neumann–Zagier determinant on the spine.** -/
theorem sqDet_spine (hT : T.IsTorusCusped) (F : T.CuspFrame) (e : T.Tet ≃ T.Edge)
    (r : ι ↪ T.Tet) (L : ι → T.CuspLoop) (c : ι ≃ T.Cusp)
    (hc : ∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k)
    (hinc : (Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℂ)).sqDet = 4)
    (φ : T.Tet × Fin 3 → T.Tet → Fin 4 → Fin 4 → ℂ) (hself : ∀ p t a, φ p t a a = 0)
    (hglue : ∀ p t a b, a ≠ b →
      φ p (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -φ p t a b)
    (hφ : ∀ p t i, D.tetVec (fun x => ∑ b, φ p x.1 x.2 b) t i = if (t, i) = p then 1 else 0) :
    (Matrix.of fun (p : T.Face × Fin 3) j => D.faceVec (D.spineFlux F L φ j) p.1 p.2).sqDet * 4 =
      (D.scaledMatrix e r L).det ^ 2 := by
  let g : T.Face × Fin 3 → T.SideIndex := fun p =>
    ⟨(p.1, (T.side (p.1, false)).2.succAbove p.2), Fin.succAbove_ne _ _⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨f, i⟩ ⟨f', i'⟩ he
      obtain ⟨rfl, he⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 he)
      exact Prod.ext rfl (Fin.succAbove_right_injective he)
    · rintro ⟨⟨f, a⟩, ha⟩
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq ha
      exact ⟨(f, i), Subtype.ext (Prod.ext rfl hi)⟩
  let A : Matrix (T.Face × Fin 3) T.SideIndex ℂ := Matrix.of fun p x =>
    if x.1.1 = p.1 then sqVec (D.v (T.side (p.1, false)).1 x.1.2) p.2 else 0
  have hselfs : ∀ j t a, D.spineFlux F L φ j t a a = 0 := by
    rintro (v | e | k | p) t a
    · simp [spineFlux, boundaryFlux_self]
    · exact D.edgeFlux_self _ t a
    · simp [spineFlux, complexFlux,
        (isCuspCycle_of_mem (loopFlux_mem_cuspCycles (L k))).apply_self]
    · exact hself p t a
  have hA : (Matrix.of fun (p : T.Face × Fin 3) j => D.faceVec (D.spineFlux F L φ j) p.1 p.2) =
      A * Matrix.of fun x j => T.sideCoords (D.spineFlux F L φ j) x := by
    ext ⟨f, i⟩ j
    simp only [Matrix.mul_apply, A, Matrix.of_apply, faceVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [← (Equiv.ofBijective g hg).sum_comp, Fintype.sum_prod_type, sum_eq_single f]
    · rw [Fin.sum_univ_succAbove _ (T.side (f, false)).2, hselfs, zero_mul, zero_add]
      simp [g, sideCoords, mul_comm]
    · intro f' _ hf
      simp [g, hf]
    · simp
  have hAd : A.sqDet =
      (∏ f : T.Face, D.sideDet (T.side (f, false)).1 (T.side (f, false)).2) ^ 2 := by
    rw [← sqDet_submatrix A (Equiv.refl _) (Equiv.ofBijective g hg), sqDet_eq_sq]
    let m : T.Face → Matrix (Fin 3) (Fin 3) ℂ := fun f => (Matrix.of fun i =>
      sqVec (D.v (T.side (f, false)).1 ((T.side (f, false)).2.succAbove i)))ᵀ
    have e2 : A.submatrix (Equiv.refl _) (Equiv.ofBijective g hg) =
        (blockDiagonal m).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
      ext ⟨f, i⟩ ⟨f', j⟩
      by_cases hf : f = f'
      · subst hf; simp [A, g, m, blockDiagonal_apply]
      · simp [A, g, m, blockDiagonal_apply, hf, Ne.symm hf]
    rw [e2, det_submatrix_equiv_self, det_blockDiagonal]
    simp only [m, det_transpose]
    rfl
  have hcard : Fintype.card T.SideIndex =
      Fintype.card (F.FreeVertex ⊕ (T.Edge ⊕ (ι ⊕ T.Tet × Fin 3))) := by
    have h1 := Fintype.card_of_bijective hg
    have h2 : 4 * Fintype.card T.Tet = 2 * Fintype.card T.Face := by
      have := Fintype.card_congr T.side
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at this
      omega
    have hpoint := F.card_freeVertex
    rw [card_cuspVertex hT.1] at hpoint
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_congr c,
      hT.card_edge_eq_card_tet] at *
    omega
  have hT0 : (∏ t, D.sideDet t 0) ^ 2 ≠ 0 := by
    refine pow_ne_zero _ (prod_ne_zero_iff.2 fun t _ h => ?_)
    have h1 := D.sideDet_sq t 0
    rw [h, zero_pow two_ne_zero, eq_comm, prod_eq_zero_iff] at h1
    obtain ⟨s, -, hs⟩ := h1
    obtain ⟨a, b, hab, rfl⟩ := TetEdge.exists_join s
    rw [show T.edge t (TetEdge.join a b) = T.joinEdge t a b from rfl,
      D.edgeAreaSq_joinEdge t hab] at hs
    exact D.w_ne t hab (pow_eq_zero_iff two_ne_zero |>.1 hs)
  have h1 := D.sqDet_keptFlux F e r L c φ hcard
  rw [hinc, D.sqDet_keptFlux_eq hT F e r L c hc φ hself hglue] at h1
  have h2 := D.sqDet_tetWeights (fun p x => ∑ b, φ p x.1 x.2 b) hφ (D.scaledMatrix e r L)
  rw [h1] at h2
  have h3 := D.prod_face_det_sq
  refine mul_right_cancel₀ hT0 ?_
  rw [hA, sqDet_mul _ _ (Fintype.card_of_bijective hg) hcard, hAd]
  linear_combination
    (∏ f : T.Face, D.sideDet (T.side (f, false)).1 (T.side (f, false)).2) ^ 2 * h2 +
    (D.scaledMatrix e r L).det ^ 2 * h3

end Decoration

end TuraevViro.GluedTetrahedra

end
