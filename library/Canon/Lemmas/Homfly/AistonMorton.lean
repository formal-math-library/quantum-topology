/-
The elements of Aiston and Morton under traces on the skein algebras of braids.
-/
import Canon.Homfly.AistonMorton
import Canon.Lemmas.Hecke.Reverse
import Canon.Lemmas.Hecke.Seminormal.YoungIdempotent
import Canon.Lemmas.Braid.SortBraid
import Canon.Lemmas.Homfly.SkeinAlgebra
import Canon.Lemmas.Homfly.SkeinOfHecke
import Canon.Lemmas.Young.Reading
import Mathlib.RingTheory.Algebraic.Basic

/-!
# The elements of Aiston and Morton in the Hecke algebra

With `c = x⁻¹ s` and `t = s ^ 2`, the map `T i ↦ c σ_i` carries the Hecke algebra with
`(T - t) (T + 1) = 0` to the skein algebra with `x⁻¹ σ - x σ⁻¹ = s - s⁻¹`; over a field it
identifies the two.  Under it the element of Aiston and Morton of a diagram is the reverse of the
element `A T_β B T_β⁻¹` of the two reading tableaux, so over a field, for transcendental `s`, it
squares to a non-zero multiple of itself.

## Main results

* `Homfly.heckeToSkeinHom`: the map, over a commutative ring.
* `Homfly.heckeToSkein`: the identification over a field.
* `Homfly.exists_youngElt`: the element of Aiston and Morton as the image of `A T_β B T_β⁻¹`.
* `Homfly.exists_smul_mul_self`: the quasi-idempotent law in the skein algebra.
* `Homfly.aistonMortonElement_eq_skeinClass`: the element as a class of braids.
-/

open Equiv Finset HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

namespace List

/-- A product of multiples by one scalar is the product multiplied by a power of it. -/
theorem prod_map_smul_const {ι R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (c : R)
    (f : ι → A) (w : List ι) :
    (w.map fun i => c • f i).prod = c ^ w.length • (w.map f).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
      smul_mul_smul_comm, pow_succ']

end List

namespace HeckeAlgebraB.ContentRep

/-- Reversal takes the lift of a permutation to the lift of the inverse permutation. -/
theorem rev_permT {R : Type*} [CommRing R] (t : Rˣ) {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    rev ((t : R) - 1) (t : R) (permT t π) = permT t π⁻¹ := by
  obtain ⟨w, rfl, hw⟩ := Garside.Perm.exists_isReduced π
  rw [← Garside.Perm.wordPerm_reverse, permT, permT,
    Garside.Perm.permBraid_wordPerm (braidRel_genT t) hw,
    Garside.Perm.permBraid_wordPerm (braidRel_genT t) hw.reverse, List.map_reverse]
  clear hw
  induction w with
  | nil => exact rev_one _ _
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, rev_mul, ih, List.reverse_cons, List.prod_append,
      List.prod_singleton]
    exact congrArg _ (rev_T _ _ (n := m + 1) i)

/-- Reversal fixes a weighted sum over a stabiliser. -/
theorem rev_stabSum {R : Type*} [CommRing R] (t : Rˣ) {m : ℕ} {ι : Type*} [DecidableEq ι] (c : R)
    (f : Fin (m + 1) → ι) :
    rev ((t : R) - 1) (t : R) (Garside.Perm.stabSum (genT t) c f) =
      Garside.Perm.stabSum (genT t) c f := by
  rw [Garside.Perm.stabSum, map_sum]
  refine Finset.sum_nbij' (fun π => π⁻¹) (fun π => π⁻¹)
    (fun π h => Garside.Perm.inv_mem_colourStab h) (fun π h => Garside.Perm.inv_mem_colourStab h)
    (fun π _ => inv_inv π) (fun π _ => inv_inv π) fun π _ => ?_
  rw [map_smul, Garside.Perm.invCount_inv]
  exact congrArg _ (rev_permT t π)

end HeckeAlgebraB.ContentRep

namespace Homfly

section CommRing

variable {K : Type*} [CommRing K] (x s : Kˣ) {z : K} (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K))

/-- The class in the skein algebra of a combination of braids. -/
noncomputable def braidSkeinClass (t z : K) (n : ℕ) :
    MonoidAlgebra K (Braid.BraidGroup n) →ₐ[K] SkeinAlgebra K t z n :=
  MonoidAlgebra.lift K (SkeinAlgebra K t z n) (Braid.BraidGroup n) (SkeinAlgebra.ofBraid t z)

/-- The class of a multiple of a braid. -/
theorem braidSkeinClass_single (t z : K) {n : ℕ} (g : Braid.BraidGroup n) (r : K) :
    braidSkeinClass t z n (MonoidAlgebra.single g r) = r • SkeinAlgebra.ofBraid t z g :=
  MonoidAlgebra.lift_single _ _ _

include hz in
/-- The multiples `x⁻¹ s σ_i` satisfy the quadratic relation with the parameter `t = s ^ 2`. -/
theorem smul_σ_mul_self {n : ℕ} (i : Fin (n - 1)) :
    (((x⁻¹ * s : Kˣ) : K) • SkeinAlgebra.ofBraid ((x⁻¹ : Kˣ) : K) z (Braid.BraidGroup.σ i)) *
        (((x⁻¹ * s : Kˣ) : K) • SkeinAlgebra.ofBraid _ z (Braid.BraidGroup.σ i)) =
      (((s * s : Kˣ) : K) - 1) •
          (((x⁻¹ * s : Kˣ) : K) • SkeinAlgebra.ofBraid _ z (Braid.BraidGroup.σ i)) +
        algebraMap K (SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n) ((s * s : Kˣ) : K) := by
  rw [smul_mul_smul_comm, SkeinAlgebra.σ_mul_self, smul_add, smul_smul, smul_smul,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, hz]
  simp only [Units.val_mul]
  have h1 : ((x⁻¹ : Kˣ) : K) * (x : K) = 1 := Units.inv_mul x
  have h2 : (s : K) * ((s⁻¹ : Kˣ) : K) = 1 := Units.mul_inv s
  congr 2
  · linear_combination ((x⁻¹ : Kˣ) : K) * (s : K) * ((s : K) * (s : K) -
      (s : K) * ((s⁻¹ : Kˣ) : K)) * h1 - ((x⁻¹ : Kˣ) : K) * (s : K) * h2
  · linear_combination (s : K) * (s : K) * (((x⁻¹ : Kˣ) : K) * (x : K) + 1) * h1

/-- The map of the Hecke algebra at `t = s ^ 2` to the skein algebra, sending `T i` to
`x⁻¹ s σ_i`. -/
noncomputable def heckeToSkeinHom (n : ℕ) :
    HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n →ₐ[K]
      SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n :=
  HeckeAlgebraB.lift _ _
    (fun i => ((x⁻¹ * s : Kˣ) : K) • SkeinAlgebra.ofBraid _ z (Braid.BraidGroup.σ i))
    (smul_σ_mul_self x s hz)
    (fun i j h => by
      simp only [smul_mul_smul_comm, ← map_mul]
      rw [Braid.BraidGroup.σ_braid h.symm])
    (fun i j h => by
      simp only [smul_mul_smul_comm, ← map_mul]
      rw [Braid.BraidGroup.σ_comm h])

/-- The image of a generator. -/
theorem heckeToSkeinHom_T {n : ℕ} (i : Fin (n - 1)) :
    heckeToSkeinHom x s hz n (T _ _ i) =
      ((x⁻¹ * s : Kˣ) : K) • SkeinAlgebra.ofBraid _ z (Braid.BraidGroup.σ i) :=
  HeckeAlgebraB.lift_T _ _ _ _ _ _ i

/-- The image of the lift of a permutation is a multiple of its positive braid. -/
theorem heckeToSkeinHom_permT {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    heckeToSkeinHom x s hz (m + 1) (permT (s * s) π) =
      ((x⁻¹ * s : Kˣ) : K) ^ Garside.Perm.invCount π •
        SkeinAlgebra.ofBraid _ z (Hecke.positivePermBraid π) := by
  obtain ⟨w, rfl, hw⟩ := Garside.Perm.exists_isReduced π
  have h : Hecke.positivePermBraid (Garside.Perm.wordPerm w) =
      (w.map fun i : Fin m => Braid.BraidGroup.σ (n := m + 1) i).prod :=
    Garside.Perm.permBraid_wordPerm (Braid.braidRel_σ m) hw
  rw [h, permT, Garside.Perm.permBraid_wordPerm (braidRel_genT _) hw,
    show Garside.Perm.invCount (Garside.Perm.wordPerm w) = w.length from hw, map_list_prod,
    map_list_prod, List.map_map, List.map_map, ← List.prod_map_smul_const]
  exact congrArg List.prod (List.map_congr_left fun i _ => heckeToSkeinHom_T x s hz (n := m + 1) i)

/-- The cell of the position `a` in the reading along rows. -/
noncomputable abbrev readingCell (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) (a : Fin n) :
    ℕ × ℕ :=
  ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)

include hz in
/-- The sum over the permutations within rows is the image of a weighted sum of lifts. -/
theorem braidSkeinClass_rowSum (d : K) (μ : YoungDiagram) {m : ℕ} (h : μ.cells.card = m + 1) :
    braidSkeinClass ((x⁻¹ : Kˣ) : K) z (m + 1)
        (rowSum (d * ((x⁻¹ * s : Kˣ) : K)) μ h) =
      heckeToSkeinHom x s hz (m + 1)
        (Garside.Perm.stabSum (genT (s * s)) d fun a => (readingCell μ h a).1) := by
  classical
  rw [rowSum, Garside.Perm.stabSum, map_sum]
  refine Eq.trans ?_ (map_sum (heckeToSkeinHom x s hz (m + 1)) _ _).symm
  refine Finset.sum_congr (Finset.ext fun π => ?_) fun π _ => ?_
  · rw [Garside.Perm.mem_colourStab, Finset.mem_filter]
    exact ⟨fun hπ => hπ.2, fun hπ => ⟨Finset.mem_univ _, hπ⟩⟩
  · rw [map_smul, show Garside.Perm.permBraid (genT (s * s)) π = permT (s * s) π from rfl,
      heckeToSkeinHom_permT, smul_smul, ← mul_pow]
    rw [show MonoidAlgebra.single (Hecke.positivePermBraid π)
        ((d * ((x⁻¹ * s : Kˣ) : K)) ^ Garside.Perm.invCount π) =
      (d * ((x⁻¹ * s : Kˣ) : K)) ^ Garside.Perm.invCount π •
        MonoidAlgebra.of K _ (Hecke.positivePermBraid π) by simp, map_smul]
    exact congrArg _ ((braidSkeinClass_single _ _ _ _).trans (one_smul _ _))

/-- The reading of a diagram along rows is a standard tableau. -/
theorem exists_std_readingCell (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    ∃ P : Std n, P.shape = μ ∧ (∀ a, P.box a = readingCell μ h a) ∧ ∀ i j : Fin n, i < j →
      (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2) := by
  obtain ⟨P, hP, hmono⟩ := exists_std_rowReading μ h
  refine ⟨P, hP, fun a => ?_, hmono⟩
  have e : (fun a => toLex (P.box a)) =
      (μ.cells.map toLex.toEmbedding).orderEmbOfFin ((Finset.card_map _).trans h) :=
    Finset.orderEmbOfFin_unique _ (fun a => Finset.mem_map_of_mem _
      (hP ▸ ((mem_cells _).2 (Std.mem_shape.2 ⟨a, rfl⟩))))
      fun i j hij => Prod.Lex.toLex_lt_toLex.2 (hmono i j hij)
  rw [readingCell, readingEquiv, Finset.coe_orderIsoOfFin_apply, ← congrFun e a]
  exact (ofLex_toLex _).symm

/-- The reading of a diagram along columns is a standard tableau, the transpose of the reading of
the transpose along rows. -/
theorem exists_std_readingCell_transpose (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    ∃ Q : Std n, Q.shape = μ ∧
      (∀ a, Q.box a = (readingCell μ.transpose ((card_cells_transpose μ).trans h) a).swap) ∧
      ∀ i j : Fin n, i < j →
        (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1) := by
  obtain ⟨Q, hQ, hmono⟩ := exists_std_colReading μ h
  refine ⟨Q, hQ, fun a => ?_, hmono⟩
  have e : (fun a => toLex (Q.box a).swap) =
      (μ.transpose.cells.map toLex.toEmbedding).orderEmbOfFin
        ((Finset.card_map _).trans ((card_cells_transpose μ).trans h)) :=
    Finset.orderEmbOfFin_unique _ (fun a => Finset.mem_map_of_mem _
      ((mem_cells _).2 (mem_transpose.2 (by
        rw [Prod.swap_swap, ← hQ]
        exact Std.mem_shape.2 ⟨a, rfl⟩))))
      fun i j hij => Prod.Lex.toLex_lt_toLex.2 (hmono i j hij)
  rw [readingCell, readingEquiv, Finset.coe_orderIsoOfFin_apply, ← congrFun e a, ofLex_toLex,
    Prod.swap_swap]

/-- The transposing permutation carries the number of a cell along rows to that along columns. -/
theorem readingCell_transposeReading (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n)
    (a : Fin n) :
    readingCell μ.transpose ((card_cells_transpose μ).trans h) (μ.transposeReading h a) =
      (readingCell μ h a).swap := by
  simp only [readingCell, transposeReading, Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.apply_symm_apply]
  rfl

include hz in
/-- **The element of Aiston and Morton is the reverse of `A T_β B T_β⁻¹`.** -/
theorem exists_youngElt (μ : YoungDiagram) {m : ℕ} (h : μ.cells.card = m + 1) :
    ∃ (P Q : Std (m + 1)) (β : Equiv.Perm (Fin (m + 1)))
      (Y : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) (m + 1)),
      P.shape = μ ∧ P.shape = Q.shape ∧
      (∀ i j : Fin (m + 1), i < j →
        (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2)) ∧
      (∀ i j : Fin (m + 1), i < j →
        (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1)) ∧
      (∀ a, P.box (β a) = Q.box a) ∧ permT (s * s) β * Y = 1 ∧
      heckeToSkeinHom x s hz (m + 1) (rev _ _ (youngElt (s * s) P Q β Y)) =
        braidSkeinClass ((x⁻¹ : Kˣ) : K) z (m + 1)
          (MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading h))⁻¹ 1 *
            rowSum (-((x * s)⁻¹ : Kˣ) : K) μ.transpose ((card_cells_transpose μ).trans h) *
            MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading h)) 1 *
            rowSum ((x⁻¹ * s : Kˣ) : K) μ h) := by
  obtain ⟨P, hP, hPbox, hPmono⟩ := exists_std_readingCell μ h
  obtain ⟨Q, hQ, hQbox, hQmono⟩ := exists_std_readingCell_transpose μ h
  obtain ⟨u, hu⟩ := isUnit_permT (s * s) (μ.transposeReading h)⁻¹
  have hβ : ∀ a, P.box ((μ.transposeReading h)⁻¹ a) = Q.box a := by
    intro a
    conv_rhs => rw [← Equiv.apply_symm_apply (μ.transposeReading h) a]
    rw [hQbox, readingCell_transposeReading, Prod.swap_swap, hPbox]
    rfl
  refine ⟨P, Q, (μ.transposeReading h)⁻¹, ↑u⁻¹, hP, hP.trans hQ.symm, hPmono, hQmono, hβ,
    by rw [← hu, Units.mul_inv], ?_⟩
  set φ := heckeToSkeinHom x s hz (m + 1)
  have hA : braidSkeinClass ((x⁻¹ : Kˣ) : K) z (m + 1)
      (rowSum ((x⁻¹ * s : Kˣ) : K) μ h) = φ (youngRow (s * s) P) := by
    have e := braidSkeinClass_rowSum x s hz 1 μ h
    rw [one_mul] at e
    rw [e, youngRow]
    congr 2
    funext a
    rw [hPbox]
  have hd : (-((x * s)⁻¹ : Kˣ) : K) =
      -((s * s : Kˣ)⁻¹ : Kˣ) * ((x⁻¹ * s : Kˣ) : K) := by
    rw [neg_mul, ← Units.val_mul, show (s * s)⁻¹ * (x⁻¹ * s) = (x * s)⁻¹ by
      rw [mul_inv, mul_inv, mul_comm x⁻¹ s, mul_assoc, inv_mul_cancel_left, mul_comm]]
  have hB : braidSkeinClass ((x⁻¹ : Kˣ) : K) z (m + 1)
      (rowSum (-((x * s)⁻¹ : Kˣ) : K) μ.transpose ((card_cells_transpose μ).trans h)) =
      φ (youngCol (s * s) Q) := by
    rw [hd, braidSkeinClass_rowSum x s hz, youngCol]
    congr 2
    funext a
    rw [hQbox]
    rfl
  have hX : φ (permT (s * s) (μ.transposeReading h)) =
      ((x⁻¹ * s : Kˣ) : K) ^ Garside.Perm.invCount (μ.transposeReading h) •
        SkeinAlgebra.ofBraid _ z (Hecke.positivePermBraid (μ.transposeReading h)) :=
    heckeToSkeinHom_permT x s hz _
  have hY : SkeinAlgebra.ofBraid _ z (Hecke.positivePermBraid (μ.transposeReading h))⁻¹ =
      ((x⁻¹ * s : Kˣ) : K) ^ Garside.Perm.invCount (μ.transposeReading h) •
        φ (rev _ _ (↑u⁻¹ : HeckeAlgebraB K _ _ (m + 1))) := by
    have h1 : φ (rev _ _ (↑u⁻¹ : HeckeAlgebraB K _ _ (m + 1))) *
        φ (permT (s * s) (μ.transposeReading h)) = 1 := by
      rw [← map_mul, ← inv_inv (μ.transposeReading h), ← rev_permT, ← rev_mul, ← hu,
        Units.mul_inv, rev_one, map_one]
    rw [hX, mul_smul_comm, ← smul_mul_assoc] at h1
    refine (left_inv_eq_right_inv h1 ?_).symm
    rw [← map_mul, mul_inv_cancel, map_one]
  have he : ∀ (g : Braid.BraidGroup (m + 1)),
      braidSkeinClass ((x⁻¹ : Kˣ) : K) z (m + 1) (MonoidAlgebra.single g 1) =
        SkeinAlgebra.ofBraid _ z g := fun g =>
    (braidSkeinClass_single _ _ _ _).trans (one_smul _ _)
  rw [youngElt, rev_mul, rev_mul, rev_mul, rev_permT, inv_inv, youngRow, youngCol, rev_stabSum,
    rev_stabSum, ← youngRow, ← youngCol]
  simp only [map_mul, hA, hB, he, hY, mul_assoc]
  rw [hX]
  simp only [smul_mul_assoc, mul_smul_comm]

/-- On no strands the element of Aiston and Morton is the unit. -/
theorem braidSkeinClass_aistonMortonAt_zero (μ : YoungDiagram) (h : μ.cells.card = 0) :
    braidSkeinClass ((x⁻¹ : Kˣ) : K) z 0
      (MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading h))⁻¹ 1 *
        rowSum (-((x * s)⁻¹ : Kˣ) : K) μ.transpose ((card_cells_transpose μ).trans h) *
        MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading h)) 1 *
        rowSum ((x⁻¹ * s : Kˣ) : K) μ h) = 1 := by
  classical
  have hr : ∀ (c : K) (ν : YoungDiagram) (hν : ν.cells.card = 0), rowSum c ν hν = 1 := by
    intro c ν hν
    rw [rowSum, Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))
      (fun π _ hπ => absurd (Subsingleton.elim π 1) hπ)
      (fun h1 => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, one_mem _⟩) h1)]
    simp [Hecke.positivePermBraid, MonoidAlgebra.one_def]
  rw [hr, hr]
  simp [Hecke.positivePermBraid, ← MonoidAlgebra.one_def]

/-- The element of Aiston and Morton, for a diagram with a given number of cells. -/
noncomputable def aistonMortonAt (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    MonoidAlgebra K (Braid.BraidGroup n) :=
  MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading h))⁻¹ 1 *
    rowSum (-((x * s)⁻¹ : Kˣ) : K) μ.transpose ((card_cells_transpose μ).trans h) *
    MonoidAlgebra.single (Hecke.positivePermBraid (μ.transposeReading h)) 1 *
    rowSum ((x⁻¹ * s : Kˣ) : K) μ h

/-- It is the element of Aiston and Morton. -/
theorem aistonMortonAt_self (μ : YoungDiagram) :
    aistonMortonAt x s μ (rfl : μ.cells.card = μ.cells.card) = aistonMortonSum x s μ :=
  rfl

end CommRing

variable {K : Type*} [Field K] (x s : Kˣ) {z : K} (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K))

/-- The identification of the Hecke algebra at `t = s ^ 2` with the skein algebra, sending `T i`
to `x⁻¹ s σ_i`. -/
noncomputable def heckeToSkein (n : ℕ) :
    HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n ≃ₐ[K]
      SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n :=
  SkeinAlgebra.heckeEquiv _ z (Units.ne_zero _) ((x⁻¹ * s : Kˣ) : K) (Units.ne_zero _) _ _
    (by
      rw [hz, Units.val_mul, Units.val_mul]
      linear_combination ((x⁻¹ : Kˣ) : K) * Units.mul_inv s)
    (by simp only [Units.val_mul]; ring) n

/-- The image of a generator. -/
theorem heckeToSkein_T {n : ℕ} (i : Fin (n - 1)) :
    heckeToSkein x s hz n (T _ _ i) =
      ((x⁻¹ * s : Kˣ) : K) • SkeinAlgebra.ofBraid _ z (Braid.BraidGroup.σ i) :=
  SkeinAlgebra.heckeEquiv_T _ _ _ _ _ _ _ _ _ i

/-- The identification is the map over commutative rings. -/
theorem heckeToSkein_apply {n : ℕ}
    (y : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n) :
    heckeToSkein x s hz n y = heckeToSkeinHom x s hz n y := by
  have e : (heckeToSkein x s hz n).toAlgHom = heckeToSkeinHom x s hz n :=
    HeckeAlgebraB.algHom_ext _ _ fun i =>
      (heckeToSkein_T x s hz i).trans (heckeToSkeinHom_T x s hz i).symm
  exact DFunLike.congr_fun e y

/-- The square of a transcendental unit is admissible and stays transcendental. -/
theorem admissible_and_injective_eval₂ {s : Kˣ} (hs : Transcendental ℤ (s : K)) :
    Admissible (s * s) ∧
      Function.Injective (Polynomial.eval₂ (Int.castRingHom K) ((s * s : Kˣ) : K)) := by
  have h2 : Transcendental ℤ ((s * s : Kˣ) : K) := by
    rw [Units.val_mul, ← pow_two]
    exact hs.pow two_pos
  refine ⟨admissible_of_pow_ne_one _ fun j hj e => h2 ⟨Polynomial.X ^ j - 1, ?_, ?_⟩, ?_⟩
  · exact Polynomial.X_pow_sub_C_ne_zero hj 1
  · rw [map_sub, map_pow, Polynomial.aeval_X, map_one, e, sub_self]
  · have h3 := transcendental_iff_injective.1 h2
    intro p q hpq
    exact h3 (by simpa [Polynomial.aeval_def] using hpq)

include hz in
/-- **The class of the element is a non-zero quasi-idempotent**, and every trace takes on it the
scalar times the value at the matrix unit of a tableau of its shape. -/
theorem exists_quasiIdempotent [CharZero K] (hs : Transcendental ℤ (s : K))
    (ht : Admissible (s * s)) (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    ∃ (P : Std n) (α : K) (E : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n),
      P.shape = μ ∧ α ≠ 0 ∧ E ≠ 0 ∧ E * E = α • E ∧
      heckeToSkein x s hz n (rev _ _ E) =
        braidSkeinClass ((x⁻¹ : Kˣ) : K) z n (aistonMortonAt x s μ h) ∧
      ∀ {S : Type*} [AddCommGroup S] [Module K S]
        (τ : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n →ₗ[K] S),
        (∀ u w, τ (u * w) = τ (w * u)) → τ E = α • τ (matUnit ht P P) := by
  cases n with
  | zero =>
    obtain ⟨P, hP, -⟩ := exists_std_readingCell μ h
    have h1 := sum_matUnit_self ht 0
    rw [Fintype.sum_eq_single P fun V _ => absurd (Std.ext fun j => j.elim0) ‹V ≠ P›] at h1
    refine ⟨P, 1, 1, hP, one_ne_zero, fun e => ?_, by rw [one_smul, mul_one], ?_, fun τ _ => ?_⟩
    · have e' := congrArg (fun y => seminormalRep ht 0 y P P) e
      simp [map_one] at e'
    · rw [rev_one, map_one, aistonMortonAt, braidSkeinClass_aistonMortonAt_zero x s μ h]
    · rw [one_smul, h1]
  | succ m =>
    obtain ⟨P, Q, β, Y, hP, hPQ, hPr, hQr, hβ, hY, he⟩ := exists_youngElt x s hz μ h
    obtain ⟨-, htr⟩ := admissible_and_injective_eval₂ hs
    refine ⟨P, youngScalar ht P Q β Y, youngElt (s * s) P Q β Y, hP,
      youngScalar_ne_zero ht hPr hQr hPQ β Y htr hβ hY, fun e => ?_,
      youngElt_mul_self ht hPr hQr hPQ β Y,
      (heckeToSkein_apply x s hz _).trans he,
      fun τ hτ => map_youngElt ht hPr hQr hPQ β Y τ hτ⟩
    exact youngScalar_ne_zero ht hPr hQr hPQ β Y htr hβ hY (by
      rw [youngScalar, e, map_zero, Matrix.zero_apply])

include hz in
/-- **The quasi-idempotent law in the skein algebra.** -/
theorem exists_smul_mul_self [CharZero K] (hs : Transcendental ℤ (s : K)) (μ : YoungDiagram) :
    braidSkeinClass ((x⁻¹ : Kˣ) : K) z μ.cells.card (aistonMortonSum x s μ) ≠ 0 ∧
      ∃ α : K, α ≠ 0 ∧
        braidSkeinClass ((x⁻¹ : Kˣ) : K) z μ.cells.card (aistonMortonSum x s μ) *
            braidSkeinClass ((x⁻¹ : Kˣ) : K) z μ.cells.card (aistonMortonSum x s μ) =
          α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z μ.cells.card (aistonMortonSum x s μ) := by
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ hs
  obtain ⟨P, α, E, -, hα, hE, hEE, he, -⟩ :=
    exists_quasiIdempotent.{_, 0} x s hz hs ht μ (rfl : μ.cells.card = μ.cells.card)
  rw [← aistonMortonAt_self, ← he]
  refine ⟨fun e => hE ?_, α, hα, ?_⟩
  · rw [← rev_rev _ _ E, (map_eq_zero_iff _ (AlgEquiv.injective _)).1 e, map_zero]
  · rw [← map_mul, ← rev_mul, hEE, map_smul, map_smul]

/-- The element of Aiston and Morton is the class of its combination of braids. -/
theorem aistonMortonElement_eq_skeinClass (x s : Kˣ) (μ : YoungDiagram) :
    aistonMortonElement x s μ =
      braidSkeinClass ((x⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card
        (aistonMortonSum x s μ) := by
  have h : RingQuot.mkAlgHom K (skeinRel K (↑x⁻¹ : K) ((s : K) - ↑s⁻¹) μ.cells.card) =
      braidSkeinClass ((x⁻¹ : Kˣ) : K) ((s : K) - ((s⁻¹ : Kˣ) : K)) μ.cells.card :=
    MonoidAlgebra.algHom_ext
      (fun g => ((braidSkeinClass_single _ _ g (1 : K)).trans (one_smul K _)).symm) (by ext)
  exact AlgHom.congr_fun h (aistonMortonSum x s μ)

end Homfly
