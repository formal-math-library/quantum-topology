/-
A complex on regular cells is a twisted incidence after a change of frames.
-/
import Canon.Lemmas.Topology.RegularCells.Cycles
import Canon.Lemmas.Torsion.Matching
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Complexes on regular cells and twisted incidences

Let `v` be an orthogonal cocycle on the pairs of a cell and a cell below it and `ε` an integral
incidence.  A complex `B` of `3`-by-`3` blocks supported on the cells below, with blocks of
determinant of square `1` where `ε` is a sign, becomes the twisted incidence `ε • v` after a
change of frames as soon as this holds on the nodes and edges: the changed boundary of a cell is a
cycle below it, and those are the multiples of `ε`.

* `Gauge.CellTorsion.twistedIncidence`: the blocks `ε • v`.
* `Gauge.CellTorsion.exists_gauge_of_edges`: the change of frames.
* `Gauge.CellTorsion.abs_acyclicTorsion_gauge`: changes of frames keep the torsion up to sign.
-/

open Matrix

noncomputable section

namespace Gauge.CellTorsion

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Type*} [Fintype C] [DecidableEq C]
  {R : Topology.RegularCells X C} {ε : C → C → ℤ} {v : C → C → Matrix (Fin 3) (Fin 3) ℝ}

/-- The blocks of the incidence twisted by a cocycle. -/
def twistedIncidence (ε : C → C → ℤ) (v : C → C → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix C C (Matrix (Fin 3) (Fin 3) ℝ) :=
  of fun f c => ε f c • v f c

/-- An orthogonal matrix has determinant of square `1`. -/
theorem det_mul_self_of_orth {A : Matrix (Fin 3) (Fin 3) ℝ} (h : Aᵀ * A = 1) :
    A.det * A.det = 1 := by
  simpa [det_transpose] using congrArg det h

/-- **Blocks below a cell with boundary zero** are multiples of the twisted incidence. -/
theorem exists_eq_twistedIncidence_mul (hε : R.IsIncidence ε)
    (hv : ∀ f c, R.Below f c → (v f c)ᵀ * v f c = 1)
    (hcocycle : ∀ g f c, R.Below g f → R.Below f c → v g f * v f c = v g c) {c : C}
    (hc : 2 ≤ R.dim c) (b : C → Matrix (Fin 3) (Fin 3) ℝ)
    (hb : ∀ f, b f ≠ 0 → R.dim f + 1 = R.dim c ∧ R.Below f c)
    (hcyc : ∀ g, ∑ f, twistedIncidence ε v g f * b f = 0) :
    ∃ K, ∀ f, b f = twistedIncidence ε v f c * K := by
  let z : C → Matrix (Fin 3) (Fin 3) ℝ := fun f => (v f c)ᵀ * b f
  have hz : ∀ f, z f ≠ 0 → R.dim f + 1 = R.dim c ∧ R.Below f c := fun f h =>
    hb f fun h0 => h (by simp [z, h0])
  have hvz : ∀ f, v f c * z f = b f := fun f => by
    by_cases h : b f = 0
    · simp [z, h]
    · rw [← Matrix.mul_assoc, mul_eq_one_comm.1 (hv f c (hb f h).2), Matrix.one_mul]
  have hzero : ∀ g, ∑ f, ε g f • z f = 0 := by
    intro g
    by_cases hg : ∃ f, ε g f ≠ 0 ∧ z f ≠ 0
    swap
    · refine Finset.sum_eq_zero fun f _ => ?_
      by_contra h
      exact hg ⟨f, fun h0 => h (by simp [h0]), fun h0 => h (by simp [h0])⟩
    obtain ⟨f₀, h1, h2⟩ := hg
    have hgc : R.Below g c := (hε.support g f₀ h1).2.trans (hz f₀ h2).2
    have h : v g c * ∑ f, ε g f • z f = 0 := by
      rw [Finset.mul_sum, ← hcyc g]
      refine Finset.sum_congr rfl fun f _ => ?_
      rcases eq_or_ne (ε g f) 0 with he | he
      · simp [twistedIncidence, he]
      rcases eq_or_ne (b f) 0 with hf | hf
      · simp [z, hf]
      · rw [← hcocycle g f c (hε.support g f he).2 (hb f hf).2, twistedIncidence, of_apply,
          mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc, hvz]
    simpa [← Matrix.mul_assoc, hv g c hgc] using congrArg ((v g c)ᵀ * ·) h
  have : IsAddTorsionFree (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (IsAddTorsionFree (Fin 3 → Fin 3 → ℝ))
  obtain ⟨K, hK⟩ := Topology.RegularCells.exists_eq_smul_incidence hε (by omega) z hz hzero
    fun h => absurd h (by omega)
  exact ⟨K, fun f => by rw [← hvz, hK, twistedIncidence, of_apply, mul_smul_comm, smul_mul_assoc]⟩

/-- **The change of frames.**  A complex of blocks on the cells is the twisted incidence in other
frames if it is so on the nodes and edges. -/
theorem exists_gauge_of_edges (hε : R.IsIncidence ε)
    (hv : ∀ f c, R.Below f c → (v f c)ᵀ * v f c = 1)
    (hcocycle : ∀ g f c, R.Below g f → R.Below f c → v g f * v f c = v g c)
    {B : Matrix C C (Matrix (Fin 3) (Fin 3) ℝ)}
    (hB : ∀ f c, B f c ≠ 0 → R.dim f + 1 = R.dim c ∧ R.Below f c) (hBB : B * B = 0)
    (hunit : ∀ f c, 2 ≤ R.dim c → ε f c * ε f c = 1 → (B f c).det * (B f c).det = 1)
    {K₀ : C → Matrix (Fin 3) (Fin 3) ℝ}
    (hK₀ : ∀ c, R.dim c ≤ 1 → (K₀ c).det * (K₀ c).det = 1 ∧
      ∀ f, twistedIncidence ε v f c * K₀ c = K₀ f * B f c) :
    ∃ K : C → Matrix (Fin 3) (Fin 3) ℝ, (∀ c, (K c).det * (K c).det = 1) ∧
      (∀ c, R.dim c ≤ 1 → K c = K₀ c) ∧
      ∀ f c, twistedIncidence ε v f c * K c = K f * B f c := by
  classical
  have step : ∀ k, ∃ K : C → Matrix (Fin 3) (Fin 3) ℝ, (∀ c, R.dim c ≤ 1 → K c = K₀ c) ∧
      ∀ c, R.dim c ≤ k + 1 → (K c).det * (K c).det = 1 ∧
        ∀ f, twistedIncidence ε v f c * K c = K f * B f c := by
    intro k
    induction k with
    | zero => exact ⟨K₀, fun _ _ => rfl, hK₀⟩
    | succ k ih =>
      obtain ⟨K, hK, hKc⟩ := ih
      have hcol : ∀ c, R.dim c = k + 2 →
          ∃ L, ∀ f, K f * B f c = twistedIncidence ε v f c * L := by
        intro c hc
        refine exists_eq_twistedIncidence_mul hε hv hcocycle (by omega) _
          (fun f hf => hB f c fun h => hf (by rw [h, mul_zero])) fun g => ?_
        calc ∑ f, twistedIncidence ε v g f * (K f * B f c) =
            ∑ f, K g * (B g f * B f c) := Finset.sum_congr rfl fun f _ => by
              rcases eq_or_ne (B f c) 0 with h | h
              · simp [h]
              · rw [← Matrix.mul_assoc, (hKc f (by have := (hB f c h).1; omega)).2,
                  Matrix.mul_assoc]
          _ = K g * (B * B) g c := by rw [← Finset.mul_sum, Matrix.mul_apply]
          _ = 0 := by rw [hBB, Matrix.zero_apply, mul_zero]
      choose L hL using hcol
      refine ⟨fun c => if h : R.dim c = k + 2 then L c h else K c, fun c hc => ?_, fun c hc => ?_⟩
      · dsimp only
        rw [dif_neg (by omega)]
        exact hK c hc
      have hrow : ∀ f, B f c ≠ 0 →
          (if h : R.dim f = k + 2 then L f h else K f) = K f := fun f hf =>
        dif_neg fun h => by have := (hB f c hf).1; omega
      by_cases hk : R.dim c = k + 2
      · dsimp only
        rw [dif_pos hk]
        refine ⟨?_, fun f => ?_⟩
        · obtain ⟨f, hf⟩ := hε.exists_unit c (by omega)
          have hf0 : ε f c ≠ 0 := fun h => by simp [h] at hf
          obtain ⟨hdim, hfc⟩ := hε.support f c hf0
          have h := congrArg det (hL c hk f)
          have hdet : (K f * B f c).det * (K f * B f c).det = 1 := by
            rw [det_mul, mul_mul_mul_comm, (hKc f (by omega)).1,
              hunit f c (by omega) hf, one_mul]
          rw [h, det_mul, mul_mul_mul_comm] at hdet
          have hU : (twistedIncidence ε v f c).det * (twistedIncidence ε v f c).det = 1 := by
            have hd := det_mul_self_of_orth (hv f c hfc)
            rcases mul_self_eq_one_iff.1 hf with h1 | h1 <;>
              simp [twistedIncidence, h1, det_neg] <;> linear_combination hd
          rwa [hU, one_mul] at hdet
        · rw [← hL c hk f]
          rcases eq_or_ne (B f c) 0 with h | h
          · simp [h]
          · rw [hrow f h]
      · dsimp only
        rw [dif_neg hk]
        obtain ⟨h1, h2⟩ := hKc c (by omega)
        refine ⟨h1, fun f => ?_⟩
        rw [h2 f]
        rcases eq_or_ne (B f c) 0 with h | h
        · simp [h]
        · rw [hrow f h]
  obtain ⟨K, hK, hKc⟩ := step (Finset.univ.sup R.dim)
  have hle : ∀ c, R.dim c ≤ Finset.univ.sup R.dim + 1 := fun c =>
    (Finset.le_sup (f := R.dim) (Finset.mem_univ c)).trans (Nat.le_succ _)
  exact ⟨K, fun c => (hKc c (hle c)).1, hK, fun f c => (hKc c (hle c)).2 f⟩

/-- **Changes of frames keep the torsion up to sign.** -/
theorem abs_acyclicTorsion_gauge {κ : ℕ → Type} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (M : ∀ j, Matrix (κ j × Fin 3) (κ (j + 1) × Fin 3) ℝ) (hM : ∀ j, M j * M (j + 1) = 0)
    (M' : ∀ j, Matrix (κ j × Fin 3) (κ (j + 1) × Fin 3) ℝ) (hM' : ∀ j, M' j * M' (j + 1) = 0)
    (K : ∀ j, κ j → Matrix (Fin 3) (Fin 3) ℝ) (hK : ∀ j x, (K j x).det * (K j x).det = 1)
    (h : ∀ j (x : κ j) (y : κ (j + 1)),
      (of fun a b => M' j (x, a) (y, b)) * K (j + 1) y =
        K j x * of fun a b => M j (x, a) (y, b))
    {N N' : ℕ → ℕ} (e : ∀ j, κ j × Fin 3 ≃ Fin (N j)) (e' : ∀ j, κ j × Fin 3 ≃ Fin (N' j)) (m : ℕ)
    (hm : ∀ i, m < i → N' i = 0) :
    ((Torsion.matrixComplex M' hM').Acyclic ↔ (Torsion.matrixComplex M hM).Acyclic) ∧
      ((Torsion.matrixComplex M hM).Acyclic →
        |Torsion.acyclicTorsion (Torsion.matrixComplex M' hM') (Torsion.matrixBasis M' hM' e')| =
          |Torsion.acyclicTorsion (Torsion.matrixComplex M hM) (Torsion.matrixBasis M hM e)|) := by
  classical
  let P : ∀ j, Matrix (κ j × Fin 3) (κ j × Fin 3) ℝ := fun j =>
    of fun a c => (if a.1 = c.1 then (1 : ℝ) else 0) * K j a.1 a.2 c.2
  have hP : ∀ j, M' j * P (j + 1) = P j * M j := by
    intro j
    ext ⟨x, a⟩ ⟨y, b⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_eq_single y (fun z _ hz => by simp [P, hz]) (by simp),
      Finset.sum_eq_single x (fun z _ hz => by simp [P, Ne.symm hz]) (by simp)]
    simpa [P, Matrix.mul_apply] using congrFun (congrFun (h j x y) a) b
  refine Torsion.abs_acyclicTorsion_eq_of_expansion_matrix (τ := fun _ => Empty) M hM M' hM' P hP
    (fun _ => 0)
    (fun j => (Equiv.sumCongr (Equiv.refl _) (Equiv.sumEmpty Empty Empty)).trans
      (Equiv.sumEmpty (κ j × Fin 3) Empty)) (fun j => ?_) e e' m hm
  have hPj : (fromCols (P j) (fromCols (M' j * (0 : Matrix (κ (j + 1) × Fin 3) Empty ℝ))
      (0 : Matrix (κ j × Fin 3) Empty ℝ))).submatrix id
      ((Equiv.sumCongr (Equiv.refl (κ j × Fin 3)) (Equiv.sumEmpty Empty Empty)).trans
        (Equiv.sumEmpty (κ j × Fin 3) Empty)).symm = P j := by
    ext a c
    simp
  rw [hPj]
  exact Torsion.det_twisted_mul_self_eq_one (fun a c : κ j => if a = c then (1 : ℝ) else 0)
    (fun a _ => K j a) (fun _ => 0) (fun a c hne hac => by simp [hne] at hac) (fun a => by simp)
    fun a => hK j a

end Gauge.CellTorsion
