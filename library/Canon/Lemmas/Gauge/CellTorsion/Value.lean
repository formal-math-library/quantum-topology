/-
The Reidemeister torsion of a connection from regular cells.
-/
import Canon.Lemmas.Gauge.CellTorsion.Flags
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Acyclic
import Canon.Lemmas.Torsion.BlockDiagonal
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Reidemeister torsion of a connection from regular cells

A flat connection on a space cut into regular cells has frames on the triangulation by the flags
of the cells whose transition matrices are read at the top cells.  Then the torsion of the
connection is computed by the complex of the cells, whose cells may be named by any types.

* `Gauge.IsReidemeisterTorsion.exists_numbering`: a numbering that grows with the dimension.
* `Gauge.IsReidemeisterTorsion.det_ne_zero_and_value_eq_of_cells`: the value on the flags.
* `Gauge.IsReidemeisterTorsion.isReidemeisterTorsion_of_cells`: the torsion of the connection.
-/

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator
open CategoryTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

namespace IsReidemeisterTorsion

/-- Finitely many cells have a numbering that grows with their dimensions. -/
theorem exists_numbering {C : Type*} [Fintype C] (dim : C → ℕ) :
    ∃ e : C ≃ Fin (Fintype.card C), ∀ a b, dim a < dim b → e a < e b := by
  let e₀ := Fintype.equivFin C
  refine ⟨e₀.trans (Tuple.sort (dim ∘ e₀.symm)).symm, fun a b h => ?_⟩
  by_contra hle
  have h' := Tuple.monotone_sort (dim ∘ e₀.symm) (not_lt.1 hle)
  simp at h'
  omega

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Type} [Fintype C] [DecidableEq C]
  {R : Topology.RegularCells X C} {n r : ℕ} {e : C ≃ Fin n} {ε : C → C → ℤ}
  {ι : ℕ → Type} [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)]

/-- The value on the flags from the torsion of the complex of the cells, named by any types. -/
theorem det_ne_zero_and_value_eq_of_cells (hε : R.IsIncidence ε)
    (he : ∀ a b, R.dim a < R.dim b → e a < e b) (u : C → C → Matrix (Fin r) (Fin r) ℝ)
    (hu : ∀ c, u c c = 1) (hcoc : ∀ a b c, R.Below a b → R.Below b c → u b c * u a b = u a c)
    (F : Finset (Finset (Fin n))) (hF : ∀ s, s ∈ F ↔ R.IsFlag (s.map e.symm.toEmbedding))
    (g : Finset (Fin n) → Finset (Fin n) → Matrix (Fin r) (Fin r) ℝ)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → ∀ hs hs',
      g s s' = u (e.symm (s.max' hs)) (e.symm (s'.max' hs')))
    (κ : ∀ q, ι q ≃ {c // R.dim c = q})
    (M : ∀ q, Matrix (ι q × Fin r) (ι (q + 1) × Fin r) ℝ)
    (hM : ∀ q a i c j, M q (a, i) (c, j) =
      ε (κ q a).1 (κ (q + 1) c).1 * u (κ q a).1 (κ (q + 1) c).1 j i)
    (hMM : ∀ q, M q * M (q + 1) = 0) {K : ℕ → ℕ} (e₁ : ∀ q, ι q × Fin r ≃ Fin (K q))
    (hac : (Torsion.matrixComplex M hMM).Acyclic) :
    (∀ q, (laplacian F g q).det ≠ 0) ∧ value (k := 0) F g 0 =
      |Torsion.acyclicTorsion (Torsion.matrixComplex M hMM) (Torsion.matrixBasis M hMM e₁)|⁻¹ := by
  let D : ∀ q, Matrix ({c // R.dim c = q} × Fin r) ({c // R.dim c = q + 1} × Fin r) ℝ :=
    fun q x y => ε x.1.1 y.1.1 * u x.1.1 y.1.1 y.2 x.2
  let γ : ∀ q, {c // R.dim c = q} × Fin r ≃ ι q × Fin r := fun q =>
    (κ q).symm.prodCongr (Equiv.refl _)
  have hD : D = fun q => (M q).submatrix (γ q) (γ (q + 1)) := by
    funext q
    ext ⟨a, i⟩ ⟨c, j⟩
    simp [γ, D, hM]
  have hDD : ∀ q, (M q).submatrix (γ q) (γ (q + 1)) *
      (M (q + 1)).submatrix (γ (q + 1)) (γ (q + 1 + 1)) = 0 := fun q => by
    rw [Matrix.submatrix_mul_equiv, hMM, Matrix.submatrix_zero]
    rfl
  have hK : ∀ q, n < q → K q = 0 := fun q hq => by
    have : IsEmpty {c // R.dim c = q} := ⟨fun c => by
      have hdim : ∀ k (d : C), R.dim d = k → k ≤ (e d).val := by
        intro k
        induction k with
        | zero => exact fun _ _ => Nat.zero_le _
        | succ k ih =>
          intro d hd
          obtain ⟨f, hf⟩ := hε.exists_unit d (by omega)
          obtain ⟨h1, h2⟩ := hε.support f d fun h => by simp [h] at hf
          have h3 : (e f).val < (e d).val := h2.lt_of_monotone he
          have := ih f (by omega)
          omega
      have := hdim _ c.1 c.2
      have := (e c.1).isLt
      omega⟩
    simpa using (Fintype.card_congr ((γ q).trans (e₁ q))).symm
  obtain ⟨h1, h2⟩ := Torsion.acyclicTorsion_matrixComplex_submatrix M hMM γ hDD
    (fun q => (γ q).trans (e₁ q)) n hK
  obtain ⟨h3, h4⟩ := acyclic_iff_and_value_eq_of_flags hε he u hu hcoc F hF g hg
    (fun q => (M q).submatrix (γ q) (γ (q + 1)))
    (fun q a i c j => by
      rw [show (M q).submatrix (γ q) (γ (q + 1)) = D q from (congrFun hD q).symm])
    hDD fun q => (γ q).trans (e₁ q)
  refine ⟨h3.2 (h1.2 hac), ?_⟩
  rw [h4 (h1.2 hac), h2]
  congr 4
  funext q
  ext x
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I ∞ X] [CompactSpace X] {N : ℕ}
  {G : Submonoid (Matrix (Fin N) (Fin N) ℂ)}

/-- **The torsion of a flat connection from regular cells.** -/
theorem isReidemeisterTorsion_of_cells (hG : G ≤ Matrix.unitaryGroup (Fin N) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin N) (Fin N) ℂ)))
    {B : LinearMap.BilinForm ℝ (Matrix (Fin N) (Fin N) ℂ)} (hB : IsInvariantInnerProduct G B)
    {A : Connection I X G} (hflat : A.IsFlat)
    (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) (hε : R.IsIncidence ε)
    (he : ∀ a b, R.dim a < R.dim b → e a < e b) (u : C → C → Matrix (Fin r) (Fin r) ℝ)
    (hu : ∀ c, u c c = 1) (hcoc : ∀ a b c, R.Below a b → R.Below b c → u b c * u a b = u a c)
    (frame : Finset (Fin n) → Fin r → X → Matrix (Fin N) (Fin N) ℂ)
    (g : Finset (Fin n) → Finset (Fin n) → Matrix (Fin r) (Fin r) ℝ)
    (hFS : IsFrameSystem A B (R.triangulation e) frame g)
    (hg : ∀ s s' : Finset (Fin n), R.IsFlag (s.map e.symm.toEmbedding) →
      R.IsFlag (s'.map e.symm.toEmbedding) → s ⊆ s' → ∀ hs hs',
      g s s' = u (e.symm (s.max' hs)) (e.symm (s'.max' hs')))
    (κ : ∀ q, ι q ≃ {c // R.dim c = q})
    (M : ∀ q, Matrix (ι q × Fin r) (ι (q + 1) × Fin r) ℝ)
    (hM : ∀ q a i c j, M q (a, i) (c, j) =
      ε (κ q a).1 (κ (q + 1) c).1 * u (κ q a).1 (κ (q + 1) c).1 j i)
    (hMM : ∀ q, M q * M (q + 1) = 0) {K : ℕ → ℕ} (e₁ : ∀ q, ι q × Fin r ≃ Fin (K q))
    (hac : (Torsion.matrixComplex M hMM).Acyclic) :
    Gauge.IsReidemeisterTorsion A B h
      |Torsion.acyclicTorsion (Torsion.matrixComplex M hMM) (Torsion.matrixBasis M hMM e₁)|⁻¹ := by
  obtain ⟨hdet, hval⟩ := det_ne_zero_and_value_eq_of_cells hε he u hu hcoc
    (faces (R.triangulation e)) (mem_faces_triangulation R e) g
    (fun s hs s' hs' => hg s s' ((mem_faces_triangulation R e s).1 hs)
      ((mem_faces_triangulation R e s').1 hs')) κ M hM hMM e₁ hac
  rw [← hval]
  exact isReidemeisterTorsion_value_zero hG hc hB hflat hFS hdet

end IsReidemeisterTorsion

end Gauge
