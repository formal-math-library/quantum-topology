/-
Homotopy colimits of acyclic complexes.
-/
import Canon.Lemmas.FieldTheoryResults.BlobGluing.Hocolim
import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-!
# Homotopy colimits of acyclic complexes

The homotopy colimit of a diagram of acyclic complexes is acyclic.

## Main results

* `FurtherNotions.HomotopyColimit.exactAt_hocolim`.
-/

open CategoryTheory Limits ZeroObject ChainFactorization FieldTheoryResults.BlobGluing

universe w

noncomputable section

namespace FurtherNotions.HomotopyColimit

variable {P : Type} [Preorder P] {K : Type w} [CommRing K]

/-- Exchanging the two degrees of a bicomplex multiplies bidegree `(p, q)` by `(-1) ^ (p * q)`. -/
local instance : TotalComplexShapeSymmetry (.down ℕ) (.down ℕ) (.down ℕ) where
  symm p q := add_comm q p
  σ p q := (-1) ^ (p * q)
  σ_ε₁ {p p'} h q := by
    obtain rfl : p' + 1 = p := h
    change (-1 : ℤˣ) ^ ((p' + 1) * q) * 1 = (-1) ^ q * (-1) ^ (p' * q)
    rw [mul_one, add_one_mul, pow_add, mul_comm]
  σ_ε₂ p {q q'} h := by
    obtain rfl : q' + 1 = q := h
    change (-1 : ℤˣ) ^ (p * (q' + 1)) * (-1) ^ p = 1 * (-1) ^ (p * q')
    rw [one_mul, mul_add_one, pow_add, mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, mul_one]

/-- Exactness of a complex of modules, on elements. -/
theorem exactAt_iff {X : ChainComplex (ModuleCat.{w} K) ℕ} {n : ℕ} : X.ExactAt n ↔
    ∀ z, X.d n (n - 1) z = 0 → ∃ w, X.d (n + 1) n w = z := by
  rw [X.exactAt_iff' (n + 1) n (n - 1) (by simp) (by cases n <;> simp),
    ShortComplex.moduleCat_exact_iff]
  rfl

variable {F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- The component of a sum over sequences at one sequence. -/
def component (m q : ℕ) (σ : Fin (m + 1) →o P) : sequenceTerm F m q ⟶ (F.obj (σ 0)).X q :=
  open Classical in
  Cofan.IsColimit.desc (isColimitSequenceTerm q m) fun τ =>
    if h : τ = σ then eqToHom (by rw [h]) else 0

theorem component_incl_self {m q : ℕ} (σ : Fin (m + 1) →o P) (y : (F.obj (σ 0)).X q) :
    component m q σ (sequenceIncl F σ q y) = y := by
  have e : sequenceIncl F σ q ≫ component m q σ = 𝟙 _ :=
    (Cofan.IsColimit.fac (isColimitSequenceTerm q m) _ σ).trans (dif_pos rfl)
  exact congr($e y)

theorem component_incl_of_ne {m q : ℕ} {σ τ : Fin (m + 1) →o P} (h : τ ≠ σ)
    (y : (F.obj (τ 0)).X q) : component m q σ (sequenceIncl F τ q y) = 0 := by
  have e : sequenceIncl F τ q ≫ component m q σ = 0 :=
    (Cofan.IsColimit.fac (isColimitSequenceTerm q m) _ τ).trans (dif_neg h)
  exact congr($e y)

/-- The sum over sequences of exact complexes is exact. -/
theorem exactAt_sequences {q : ℕ} (h : ∀ x, (F.obj x).ExactAt q) (m : ℕ) :
    (∐ fun σ : Fin (m + 1) →o P => F.obj (σ 0)).ExactAt q := by
  rw [exactAt_iff]
  intro z hz
  have hd (i j : ℕ) (σ : Fin (m + 1) →o P) (y : (F.obj (σ 0)).X i) :
      (∐ fun σ : Fin (m + 1) →o P => F.obj (σ 0)).d i j (sequenceIncl F σ i y) =
        sequenceIncl F σ j ((F.obj (σ 0)).d i j y) :=
    congr($((Sigma.ι (fun τ : Fin (m + 1) →o P => F.obj (τ 0)) σ).comm i j) y)
  obtain ⟨E, y, rfl⟩ := exists_sum_sequenceIncl q z
  have hy (σ) (hσ : σ ∈ E) : (F.obj (σ 0)).d q (q - 1) (y σ) = 0 := by
    have e := congrArg (component m (q - 1) σ) hz
    rw [map_sum, map_sum, map_zero (component m (q - 1) σ).hom, Finset.sum_eq_single σ
      (fun τ _ hτ => by rw [hd, component_incl_of_ne hτ]) fun h => absurd hσ h, hd,
      component_incl_self] at e
    exact e
  choose w hw using fun σ : {σ // σ ∈ E} => exactAt_iff.1 (h (σ.1 0)) (y σ) (hy σ σ.2)
  refine ⟨∑ σ : {σ // σ ∈ E}, sequenceIncl F σ.1 (q + 1) (w σ), ?_⟩
  rw [map_sum, ← Finset.sum_coe_sort E fun σ => sequenceIncl F σ q (y σ)]
  exact Finset.sum_congr rfl fun σ _ => (hd _ _ _ _).trans (congrArg _ (hw σ))

/-- **Homotopy invariance.**  The homotopy colimit of exact complexes is exact. -/
theorem exactAt_hocolim (h : ∀ x q, (F.obj x).ExactAt q) (n : ℕ) : (hocolim F).ExactAt n := by
  let L : HomologicalComplex₂ (ModuleCat.{w} K) (.down ℕ) (.down ℕ) :=
    (AlgebraicTopology.alternatingFaceMapComplex _).obj (sequenceObject F)
  have h0 (q : ℕ) (b : (0 : ChainComplex (ModuleCat.{w} K) ℕ).X q) : b = 0 :=
    congr(HomologicalComplex.Hom.f $((isZero_zero (ChainComplex (ModuleCat.{w} K) ℕ)).eq_of_src
      (𝟙 _) 0) q b)
  have hL : QuasiIso (0 : L.total (.down ℕ) ⟶ 0) := by
    refine quasiIso_of_exact_rows _ (fun _ _ _ _ => comp_zero) (fun m q z hz => ?_)
      (fun m z _ => ?_) fun q b => ⟨0, (map_zero _).trans (h0 q b).symm⟩
    · exact exactAt_iff.1 (exactAt_sequences (fun x => h x (q + 1)) m) z hz
    · exact exactAt_iff.1 (exactAt_sequences (fun x => h x 0) m) z (by
        rw [HomologicalComplex.shape _ _ _ (by simp)]
        rfl)
  have hn : (L.total (.down ℕ)).ExactAt n :=
    (exactAt_iff_of_quasiIsoAt (0 : L.total (.down ℕ) ⟶ 0) n).2
      (exactAt_iff.2 fun z _ => ⟨0, (map_zero _).trans (h0 n z).symm⟩)
  exact (exactAt_iff_of_quasiIsoAt (L.totalFlipIso (.down ℕ)).hom n).2 hn

end FurtherNotions.HomotopyColimit

end
