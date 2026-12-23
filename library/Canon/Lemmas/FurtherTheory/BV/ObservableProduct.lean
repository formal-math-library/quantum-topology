/-
Uniqueness, commutativity, associativity and support of the product of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compose
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Exists
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Laws

/-!
# The product of quantum observables

The product is determined on test kernels, is graded commutative, and on disjoint open sets it
exists as an observable on every set that holds both, is the product of series at small scales
and is associative.

## Main results

* `FurtherTheory.BV.isObservableProduct_apply_eq`: uniqueness.
* `FurtherTheory.BV.isObservableProduct_comm`: graded commutativity.
* `FurtherTheory.BV.exists_isObservableProduct`: existence and support.
* `FurtherTheory.BV.isObservableProduct_assoc`: associativity.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace FurtherTheory.BV

open BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
  {U V W : Set M} {p q r : ℤ} {A B C AB BC O O' : I.Family}

/-- A family of series as an element of the module of series. -/
def quantumSeries (A : Parametrix G → Series T.bundle) : QuantumSeries G :=
  fun a Φ => A Φ a.1 a.2

/-- **The product is determined on test kernels.** -/
theorem isObservableProduct_apply_eq (h : I.IsObservableProduct A B O)
    (h' : I.IsObservableProduct A B O') (Φ : Parametrix G) (i m : ℕ) {w : Kernel T.bundle m}
    (hw : IsTestKernel w) : O Φ i m w = O' Φ i m w := by
  obtain ⟨Z, hZ, -, e⟩ := h Φ i m
  obtain ⟨Z', hZ', -, e'⟩ := h' Φ i m
  obtain ⟨Ψ, hΨ⟩ := G.exists_isWithin (hZ.inter hZ')
  obtain ⟨⟨P, R, hP, hR⟩, eΨ⟩ := e Ψ fun x hx => (hΨ hx).1
  rw [← eΨ P hP R hR w hw, (e' Ψ fun x hx => (hΨ hx).2).2 P hP R hR w hw]

/-- **The product is graded commutative.** -/
theorem isObservableProduct_comm (hA : I.IsObservable U p A) (hB : I.IsObservable V q B)
    (h : I.IsObservableProduct A B O) (h' : I.IsObservableProduct B A O') (Φ : Parametrix G)
    (i m : ℕ) {w : Kernel T.bundle m} (hw : IsTestKernel w) :
    O Φ i m w = (-1 : ℝ) ^ (p * q) * O' Φ i m w := by
  obtain ⟨Z, hZ, -, e⟩ := h Φ i m
  obtain ⟨Z', hZ', -, e'⟩ := h' Φ i m
  obtain ⟨Ψ, hΨ⟩ := G.exists_isWithin (hZ.inter hZ')
  obtain ⟨⟨P, R, hP, hR⟩, eΨ⟩ := e' Ψ fun x hx => (hΨ hx).2
  have hc : ∀ (Y : Series T.bundle) j l (v : Kernel T.bundle l),
      seriesSMul (PowerSeries.C ((-1 : ℝ) ^ (p * q))) Y j l v = (-1 : ℝ) ^ (p * q) * Y j l v := by
    intro Y j l v
    simp only [seriesSMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (0, j)]
    · simp
    · rintro ⟨a, b⟩ hab hne
      have : a ≠ 0 := by
        rintro rfl
        exact hne (by simpa using hab)
      simp [PowerSeries.coeff_C, this]
    · simp
  have hs := (hR.seriesSMul hP.isContractionKernel (PowerSeries.C ((-1 : ℝ) ^ (p * q)))).congr_start
    (X' := seriesMul (A Ψ) (B Ψ)) fun j l v hv => by
      rw [hc, ← seriesObservableMul_apply _ _ _ _ hv.1, ← seriesObservableMul_apply _ _ _ _ hv.1,
        seriesObservableMul_comm (fun a => hA.isClassicalObservable Ψ a)
          fun a => hB.isClassicalObservable Ψ a, negOnePow_smul_eq]
      rfl
  rw [← (e Ψ fun x hx => (hΨ hx).1).2 P hP _ hs w hw, hc, eΨ P hP R hR w hw]

/-- **On disjoint open sets the product exists**, and it is an observable on every open set that
holds both. -/
theorem exists_isObservableProduct (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hA : I.IsObservable U p A) (hB : I.IsObservable V q B) :
    ∃ R : I.Family, (∀ W, IsOpen W → U ⊆ W → V ⊆ W → I.IsObservable W (p + q) R) ∧
      I.IsSmallScaleProduct A B R ∧ I.IsObservableProduct A B R := by
  obtain ⟨R, hR, hs, hp⟩ := I.exists_isSmallScaleProduct (fun Z hZ => G.exists_isWithin hZ)
    (fun {_ _ _ _ _ _} hP hQ hR {_ _ _ _} hO h₁ h₂ => I.isObservableFlow_comp hP hQ hR
      hP.isContractionKernel hQ.isContractionKernel hO h₁ h₂)
    hU hV hUV (A := quantumSeries A) (B := quantumSeries B) hA hB
  exact ⟨R.family, hR, hs, hp⟩

/-- **On disjoint open sets the product is the product of series at small scales.** -/
theorem isSmallScaleProduct_of_isObservableProduct (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hA : I.IsObservable U p A) (hB : I.IsObservable V q B)
    (h : I.IsObservableProduct A B O) : I.IsSmallScaleProduct A B O := by
  obtain ⟨R, -, hs, hR⟩ := exists_isObservableProduct I hU hV hUV hA hB
  intro i m
  obtain ⟨Z, hZ, e⟩ := hs i m
  exact ⟨Z, hZ, fun Ψ hΨ w hw =>
    (isObservableProduct_apply_eq I h hR Ψ i m hw).trans (e Ψ hΨ w hw)⟩

/-- **The product is associative** on three disjoint open sets. -/
theorem isObservableProduct_assoc (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hUV : Disjoint U V) (hUW : Disjoint U W) (hVW : Disjoint V W) (hA : I.IsObservable U p A)
    (hB : I.IsObservable V q B) (hC : I.IsObservable W r C)
    (hAB : I.IsObservableProduct A B AB) (hABmem : I.IsObservable (U ∪ V) (p + q) AB)
    (hBC : I.IsObservableProduct B C BC) (hBCmem : I.IsObservable (V ∪ W) (q + r) BC)
    (hO : I.IsObservableProduct AB C O) (hO' : I.IsObservableProduct A BC O')
    (Φ : Parametrix G) (i m : ℕ) {w : Kernel T.bundle m} (hw : IsTestKernel w) :
    O Φ i m w = O' Φ i m w := by
  obtain ⟨R, hR, hs, hp⟩ := exists_isObservableProduct I (hU.union hV) hW
    (hUW.union_left hVW) hABmem hC
  obtain ⟨R', hR', hs', hp'⟩ := exists_isObservableProduct I hU (hV.union hW)
    (hUV.union_right hUW) hA hBCmem
  have hwithin := fun (Z : Set (Fin 2 → M)) (hZ : IsDiagonalNhd Z) => G.exists_isWithin hZ
  have e : quantumSeries R = quantumSeries R' :=
    Quantisation.IsSmallScaleProduct.assoc (I := I) exists_isPropagatorDifference hwithin
      (A := quantumSeries A) (B := quantumSeries B) (C := quantumSeries C)
      (AB := quantumSeries AB) (BC := quantumSeries BC) hA hB hC hABmem hBCmem
      (hR (U ∪ V ∪ W) ((hU.union hV).union hW) subset_union_left subset_union_right)
      (by
        rw [union_assoc]
        exact hR' _ (hU.union (hV.union hW)) subset_union_left subset_union_right)
      (isSmallScaleProduct_of_isObservableProduct I hU hV hUV hA hB hAB) hs
      (isSmallScaleProduct_of_isObservableProduct I hV hW hVW hB hC hBC) hs'
  rw [isObservableProduct_apply_eq I hO hp Φ i m hw,
    isObservableProduct_apply_eq I hO' hp' Φ i m hw]
  exact congrFun (congrFun (congrFun e (i, m)) Φ) w

end FurtherTheory.BV
