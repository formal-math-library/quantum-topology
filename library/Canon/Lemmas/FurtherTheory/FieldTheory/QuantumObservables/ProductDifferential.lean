/-
The differential of quantum observables is a derivation of their product.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.ContractionKernel
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Difference
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Laws
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.ScaleDifferential
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Vanishing
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.Algebra

/-!
# The differential and the product of quantum observables

At small scales observables on disjoint sets have disjoint compact supports and the regularised
kernel links none of their points, so their cross terms vanish and the differential is a
derivation of their product; observables that agree at small scales are equal.

## Main results

* `FurtherTheory.QuantumObservables.exists_scale_observableCross_eq_zero`: the cross terms vanish.
* `FurtherTheory.QuantumObservables.differential_eq`: the Leibniz rule.
* `FurtherTheory.QuantumObservables.differentialOf_productOf`: the rule for the
  operations as functions.
-/

open scoped Manifold ContDiff
open Finset TopologicalSpace

noncomputable section

universe u

open BVTheory BVTheory.QuantisationOf

namespace FurtherTheory.QuantumObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

variable {S₀ : Jet T.bundle} {I : QuantisationOf G S₀} {U V W W' : Set M} {p q r s : ℤ}
  {A B O dA dB dO P₁ P₂ : QuantumSeries G}

/-- **Cross terms of observables on disjoint sets vanish at small scales.** -/
theorem exists_scale_observableCross_eq_zero (hA : I.IsObservable U p A.family)
    (hB : I.IsObservable V q B.family) (hUV : Disjoint U V) (i m : ℕ) :
    ∃ Z, IsDiagonalNhd Z ∧ ∀ Ψ : Parametrix G, Ψ.IsWithin Z → ∀ K, IsRegularisedKernel Ψ K →
      ∀ j ≤ i, ∀ l ≤ i, observableCross K (A.family Ψ j) (B.family Ψ l) m = 0 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  choose C hCU hC WA hWA hAC using fun a : ℕ × ℕ => hA.support a.1 a.2
  choose D hDV hD WB hWB hBD using fun a : ℕ × ℕ => hB.support a.1 a.2
  set t := Finset.range (i + 1) ×ˢ Finset.range (m + 2) with ht
  set CA := ⋃ a ∈ t, C a
  set CB := ⋃ a ∈ t, D a
  have hCA : IsCompact CA := t.isCompact_biUnion fun a _ => hC a
  have hCB : IsCompact CB := t.isCompact_biUnion fun a _ => hD a
  have hd : CA ⊆ CBᶜ := fun x hx hx' => Set.disjoint_left.1 hUV
    (Set.iUnion₂_subset (fun a _ => hCU a) hx) (Set.iUnion₂_subset (fun a _ => hDV a) hx')
  obtain ⟨C₁, hC₁, hsub₁, hC₁B⟩ := exists_compact_between hCA hCB.isClosed.isOpen_compl hd
  obtain ⟨C', -, -, hC'B, L, hL, hlink⟩ :=
    exists_link_compact hC₁ hCB.isClosed.isOpen_compl hC₁B
  refine ⟨L ∩ ⋂ a : t, WA a ∩ WB a, hL.inter
    (IsDiagonalNhd.iInter fun a : t => (hWA a).inter (hWB a)), fun Ψ hΨ K hK j hj l hl => ?_⟩
  have hKL : tsupport K ⊆ L := fun x hx => by
    rcases hK.tsupport_subset hx with hd' | hs
    · rw [show x = fun _ => x 0 from funext fun a => by
        fin_cases a
        · rfl
        · exact (hd' : x 0 = x 1).symm]
      exact hL.2 _
    · exact (hΨ hs).1
  rw [observableCross_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨⟨k₁, k₂⟩, hk⟩ := a
  obtain rfl : k₁ + k₂ = m := HasAntidiagonal.mem_antidiagonal.mp hk
  have hjt : (j, 1 + k₁) ∈ t := Finset.mem_product.2
    ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  have hlt : (l, 1 + k₂) ∈ t := Finset.mem_product.2
    ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  have hAsupp : distSupport (A.family Ψ j (1 + k₁)) ⊆ Set.univ.pi fun _ => interior C₁ :=
    (hAC (j, 1 + k₁) Ψ fun x hx => (Set.mem_iInter.1 (hΨ hx).2 ⟨_, hjt⟩).1).trans
      (Set.pi_mono fun _ _ => (Set.subset_biUnion_of_mem (u := C) hjt).trans hsub₁)
  have hBsupp : distSupport (B.family Ψ l (1 + k₂)) ⊆ Set.univ.pi fun _ => CB :=
    (hBD (l, 1 + k₂) Ψ fun x hx => (Set.mem_iInter.1 (hΨ hx).2 ⟨_, hlt⟩).2).trans
      (Set.pi_mono fun _ _ => Set.subset_biUnion_of_mem (u := D) hlt)
  funext w
  by_cases hw : IsSmoothKernel w
  · show onSmooth (crossContract K _ _) w = 0
    rw [onSmooth_apply _ hw]
    refine crossContract_eq_zero (hA.isDistribution Ψ j _) (hB.isDistribution Ψ l _) K
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_interior) hAsupp
      fun x hx y hy a b hab => ?_
    exact absurd (hBsupp hy b trivial)
      (hC'B (hlink _ _ (interior_subset (hx a trivial)) (hab.imp (@hKL _) (@hKL _))))
  · exact onSmooth_of_not _ hw

/-- At one scale the differential of a series is that of the definition. -/
theorem eq_scaleDifferential_of_isObservableDifferential (hO : I.IsObservable U p O.family)
    (hdO : I.IsObservable V (p + 1) dO.family) (h : I.IsObservableDifferential O.family dO.family)
    {Φ : Parametrix G} {K : Kernel T.bundle 2} (hK : IsRegularisedKernel Φ K) (i m : ℕ) :
    dO.family Φ i m =
      scaleDifferential T.differential K (I.interaction Φ) (O.family Φ) i m := by
  have hm := scaleDifferential_mem T.isEllipticComplex.isFieldOperator hK.1 hK.isProper
    (fun x α => hK.apply_of_wordDegree_ne x (α := α)) (I.isInteraction Φ)
    (fun j l => (hO.isClassicalObservable Φ j).coeff l) i m
  refine (hdO.isDistribution Φ i m).ext_testKernel hm.1
    (hdO.hasCompactSupportIn Φ i m).isCompact_distSupport hm.2.1.isCompact_distSupport
    fun w hw => ?_
  rw [h Φ K hK i m w hw, scaleDifferential_apply _ _ _ _ _ _ hw.1]

variable (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
  (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
  (hP : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
    IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
include hex hwithin hP

/-- **The differential is a derivation of the product** of observables on disjoint sets. -/
theorem differential_eq (hUV : Disjoint U V) (hA : I.IsObservable U p A.family)
    (hB : I.IsObservable V q B.family) (hO : I.IsObservable W (p + q) O.family)
    (hdA : I.IsObservable U (p + 1) dA.family) (hdB : I.IsObservable V (q + 1) dB.family)
    (hdO : I.IsObservable W (p + q + 1) dO.family) (hP₁ : I.IsObservable W' r P₁.family)
    (hP₂ : I.IsObservable W' r P₂.family)
    (hA' : I.IsObservableDifferential A.family dA.family)
    (hB' : I.IsObservableDifferential B.family dB.family)
    (hO' : I.IsObservableDifferential O.family dO.family)
    (h : I.IsSmallScaleProduct A.family B.family O.family)
    (h₁ : I.IsSmallScaleProduct dA.family B.family P₁.family)
    (h₂ : I.IsSmallScaleProduct A.family dB.family P₂.family) :
    dO = P₁ + p.negOnePow • P₂ := by
  have hmem : I.IsObservable W' r (P₁ + p.negOnePow • P₂).family := by
    rw [intUnits_smul_eq]
    exact I.isObservable_add hP hP₁ (I.isObservable_smul hP _ hP₂)
  refine eq_of_forall_exists_scale hex hwithin hdO hmem fun ⟨i, m⟩ => ?_
  obtain ⟨Z, hZ, e⟩ := h.exists_eq_mul hA hB hO (range (i + 1) ×ˢ range (m + 3))
  obtain ⟨Z₁, hZ₁, e₁⟩ := h₁.exists_eq_mul hdA hB hP₁ {(i, m)}
  obtain ⟨Z₂, hZ₂, e₂⟩ := h₂.exists_eq_mul hA hdB hP₂ {(i, m)}
  obtain ⟨Z₃, hZ₃, e₃⟩ := exists_scale_observableCross_eq_zero hA hB hUV i m
  refine ⟨Z ∩ Z₁ ∩ (Z₂ ∩ Z₃), (hZ.inter hZ₁).inter (hZ₂.inter hZ₃), fun Ψ hΨ => ?_⟩
  obtain ⟨K, hK⟩ := exists_isRegularisedKernel Ψ
  rw [eq_scaleDifferential_of_isObservableDifferential hO hdO hO' hK,
    scaleDifferential_congr fun j hj l hl => e Ψ (fun x hx => (hΨ hx).1.1) (j, l)
      (mem_product.2 ⟨mem_range.2 (Nat.lt_succ_iff.2 hj), mem_range.2 (Nat.lt_succ_iff.2 hl)⟩),
    scaleDifferential_seriesObservableMul T.isEllipticComplex.isFieldOperator hK.1 hK.isProper
      (fun x α => hK.apply_of_wordDegree_ne x (α := α))
      (fun j => hA.isClassicalObservable Ψ j) (fun j => hB.isClassicalObservable Ψ j)
      (I.isInteraction Ψ) i m]
  have hcross : shiftSeq id (fun j => ∑ b ∈ antidiagonal j,
      observableCross K (A.family Ψ b.1) (B.family Ψ b.2)) i m = 0 := by
    rcases i with _ | i
    · rfl
    · simp only [shiftSeq, id, Finset.sum_apply]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hb' := HasAntidiagonal.mem_antidiagonal.mp hb
      exact e₃ Ψ (fun x hx => (hΨ hx).2.2) K hK b.1 (by omega) b.2 (by omega)
  simp only [Pi.add_apply, Pi.smul_apply, hcross, smul_zero, add_zero]
  show _ = P₁.family Ψ i m + p.negOnePow • P₂.family Ψ i m
  rw [e₁ Ψ (fun x hx => (hΨ hx).1.2) (i, m) (mem_singleton_self _),
    e₂ Ψ (fun x hx => (hΨ hx).2.1) (i, m) (mem_singleton_self _), Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow ℝ]
  refine congrArg₂ (· + ·) ?_ (congrArg ((-1 : ℝ) ^ p • ·) ?_)
  · exact seriesObservableMul_congr (fun j _ l _ =>
      (eq_scaleDifferential_of_isObservableDifferential hA hdA hA' hK j l).symm)
      fun _ _ _ _ => rfl
  · exact seriesObservableMul_congr (fun _ _ _ _ => rfl) fun j _ l _ =>
      (eq_scaleDifferential_of_isObservableDifferential hB hdB hB' hK j l).symm

omit hex hwithin hP in
/-- **The Leibniz rule for the operations as functions.** -/
theorem differentialOf_productOf {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hdiff : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
      ∃ R : QuantumSeries G, I.IsObservable U (p + 1) R.family ∧
      I.IsObservableDifferential O.family R.family)
    (hprod : ∀ {U V W : Opens M}, U ≤ W → V ≤ W → Disjoint U V → ∀ p q,
      ∀ A : QuantumSeries G, I.IsObservable U p A.family → ∀ B : QuantumSeries G,
        I.IsObservable V q B.family → ∃ R : QuantumSeries G, I.IsObservable W (p + q) R.family ∧
        I.IsSmallScaleProduct A.family B.family R.family ∧
          I.IsObservableProduct A.family B.family R.family)
    {U V : Opens M} (hd : Disjoint U V) (p q : ℤ) (A : QuantumSeries G)
    (hA : I.IsObservable U p A.family) (B : QuantumSeries G) (hB : I.IsObservable V q B.family) :
    I.differentialOf (I.productOf A B) = I.productOf (I.differentialOf A) B +
      p.negOnePow • I.productOf A (I.differentialOf B) := by
  have hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P :=
    exists_isPropagatorDifference
  have hker : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P := fun _ _ _ h => h.isContractionKernel
  have hK : ∀ Φ : Parametrix G, ∃ K, IsRegularisedKernel Φ K := exists_isRegularisedKernel
  have hdA := differentialOf_spec I hK hdiff hA
  have hdB := differentialOf_spec I hK hdiff hB
  have hO := productOf_spec I (W := U ⊔ V) hex hwithin hprod le_sup_left le_sup_right hd hA hB
  have h₁ := productOf_spec I (W := U ⊔ V) hex hwithin hprod le_sup_left le_sup_right hd hdA.1 hB
  have h₂ := productOf_spec I (W := U ⊔ V) hex hwithin hprod le_sup_left le_sup_right hd hA hdB.1
  have hdO := differentialOf_spec I hK hdiff hO.1
  rw [add_right_comm] at h₁
  rw [← add_assoc] at h₂
  refine differential_eq hex hwithin hker (Opens.coe_disjoint.2 hd) hA hB hO.1 hdA.1 hdB.1
    hdO.1 h₁.1 h₂.1 hdA.2 hdB.2 hdO.2 hO.2.1 h₁.2.1 h₂.2.1

end FurtherTheory.QuantumObservables
