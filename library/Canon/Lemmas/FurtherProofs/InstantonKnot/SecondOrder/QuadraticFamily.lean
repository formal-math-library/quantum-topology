/-
Smooth families of quadratic operators of order one on sections of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.FieldFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Product

/-!
# Smooth families of quadratic operators

Let the coefficients of quadratic operators of order one between two bundles change smoothly with a
parameter, within a compact set.  Then these operators are a smooth map of the parameter and a
section of class `L²_2` to the sections of class `L²_1`.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsFieldFamily.exists_contDiff_quadratic`.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsSobolevPiece)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A sum of smooth families of linear maps and of a quadratic map. -/
theorem contDiff_quadratic {Λ X Y Y' Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : Λ → Z} (hc : ContDiff ℝ ∞ c) {A : Λ → Y →L[ℝ] Z} (hA : ContDiff ℝ ∞ A)
    {B : Λ → Y' →L[ℝ] Z} (hB : ContDiff ℝ ∞ B) {N : Λ → X →L[ℝ] X} (hN : ContDiff ℝ ∞ N)
    (j : X →L[ℝ] Y) (j' : X →L[ℝ] Y') (b : X →L[ℝ] X →L[ℝ] Z) : ContDiff ℝ ∞ fun z : Λ × X =>
      c z.1 + A z.1 (j z.2) + B z.1 (j' z.2) +
        (1 / 2 : ℝ) • (b (z.2 + N z.1 z.2) (z.2 + N z.1 z.2) - b z.2 z.2) := by
  fun_prop

/-- The values of such a sum. -/
theorem coeFn_quadratic {X W Z : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : Z →L[ℝ] Lp W 2 μ) {z₁ z₂ z₃ z₄ z₅ : Z} {g₁ g₂ g₃ g₄ g₅ : X → W} (h₁ : v z₁ =ᵐ[μ] g₁)
    (h₂ : v z₂ =ᵐ[μ] g₂) (h₃ : v z₃ =ᵐ[μ] g₃) (h₄ : v z₄ =ᵐ[μ] g₄) (h₅ : v z₅ =ᵐ[μ] g₅) :
    v (z₁ + z₂ + z₃ + (1 / 2 : ℝ) • (z₄ - z₅)) =ᵐ[μ]
      fun x => g₁ x + g₂ x + g₃ x + (1 / 2 : ℝ) • (g₄ x - g₅ x) := by
  rw [map_add, map_add, map_add, map_smul, map_sub]
  filter_upwards [Lp.coeFn_add (v z₁ + v z₂ + v z₃) ((1 / 2 : ℝ) • (v z₄ - v z₅)),
    Lp.coeFn_add (v z₁ + v z₂) (v z₃), Lp.coeFn_add (v z₁) (v z₂),
    Lp.coeFn_smul (1 / 2 : ℝ) (v z₄ - v z₅), Lp.coeFn_sub (v z₄) (v z₅), h₁, h₂, h₃, h₄, h₅]
    with x a b c d e e₁ e₂ e₃ e₄ e₅
  simp only [a, b, c, d, e, e₁, e₂, e₃, e₄, e₅, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {F : MetricBundle T V} {F' : MetricBundle T W} {K : Set M} {C : ℝ≥0}

/-- A smooth family of sections with support in a compact set is a smooth map to the sections of
class `L²_1`. -/
theorem exists_contDiff_isJet {c : P → M → W} (hc : F'.IsSmoothFamily univ c)
    (hK : IsCompact K) (hc0 : ∀ p, ∀ x ∉ K, c p x = 0) :
    ∃ J : P → F'.jets, ContDiff ℝ ∞ J ∧ ∀ p, F'.IsJet (J p).1 (c p) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hA : (trivial T ℝ).IsFieldFamily F' K fun p x => .toSpanSingleton ℝ (c p x) :=
    ⟨hK, fun p x hx => by rw [hc0 p x hx, ContinuousLinearMap.toSpanSingleton_zero], fun hw =>
      F'.isParallelPairing_smul.isSmoothFamily hw.isSmoothFamily hc⟩
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  obtain ⟨θ, hθ0, hθ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := ⊤)
    isOpen_interior.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKK)
  obtain ⟨J, hJ⟩ := (isSmooth_trivial (T := T).2 θ.contMDiff).exists_isJet
    (HasCompactSupport.intro hK' fun x hx => hθ0 fun h => hx (interior_subset h))
  refine ⟨fun p => hA.jetMap p J, hA.contDiff_jetMap.clm_apply contDiff_const, fun p => ?_⟩
  convert hA.isJet_jetMap hJ p using 1
  funext x
  by_cases hx : x ∈ K
  · simp [hθ1 hx]
  · simp [hc0 p x hx]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The product of a smooth section with itself. -/
private theorem coeFn_secondProduct_self (hC : IsSobolevPiece I T.frame univ C)
    {B : V →ₗ[ℝ] V →ₗ[ℝ] W} (hB : IsParallelPairing F F F' B) {J : F.secondJets} {w : M → V}
    (hJ : F.IsSecondJet J.1 w) :
    F'.jetValue (secondProduct hC hB J J) =ᵐ[T.volume] fun x => B (w x) (w x) := by
  have h1 : F.jetValue (F.toJet J) =ᵐ[T.volume] w := hJ.fst.fst_ae_eq
  filter_upwards [coeFn_jetValue_secondProduct hC hB J J, h1] with x h2 h3
  rw [h2, h3]

/-- **Smooth families of quadratic operators** of order one act smoothly on sections of class
`L²_2`. -/
theorem IsFieldFamily.exists_contDiff_quadratic (hC : IsSobolevPiece I T.frame univ C)
    {B : V →ₗ[ℝ] V →ₗ[ℝ] W} (hB : IsParallelPairing F F F' B) {c : P → M → W}
    (hc : F'.IsSmoothFamily univ c) (hc0 : ∀ p, ∀ x ∉ K, c p x = 0) {A : P → M → V →L[ℝ] W}
    (hA : F.IsFieldFamily F' K A)
    {Z : P → M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (hZ : F.forms.IsFieldFamily F' K Z)
    {N : P → M → V →L[ℝ] V} (hN : F.IsFieldFamily F K N) :
    ∃ m : P × F.secondJets → F'.jets, ContDiff ℝ ∞ m ∧
      ∀ p (J : F.secondJets) w, F.IsSecondJet J.1 w →
        F'.jetValue (m (p, J)) =ᵐ[T.volume] fun x => c p x + A p x (w x) +
          Z p x (F.gradient w x) + (1 / 2 : ℝ) • (B (w x + N p x (w x)) (w x + N p x (w x)) -
            B (w x) (w x)) := by
  obtain ⟨c', h, hc'⟩ := exists_contDiff_isJet hc hA.isCompact hc0
  exact ⟨_, contDiff_quadratic h hA.contDiff_jetMap
    hZ.contDiff_jetMap hN.contDiff_secondJetMap F.toJet F.gradientJet (secondProduct hC hB),
      fun p J w hJ => coeFn_quadratic F'.jetValue (hc' p).fst_ae_eq
        (hA.isJet_jetMap (J := F.toJet J) hJ.fst p).fst_ae_eq
        (hZ.isJet_jetMap (J := F.gradientJet J) hJ.snd p).fst_ae_eq
        (coeFn_secondProduct_self hC hB (hJ.add (hN.isSecondJet_secondJetMap hJ p)))
        (coeFn_secondProduct_self hC hB hJ)⟩

end MetricBundle

end FurtherProofs.InstantonKnot
