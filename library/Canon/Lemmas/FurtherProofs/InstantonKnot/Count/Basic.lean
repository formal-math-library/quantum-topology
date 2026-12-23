/-
Families of equations of gauge theory and signed numbers of their solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets

/-!
# Numbers of solutions

An equation of gauge theory on a four-manifold is given for each metric and is invariant under gauge
transformations; near a solution one more equation fixes the gauge.  The examples are the equation
of anti-self-duality and the equations of Seiberg and Witten.

A problem is a family of perturbed equations, one for each parameter, together with further
conditions on the parameter and the field.  The metric may depend on the parameter.  A solution is
regular if the linearised problem with gauge fixing is an isomorphism.  The number of solutions in a
set is the sum of the signs of the classes of regular solutions.

## Main definitions

* `FurtherProofs.InstantonKnot.Theory T V D`: equations of gauge theory.
* `FurtherProofs.InstantonKnot.QuaternionBundle.theory`: the equation of anti-self-duality.
* `FurtherProofs.InstantonKnot.Problem 𝒯 Λ Φ`: families with parameters in `Λ` and conditions with
  values in `Φ`.
* `FurtherProofs.InstantonKnot.Problem.IsSolution`: the solutions, pairs of a parameter and a
  field.
* `FurtherProofs.InstantonKnot.Problem.IsLinearization z L`: the operator `L` is the linearised
  problem at `z`.
* `FurtherProofs.InstantonKnot.Problem.count K σ`: the number of solutions in `K` with signs `σ`.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsLinearization.eq`: the linearised problem is determined.
* `FurtherProofs.InstantonKnot.Problem.count_eq_sum`: the number as a sum over representatives.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- An equation of gauge theory on a four-manifold, for fields with values in `V` and variations
with values in `D`. -/
structure Theory (T : MetricFrame I M 4) (V D : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] where
  /-- The fields. -/
  IsField : (M → V) → Prop
  /-- Gauge equivalence. -/
  IsGaugeEquivalent : (M → V) → (M → V) → Prop
  equivalence : Equivalence IsGaugeEquivalent
  /-- The left side of the equation for each metric. -/
  equation : T.Stretch → (M → V) → M → V
  /-- The term which fixes the gauge near the first field, in the direction of the second. -/
  fixing : T.Stretch → (M → V) → (M → V) → M → V
  /-- The bundle of the variations. -/
  bundle : MetricBundle T D
  /-- The variations as fields. -/
  inclusion : D →ₗᵢ[ℝ] V

variable {T : MetricFrame I M 4}

/-- The equation of anti-self-duality for bounded connections. -/
@[simps]
def QuaternionBundle.theory (F : QuaternionBundle T) : Theory T FormSpace (ImaginaryForm 4) where
  IsField A := F.IsConnection A ∧ ∃ C, ∀ x, ‖A x‖ ≤ C
  IsGaugeEquivalent := F.IsGaugeEquivalent
  equivalence := ⟨.refl, .symm, .trans⟩
  equation G A x := WithLp.toLp 2 (Fin.cons 0 fun i =>
    (F.stretch G).selfDualCurvature (G.components A) i x)
  fixing G A a x := WithLp.toLp 2 (Fin.cons ((F.stretch G).divergence (G.components a) x +
    ∑ k, ⁅G.components A x k, G.components a x k⁆) 0)
  bundle := F.imaginaryForms
  inclusion := toForm

variable {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D]

/-- A family of perturbed equations with parameters in `Λ`, and conditions with values in `Φ`. -/
structure Problem (𝒯 : Theory T V D) (Λ Φ : Type*) where
  /-- The metric for each parameter. -/
  metric : Λ → T.Stretch
  /-- The term which is added to the equation. -/
  term : Λ → (M → V) → M → V
  /-- The function which has to vanish. -/
  condition : Λ → (M → V) → Φ

namespace Problem

variable {𝒯 : Theory T V D} {Λ Φ : Type*} (P : Problem 𝒯 Λ Φ)

/-- The left side of the equation for the parameter `z.1` and the field `z.2`. -/
def equation (z : Λ × (M → V)) (x : M) : V :=
  𝒯.equation (P.metric z.1) z.2 x + P.term z.1 z.2 x

/-- The problem for parameters which depend on others. -/
def comp {Λ' : Type*} (f : Λ' → Λ) : Problem 𝒯 Λ' Φ where
  metric := P.metric ∘ f
  term := P.term ∘ f
  condition := P.condition ∘ f

/-- The problem with the further condition that `u` has the value `a`. -/
def level (u : Λ → (M → V) → ℝ) (a : ℝ) : Problem 𝒯 Λ (Φ × ℝ) where
  metric := P.metric
  term := P.term
  condition l A := (P.condition l A, u l A - a)

/-- The field `z.2` solves the equation for the parameter `z.1` and satisfies the conditions. -/
structure IsSolution [Zero Φ] (z : Λ × (M → V)) : Prop where
  isField : 𝒯.IsField z.2
  equation_eq_zero : P.equation z = 0
  condition_eq_zero : P.condition z.1 z.2 = 0

/-- The solutions in `K`. -/
def solutions [Zero Φ] (K : Set (Λ × (M → V))) : Set (Λ × (M → V)) :=
  {z | P.IsSolution z ∧ z ∈ K}

/-- Gauge equivalence of solutions. -/
def setoid [Zero Φ] (K : Set (Λ × (M → V))) : Setoid (P.solutions K) where
  r z z' := z.1.1 = z'.1.1 ∧ 𝒯.IsGaugeEquivalent z.1.2 z'.1.2
  iseqv := ⟨fun _ => ⟨rfl, 𝒯.equivalence.refl _⟩, fun h => ⟨h.1.symm, 𝒯.equivalence.symm h.2⟩,
    fun h h' => ⟨h.1.trans h'.1, 𝒯.equivalence.trans h.2 h'.2⟩⟩

/-- The equation with gauge fixing near `z`. -/
def sliceEquation [Add Λ] (z y : Λ × (M → V)) (x : M) : V :=
  P.equation (z + y) x + 𝒯.fixing (P.metric z.1) z.2 y.2 x

variable [FiniteDimensional ℝ D] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The operator `L` is the linearised problem at `z`, with gauge fixing. -/
def IsLinearization (z : Λ × (M → V))
    (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) : Prop :=
  ∀ (l : Λ) (J : 𝒯.bundle.jets) (w : M → D),
    𝒯.bundle.IsJet J.1 w → let y := (l, fun x => 𝒯.inclusion (w x))
    (∀ᵐ x ∂T.volume, HasDerivAt (fun s : ℝ => P.sliceEquation z (s • y) x)
      (𝒯.inclusion ((L (l, J)).1 x)) 0) ∧
    HasDerivAt (fun s : ℝ => P.condition (z + s • y).1 (z + s • y).2) (L (l, J)).2 0

variable {P} in
/-- **The linearised problem is determined.** -/
theorem IsLinearization.eq {z : Λ × (M → V)}
    {L L' : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}
    (h : P.IsLinearization z L) (h' : P.IsLinearization z L') : L = L' := by
  refine ContinuousLinearMap.ext fun ⟨l, J⟩ => ?_
  refine MetricBundle.jets_induction (P := fun J => L (l, J) = L' (l, J))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
  refine Prod.ext (Lp.ext ?_) ((h l J w hJ).2.unique (h' l J w hJ).2)
  filter_upwards [(h l J w hJ).1, (h' l J w hJ).1] with x h1 h2
  exact 𝒯.inclusion.injective (h1.unique h2)

/-- The linearised problem at `z` is an isomorphism. -/
def IsRegular (z : Λ × (M → V)) : Prop := ∃ L, P.IsLinearization z L ∧ L.IsInvertible

open Classical in
/-- **The number of solutions in `K`**: the sum of the signs `σ` of the classes of regular
solutions. -/
def count (K : Set (Λ × (M → V))) (σ : Λ × (M → V) → ℤ) : ℤ :=
  ∑ᶠ c : Quotient (P.setoid K), if P.IsRegular c.out.1 then σ c.out.1 else 0

/-- **The number of solutions as a sum over representatives.** -/
theorem count_eq_sum {K : Set (Λ × (M → V))} {σ : Λ × (M → V) → ℤ}
    (hσ : ∀ z ∈ P.solutions K, ∀ z' ∈ P.solutions K, z.1 = z'.1 → 𝒯.IsGaugeEquivalent z.2 z'.2 →
      P.IsRegular z → P.IsRegular z' ∧ σ z = σ z')
    {R : Finset (Λ × (M → V))} (hR : ∀ z ∈ R, z ∈ P.solutions K ∧ P.IsRegular z)
    (hR' : ∀ z ∈ P.solutions K, P.IsRegular z →
      ∃! r, r ∈ R ∧ r.1 = z.1 ∧ 𝒯.IsGaugeEquivalent r.2 z.2) :
    P.count K σ = ∑ r ∈ R, σ r := by
  classical
  let φ (r : R) : Quotient (P.setoid K) := ⟦⟨r, (hR r r.2).1⟩⟧
  have hφ (r : R) : (φ r).out.1.1 = r.1.1 ∧ 𝒯.IsGaugeEquivalent (φ r).out.1.2 r.1.2 :=
    Quotient.mk_out (s := P.setoid K) _
  have h1 : Function.Injective φ := fun r r' h => Subtype.ext <|
    (hR' r (hR r r.2).1 (hR r r.2).2).unique ⟨r.2, rfl, 𝒯.equivalence.refl _⟩
      ⟨r'.2, (hφ r').1.symm.trans (h ▸ (hφ r).1),
        𝒯.equivalence.trans (𝒯.equivalence.symm (hφ r').2) (h ▸ (hφ r).2)⟩
  rw [count, finsum_eq_sum_of_support_subset (s := Finset.univ.image φ) _ fun c hc => ?_,
    Finset.sum_image h1.injOn, ← Finset.sum_coe_sort R]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have h2 := hσ _ (hR r r.2).1 _ (φ r).out.2 (hφ r).1.symm (𝒯.equivalence.symm (hφ r).2)
      (hR r r.2).2
    rw [if_pos h2.1, h2.2]
  · have h2 : P.IsRegular c.out.1 := by
      by_contra h
      exact hc (if_neg h)
    obtain ⟨r, hr, -⟩ := hR' _ c.out.2 h2
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    exact ⟨⟨r, hr.1⟩, (Quotient.mk_eq_iff_out (s := P.setoid K)).2 hr.2⟩

end Problem

end FurtherProofs.InstantonKnot
