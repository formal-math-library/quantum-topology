/-
Regular solutions of an equation over an orbifold persist for nearby values of further parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Persistence
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FurtherParameter
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.LevelNumber

/-!
# Regular solutions persist over orbifolds

The parameters of a problem are pairs of a parameter `l` and of a further parameter `w`, for example
a small change of the perturbation.  If for one value of `w` all solutions are regular, and if the
solutions for nearby values are compact up to gauge transformations, then all solutions for nearby
values are regular, and their classes correspond to each other.

## Main definitions

* `FurtherProofs.Orbifold.Problem.IsRegularAt z`: the solution `z` is regular for a fixed value of
  the further parameter.
* `FurtherProofs.Orbifold.Problem.ClassesAt K w`: the classes of solutions for the value `w`.
* `FurtherProofs.Orbifold.Problem.HasOneClass K`: there is one class of regular solutions.

## Main results

* `FurtherProofs.Orbifold.Problem.HasSlices.eventually_nonempty_equiv`: for nearby values the
  solutions are regular and have the same classes.
* `FurtherProofs.Orbifold.Problem.HasOneClass.exists_count_eq`: the number of solutions if there
  is one class.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (Persists eventually_isInvertible_comp exists_finset_persists
  isInvertible_prod_parameter)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] {𝒯 : Theory T V D} {Λ Λ' Φ : Type*}

namespace Problem

section Classes

variable [Zero Φ] {P : Problem 𝒯 (Λ × Λ') Φ} {K : Set ((Λ × Λ') × (M → V))}

/-- The classes of the solutions in `K` for the value `w` of the further parameter. -/
abbrev ClassesAt (P : Problem 𝒯 (Λ × Λ') Φ) (K : Set ((Λ × Λ') × (M → V))) (w : Λ') : Type _ :=
  Quotient ((P.comp fun l => (l, w)).setoid {z | ((z.1, w), z.2) ∈ K})

theorem mem_solutions_comp_iff {w : Λ'} {z : Λ × (M → V)} :
    z ∈ (P.comp fun l => (l, w)).solutions {z | ((z.1, w), z.2) ∈ K} ↔
      ((z.1, w), z.2) ∈ P.solutions K :=
  ⟨fun h => ⟨⟨h.1.1, h.1.2, h.1.3⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2, h.1.3⟩, h.2⟩⟩

end Classes

variable [FiniteDimensional ℝ D] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- There is one class of regular solutions in `K`. -/
def HasOneClass (P : Problem 𝒯 Λ Φ) (K : Set (Λ × (M → V))) : Prop :=
  ∃ z ∈ P.solutions K, P.IsRegular z ∧
    ∀ z' ∈ P.solutions K, P.IsRegular z' → z.1 = z'.1 ∧ 𝒯.IsGaugeEquivalent z.2 z'.2

/-- **The number of solutions** if there is one class: it is the sign of this class. -/
theorem HasOneClass.exists_count_eq {P : Problem 𝒯 Λ Φ} {K : Set (Λ × (M → V))}
    (h : P.HasOneClass K) {σ : Λ × (M → V) → ℤ}
    (hσ : ∀ z ∈ P.solutions K, ∀ z' ∈ P.solutions K, z.1 = z'.1 → 𝒯.IsGaugeEquivalent z.2 z'.2 →
      P.IsRegular z → P.IsRegular z' ∧ σ z = σ z') :
    ∃ z ∈ P.solutions K, P.IsRegular z ∧ P.count K σ = σ z := by
  obtain ⟨z, hz, hr, h1⟩ := h
  refine ⟨z, hz, hr, (P.count_eq_sum hσ (R := {z}) (fun w hw => ?_) fun w hw hwr =>
    ⟨z, ⟨Finset.mem_singleton_self z, h1 w hw hwr⟩, fun r hr => Finset.mem_singleton.1 hr.1⟩).trans
      (Finset.sum_singleton _ _)⟩
  rw [Finset.mem_singleton.1 hw]
  exact ⟨hz, hr⟩

variable [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']

variable {P : Problem 𝒯 (Λ × Λ') Φ}

/-- The solution `z` is regular for the fixed value `z.1.2` of the further parameter. -/
def IsRegularAt (P : Problem 𝒯 (Λ × Λ') Φ) (z : (Λ × Λ') × (M → V)) : Prop :=
  (P.comp fun l => (l, z.1.2)).IsRegular (z.1.1, z.2)

theorem isRegularAt_iff {z : (Λ × Λ') × (M → V)}
    {L : (Λ × Λ') × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hL : P.IsLinearization z L) :
    P.IsRegularAt z ↔ (L ∘L (ContinuousLinearMap.inl ℝ Λ Λ').prodMap (.id ℝ _)).IsInvertible := by
  have h1 := hL.comp (f := fun l => (l, z.1.2)) (π := .inl ℝ Λ Λ') (l' := z.1.1) fun l =>
    Prod.ext rfl (by simp)
  exact ⟨fun ⟨L', hL', hi⟩ => h1.eq hL' ▸ hi, fun hi => ⟨_, h1, hi⟩⟩

variable {X Y S G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {W : SliceSpaces 𝒯 (Λ × Λ') X Y} [PseudoEMetricSpace S] [Group G]
  [MulAction G S] {K : Set ((Λ × Λ') × (M → V))} {f : S → (Λ × Λ') × (M → V)}
  (h : P.HasSlices W K G f)
include h

private theorem HasSlices.nonempty_equiv {w : Λ'} {R : Finset S} {k : S → S}
    (hR : ∀ r ∈ R, (f (k r)).1.2 = w)
    (hR' : ∀ y, (f y).1.2 = w → ∃! r, r ∈ R ∧ ∃ g : G, g • y = k r) :
    Nonempty (R ≃ P.ClassesAt K w) := by
  let φ (r : R) : P.ClassesAt K w := ⟦⟨((f (k r)).1.1, (f (k r)).2), mem_solutions_comp_iff.2 (by
    have := h.mem_solutions (k r)
    rwa [← hR r r.2])⟩⟧
  refine ⟨.ofBijective φ ⟨fun r r' hr => ?_, fun c => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Quotient.exact hr
    obtain ⟨g, hg⟩ := h.exists_smul_eq_iff (y := k r) (y' := k r').2
      ⟨Prod.ext h1 ((hR r r.2).trans (hR r' r'.2).symm), h2⟩
    exact Subtype.ext ((hR' (k r) (hR r r.2)).unique ⟨r.2, 1, one_smul _ _⟩ ⟨r'.2, g, hg⟩)
  · induction c using Quotient.inductionOn with
    | _ z =>
      have h1 := mem_solutions_comp_iff.1 z.2
      rw [← h.range_eq] at h1
      obtain ⟨y, hy⟩ := h1
      obtain ⟨r, ⟨hr, hg⟩, -⟩ := hR' y (by rw [hy])
      obtain ⟨h2, h3⟩ := h.exists_smul_eq_iff.1 hg
      rw [hy] at h2 h3
      exact ⟨⟨r, hr⟩, Quotient.sound
        ⟨congrArg (fun l : Λ × Λ' => l.1) h2.symm, 𝒯.equivalence.symm h3⟩⟩

/-- The further parameter is continuous on a space of solutions. -/
private theorem HasSlices.continuous_parameter : Continuous fun y => (f y).1.2 := by
  refine continuous_iff_continuousAt.2 fun z N hN => ?_
  obtain ⟨Ψ, U, hΨ⟩ := h.exists_isSlice z
  have h1 : Tendsto (fun x : (Λ × Λ') × X => (f z).1.2 + x.1.2) (𝓝 0) (𝓝 (f z).1.2) := by
    have : Continuous fun x : (Λ × Λ') × X => (f z).1.2 + x.1.2 := by fun_prop
    simpa using this.tendsto 0
  refine (hΨ.eventually_exists _ (h1 hN)).mono fun y hy => ?_
  obtain ⟨x, hx, -, g, hg⟩ := hy
  show (f y).1.2 ∈ N
  rw [← h.fst_smul g, hg.fst_eq]
  exact hx

section Persists

variable [CompleteSpace Λ] [CompleteSpace Λ'] [CompleteSpace Φ] [CompleteSpace X] [CompleteSpace Y]
  [I.Boundaryless]

/-- **Regular solutions persist** for nearby values of the further parameter. -/
theorem HasSlices.persists {z : S} (hz : P.IsRegularAt (f z)) :
    Persists G (fun y => (f y).1.2) z := by
  obtain ⟨Ψ, U, hΨ⟩ := h.exists_isSlice z
  exact hΨ.toIsTranslateChart.persists (by
      rw [Prod.fst_zero, Prod.snd_zero, map_zero]
      exact Theory.isTranslate_zero _)
    (fun x y y' h1 h2 => h.exists_smul_eq (h1.eq h2)) (fun g y => by rw [h.fst_smul])
    (q := (.snd ℝ Λ Λ' ∘L .fst ℝ (Λ × Λ') _) ∘L (ContinuousLinearMap.id ℝ _).prodMap W.variation)
    (fun x y hy => by rw [hy.fst_eq]; rfl)
    (hΨ.isPart.isInvertible_prod (isInvertible_prod_parameter
      ((isRegularAt_iff hΨ.isLinearization).1 hz)))

end Persists

variable [CompleteSpace Λ] (hG : ∀ z ∈ P.solutions K, ∀ z' ∈ P.solutions K, z.1 = z'.1 →
  𝒯.IsGaugeEquivalent z.2 z'.2 → P.IsRegularAt z → P.IsRegularAt z')
include hG

/-- Solutions near a regular one are regular. -/
theorem HasSlices.eventually_isRegularAt {z : S} (hz : P.IsRegularAt (f z)) :
    ∀ᶠ y in 𝓝 z, P.IsRegularAt (f y) := by
  obtain ⟨Ψ, U, hΨ⟩ := h.exists_isSlice z
  have h1 := eventually_isInvertible_comp ((isRegularAt_iff hΨ.isLinearization).1 hz)
  refine (hΨ.eventually_exists _ (hΨ.eventually_linearization_mem _ h1)).mono fun y hy => ?_
  obtain ⟨x, hx, hx0, g, hg⟩ := hy
  obtain ⟨Ψ', U', hΨ'⟩ := h.exists_isSlice (g • y)
  obtain ⟨h2, h3⟩ := h.exists_smul_eq_iff.1 ⟨g, rfl⟩
  exact hG _ (h.mem_solutions _) _ (h.mem_solutions y) h2.symm (𝒯.equivalence.symm h3)
    ((isRegularAt_iff hΨ'.isLinearization).2 (hx hx0 _ hg))

/-- **Regular problems near a regular one.**  If the solutions for the value `w₀` are regular, and
if the solutions for nearby values are compact, then for nearby values the solutions are regular and
have the same classes. -/
theorem HasSlices.eventually_nonempty_equiv [CompleteSpace Λ'] [CompleteSpace Φ] [CompleteSpace X]
    [CompleteSpace Y] [I.Boundaryless] [IsIsometricSMul G S] {w₀ : Λ'}
    (hcompact : ∀ y : ℕ → S, Tendsto (fun n => (f (y n)).1.2) atTop (𝓝 w₀) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hreg : ∀ z ∈ P.solutions K, z.1.2 = w₀ → P.IsRegularAt z) :
    ∀ᶠ w in 𝓝 w₀, (∀ z ∈ P.solutions K, z.1.2 = w → P.IsRegularAt z) ∧
      Nonempty (P.ClassesAt K w₀ ≃ P.ClassesAt K w) := by
  have hr {z} (hz : (f z).1.2 = w₀) := hreg (f z) (h.mem_solutions z) hz
  obtain ⟨R, ⟨hR, hR'⟩, hN⟩ := exists_finset_persists (G := G) (π := fun y => (f y).1.2) (w₀ := w₀)
    h.continuous_parameter (fun g y => by rw [h.fst_smul]) hcompact fun z hz => h.persists (hr hz)
  obtain ⟨e⟩ := h.nonempty_equiv (k := id) hR hR'
  filter_upwards [hN (fun _ => {y | P.IsRegularAt (f y)}) fun r hr' =>
    h.eventually_isRegularAt hG (hr (hR r hr'))] with w ⟨k, hk, hk'⟩
  obtain ⟨e'⟩ := h.nonempty_equiv (fun r hr => (hk r hr).2) hk'
  refine ⟨fun z hz hzw => ?_, ⟨e.symm.trans e'⟩⟩
  rw [← h.range_eq] at hz
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨r, ⟨hr, hg⟩, -⟩ := hk' y hzw
  obtain ⟨h2, h3⟩ := h.exists_smul_eq_iff.1 hg
  exact hG _ (h.mem_solutions _) _ (h.mem_solutions y) h2.symm (𝒯.equivalence.symm h3) (hk r hr).1

end Problem

end FurtherProofs.Orbifold
