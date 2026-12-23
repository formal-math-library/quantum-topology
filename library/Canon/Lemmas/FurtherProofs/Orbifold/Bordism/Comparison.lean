/-
The numbers of solutions on a bordism over orbifolds do not depend on the data, up to homotopy.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Coincidence
import Canon.Lemmas.FurtherProofs.Orbifold.Count.PathCalculus
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UniqueSigns

/-!
# The numbers of solutions for two data on a bordism over orbifolds

Two data on a bordism are changed on the ends until both contain one term which lives late on the
ends.  Then a path joins them, for example in the class of the data whose terms depend on the slices
of the ends.  The solutions along the path are a homotopy.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.Model.IsCount m 𝒟 r r' c`: the numbers of solutions for
  some data in the class `𝒟` are `c`.

## Main results

* `FurtherProofs.Orbifold.Bordism.Model.exists_isOver`: data which contain a given late term.
* `FurtherProofs.Orbifold.Bordism.Model.IsCount.exists_eq`: the same for the numbers.
* `FurtherProofs.Orbifold.Bordism.Model.IsCount.isHomotopic`: **the numbers of solutions
  for two data on a bordism are homotopic**, up to a sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'} {m : X.Model}
  {Q : Perturbation m.bundle} {R : ℝ} {r : ι → ℕ} {r' : κ → ℕ}

/-- **Data with a given late term.**  The perturbation `Q` is that of the slices far out on the ends
and begins after the metric of the data `P` has become constant. -/
theorem Model.exists_isOver [Finite ι] [Finite κ] (σ : SignSystem m.ends Q r r')
    (hQ : ∀ x ∈ Q.support, R ≤ m.ends.time x) (hQl : Q.IsLocalOver m.ends.time) {R' : ℝ}
    (hQ' : ∀ k, (m.ends.toEnd k).IsSliceTermAfter Q.toFun R') {P : Family m.bundle Unit}
    (hP : P.IsCylindrical m.ends) (hR : ∀ x ∈ P.core, m.ends.time x < R)
    {o : ∀ x, P.Signs (m.ends.withLimits x)} (ho : IsCoherent r r' P o) :
    ∃ (P' : Family m.bundle Unit) (hP' : P'.IsOver m.ends Q),
      (∀ l, P'.metric l = P.metric l ∧
        ∀ A, m.bundle.IsConnection A → P'.term l A = P.term l A) ∧
      ((P.problem fun _ _ => ()).Coincides (P'.problem fun _ _ => ())) ∧ ∃ e : ℤˣ, ∀ x y,
        entries o (P.problem fun _ _ => ()) univ x y = e * σ.number hP' univ (limits x y) := by
  obtain ⟨P', hP', h⟩ := hP.exists_isOver hR hQ hQl hQ'
  have h1 : (P.problem fun _ _ => ()).Coincides (P'.problem fun _ _ => ()) :=
    ⟨funext fun l => (h l).1, rfl,
      fun l hA hw => (h l).2 _ (hA.1.add (QuaternionBundle.isConnection_toForm hw))⟩
  obtain ⟨e, he⟩ := (σ.isCoherent hP').exists_isMultiple (ho.signs h1) hP'.toIsCylindrical
    fun e => (Sum.elim N N' e).isRegular
  exact ⟨P', hP', h, h1, e, fun x y =>
    h1.number_eq_mul (he (limits x y))⟩

/-- **Coherent signs exist** for all cylindrical data. -/
theorem exists_isCoherent [Finite ι] [Finite κ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {W : F.Ends (slice N N') (endSign ι κ)}
    (hr : Injective r) (hr' : Injective r') {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
    (hP : P.IsCylindrical W) : ∃ o : ∀ x, P.Signs (W.withLimits x), IsCoherent r r' P o := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  obtain ⟨R, hR⟩ := (P.isCompact_core.image W.isEndSystem.contMDiff.continuous).bddAbove
  obtain ⟨Q, hQR, hQl, -, hQ⟩ := W.exists_isLate (R := max R 0 + 1) (by positivity)
  obtain ⟨σ⟩ := nonempty_signSystem W Q hr hr'
  obtain ⟨P', hP', h⟩ := hP.exists_isOver (fun x hx => ((hR (mem_image_of_mem _ hx)).trans
    (le_max_left _ _)).trans_lt (lt_add_one _)) hQR hQl hQ
  have h1 : (P.problem fun _ _ => ()).Coincides (P'.problem fun _ _ => ()) :=
    ⟨funext fun l => (h l).1, rfl,
      fun l hA hw => (h l).2 _ (hA.1.add (QuaternionBundle.isConnection_toForm hw))⟩
  exact ⟨_, (σ.isCoherent hP').signs h1.symm⟩

/-- The entries of `c` are the numbers of solutions for regular data on a bordism, whose metric and
terms are in one of the sets `𝒟 R`. -/
def Model.IsCount (m : X.Model)
    (𝒟 : ℝ → Set (m.frame.Stretch × ((X.Space → FormSpace) → X.Space → FormSpace)))
    (r : ι → ℕ) (r' : κ → ℕ) (c : Entries N N') : Prop :=
  ∃ (P : Family m.bundle Unit) (o : ∀ x, P.Signs (m.ends.withLimits x)),
    P.IsCylindrical m.ends ∧ (∃ R, ∀ l, (P.metric l, P.term l) ∈ 𝒟 R) ∧
    (∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ m.ends.withLimits x} 0) ∧
      IsCoherent r r' P o ∧ c = entries o (P.problem fun _ _ => ()) univ

/-- The numbers of solutions are those of data which contain a given late term. -/
theorem Model.IsCount.exists_eq [Finite ι] [Finite κ]
    {𝒟 : ℝ → Set (m.frame.Stretch × ((X.Space → FormSpace) → X.Space → FormSpace))}
    {c : Entries N N'} (h : m.IsCount 𝒟 r r' c) (hD : Monotone 𝒟)
    (hD' : ∀ {R G τ τ'}, (G, τ) ∈ 𝒟 R → (∀ A, m.bundle.IsConnection A → τ' A = τ A) →
      (G, τ') ∈ 𝒟 R) :
    ∃ R₀, ∀ R ≥ R₀, ∀ {Q : Perturbation m.bundle}, (∀ x ∈ Q.support, R ≤ m.ends.time x) →
      Q.IsLocalOver m.ends.time → ∀ {R'}, (∀ k, (m.ends.toEnd k).IsSliceTermAfter Q.toFun R') →
      ∀ σ : SignSystem m.ends Q r r', ∃ (P : Family m.bundle Unit)
        (hP : P.IsRegularIn m.ends Q (𝒟 R) 0) (e : ℤˣ),
          ∀ x y, c x y = e * σ.number hP.toIsOver univ (limits x y) := by
  obtain ⟨P, o, hP, ⟨R₁, hR₁⟩, hr, ho, rfl⟩ := h
  obtain ⟨R₂, hR₂⟩ :=
    (P.isCompact_core.image m.ends.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max R₁ (R₂ + 1), fun R hR Q hQ hQl R' hQ' σ => ?_⟩
  obtain ⟨P', hP', h', h1, e, he⟩ := m.exists_isOver σ hQ hQl hQ' hP (fun x hx =>
    (hR₂ (mem_image_of_mem _ hx)).trans_lt (by linarith [(max_le_iff.1 hR).2])) ho
  refine ⟨P', ⟨⟨hP', fun l => ?_⟩, fun x => h1.isRegularTo_iff.2 (hr x)⟩, e, he⟩
  rw [(h' l).1]
  exact hD' (hD ((le_max_left _ _).trans hR) (hR₁ l)) (h' l).2

/-- **The numbers of solutions for two data on a bordism** are homotopic, up to a sign. -/
theorem Model.IsCount.isHomotopic [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {𝒟 : ℝ → Set (m.frame.Stretch × ((X.Space → FormSpace) → X.Space → FormSpace))}
    {c : Bool → Entries N N'} (h : ∀ i, m.IsCount 𝒟 r r' (c i)) (hD : Monotone 𝒟)
    (hD' : ∀ {R G τ τ'}, (G, τ) ∈ 𝒟 R → (∀ A, m.bundle.IsConnection A → τ' A = τ A) →
      (G, τ') ∈ 𝒟 R)
    (hr : Injective r) (hr' : Injective r')
    (hC : ∀ {R : ℝ} {Q : Perturbation m.bundle}, m.ends.IsLate Q.toFun R →
      ∀ σ : SignSystem m.ends Q r r', ComparisonLaws σ (𝒟 R)) :
    Entries.IsHomotopic r r' (c false) (c true) := by
  -- one late term for both data
  choose R₀ hR₀ using fun i => (h i).exists_eq hD hD'
  obtain ⟨R, hR⟩ := (Set.finite_range R₀).bddAbove
  obtain ⟨Q, hQR, hQl, hQ, hQ'⟩ := m.ends.exists_isLate (R := max R 1) (by positivity)
  obtain ⟨σ⟩ := nonempty_signSystem m.ends Q hr hr'
  choose P hP e he using fun i =>
    hR₀ i _ ((hR (mem_range_self i)).trans (le_max_left R 1)) hQR hQl hQ' σ
  -- the path between them
  obtain ⟨a, ha⟩ := (hC hQ σ).exists_isPathNumber (hP false) (hP true)
  have h3 := (hC hQ σ).number_sub_eq (hP false).toIsOver (hP true).toIsOver ha
  refine ⟨e true * e false, ((e true : ℤ) * homotopySign Unit) • a, ?_⟩
  rw [map_zsmul]
  funext x y
  have h4 := h3 x y
  have h5 := Int.units_coe_mul_self (e false)
  simp only [Pi.sub_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul, he, Units.val_mul]
  change _ * (a.differentialRight r x y + a.differentialLeft r' x y) = _
  linear_combination (-(e true : ℤ)) * h4 +
    ((e true : ℤ) * σ.number (hP false).toIsOver univ (limits x y)) * h5

end FurtherProofs.Orbifold.Bordism
