/-
The numbers of solutions on two levels of a condition, counted without signs over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.LevelParity
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Boundary

/-!
# Numbers modulo two on the levels of a condition

If the classes of solutions form a curve, the numbers of regular solutions on two levels of a
condition agree modulo two.  So the number of the boundary points of such a curve is even.  If a
finite group acts freely on the classes, this also holds modulo twice its order.  No signs enter, so
the linearised equations need no orientations.

## Main definition

* `FurtherProofs.Orbifold.Problem.parity K`: the number of solutions in `K` modulo two.

## Main results

* `FurtherProofs.Orbifold.Problem.HasSlices.number_level_modEq`: **the numbers on two levels**.
* `FurtherProofs.Orbifold.Problem.HasSlices.dvd_sum_number_level`: **the points at the boundary**
  of a family of dimension one.
* `FurtherProofs.Orbifold.Problem.HasSlices.parity_level_eq`,
  `FurtherProofs.Orbifold.Problem.HasSlices.sum_parity_level_eq_zero`: these numbers modulo two.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (Invariance.IsRegular)

noncomputable section

namespace FurtherProofs.Orbifold.Problem

open FurtherProofs.InstantonKnot (ActsOnOrbits eventually_isRegular
  exists_card_level_modEq_of_free isInvertible_withCondition_iff step step_nonneg step_of_ge
  sumStep)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {P : Problem 𝒯 Λ Φ}

variable (P) in
/-- **The number of solutions in `K` modulo two.** -/
def parity (K : Set (Λ × (M → V))) : ZMod 2 := P.number K 1

variable {X Y S G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {W : SliceSpaces 𝒯 Λ X Y} [PseudoEMetricSpace S] [Group G] [MulAction G S]
  {f : S → Λ × (M → V)} {K : Set (Λ × (M → V))}

namespace HasSlices

variable (h : P.HasSlices W K G f) [FiniteDimensional ℝ Λ] [CompleteSpace Φ]
  [IsIsometricSMul G S] [CompleteSpace X] [CompleteSpace Y]
include h

section Free

variable {Γ : Type*} [Group Γ] [Finite Γ] {θ : Γ → S → S} (hθ : ActsOnOrbits G θ)
include hθ

/-- **The numbers of classes on two levels of a condition**, if the problem is regular without the
condition. -/
private theorem exists_card_modEq {u : Λ → (M → V) → ℝ} (hu : 𝒯.IsCondition u)
    (huθ : ∀ c y, u (f (θ c y)).1 (f (θ c y)).2 = u (f y).1 (f y).2)
    (hreg : ∀ y, Invariance.IsRegular (P.linearization (f y))) {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → S, (∀ n, u (f (y n)).1 (f (y n)).2 ∈ Icc a b) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hend : ∀ y, u (f y).1 (f y).2 = a ∨ u (f y).1 (f y).2 = b → (P.level u 0).IsRegular (f y)) :
    ∃ Ra Rb : Finset S, ((∀ r ∈ Ra, u (f r).1 (f r).2 = a) ∧ ∀ y, u (f y).1 (f y).2 = a →
        ∃! r, r ∈ Ra ∧ ∃ g : G, g • y = r) ∧
      ((∀ r ∈ Rb, u (f r).1 (f r).2 = b) ∧ ∀ y, u (f y).1 (f y).2 = b →
        ∃! r, r ∈ Rb ∧ ∃ g : G, g • y = r) ∧ Ra.card ≡ Rb.card [MOD 2 * Nat.card Γ] := by
  choose Ψ U hU using h.exists_isSlice
  choose c hc hcu using fun z => hu.exists_contDiff (h.mem_solutions z).1.isField
  have hc1 z : ContDiff ℝ 1 (c z) := (hc z).of_le one_le_two
  let i : Λ × X →L[ℝ] Λ × 𝒯.bundle.jets := (ContinuousLinearMap.id ℝ Λ).prodMap W.variation
  have hκ z : ContDiff ℝ 1 (fun x => c z (((f z).1, 0) + i x) - u (f z).1 (f z).2) ∧
      fderiv ℝ (fun x => c z (((f z).1, 0) + i x) - u (f z).1 (f z).2) 0 =
        fderiv ℝ (c z) ((f z).1, 0) ∘L i := by
    refine ⟨((hc1 z).comp (contDiff_const.add i.contDiff)).sub contDiff_const, ?_⟩
    have h1 : HasFDerivAt (c z) (fderiv ℝ (c z) ((f z).1, 0)) (((f z).1, 0) + i 0) := by
      rw [map_zero, add_zero]
      exact ((hc1 z).differentiable one_ne_zero _).hasFDerivAt
    exact ((h1.comp (0 : Λ × X) (i.hasFDerivAt.const_add _)).sub_const _).fderiv
  refine exists_card_level_modEq_of_free (τ := fun y => u (f y).1 (f y).2) hθ huθ
    (t := fun z (x : Λ × X) y => 𝒯.IsTranslate (f z) (x.1, W.variation x.2) (f y))
    (fun z => (hU z).toIsTranslateChart) (fun z => isTranslate_variation_zero W z)
    (fun z x y y' h' h'' => h.exists_smul_eq (h'.eq h''))
    (fun z => (hU z).isPart.isRegular (hreg z)) (fun z => (hκ z).1)
    (fun z x y h' => congrArg (· - _) (h'.apply_eq (hcu z))) (h.continuous_condition hu)
    (h.condition_smul hu) hab hcompact fun z hz => ?_
  obtain ⟨L, hL, hi⟩ := hend z hz
  have h1 := (hU z).isLinearization.level (hcu z) ((hc1 z).differentiable one_ne_zero _) 0
  rw [← h1.eq hL, isInvertible_withCondition_iff] at hi
  exact (hκ z).2 ▸ (hU z).isPart.isInvertible (hreg z) hi

variable (hθr : ∀ c y, Invariance.IsRegular (P.linearization (f y)) →
  Invariance.IsRegular (P.linearization (f (θ c y))))
include hθr

/-- **The numbers of solutions on two levels of a condition** agree modulo twice the order of a
finite group which acts freely on the classes.  The solutions over `[a, b]` are compact modulo the
group `G`, and there the linearised problem without the condition is onto with a kernel of dimension
one. -/
theorem number_level_modEq {u : Λ → (M → V) → ℝ} (hu : 𝒯.IsCondition u)
    (huθ : ∀ c y, u (f (θ c y)).1 (f (θ c y)).2 = u (f y).1 (f y).2)
    (hG : ∀ g : G, ∃ a b r, (P.level u 0).IsEquivariant W f 1 g a b r) {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ y, u (f y).1 (f y).2 ∈ Icc a b → Invariance.IsRegular (P.linearization (f y)))
    (hcompact : ∀ y : ℕ → S, (∀ n, u (f (y n)).1 (f (y n)).2 ∈ Icc a b) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (ha : ∀ z ∈ (P.level u a).solutions K, (P.level u a).IsRegular z)
    (hb : ∀ z ∈ (P.level u b).solutions K, (P.level u b).IsRegular z) :
    (P.level u a).number K 1 ≡ (P.level u b).number K 1 [ZMOD 2 * Nat.card Γ] := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  -- the regular solutions
  let R : SubMulAction G S :=
    { carrier := {y | Invariance.IsRegular (P.linearization (f y))}
      smul_mem' := fun g y hy => h.isRegular_smul hu hG g hy }
  have hR (z) (hz : z ∈ R) (Ψ U) (h' : P.IsSlice W G f z Ψ U) : ∀ᶠ x in 𝓝 0, Ψ x = 0 → ∀ y,
      𝒯.IsTranslate (f z) (x.1, W.variation x.2) (f y) → y ∈ R :=
    h'.eventually_linearization_mem _ (eventually_isRegular hz)
  have : IsIsometricSMul G R := ⟨fun g y y' => edist_smul_left g (y : S) (y' : S)⟩
  have hend (e : ℝ) (he : ∀ z ∈ (P.level u e).solutions K, (P.level u e).IsRegular z) (y : S)
      (hy : u (f y).1 (f y).2 = e) : (P.level u 0).IsRegular (f y) := by
    obtain ⟨l, hl⟩ := h.exists_isLinearization hu
    obtain ⟨L, hL, hi⟩ := he (f y) (mem_solutions_level.2 ⟨h.mem_solutions y, hy⟩)
    exact ⟨_, hl y 0, (hl y e).eq hL ▸ hi⟩
  have hcompact' (y : ℕ → R) (hy : ∀ n, u (f (y n)).1 (f (y n)).2 ∈ Icc a b) :
      ∃ (z : R) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z) := by
    obtain ⟨z, φ, g, hφ, hz⟩ := hcompact (fun n => y n) hy
    have h1 : u (f z).1 (f z).2 ∈ Icc a b :=
      isClosed_Icc.mem_of_tendsto (((h.continuous_condition hu).tendsto z).comp hz)
        (.of_forall fun n => by
          rw [Function.comp_apply, h.condition_smul hu]
          exact hy _)
    exact ⟨⟨z, hreg z h1⟩, φ, g, hφ, tendsto_subtype_rng.2 hz⟩
  have hθR : ActsOnOrbits G fun c (y : R) => (⟨θ c y, hθr c y y.2⟩ : R) :=
    ⟨fun c => ((hθ.continuous c).comp continuous_subtype_val).subtype_mk _,
      fun c g y => (hθ.exists_smul_eq_smul c g y).imp fun _ => Subtype.ext,
      fun y => (hθ.exists_smul_eq_one y).imp fun _ => Subtype.ext,
      fun c d y => (hθ.exists_smul_eq_mul c d y).imp fun _ => Subtype.ext,
      fun ⟨g, hg⟩ => hθ.eq_one ⟨g, congrArg Subtype.val hg⟩⟩
  obtain ⟨Ra, Rb, hRa, hRb, hsum⟩ := (h.restrict R hR).exists_card_modEq hθR hu
    (fun c y => huθ c y) (fun y => y.2) hab hcompact' fun y hy =>
      hy.elim (hend a ha y) (hend b hb y)
  have hnum {e : ℝ} (he : ∀ z ∈ (P.level u e).solutions K, (P.level u e).IsRegular z)
      (heI : e ∈ Icc a b) {Re : Finset R} (hRe : (∀ r ∈ Re, u (f r).1 (f r).2 = e) ∧
        ∀ y : R, u (f y).1 (f y).2 = e → ∃! r, r ∈ Re ∧ ∃ g : G, g • y = r) :
      (P.level u e).number K 1 = Re.card := by
    rw [h.number_eq_sum hu hG he (R := Re.map (Function.Embedding.subtype _)) ?_ ?_]
    · simp
    · intro r hr
      obtain ⟨r, hr₁, rfl⟩ := Finset.mem_map.1 hr
      exact hRe.1 r hr₁
    · intro y hy
      obtain ⟨r, ⟨hr, g, hg⟩, hr'⟩ := hRe.2 ⟨y, hreg y (hy ▸ heI)⟩ hy
      refine ⟨r, ⟨Finset.mem_map_of_mem _ hr, g, congrArg Subtype.val hg⟩, ?_⟩
      rintro _ ⟨hs, g', hg'⟩
      obtain ⟨s, hs₁, rfl⟩ := Finset.mem_map.1 hs
      exact congrArg Subtype.val (hr' s ⟨hs₁, g', Subtype.ext hg'⟩)
  rw [hnum ha (left_mem_Icc.2 hab.le) hRa, hnum hb (right_mem_Icc.2 hab.le) hRb]
  exact_mod_cast Int.natCast_modEq_iff.2 hsum

variable {ι : Type*} [Fintype ι] {b : ι → Λ → (M → V) → ℝ} {r : ι → ℝ}

/-- **The number of the points at the boundary of a family of dimension one** is divisible by twice
the order of a finite group which acts freely on the classes.  At most one of the conditions `b i`
comes near its value `r i` at a time.  The solutions at which no condition exceeds its value are
compact modulo the group `G`, and there the linearised problem is onto with a kernel of dimension
one. -/
theorem dvd_sum_number_level (hb : ∀ i, 𝒯.IsCondition (b i))
    (hbθ : ∀ i c y, b i (f (θ c y)).1 (f (θ c y)).2 = b i (f y).1 (f y).2)
    (hd : ∀ z ∈ P.solutions K, ∀ i, r i - 1 ≤ b i z.1 z.2 → ∀ j ≠ i, b j z.1 z.2 < r j - 1)
    (hG : ∀ u, 𝒯.IsCondition u → ∀ g : G, ∃ a b r, (P.level u 0).IsEquivariant W f 1 g a b r)
    (hreg : ∀ y, (∀ i, b i (f y).1 (f y).2 ≤ r i) → Invariance.IsRegular (P.linearization (f y)))
    (hcompact : ∀ y : ℕ → S, (∀ n i, b i (f (y n)).1 (f (y n)).2 ≤ r i) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hr : ∀ i, ∀ z ∈ (P.level (b i) (r i)).solutions K, (P.level (b i) (r i)).IsRegular z) :
    2 * (Nat.card Γ : ℤ) ∣ ∑ i, (P.level (b i) (r i)).number K 1 := by
  have hf i : Finite (Quotient ((P.level (b i) (r i)).setoid K)) :=
    h.finite_quotient_level (hb i) (fun y hy => hcompact y fun n j => by
      rcases eq_or_ne j i with rfl | hj
      · exact (hy n).le
      · linarith [hd _ (h.mem_solutions (y n)) i (by linarith [hy n]) j hj]) (hr i)
  have hu := Theory.IsCondition.sumStep (r := r) hb
  have hle {y} (hy : sumStep b r (f y).1 (f y).2 ≤ 1) (i) : b i (f y).1 (f y).2 ≤ r i := by
    by_contra! h'
    have h1 := (Finset.single_le_sum (f := fun i => step (b i (f y).1 (f y).2 - r i))
      (fun i _ => step_nonneg _) (Finset.mem_univ i)).trans hy
    rw [step_of_ge (by linarith)] at h1
    linarith
  have h0 (z) : z ∉ (P.level (sumStep b r) (-1)).solutions K := fun hz => by
    have h1 : 0 ≤ sumStep b r z.1 z.2 := Finset.sum_nonneg fun i _ => step_nonneg _
    linarith [(mem_solutions_level.1 hz).2]
  have h1 : (P.level (sumStep b r) 1).number K 1 = ∑ i, (P.level (b i) (r i)).number K 1 :=
    number_level_sumStep hb hd (fun i z hz z' hz' h' h'' _ => ⟨hr i z' hz', rfl⟩) hf
  have h2 : (P.level (sumStep b r) (-1)).number K 1 = 0 := by
    have : IsEmpty (Quotient ((P.level (sumStep b r) (-1)).setoid K)) := ⟨fun c => h0 _ c.out.2⟩
    rw [number, count, finsum_of_isEmpty]
  have h3 := h.number_level_modEq hθ hθr hu (fun c y => by simp only [sumStep, hbθ]) (hG _ hu)
    (by norm_num : (-1 : ℝ) ≤ 1) (fun y hy => hreg y (hle hy.2))
    (fun y hy => hcompact y fun n => hle (hy n).2) (fun z hz => absurd hz (h0 z)) fun z hz => by
      obtain ⟨i, hi⟩ := (mem_solutions_level_sumStep hd).1 hz
      exact (isRegular_level_sumStep hb hd hi).2 (hr i z hi)
  rw [h1, h2] at h3
  simpa using h3.dvd

end Free

/-- **The numbers of solutions on two levels of a condition agree modulo two.**  The solutions over
`[a, b]` are compact modulo the group, and there the linearised problem without the condition is
onto with a kernel of dimension one. -/
theorem parity_level_eq {u : Λ → (M → V) → ℝ} (hu : 𝒯.IsCondition u)
    (hG : ∀ g : G, ∃ a b r, (P.level u 0).IsEquivariant W f 1 g a b r) {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ y, u (f y).1 (f y).2 ∈ Icc a b → Invariance.IsRegular (P.linearization (f y)))
    (hcompact : ∀ y : ℕ → S, (∀ n, u (f (y n)).1 (f (y n)).2 ∈ Icc a b) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (ha : ∀ z ∈ (P.level u a).solutions K, (P.level u a).IsRegular z)
    (hb : ∀ z ∈ (P.level u b).solutions K, (P.level u b).IsRegular z) :
    (P.level u a).parity K = (P.level u b).parity K := by
  have h1 := h.number_level_modEq .id (fun _ _ => id) hu (fun _ _ => rfl) hG hab hreg hcompact ha hb
  rw [Nat.card_unique, Nat.cast_one, mul_one] at h1
  exact (ZMod.intCast_eq_intCast_iff _ _ 2).2 h1

variable {ι : Type*} [Fintype ι] {b : ι → Λ → (M → V) → ℝ} {r : ι → ℝ}

/-- **The number of the points at the boundary of a family of dimension one is even.**  At most one
of the conditions `b i` comes near its value `r i` at a time.  The solutions at which no condition
exceeds its value are compact modulo the group, and there the linearised problem is onto with a
kernel of dimension one. -/
theorem sum_parity_level_eq_zero (hb : ∀ i, 𝒯.IsCondition (b i))
    (hd : ∀ z ∈ P.solutions K, ∀ i, r i - 1 ≤ b i z.1 z.2 → ∀ j ≠ i, b j z.1 z.2 < r j - 1)
    (hG : ∀ u, 𝒯.IsCondition u → ∀ g : G, ∃ a b r, (P.level u 0).IsEquivariant W f 1 g a b r)
    (hreg : ∀ y, (∀ i, b i (f y).1 (f y).2 ≤ r i) → Invariance.IsRegular (P.linearization (f y)))
    (hcompact : ∀ y : ℕ → S, (∀ n i, b i (f (y n)).1 (f (y n)).2 ≤ r i) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hr : ∀ i, ∀ z ∈ (P.level (b i) (r i)).solutions K, (P.level (b i) (r i)).IsRegular z) :
    ∑ i, (P.level (b i) (r i)).parity K = 0 := by
  have h1 := h.dvd_sum_number_level .id (fun _ _ => id) hb (fun _ _ _ => rfl) hd hG hreg hcompact hr
  rw [Nat.card_unique, Nat.cast_one, mul_one] at h1
  simp only [parity]
  rw [← Int.cast_sum]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h1

end HasSlices

end FurtherProofs.Orbifold.Problem
