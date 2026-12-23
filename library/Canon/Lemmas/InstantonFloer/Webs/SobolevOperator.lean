/-
The linearised equation of instantons over the cobordisms of webs between Sobolev completions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularClasses
import Canon.Lemmas.FurtherProofs.Webs.CobordismIndex
import Canon.Lemmas.FurtherProofs.Webs.OfficialFamily

/-!
# Regular instantons over foams and Sobolev completions

At an instanton over a cobordism of webs with cylindrical ends the linearised equation with gauge
fixing is asked to be onto, and has its index, on smooth forms which decay exponentially.  For each
`k` it extends to a Fredholm operator from the one-forms of class `L²_(k + 1)` to the functions and
self-dual two-forms of class `L²_k`, without a weight and with each small exponential weight.  These
operators have the same index, and they are onto exactly if the instanton is regular.

## Main definition

* `InstantonWeb.CylinderCobordism.IsNormSet`: the sets in the charts over which norms are taken.

## Main results

* `InstantonWeb.CylinderCobordism.isRegular_iff_onto_sobolev`,
  `InstantonWeb.CylinderCobordism.isRegular_iff_onto_weighted`: **regular instantons.**
* `InstantonWeb.CylinderCobordism.hasIndex_iff_sobolev`,
  `InstantonWeb.CylinderCobordism.hasIndex_iff_weighted`: **the index.**
* `InstantonWeb.CylinderCobordism.eventually_exists_isSobolevOperator`: the operators exist.
-/

open scoped Manifold ContDiff Topology
open Filter Set MeasureTheory FurtherProofs.Orbifold.Official

universe u v

noncomputable section

namespace InstantonWeb.CylinderCobordism

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)

/-- The sets in the charts over which the norms of class `L²_k` are taken: compact sets, and half
cylinders over compact sets in the charts of the two ends. -/
inductive IsNormSet : X.atlas.Index → Set (Coord 4) → Prop
  | compact {i C} : IsCompact C → C ⊆ X.atlas.domain i → IsNormSet i C
  | left {i C} : IsCompact C → C ⊆ a.atlas.domain i →
      IsNormSet (X.left.index i) {z | z 0 ≤ -1 ∧ spacePart z ∈ C}
  | right {i C} : IsCompact C → C ⊆ b.atlas.domain i →
      IsNormSet (X.right.index i) {z | 2 ≤ z 0 ∧ spacePart z ∈ C}

variable {X} [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {T : X.Triple}

attribute [local instance] borel

local instance : BorelSpace M := ⟨rfl⟩

/-- The sets in the charts of the cobordism with its ends. -/
theorem isNormSet_iff (hT : X.HasLimits T) {i : X.atlas.Index} {C : Set (Coord 4)} :
    (X.bifoldEnds a.convex_domain b.convex_domain hT.2.2.1 hT.2.2.2).IsNormSet 1 i C ↔
      X.IsNormSet i C := by
  have h1 (K : Set (Coord 3)) : {z : Coord 4 | (0 : ℝ) + 1 ≤ -1 * z 0 ∧ spacePart z ∈ K} =
      {z | z 0 ≤ -1 ∧ spacePart z ∈ K} := Set.ext fun z => and_congr_left' (by
    constructor <;> intro h <;> linarith)
  have h2 (K : Set (Coord 3)) : {z : Coord 4 | (1 : ℝ) + 1 ≤ 1 * z 0 ∧ spacePart z ∈ K} =
      {z | 2 ≤ z 0 ∧ spacePart z ∈ K} := Set.ext fun z => and_congr_left' (by
    constructor <;> intro h <;> linarith)
  constructor
  · rintro (⟨hC, hCi⟩ | ⟨e | e, j, K, hK, hKj, rfl, rfl⟩)
    · exact .compact hC hCi
    · exact (congrArg (X.IsNormSet _) (h1 K)).mpr (.left hK hKj)
    · exact (congrArg (X.IsNormSet _) (h2 K)).mpr (.right hK hKj)
  · rintro (⟨hC, hCi⟩ | ⟨hC, hCi⟩ | ⟨hC, hCi⟩)
    exacts [.inl ⟨hC, hCi⟩, .inr ⟨.inl 0, _, _, hC, hCi, rfl, h1 _⟩,
      .inr ⟨.inr 0, _, _, hC, hCi, rfl, h2 _⟩]

/-- Functions of the time over the orbifold of the cobordism. -/
private theorem isExponent {hα : X.left.IsAsymptotic T.1 T.2.1 (Iic (-1))}
    {hβ : X.right.IsAsymptotic T.1 T.2.2 (Ici 2)} {S} {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (m : (X.bifoldEnds a.convex_domain b.convex_domain hα hβ).Model X.isOriented
      X.convex_domain S δ) {σ : ℝ → ℝ} {r : ℝ} (hσ : ContDiff ℝ ∞ σ)
    (h0 : ∀ t ∈ Icc (-1) 2, σ t = 0) (hr : ∀ t, |deriv σ t| ≤ r)
    (hσ' : ∀ l, ∃ K, ∀ t, |iteratedDeriv (l + 1) σ t| ≤ K) :
    m.ends.IsExponent r fun p : ℝ × M => σ p.1 where
  nonneg := (abs_nonneg _).trans (hr 0)
  exists_eq_zero := by
    refine ⟨1 / 2, one_half_pos, fun (x : ℝ × M) hx => by_contra fun h => ?_⟩
    let D := X.bifoldEnds a.convex_domain b.convex_domain hα hβ
    have h1 (e) (y : (X.slices a.convex_domain b.convex_domain T.2.1 T.2.2 e).Slice)
        (hy : D.collar e (x.1, y) = x) (h1 : (Sum.elim (fun _ => 0) fun _ => 1 : _ → ℝ) e + 1 <
          (Sum.elim (fun _ => -1) fun _ => 1 : _ → ℝ) e * x.1) : False := by
      obtain ⟨t, h2, h3⟩ := D.exists_time_eq δ e x.1
      have h4 : 0 < (Sum.elim (fun _ => -1) fun _ => 1 : _ → ℝ) e * t := by linarith
      have h5 := m.ends.isEndSystem.apply_map e (t, y) (((m.ends.endAt e).mem_source_map _).2 h4)
      have h6 := (m.map_eq e (t, y) h4).trans
        ((congrArg (fun t => D.collar e (t, y)) h2).trans hy)
      have h7 : m.ends.time x = (Sum.elim (fun _ => -1) fun _ => 1 : _ → ℝ) e * t :=
        (congrArg m.ends.time h6.symm).trans h5
      linarith
    have h2 : x.1 < -1 ∨ 2 < x.1 := by
      by_contra! h2
      exact h (h0 _ h2)
    rcases h2 with h2 | h2
    · exact h1 (.inl 0) x.2 rfl (show (0 : ℝ) + 1 < -1 * x.1 by linarith)
    · exact h1 (.inr 0) x.2 rfl (show (1 : ℝ) + 1 < 1 * x.1 by linarith)
  exists_eq e := by
    refine ⟨fun t => σ ((X.bifoldEnds a.convex_domain b.convex_domain hα hβ).time δ e t),
      hσ.comp (contDiff_id.add contDiff_const), fun t => ?_,
      fun l => (hσ' l).elim fun K hK => ⟨K.toNNReal, fun t => ?_⟩, fun t y ht => ?_⟩
    · exact (congrArg abs (deriv_comp_add_const σ _ t)).trans_le (hr _)
    · exact (congrArg abs (congrFun (iteratedDeriv_comp_add_const (l + 1) σ _) t)).trans_le
        ((hK _).trans K.le_coe_toNNReal)
    · refine (congrArg (fun x : ℝ × M => σ x.1) (m.map_eq e (t, y) ht)).trans ?_
      rcases e with e | e <;> rfl

variable {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (h0 : ∀ t ∈ Icc (-1) 2, s t = 0)
  (h1 : ∀ l, ∃ K, ∀ t, |iteratedDeriv (l + 1) s t| ≤ K) (hT : X.HasLimits T)
include hs h0 h1 hT

/-- The operators over the orbifold of the cobordism. -/
private theorem exists_operator :
    (∀ u ∈ oneForms T.1.bundle ⊓ compactForms X.atlas _, ∃ y ∈ selfDualPairs X.metric T.1.bundle ⊓
      (compactForms X.atlas _).prod (compactForms X.atlas _), X.SolvesLinearized T u y) ∧
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ k, ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : CompleteSpace E) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F)
      (L : E →L[ℝ] F), IsSobolevOperator k X.metric T.1.bundle X.IsNormSet
        (fun p => Real.exp (δ * s p.1)) (X.SolvesLinearized T) L ∧ L.IsFredholm ∧
          (∀ d, X.HasIndex T d ↔ L.toLinearMap.index = d) ∧
            (X.IsRegular T ↔ Function.Surjective L) := by
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm a.metric a.isOriented a.convex_domain a.perturbation
    T.2.1.spin T.2.1.isConnection
  obtain ⟨S', -, hS'⟩ := exists_isSmoothTerm b.metric b.isOriented b.convex_domain b.perturbation
    T.2.2.spin T.2.2.isConnection
  obtain ⟨δ₁, hδ₁, h2⟩ := X.collar_leftEnd
  obtain ⟨δ₂, hδ₂, h3⟩ := X.collar_rightEnd
  obtain ⟨δ, hδ, hδ₀, hδ₁, hδ₂⟩ : ∃ δ > 0, δ ≤ 1 / 2 ∧ δ + δ ≤ δ₁ ∧ δ + δ ≤ δ₂ :=
    ⟨min (1 / 2) (min δ₁ δ₂ / 2), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 2) (min δ₁ δ₂ / 2), min_le_left δ₁ δ₂], by
      linarith [min_le_right (1 / 2) (min δ₁ δ₂ / 2), min_le_right δ₁ δ₂]⟩
  have h4 (s : ℝ) (hs : s ≤ δ + δ) : X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
      X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0 := by
    obtain ⟨h5, h6⟩ := (h2 s).1 (hs.trans hδ₁)
    exact ⟨h5, h6, (h3 s).1 (hs.trans hδ₂)⟩
  obtain ⟨m⟩ := BifoldEnds.nonempty_model (D := X.bifoldEnds a.convex_domain b.convex_domain
    hT.2.2.1 hT.2.2.2) (ho := X.isOriented) (hA := X.convex_domain) (S := X.sliceTerm _ _ S S')
      T.1.isConnection hδ
  obtain ⟨Q, hQ1, -, -, hQt, -⟩ := X.exists_family hT.2.2.1 hT.2.2.2 hS hS' hδ.le hδ h4 m
  obtain ⟨h5, r, hr, h6⟩ := X.exists_isSobolevOperator_withForm a.convex_domain b.convex_domain
    X.convex_domain hT.2.2.1 hT.2.2.2 hS hS' (isRegular (M := M) (c := T.2.1) hS a.isGood)
      (isRegular (M := M) (c := T.2.2) hS' b.isGood) hδ (fun s hs => h4 s (by linarith)) m hQ1 hQt
        (B := ⟨_, T.1.isConnection⟩) (α₁ := ⟨_, T.2.1.isConnection⟩) (β₁ := ⟨_, T.2.2.isConnection⟩)
          hT
  obtain ⟨K, hK⟩ := h1 0
  simp only [zero_add, iteratedDeriv_one] at hK
  have h7 : Tendsto (fun δ => |δ| * K) (𝓝 0) (𝓝 0) :=
    (continuous_abs.mul continuous_const).tendsto' _ _ (by simp)
  have h8 : (X.bifoldEnds a.convex_domain b.convex_domain hT.2.2.1 hT.2.2.2).IsNormSet 1 =
      X.IsNormSet := funext₂ fun i C => propext (isNormSet_iff hT)
  rw [← h8]
  refine ⟨h5, (h7.eventually_le_const hr).mono fun ε hε => h6 _ (isExponent hδ₀ m
    (contDiff_const.mul hs) (fun t ht => by rw [h0 t ht, mul_zero]) (fun t => ?_) fun l => ?_)⟩
  · rw [deriv_const_mul _ (hs.differentiable (by simp) t), abs_mul]
    exact (mul_le_mul_of_nonneg_left (hK t) (abs_nonneg ε)).trans hε
  · obtain ⟨K, hK⟩ := h1 l
    refine ⟨|ε| * K, fun t => ?_⟩
    rw [iteratedDeriv_const_mul_field, abs_mul]
    exact mul_le_mul_of_nonneg_left (hK t) (abs_nonneg ε)

/-- **The linearised equation extends** to operators from the completions of the one-forms in the
norm of class `L²_(k + 1)` to those of the right sides in the norm of class `L²_k`, with small
weights. -/
theorem eventually_exists_isSobolevOperator : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ k,
    ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F) (D : E →L[ℝ] F),
      IsSobolevOperator k X.metric T.1.bundle X.IsNormSet (fun p => Real.exp (δ * s p.1))
        (X.SolvesLinearized T) D :=
  (exists_operator hs h0 h1 hT).2.mono fun _ h k => by
    obtain ⟨E, F, i₁, i₂, i₃, i₄, i₅, i₆, L, hL, -⟩ := h k
    exact ⟨E, F, i₁, i₂, i₃, i₄, i₅, i₆, L, hL⟩

/-- The properties of the operators. -/
private theorem eventually_isFredholm_and : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (k : ℕ) (D : E →L[ℝ] F),
    IsSobolevOperator k X.metric T.1.bundle X.IsNormSet (fun p => Real.exp (δ * s p.1))
      (X.SolvesLinearized T) D → D.IsFredholm ∧ (∀ d, X.HasIndex T d ↔ D.toLinearMap.index = d) ∧
        (X.IsRegular T ↔ Function.Surjective D) := by
  obtain ⟨h2, h3⟩ := exists_operator hs h0 h1 hT
  filter_upwards [h3] with δ h3 E F _ _ _ _ _ _ k D hD
  obtain ⟨_, _, _, _, _, _, _, _, L, hL, h4, h5, h6⟩ := h3 k
  obtain ⟨e, f, rfl⟩ := hD.exists_equiv hL h2
  obtain ⟨h7, h8⟩ := FloerAnalysis.isFredholm_equiv_comp h4 e f
  exact ⟨h7, fun d => h8 ▸ h5 d, h6.trans ((EquivLike.comp_surjective _ f).trans
    (EquivLike.surjective_comp e _)).symm⟩

/-- **The index of an instanton** is that of the operators between the Sobolev completions with the
small weights `exp (δ * s t)`, where the function `s` of the time vanishes between the ends. -/
theorem hasIndex_iff_weighted : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (k : ℕ) (D : E →L[ℝ] F),
    IsSobolevOperator k X.metric T.1.bundle X.IsNormSet (fun p => Real.exp (δ * s p.1))
      (X.SolvesLinearized T) D → D.IsFredholm ∧ ∀ d, X.HasIndex T d ↔ D.toLinearMap.index = d :=
  (eventually_isFredholm_and hs h0 h1 hT).mono fun _ h _ _ _ _ _ _ _ _ k D hD =>
    ⟨(h k D hD).1, (h k D hD).2.1⟩

/-- **An instanton is regular** exactly if the operator between the Sobolev completions with the
weight `exp (δ * s t)` is onto, for each small `δ`. -/
theorem isRegular_iff_onto_weighted : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (k : ℕ) (D : E →L[ℝ] F),
    IsSobolevOperator k X.metric T.1.bundle X.IsNormSet (fun p => Real.exp (δ * s p.1))
      (X.SolvesLinearized T) D → (X.IsRegular T ↔ Function.Surjective D) :=
  (eventually_isFredholm_and hs h0 h1 hT).mono fun _ h _ _ _ _ _ _ _ _ k D hD => (h k D hD).2.2

omit hs h0 h1

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ} {D : E →L[ℝ] F}
  (hD : IsSobolevOperator k X.metric T.1.bundle X.IsNormSet 1 (X.SolvesLinearized T) D)
include hD

/-- The operator without a weight. -/
private theorem isFredholm_and : D.IsFredholm ∧
    (∀ d, X.HasIndex T d ↔ D.toLinearMap.index = d) ∧ (X.IsRegular T ↔ Function.Surjective D) :=
  (eventually_isFredholm_and (s := 0) contDiff_const (fun _ _ => rfl) (fun l => ⟨0, fun t => by
    simp⟩) hT).self_of_nhds k D (by simpa [Pi.one_def] using hD)

/-- The operator is Fredholm. -/
theorem isFredholm_of_isSobolevOperator : D.IsFredholm := (isFredholm_and hT hD).1

/-- **The index of an instanton** is that of the operator between the Sobolev completions. -/
theorem hasIndex_iff_sobolev {d : ℤ} : X.HasIndex T d ↔ D.toLinearMap.index = d :=
  (isFredholm_and hT hD).2.1 d

/-- **An instanton is regular** exactly if the operator between the Sobolev completions is onto. -/
theorem isRegular_iff_onto_sobolev : X.IsRegular T ↔ Function.Surjective D :=
  (isFredholm_and hT hD).2.2

end InstantonWeb.CylinderCobordism
