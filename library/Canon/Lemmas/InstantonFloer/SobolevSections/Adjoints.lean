/-
Differential operators on the sections over the cylinder on the 3-sphere have adjoints.
-/
import Canon.InstantonFloer.Orientation.TrajectorySign
import Canon.Lemmas.InstantonFloer.SobolevSections.TestFunctions

/-!
# Adjoints of differential operators

Over an open part `V` of the sphere the operators that are made of derivatives in the time and along
the left-invariant frame and of smooth linear maps of the values have an adjoint on the smooth
sections with compact support in `ℝ × V`.

## Main definitions

* `SingularInstanton.HasAdjoint`: operators from sections to functions with an adjoint.
* `SingularInstanton.HasPairAdjoint`: operators between sections with an adjoint.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open MeasureTheory Metric

noncomputable section

namespace SingularInstanton

variable {U V : Set ℍ[ℝ]}

/-- The smooth sections with compact support in `ℝ × V`: their components are test functions. -/
def testPairs (V : Set ℍ[ℝ]) : Set PairPath :=
  {φ | (fun t => (φ t).1) ∈ testFunctions V ∧ ∀ a, (fun t => (φ t).2 a) ∈ testFunctions V}

/-- The smooth sections with compact support of the cylinder data. -/
theorem testSections_cylinderData (V : Set ℍ[ℝ]) (G : Gram) :
    (cylinderData V G).testSections = testPairs V := by
  ext φ
  constructor
  · rintro ⟨h1, h2, h3, K, hK, hKV, h0⟩
    exact ⟨⟨h1, fun t x => (h3 t x).1, K, hK, hKV, fun t x hx => (h0 t x hx).1⟩, fun a =>
      ⟨h2 a, fun t x => (h3 t x).2 a, K, hK, hKV, fun t x hx => (h0 t x hx).2 a⟩⟩
  · rintro ⟨⟨h1, h3, K, hK, hKV, h0⟩, h2⟩
    choose g1 g3 L hL hLV g0 using h2
    refine ⟨h1, g1, fun t x => ⟨h3 t x, fun a => g3 a t x⟩, K ∪ ⋃ a, L a,
      hK.union (isCompact_iUnion hL), ?_, fun t x hx => ?_⟩
    · rintro p (hp | hp)
      · exact hKV p hp
      · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hp
        exact hLV a p ha
    · rw [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hx
      exact ⟨h0 t x hx.1, fun a => g0 a t x (hx.2 a)⟩

/-- Test functions form a vector space. -/
theorem add_smul_mem_testFunctions {φ ψ : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hφ : φ ∈ testFunctions V)
    (hψ : ψ ∈ testFunctions V) (c : ℝ) : φ + c • ψ ∈ testFunctions V := by
  obtain ⟨h1, h2, K, hK, hKV, h0⟩ := hφ
  obtain ⟨g1, g2, L, hL, hLV, g0⟩ := hψ
  refine ⟨h1.add (g1.const_smul c), fun t x => by simp [h2, g2], K ∪ L, hK.union hL,
    fun p hp => hp.elim (hKV p) (hLV p), fun t x hx => ?_⟩
  rw [Set.mem_union, not_or] at hx
  simp [h0 t x hx.1, g0 t x hx.2]

theorem zero_mem_testFunctions : (0 : ℝ → ℍ[ℝ] → ℍ[ℝ]) ∈ testFunctions V :=
  ⟨contDiffOn_const, fun _ _ => rfl, ∅, isCompact_empty, fun _ h => h.elim, fun _ _ _ => rfl⟩

theorem add_mem_testPairs {φ ψ : PairPath} (hφ : φ ∈ testPairs V) (hψ : ψ ∈ testPairs V) :
    φ + ψ ∈ testPairs V := by
  have key : ∀ {f g : ℝ → ℍ[ℝ] → ℍ[ℝ]}, f ∈ testFunctions V → g ∈ testFunctions V →
      f + g ∈ testFunctions V := fun hf hg => by
    have e := add_smul_mem_testFunctions hf hg 1
    rwa [one_smul] at e
  exact ⟨key hφ.1 hψ.1, fun a => key (hφ.2 a) (hψ.2 a)⟩

/-- The integral of the inner product is additive in each test function. -/
theorem pairing_add {η ψ ψ' : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hη : η ∈ testFunctions V)
    (hψ : ψ ∈ testFunctions V) (hψ' : ψ' ∈ testFunctions V) :
    pairing η (ψ + ψ') = pairing η ψ + pairing η ψ' ∧
      pairing (ψ + ψ') η = pairing ψ η + pairing ψ' η := by
  constructor
  · rw [pairing, pairing, pairing, ← integral_add (integrable_inner_testFunctions hη hψ)
      (integrable_inner_testFunctions hη hψ')]
    simp only [Pi.add_apply, inner_add_right]
  · rw [pairing, pairing, pairing, ← integral_add (integrable_inner_testFunctions hψ hη)
      (integrable_inner_testFunctions hψ' hη)]
    simp only [Pi.add_apply, inner_add_left]

/-- The integral against a section through its components. -/
theorem integralAgainst_eq_pairing {η φ : PairPath} (hη : η ∈ testPairs V) (hφ : φ ∈ testPairs V) :
    integralAgainst η φ = pairing (fun t => (η t).1) (fun t => (φ t).1) +
      ∑ a, pairing (fun t => (η t).2 a) fun t => (φ t).2 a := by
  have i1 := integrable_inner_testFunctions hη.1 hφ.1
  have i2 := fun a => integrable_inner_testFunctions (hη.2 a) (hφ.2 a)
  simp only [pairing]
  rw [← integral_finsetSum _ fun a _ => i2 a, ← integral_add i1 (integrable_finsetSum _ fun a _ => i2 a)]
  rfl

theorem integralAgainst_add_left {η η' φ : PairPath} (hη : η ∈ testPairs V)
    (hη' : η' ∈ testPairs V) (hφ : φ ∈ testPairs V) :
    integralAgainst (η + η') φ = integralAgainst η φ + integralAgainst η' φ := by
  rw [integralAgainst_eq_pairing (add_mem_testPairs hη hη') hφ, integralAgainst_eq_pairing hη hφ,
    integralAgainst_eq_pairing hη' hφ]
  have e1 := (pairing_add hφ.1 hη.1 hη'.1).2
  have e2 := fun a => (pairing_add (hφ.2 a) (hη.2 a) (hη'.2 a)).2
  have e3 : ∑ a, pairing (fun t => ((η + η') t).2 a) (fun t => (φ t).2 a) =
      ∑ a, pairing (fun t => (η t).2 a) (fun t => (φ t).2 a) +
        ∑ a, pairing (fun t => (η' t).2 a) fun t => (φ t).2 a := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => e2 a
  rw [e3]
  refine (congrArg (· + _) e1).trans ?_
  ring

/-- The operator `R` from sections to functions carries smooth sections with compact support to
test functions and has an adjoint on them. -/
structure HasAdjoint (V : Set ℍ[ℝ]) (R : PairPath → ℝ → ℍ[ℝ] → ℍ[ℝ]) : Prop where
  mapsTo : ∀ φ ∈ testPairs V, R φ ∈ testFunctions V
  exists_adjoint : ∀ η ∈ testFunctions V, ∃ η' ∈ testPairs V, ∀ φ ∈ testPairs V,
    pairing η (R φ) = integralAgainst η' φ

namespace HasAdjoint

variable {R R' : PairPath → ℝ → ℍ[ℝ] → ℍ[ℝ]}

theorem fst : HasAdjoint V fun φ t => (φ t).1 where
  mapsTo φ hφ := hφ.1
  exists_adjoint η hη := by
    have h : (fun t => (η t, 0) : PairPath) ∈ testPairs V := ⟨hη, fun _ => zero_mem_testFunctions⟩
    refine ⟨_, h, fun φ hφ => ?_⟩
    rw [integralAgainst_eq_pairing h hφ, Finset.sum_eq_zero fun a _ => ?_, add_zero]
    simp [pairing]

theorem snd (a : Fin 3) : HasAdjoint V fun φ t => (φ t).2 a where
  mapsTo φ hφ := hφ.2 a
  exists_adjoint η hη := by
    have h : (fun t => (0, Pi.single a (η t)) : PairPath) ∈ testPairs V := by
      refine ⟨zero_mem_testFunctions, fun b => ?_⟩
      rcases eq_or_ne b a with rfl | hb
      · simpa using hη
      · simp only [Pi.single_eq_of_ne hb]
        exact zero_mem_testFunctions
    refine ⟨_, h, fun φ hφ => ?_⟩
    rw [integralAgainst_eq_pairing h hφ, Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
    · simp [pairing]
    · simp [pairing, Pi.single_eq_of_ne hb]

theorem add (h : HasAdjoint V R) (h' : HasAdjoint V R') : HasAdjoint V fun φ => R φ + R' φ where
  mapsTo φ hφ := by
    have e := add_smul_mem_testFunctions (h.mapsTo φ hφ) (h'.mapsTo φ hφ) 1
    rwa [one_smul] at e
  exists_adjoint η hη := by
    obtain ⟨η₁, h1, e1⟩ := h.exists_adjoint η hη
    obtain ⟨η₂, h2, e2⟩ := h'.exists_adjoint η hη
    refine ⟨η₁ + η₂, add_mem_testPairs h1 h2, fun φ hφ => ?_⟩
    rw [(pairing_add hη (h.mapsTo φ hφ) (h'.mapsTo φ hφ)).1, e1 φ hφ, e2 φ hφ,
      integralAgainst_add_left h1 h2 hφ]

theorem sum {R : Fin 3 → PairPath → ℝ → ℍ[ℝ] → ℍ[ℝ]} (h : ∀ a, HasAdjoint V (R a)) :
    HasAdjoint V fun φ t x => ∑ a, R a φ t x := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

/-- Composition with a map of functions that has an adjoint on test functions. -/
theorem comp_map (h : HasAdjoint V R) {P P' : (ℝ → ℍ[ℝ] → ℍ[ℝ]) → ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hP : ∀ ψ ∈ testFunctions V, P ψ ∈ testFunctions V)
    (hP' : ∀ ψ ∈ testFunctions V, P' ψ ∈ testFunctions V)
    (he : ∀ η ∈ testFunctions V, ∀ ψ ∈ testFunctions V, pairing η (P ψ) = pairing (P' η) ψ) :
    HasAdjoint V fun φ => P (R φ) where
  mapsTo φ hφ := hP _ (h.mapsTo φ hφ)
  exists_adjoint η hη := by
    obtain ⟨η', h1, e1⟩ := h.exists_adjoint _ (hP' η hη)
    exact ⟨η', h1, fun φ hφ => (he η hη _ (h.mapsTo φ hφ)).trans (e1 φ hφ)⟩

/-- The derivative along the frame. -/
theorem frameDeriv (h : HasAdjoint V R) (a : Fin 3) :
    HasAdjoint V fun φ t => SingularInstanton.frameDeriv a (R φ t) := by
  refine h.comp_map (P := fun ψ t => SingularInstanton.frameDeriv a (ψ t))
    (P' := fun ψ => -fun t => SingularInstanton.frameDeriv a (ψ t))
    (fun ψ hψ => frameDeriv_mem_testFunctions a hψ) (fun ψ hψ => ?_) fun η hη ψ hψ => ?_
  · have e := add_smul_mem_testFunctions zero_mem_testFunctions
      (frameDeriv_mem_testFunctions a hψ) (-1)
    rwa [zero_add, neg_one_smul] at e
  · rw [pairing_frameDeriv a hη hψ]
    simp only [pairing, Pi.neg_apply, inner_neg_left, integral_neg]

/-- The derivative in the time. -/
theorem deriv (h : HasAdjoint V R) :
    HasAdjoint V fun φ t x => _root_.deriv (fun s => R φ s x) t := by
  refine h.comp_map (P := fun ψ t x => _root_.deriv (fun s => ψ s x) t)
    (P' := fun ψ => -fun t x => _root_.deriv (fun s => ψ s x) t)
    (fun ψ hψ => deriv_mem_testFunctions hψ) (fun ψ hψ => ?_) fun η hη ψ hψ => ?_
  · have e := add_smul_mem_testFunctions zero_mem_testFunctions (deriv_mem_testFunctions hψ) (-1)
    rwa [zero_add, neg_one_smul] at e
  · rw [pairing_deriv hη hψ]
    simp only [pairing, Pi.neg_apply, inner_neg_left, integral_neg]

theorem congr (h : HasAdjoint V R) (he : ∀ φ ∈ testPairs V, R' φ = R φ) : HasAdjoint V R' where
  mapsTo φ hφ := by
    rw [he φ hφ]
    exact h.mapsTo φ hφ
  exists_adjoint η hη := by
    obtain ⟨η', h1, e1⟩ := h.exists_adjoint η hη
    exact ⟨η', h1, fun φ hφ => by rw [he φ hφ, e1 φ hφ]⟩

/-- Multiplication by a function that is smooth over `V`. -/
theorem smul (h : HasAdjoint V R) {c : ℝ → ℍ[ℝ] → ℝ} (hc : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ V →
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => c q.1 (‖q.2‖⁻¹ • q.2)) p) :
    HasAdjoint V fun φ t x => c t x • R φ t x := by
  have hm : ∀ ψ ∈ testFunctions V, (fun t x => c t x • ψ t x) ∈ testFunctions V := fun ψ hψ =>
    map_mem_testFunctions (F := fun t x y => c t x • y) (fun hp hψ => (hc _ hp).smul hψ)
      (fun _ _ => smul_zero _) (fun _ _ y hy => by simp [hy]) hψ
  refine h.comp_map (P := fun ψ t x => c t x • ψ t x) hm hm fun η _ ψ _ => ?_
  simp only [pairing, inner_smul_left, inner_smul_right, RCLike.conj_to_real]

theorem sub (h : HasAdjoint V R) (h' : HasAdjoint V R') :
    HasAdjoint V fun φ t x => R φ t x - R' φ t x := by
  have e := h.add (h'.smul (c := fun _ _ => -1) fun _ _ => contDiffAt_const)
  refine e.congr fun φ _ => funext fun t => funext fun x => ?_
  simp [sub_eq_add_neg]

/-- The inner product of quaternions and products. -/
theorem inner_mul_left_right (a x y : ℍ[ℝ]) :
    ⟪x, a * y⟫ = ⟪star a * x, y⟫ ∧ ⟪x, y * a⟫ = ⟪x * star a, y⟫ := by
  constructor <;> simp only [inner_eq_components, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star] <;> ring

/-- Conjugation of quaternions is smooth. -/
theorem contDiff_star : ContDiff ℝ ∞ (star : ℍ[ℝ] → ℍ[ℝ]) := by
  have e : (star : ℍ[ℝ] → ℍ[ℝ]) = fun x => (2 * innerSL ℝ (1 : ℍ[ℝ]) x) • (1 : ℍ[ℝ]) - x := by
    funext x
    ext <;> (simp [inner_eq_components]; try ring)
  rw [e]
  exact ((contDiff_const.mul (innerSL ℝ (1 : ℍ[ℝ])).contDiff).smul contDiff_const).sub contDiff_id

/-- The commutator with a function that is smooth over `V`. -/
theorem lie (h : HasAdjoint V R) {B : ℍ[ℝ] → ℍ[ℝ]} (hB : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ V →
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => B (‖q.2‖⁻¹ • q.2)) p) :
    HasAdjoint V fun φ t x => ⁅B x, R φ t x⁆ := by
  have hm : ∀ (C : ℍ[ℝ] → ℍ[ℝ]), (∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ V →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => C (‖q.2‖⁻¹ • q.2)) p) → ∀ ψ ∈ testFunctions V,
      (fun t x => ⁅C x, ψ t x⁆) ∈ testFunctions V := fun C hC ψ hψ =>
    map_mem_testFunctions (F := fun _ x y => ⁅C x, y⁆)
      (fun hp hψ => ((hC _ hp).mul hψ).sub (hψ.mul (hC _ hp)))
      (fun _ _ => by rw [Ring.lie_def, mul_zero, zero_mul, sub_zero]) (fun _ _ y _ => by
        rw [Ring.lie_def, Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul]; ring) hψ
  refine h.comp_map (P := fun ψ t x => ⁅B x, ψ t x⁆) (P' := fun ψ t x => ⁅star (B x), ψ t x⁆)
    (hm B hB) (hm _ fun p hp => ?_) fun η _ ψ _ => ?_
  · exact contDiff_star.contDiffAt.comp p (hB p hp)
  · simp only [pairing, Ring.lie_def, inner_sub_left, inner_sub_right,
      (inner_mul_left_right (B _) _ _).1, (inner_mul_left_right (B _) _ _).2]

end HasAdjoint

/-- The operator `D` between sections over the cylinder has an adjoint on the smooth sections with
compact support. -/
def HasPairAdjoint (V : Set ℍ[ℝ]) (D : PairPath → PairPath) : Prop :=
  (HasAdjoint V fun φ t => (D φ t).1) ∧ ∀ a, HasAdjoint V fun φ t => (D φ t).2 a

namespace HasPairAdjoint

variable {D D' : PairPath → PairPath}

theorem mapsTo (h : HasPairAdjoint V D) {φ : PairPath} (hφ : φ ∈ testPairs V) :
    D φ ∈ testPairs V :=
  ⟨h.1.mapsTo φ hφ, fun a => (h.2 a).mapsTo φ hφ⟩

/-- The adjoint against a smooth section with compact support. -/
theorem exists_adjoint (h : HasPairAdjoint V D) {η : PairPath} (hη : η ∈ testPairs V) :
    ∃ η' ∈ testPairs V, ∀ φ ∈ testPairs V, integralAgainst η (D φ) = integralAgainst η' φ := by
  obtain ⟨η₀, h0, e0⟩ := h.1.exists_adjoint _ hη.1
  choose ζ hζ e using fun a => (h.2 a).exists_adjoint _ (hη.2 a)
  refine ⟨η₀ + ζ 0 + ζ 1 + ζ 2, add_mem_testPairs (add_mem_testPairs (add_mem_testPairs h0 (hζ 0))
    (hζ 1)) (hζ 2), fun φ hφ => ?_⟩
  rw [integralAgainst_eq_pairing hη (h.mapsTo hφ), e0 φ hφ, Fin.sum_univ_three, e 0 φ hφ, e 1 φ hφ,
    e 2 φ hφ, integralAgainst_add_left (add_mem_testPairs (add_mem_testPairs h0 (hζ 0)) (hζ 1))
    (hζ 2) hφ, integralAgainst_add_left (add_mem_testPairs h0 (hζ 0)) (hζ 1) hφ,
    integralAgainst_add_left h0 (hζ 0) hφ]
  ring

/-- Composition of an operator to functions with one between sections. -/
theorem comp_row {R : PairPath → ℝ → ℍ[ℝ] → ℍ[ℝ]} (hR : HasAdjoint V R) (h : HasPairAdjoint V D) :
    HasAdjoint V fun φ => R (D φ) where
  mapsTo φ hφ := hR.mapsTo _ (h.mapsTo hφ)
  exists_adjoint η hη := by
    obtain ⟨η₁, h1, e1⟩ := hR.exists_adjoint η hη
    obtain ⟨η₂, h2, e2⟩ := h.exists_adjoint h1
    exact ⟨η₂, h2, fun φ hφ => (e1 _ (h.mapsTo hφ)).trans (e2 φ hφ)⟩

theorem comp (h : HasPairAdjoint V D) (h' : HasPairAdjoint V D') :
    HasPairAdjoint V fun φ => D (D' φ) :=
  ⟨comp_row h.1 h', fun a => comp_row (h.2 a) h'⟩

theorem add (h : HasPairAdjoint V D) (h' : HasPairAdjoint V D') :
    HasPairAdjoint V fun φ => D φ + D' φ :=
  ⟨h.1.add h'.1, fun a => (h.2 a).add (h'.2 a)⟩

/-- Multiplication by a smooth function of the time. -/
theorem smul (h : HasPairAdjoint V D) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    HasPairAdjoint V fun φ t => c t • D φ t :=
  ⟨h.1.smul (c := fun t _ => c t) fun p _ => hc.contDiffAt.comp p contDiffAt_fst,
    fun a => (h.2 a).smul (c := fun t _ => c t) fun p _ => hc.contDiffAt.comp p contDiffAt_fst⟩

theorem congr (h : HasPairAdjoint V D) (he : ∀ φ ∈ testPairs V, D' φ = D φ) :
    HasPairAdjoint V D' :=
  ⟨h.1.congr fun φ hφ => by rw [he φ hφ], fun a => (h.2 a).congr fun φ hφ => by rw [he φ hφ]⟩

end HasPairAdjoint

end SingularInstanton
