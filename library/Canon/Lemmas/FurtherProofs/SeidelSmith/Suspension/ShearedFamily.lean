/-
Sheared structures on a product are joined by sheared ones.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Motions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Stock
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Families of sheared structures

The structures on a product that cover multiplication by `i` on the base and have given parts on the
fibres are an affine space, and the tamed ones are convex in it.

## Main results

* `SeidelSmith.exists_isTamedFamily_of_isSheared`
-/

open Set HeegaardFloer HeegaardFloer.PathCoefficients EmbeddedKahler
open FloerAnalysis.GLUB (flatPath)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ}

/-- The sheared endomorphisms of square `-1`. -/
theorem shearedMap_apply_apply_iff {T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)} : (∀ v, shearedMap T b (shearedMap T b v) = -v) ↔
      (∀ a, T (T a) = -a) ∧ ∀ t, T (b t) + b (Complex.I • t) = 0 := by
  have h1 (a : Fin d → ℂ) (t : Fin n → ℂ) : shearedMap T b (shearedMap T b (joinEquiv d n (a, t))) =
      joinEquiv d n (T (T a) + (T (b t) + b (Complex.I • t)), -t) := by
    rw [shearedMap_joinEquiv, shearedMap_joinEquiv, map_add, add_assoc, smul_smul, Complex.I_mul_I,
      neg_one_smul]
  refine ⟨fun h => ?_, fun h v => ?_⟩
  · have h2 (a : Fin d → ℂ) (t : Fin n → ℂ) : T (T a) + (T (b t) + b (Complex.I • t)) = -a := by
      have := (h1 a t).symm.trans (h _)
      rw [← map_neg] at this
      exact congrArg Prod.fst ((joinEquiv d n).injective this)
    exact ⟨fun a => by simpa using h2 a 0, fun t => by simpa using h2 0 t⟩
  · obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
    rw [h1, h.1, h.2, add_zero, ← map_neg]
    rfl

/-- The sheared endomorphisms with one vertical part are an affine space. -/
theorem smul_shearedMap_add_smul (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (b b' : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) (c : ℝ) :
    (1 - c) • shearedMap T b + c • shearedMap T b' = shearedMap T ((1 - c) • b + c • b') := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
  have h : ((1 - c) • (T a + b t, Complex.I • t) + c • (T a + b' t, Complex.I • t) :
      (Fin d → ℂ) × (Fin n → ℂ)) = (T a + ((1 - c) • b t + c • b' t), Complex.I • t) := by
    refine Prod.ext ?_ ?_
    · show (1 - c) • (T a + b t) + c • (T a + b' t) = _
      module
    · show (1 - c) • Complex.I • t + c • Complex.I • t = Complex.I • t
      rw [← add_smul, sub_add_cancel, one_smul]
  rw [add_apply, smul_apply, smul_apply, shearedMap_joinEquiv, shearedMap_joinEquiv,
    shearedMap_joinEquiv, ← map_smul, ← map_smul, ← map_add, h]
  rfl

variable {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [TopologicalSpace B]
  [ChartedSpace (Fin n → ℂ) B] {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × B)}
  {A₀ A₁ : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)}

omit [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] in
/-- The values of the structures on the product are convex. -/
theorem add_mem_shearedValues {s : ℝ} {p : M × B}
    {L L' : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)} (hL : L ∈ shearedValues J O s p)
    (hL' : L' ∈ shearedValues J O s p) (c : ℝ) : (1 - c) • L + c • L' ∈ shearedValues J O s p := by
  obtain ⟨h1, ⟨b, rfl⟩, h2⟩ := hL
  obtain ⟨h1', ⟨b', rfl⟩, h2'⟩ := hL'
  rw [shearedMap_apply_apply_iff] at h1 h1'
  refine ⟨?_, ⟨_, smul_shearedMap_add_smul _ b b' c⟩, fun hp => ?_⟩
  · rw [smul_shearedMap_add_smul, shearedMap_apply_apply_iff]
    refine ⟨h1.1, fun t => ?_⟩
    have h3 := h1.2 t
    have h4 := h1'.2 t
    simp only [add_apply, smul_apply, map_add, map_smul]
    rw [add_add_add_comm, ← smul_add, ← smul_add, h3, h4, smul_zero, smul_zero, add_zero]
  · rw [h2 hp, h2' hp]
    exact ContinuousLinearMap.ext fun v => (add_smul (1 - c) c _).symm.trans (by simp)

/-- The structures between two paths. -/
def betweenPath (A₀ A₁ : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)) (c : ℝ) :
    EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B) := fun s p =>
  ((1 - c) • flatPath A₀ s p + c • flatPath A₁ s p :
    (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ))

/-- The coefficients of the structures between two paths. -/
theorem coefficients_betweenPath [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]
    (c : ℝ) (x₀ : M × B) {q : ℝ × (Fin (d + n) → ℂ)}
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x₀).target) :
    coefficients (betweenPath A₀ A₁ c) x₀ q =
      (1 - c) • coefficients A₀ x₀ q + c • coefficients A₁ x₀ q := by
  obtain ⟨u, -, hu⟩ := exists_unit_coefficients x₀ hq
  have h (X Y : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)) : ↑u * ((1 - c) • X + c • Y) * ↑u⁻¹ =
      (1 - c) • (↑u * X * ↑u⁻¹) + c • (↑u * Y * ↑u⁻¹) :=
    ContinuousLinearMap.ext fun v => by simp
  simp only [hu]
  exact h _ _

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {κ : M × B → E} {C : Set (M × B)}

/-- **Tamed sheared structures are joined by such structures.** -/
theorem exists_isTamedFamily_of_isSheared (h₀ : IsTamedStructure κ C A₀)
    (h₁ : IsTamedStructure κ C A₁) (hs₀ : IsSheared J O A₀) (hs₁ : IsSheared J O A₁) :
    ∃ 𝒜, IsTamedFamily κ C 𝒜 ∧ 𝒜 0 = A₀ ∧ 𝒜 1 = A₁ ∧ ∀ r, IsSheared J O (𝒜 r) := by
  obtain ⟨hc₀, hv₀⟩ := isSheared_iff.1 hs₀
  obtain ⟨hc₁, hv₁⟩ := isSheared_iff.1 hs₁
  have hone (c : ℝ) (X : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)) : (1 - c) • X + c • X = X :=
    (add_smul _ _ _).symm.trans (by simp)
  have hco : ∀ x₀ : M × B, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin (d + n) → ℂ)) =>
      coefficients (betweenPath A₀ A₁ (Real.smoothTransition q.1)) x₀ q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x₀).target)) := fun x₀ => by
    set S := (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x₀).target)
    have hβ : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin (d + n) → ℂ)) => Real.smoothTransition q.1) S :=
      Real.smoothTransition.contDiff.comp_contDiffOn contDiffOn_fst
    have h0 : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin (d + n) → ℂ)) => coefficients A₀ x₀ q.2) S :=
      (hc₀ x₀).comp contDiff_snd.contDiffOn fun q hq => hq.2
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin (d + n) → ℂ)) => coefficients A₁ x₀ q.2) S :=
      (hc₁ x₀).comp contDiff_snd.contDiffOn fun q hq => hq.2
    have h2 := ((contDiffOn_const (c := (1 : ℝ))).sub hβ).smul h0
    exact (h2.add (hβ.smul h1)).congr fun q hq => coefficients_betweenPath _ x₀ hq.2.2
  have hsh : ∀ r, IsSheared J O (betweenPath A₀ A₁ (Real.smoothTransition r)) := fun r => by
    refine isSheared_iff.2 ⟨fun x₀ => ?_, fun s hs p =>
      add_mem_shearedValues (hv₀ s hs p) (hv₁ s hs p) _⟩
    exact (hco x₀).comp (f := fun q => (r, q)) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun q hq => ⟨mem_univ r, hq⟩
  refine ⟨fun r => betweenPath A₀ A₁ (Real.smoothTransition r), ⟨hco, fun r =>
    ⟨(hsh r).isAlmostComplexPath, fun s hs p v hv => ?_, fun s hs p hp => ?_⟩⟩, ?_, ?_, hsh⟩
  · have h1 := convex_Ioi (𝕜 := ℝ) (0 : ℝ) (h₀.pos s hs p v hv) (h₁.pos s hs p v hv)
      (sub_nonneg.2 (Real.smoothTransition.le_one r)) (Real.smoothTransition.nonneg r)
      (sub_add_cancel _ _)
    refine lt_of_lt_of_eq h1 ?_
    have h2 (a b : Fin (d + n) → ℂ) (c : ℝ) : (1 - c) • inducedForm κ p v a +
        c • inducedForm κ p v b = inducedForm κ p v ((1 - c) • a + c • b) := by
      simp [inducedForm, symplecticForm, inner_add_right, inner_smul_right_eq_smul]
    exact h2 _ _ _
  · refine (congrArg₂ (fun X Y : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) =>
      (1 - Real.smoothTransition r) • X + Real.smoothTransition r • Y)
        (h₀.eq_complexStructure s hs p hp) (h₁.eq_complexStructure s hs p hp)).trans ?_
    exact hone _ _
  · refine (congrArg _ Real.smoothTransition.zero).trans ?_
    have h (X Y : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)) :
        (1 - (0 : ℝ)) • X + (0 : ℝ) • Y = X := ContinuousLinearMap.ext fun v => by simp
    exact funext fun s => funext fun p => h _ _
  · refine (congrArg _ Real.smoothTransition.one).trans ?_
    have h (X Y : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)) :
        (1 - (1 : ℝ)) • X + (1 : ℝ) • Y = Y := ContinuousLinearMap.ext fun v => by simp
    exact funext fun s => funext fun p => h _ _

end SeidelSmith
