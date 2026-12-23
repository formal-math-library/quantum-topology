/-
Change of the weight of the Sobolev spaces over the cylinder.
-/
import Canon.InstantonFloer.Admissible.Orientation.SobolevSections
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairForms

/-!
# Change of the weight

The product with `exp (δ t)` carries `exp (-ε t) L²_k` to `exp (-(ε - δ) t) L²_k`.  It carries the
extension of an operator to the extension of its conjugate.

## Main definition and results

* `InstantonFloer.Admissible.expEquiv`: the product with `exp (δ t)`.
* `InstantonFloer.Admissible.TendsToIn.expEquiv`: it carries limits to limits.
* `InstantonFloer.Admissible.extend_classExp`: the extension of the conjugate operator.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {ε : ℝ}

variable (A) in
/-- The product of a section over the cylinder with the function `exp (δ t)`. -/
def expEquiv (δ : ℝ) : (ℝ → FramePair A) ≃ₗ[ℝ] ℝ → FramePair A :=
  .piCongrRight fun t => .smulOfNeZero ℝ _ (Real.exp (δ * t)) (Real.exp_ne_zero _)

theorem expEquiv_apply (δ : ℝ) (u : ℝ → FramePair A) (t : ℝ) :
    expEquiv A δ u t = Real.exp (δ * t) • u t := rfl

theorem valueAt_expEquiv (δ : ℝ) (u : ℝ → FramePair A) (i : A.Index) (q : ℝ × Coord 3) :
    valueAt (expEquiv A δ u) i q = Real.exp (δ * q.1) • valueAt u i q := rfl

theorem expEquiv_neg (δ : ℝ) (u : ℝ → FramePair A) : expEquiv A (-δ) (expEquiv A δ u) = u := by
  funext t
  rw [expEquiv_apply, expEquiv_apply, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel,
    Real.exp_zero, one_smul]

theorem map_expEquiv (δ : ℝ) : (nullPaths A).map (expEquiv A δ : _ →ₗ[ℝ] _) = nullPaths A := by
  have h (δ : ℝ) {u : ℝ → FramePair A} (hu : u ∈ nullPaths A) : expEquiv A δ u ∈ nullPaths A :=
    fun i => by
      filter_upwards [hu i] with p hp
      rw [valueAt_expEquiv, hp, smul_zero]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun u hu => h δ hu) fun u hu =>
    ⟨expEquiv A (-δ) u, h (-δ) hu, ?_⟩
  have h1 := expEquiv_neg (-δ) u
  rwa [neg_neg] at h1

variable (A) in
/-- The product of a section over the cylinder with the function `exp (δ t)`, up to null sets. -/
def classExp (δ : ℝ) : SectionClass A ≃ₗ[ℝ] SectionClass A :=
  Submodule.Quotient.equiv _ _ (expEquiv A δ) (map_expEquiv δ)

theorem expEquiv_mem_testSections (δ : ℝ) {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P) :
    expEquiv A δ φ ∈ testSections P := by
  obtain ⟨R, hR⟩ := hφ.2.2
  exact ⟨fun t => (GaugeAnalysis.pairForms P).smul_mem _ (hφ.1 t), fun i =>
    ContDiffOn.smul (f := fun q : ℝ × Coord 3 => Real.exp (δ * q.1)) (by fun_prop) (hφ.2.1 i),
    R, fun t ht => (congrArg (Real.exp (δ * t) • ·) (hR t ht)).trans (smul_zero _)⟩

/-- The product with `exp (δ t)` carries limits to limits. -/
theorem TendsToIn.expEquiv {k : ℕ} {φ : ℕ → ℝ → FramePair A} {u : ℝ → FramePair A}
    (h : TendsToIn ε k φ u) (δ : ℝ) :
    TendsToIn (ε - δ) k (fun n => expEquiv A δ (φ n)) (expEquiv A δ u) := by
  refine ⟨fun i => ?_, h.2.1, fun K hK => (h.2.2 K hK).congr fun n =>
    Finset.sum_congr rfl fun i _ => ?_⟩
  · filter_upwards [h.1 i] with p hp
    exact hp.const_smul (Real.exp (δ * p.1))
  · have e : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (φ n.1 - φ n.2) i q) =
        fun q => Real.exp ((ε - δ) * q.1) • valueAt (Admissible.expEquiv A δ (φ n.1) -
          Admissible.expEquiv A δ (φ n.2)) i q := funext fun q => by
      refine Eq.trans ?_ (congrArg (Real.exp ((ε - δ) * q.1) • ·)
        (smul_sub (Real.exp (δ * q.1)) (valueAt (φ n.1) i q) (valueAt (φ n.2) i q)))
      rw [smul_smul, ← Real.exp_add, ← add_mul, sub_add_cancel]
      rfl
    rw [normSq, normSq, e]

/-- **The weight** may be moved from the spaces to the operator. -/
theorem extend_classExp {D D' : (ℝ → FramePair A) → ℝ → FramePair A} {δ : ℝ}
    (h : ∀ φ ∈ testSections P, D' (expEquiv A δ φ) = expEquiv A δ (D φ)) (u : SectionClass A) :
    extend P (ε - δ) D' (classExp A δ u) = classExp A δ (extend P ε D u) := by
  have key {ε δ : ℝ} {D D' : (ℝ → FramePair A) → ℝ → FramePair A}
      (h : ∀ φ ∈ testSections P, D' (expEquiv A δ φ) = expEquiv A δ (D φ)) {u w : SectionClass A}
      (hu : IsImage P ε D u w) : IsImage P (ε - δ) D' (classExp A δ u) (classExp A δ w) := by
    obtain ⟨v, v', φ, rfl, rfl, hφ, h1, h2⟩ := hu
    refine ⟨expEquiv A δ v, expEquiv A δ v', fun n => expEquiv A δ (φ n), rfl, rfl, fun n =>
      expEquiv_mem_testSections δ (hφ n), h1.expEquiv δ, ?_⟩
    simpa only [h _ (hφ _)] using h2.expEquiv δ
  have hI (w : SectionClass A) : IsImage P ε D u w ↔
      IsImage P (ε - δ) D' (classExp A δ u) (classExp A δ w) := by
    have hE (u : SectionClass A) : classExp A (-δ) (classExp A δ u) = u := by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      exact congrArg _ (expEquiv_neg δ v)
    refine ⟨key h, fun hw => ?_⟩
    have h1 := key (δ := -δ) (D' := D) (fun φ hφ => ?_) hw
    · rwa [hE, hE, sub_neg_eq_add, sub_add_cancel] at h1
    · have h2 := h _ (expEquiv_mem_testSections (-δ) hφ)
      have h3 := expEquiv_neg (-δ) φ
      rw [neg_neg] at h3
      rw [← expEquiv_neg δ (D _), ← h2, h3]
  by_cases he : ∃! w, IsImage P ε D u w
  · have he' := ((classExp A δ).toEquiv.existsUnique_congr hI).1 he
    rw [extend, extend, dif_pos he, dif_pos he']
    exact he'.unique he'.choose_spec.1 ((hI _).1 he.choose_spec.1)
  · have he' := mt ((classExp A δ).toEquiv.existsUnique_congr hI).2 he
    rw [extend, extend, dif_neg he, dif_neg he', map_zero]

end InstantonFloer.Admissible

end
