/-
Values of cylinder functions of twin traces in unit frames.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.Frames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwinDatum
import Canon.Lemmas.FurtherProofs.Orbifold.Official.UnitFrames

/-!
# Values of twin traces

The values of a cylinder function of twin traces on a bifold are functions of the holonomies in unit
frames over the regular part.  They depend on these only up to conjugation and signs.

## Main results

* `FurtherProofs.Orbifold.IsSign.apply_eq_core`: the loops of a solid torus have one sign.
* `FurtherProofs.Orbifold.twin_eq_mul`: twin traces up to signs.
* `FurtherProofs.Orbifold.Official.value_of_isEmpty`: cylinder functions without loops.
* `FurtherProofs.Orbifold.Official.exists_unitFrames_twin`: values of twin traces.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb TopologicalSpace
open FarTopology.Excision.ParallelFrame (conjTurn liftsRotation_conjTurn)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The loops of a solid torus have one sign. -/
theorem IsSign.apply_eq_core {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {R : Set M} {χ : (ℝ → M) → ℝ} (hχ : IsSign R χ)
    {q : ℝ → EuclideanSpace ℝ (Fin 2) → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q p.1 p.2) (hq' : ∀ y, q (2 * Real.pi) y = q 0 y)
    (hqR : ∀ t y, ‖y‖ ≤ 1 → q t y ∈ R) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    χ (fun t => q t y) = χ fun t => q t 0 := by
  let F : C(unitInterval × ℝ, M) := ⟨fun p => q p.2 ((p.1 : ℝ) • y),
    hq.continuous.comp (f := fun p : unitInterval × ℝ => (p.2, (p.1 : ℝ) • y)) (by fun_prop)⟩
  have h1 (s : unitInterval) : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (F.curry s) :=
    hq.comp (contDiff_id.prodMk (contDiff_const (c := (s : ℝ) • y))).contMDiff
  have h2 (s : unitInterval) : range (F.curry s) ⊆ R := range_subset_iff.2 fun t =>
    hqR t _ (by
      rw [norm_smul, Real.norm_of_nonneg s.2.1]
      exact mul_le_one₀ s.2.2 (norm_nonneg _) hy)
  have h3 : IsLocallyConstant fun s => χ (F.curry s) := (IsLocallyConstant.iff_eventually_eq _).2
    fun s => (F.curry.continuous.continuousAt.eventually
      (hχ.eventually_eq (h1 s) (hq' _) (h2 s))).mono fun r hr => hr (h1 r) (hq' _)
  refine Eq.trans (congrArg χ (funext fun t => ?_)) ((h3.apply_eq_of_preconnectedSpace 1 0).trans
    (congrArg χ (funext fun t => ?_)))
  · simp [F]
  · simp [F]

/-- **Twin traces** of quaternions which agree up to conjugation and signs. -/
theorem twin_eq_mul {q : ℍ[ℝ]} (hq : ‖q‖ = 1) {m m' : Fin 2 → ℍ[ℝ]} {ε : ℝ} (hm : ‖m 0‖ = 1)
    (hm' : ‖m' 0‖ = 1) (h : ∀ u, m 0 * u * star (m 0) =
      q * m' 0 * star q * u * star (q * m' 0 * star q)) (h' : q * m' 1 * star q = ε • m 1) :
    twin m' = ε * twin m := by
  have h1 : q * m' 0 * star q = m 0 ∨ q * m' 0 * star q = -m 0 :=
    GaugeAnalysis.eq_or_neg_of_conj_eq (by simp [hq, hm']) hm fun u => (h _).symm
  rw [← twin_conj hq]
  rcases h1 with h1 | h1 <;> simp [twin, h1, h', mul_left_comm]

namespace Official

open RegularPart

section Empty

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K U w : Set M} {A : BifoldAtlas n I M K}

open Classical in
/-- The values of a cylinder function without loops. -/
theorem value_of_isEmpty (D : CylinderDatum A U w) [IsEmpty (Fin D.l)] {P : BifoldBundle A}
    (L : SpinLift P (U \ (K ∪ w))) (B : FrameOneForm A) (y : EuclideanSpace ℝ (Fin 2))
    (p : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)) :
    D.value L B y = if ∃ i x, A.IsRegularPoint i x then D.h p else 0 := by
  have h (v : ℝ) : D.IsValue L B y v ↔ (∃ i x, A.IsRegularPoint i x) ∧ v = D.h p :=
    ⟨fun ⟨q, x, g, R, hx, _, _, hv⟩ =>
      ⟨⟨q.1, x, hx⟩, hv.trans (congrArg D.h (Subsingleton.elim _ _))⟩, fun ⟨⟨i, x, hx⟩, hv⟩ =>
        ⟨(i, univ), x, p.1, p.2, hx, fun ⟨k, _⟩ => isEmptyElim k, isEmptyElim, hv⟩⟩
  by_cases h1 : ∃ i x, A.IsRegularPoint i x
  · have h2 : ∃! v, D.IsValue L B y v := ⟨D.h p, (h _).2 ⟨h1, rfl⟩, fun v hv => ((h v).1 hv).2⟩
    rw [if_pos h1, CylinderDatum.value, dif_pos h2]
    exact ((h _).1 h2.choose_spec.1).2
  · rw [if_neg h1, CylinderDatum.value, dif_neg fun ⟨v, hv, _⟩ => h1 ((h v).1 hv).1]

end Empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] [T2Space M] {K U w : Set M}
  {A : BifoldAtlas 3 I M K} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B) (L : SpinLift P (U \ (K ∪ w)))

/-- **The values of twin traces** in unit frames over the regular part. -/
theorem exists_unitFrames_twin :
    ∃ (κ : Type) (G : (quaternionBundle g ho hA hB).onRegular.UnitFrames κ),
      (∀ z, ((toRegular A).symm z : M) ∈ U \ w → ∃ k, z ∈ G.dom k) ∧
      ∀ {O : Opens (RegularPart (𝓡 3) (Bifold A))} {R : Set O}
        (hR : ∀ z ∈ R, ((toRegular A).symm z.1 : M) ∈ U \ w) (D : TwinData R) {a}, 0 < D.tori.l →
          (quaternionBundle g ho hA hB).IsConnection a →
            ∀ {y : EuclideanSpace ℝ (Fin 2)}, ‖y‖ < 1 → ∃ V m, G.IsHolonomy (fun z => a z.1)
              (fun j t => (D.tori.q j t y).1) {j | (D.pair.symm j).2 = 1} V m ∧
                (D.datum g ho hA hR).value L (B + ofForm g hA P a) y =
                  D.f fun k => twin fun j => m (D.pair (k, j)) := by
  obtain ⟨κ, G, hG, h⟩ := exists_unitFrames g ho hA hB L
  refine ⟨κ, G, hG, fun hR D a hl ha y hy => ?_⟩
  obtain ⟨V, m, h1, h2⟩ := h (D.datum g ho hA hR) hl ha hy (fun j t => (D.tori.q j t y).1)
    fun _ _ => rfl
  have h3 : {j | (D.datum g ho hA hR).marked j = true} = {j | (D.pair.symm j).2 = 1} :=
    ext fun j => decide_eq_true_iff
  refine ⟨V, m, h3 ▸ h1, h2.trans (congrArg D.f (funext fun k => ?_))⟩
  have h4 : (D.datum g ho hA hR).marked (D.pair (k, 1)) = true :=
    decide_eq_true_iff.2 (by rw [Equiv.symm_apply_apply])
  have h5 {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (r : ℍ[ℝ]) :
      (GaugeAnalysis.quaternionPart (conjTurn p) * r).re = p.re * (p * r).re := by
    rw [GaugeAnalysis.quaternionPart_eq (liftsRotation_conjTurn hp), smul_mul_assoc, Quaternion.re_smul,
      smul_eq_mul]
  exact (congrArg (fun r : ℍ[ℝ] => (GaugeAnalysis.quaternionPart _ * r).re) (if_pos h4)).trans
    (h5 (h1.norm_eq_one _) _)

end Official

end FurtherProofs.Orbifold
