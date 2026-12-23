/-
Isomorphisms and sections of bifold bundles over some charts of an atlas extend to all charts.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Connections

/-!
# Isomorphisms, sections and the charts of an atlas

Isomorphisms of bifold bundles and sections of their adjoint bundles are given over some charts
which cover the bifold.

## Main definitions

* `InstantonWeb.IsNatural`: homomorphisms of bundles.

## Main results

* `InstantonWeb.exists_isNatural_part`: homomorphisms of bundles over some charts extend to all
  charts.
* `InstantonWeb.exists_isBundleIso_part`: so do isomorphisms.
* `InstantonWeb.exists_isZeroForm_part`: so do sections of the adjoint bundle.
-/

open scoped Manifold ContDiff Topology
open Set Filter GaugeAnalysis FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {ι : Type} {κ : ι → A.Index}
  {hκ : A.Covers κ} {P Q : BifoldBundle A}

/-- The endomorphisms `σ` of frames commute with the changes of frames of `P` and of `Q`. -/
def IsNatural (P Q : BifoldBundle A) (σ : FrameZeroForm A) : Prop :=
  ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
    Q.transition i j x y * σ i x = σ j y * P.transition i j x y

/-- Homomorphisms of the bundles over some charts extend to all charts. -/
theorem exists_isNatural_part (hi : κ.Injective) {σ : FrameZeroForm (A.part hκ)}
    (hσ : ∀ j, ContDiffOn ℝ ∞ (σ j) (A.domain (κ j)))
    (hn : IsNatural (P.part hκ) (Q.part hκ) σ) :
    ∃ τ : FrameZeroForm A, (∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i)) ∧ IsNatural P Q τ ∧
      τ ∘ κ = σ ∧ ∀ i ∉ range κ, ∀ x ∉ A.domain i, τ i x = 0 := by
  classical
  let τ₀ : A.Index → Coord n → End3 := fun i x =>
    star (Q.transition i (κ (hκ.point (A.chart i x)).1) x (hκ.point (A.chart i x)).2) *
      (σ (hκ.point (A.chart i x)).1 (hκ.point (A.chart i x)).2 *
        P.transition i (κ (hκ.point (A.chart i x)).1) x (hκ.point (A.chart i x)).2)
  have h0 : ∀ {i j x y}, A.IsRegularPoint i x → A.IsRegularPoint (κ j) y →
      A.chart i x = A.chart (κ j) y →
        τ₀ i x = star (Q.transition i (κ j) x y) * (σ j y * P.transition i (κ j) x y) := by
    intro i j x y hx hy e
    have hz := hκ.isRegularPoint hx
    have hc := (hκ.point_spec (A.chart i x)).2.symm
    have hzy := hc.symm.trans e
    rw [← Q.transition_comp i _ (κ j) x _ y hx hz hy hc hzy,
      ← P.transition_comp i _ (κ j) x _ y hx hz hy hc hzy, star_mul, mul_assoc, ← mul_assoc (σ j y),
      ← show Q.transition _ _ _ _ * _ = σ j y * P.transition _ _ _ _ from hn _ j _ y hz hy hzy,
      mul_assoc (Q.transition _ _ _ _), ← mul_assoc (star (Q.transition _ (κ j) _ y)),
      (Q.isRotation _ _ _ _ hz hy hzy).1, one_mul]
  choose g hg hg0 using fun i => exists_contDiffOn_of_isFree (T := A.axes i) (U := A.domain i)
    (f := τ₀ i) fun r hr => by
      obtain ⟨j, V, φ, h, hrV, hh⟩ := exists_isFrameChange_part hκ P hr
      obtain ⟨k, hk⟩ := exists_isFrameChange Q hh.isLift
      have hV := hh.isLift.1.mem_nhds hrV
      refine ⟨fun q => star (k q) * (σ j (φ q) * h q),
        (BifoldConnection.contDiff_star.contDiffAt.comp r (hk.contDiffOn.contDiffAt hV)).mul
          ((((hσ j).contDiffAt ((A.isOpen_domain _).mem_nhds (hh.isLift.2.2.1 hrV))).comp r
            (hh.contDiffAt hrV)).mul (hh.contDiffOn.contDiffAt hV)), ?_⟩
      filter_upwards [hV] with q hq hqf
      rw [hk.apply_eq hq hqf, hh.apply_eq hq hqf]
      exact (h0 ⟨hh.isLift.2.1 hq, hqf⟩ ⟨hh.isLift.2.2.1 hq,
        (isFree_iff_of_isLift hh.isLift hq).2 hqf⟩ (hh.isLift.2.2.2.2 q hq).symm).symm
  let τ : FrameZeroForm A := Function.extend κ σ fun i => (A.domain i).indicator (g i)
  have hτκ : ∀ j, τ (κ j) = σ j := fun j => hi.extend_apply _ _ j
  have hτ : ∀ i ∉ range κ, τ i = (A.domain i).indicator (g i) := fun i h =>
    Function.extend_apply' _ _ _ h
  have hτ0 : ∀ i x, A.IsRegularPoint i x → τ i x = τ₀ i x := fun i x hx => by
    by_cases h : i ∈ range κ
    · obtain ⟨j, rfl⟩ := h
      rw [hτκ, h0 hx hx rfl, Q.transition_self _ _ hx, P.transition_self _ _ hx, star_one, one_mul,
        mul_one]
    · rw [hτ i h, indicator_of_mem hx.1, hg0 i x hx.1 hx.2]
  refine ⟨τ, fun i => ?_, fun i i' x y hx hy e => ?_, funext hτκ, fun i h x hx => ?_⟩
  · by_cases h : i ∈ range κ
    · obtain ⟨j, rfl⟩ := h
      exact hτκ j ▸ hσ j
    · rw [hτ i h]
      exact (hg i).congr fun x hx => indicator_of_mem hx _
  · have hz := hκ.isRegularPoint hx
    have hc := (hκ.point_spec (A.chart i x)).2.symm
    have hc' := e.symm.trans hc
    rw [hτ0 i x hx, hτ0 i' y hy, h0 hx hz hc, h0 hy hz hc', ← Q.star_transition_mul hx hy hz hc hc',
      mul_assoc (star _), ← mul_assoc (Q.transition i _ x _), mul_star_of_isRotation
        (Q.isRotation _ _ _ _ hx hz hc), one_mul, mul_assoc (star _), mul_assoc (σ _ _),
      P.transition_comp _ _ _ _ _ _ hx hy hz e hc']
  · rw [hτ i h, indicator_of_notMem hx]

/-- A homomorphism of bundles in terms of its values over some charts. -/
theorem IsNatural.apply_eq {τ : FrameZeroForm A} (hn : IsNatural P Q τ) {i j : A.Index}
    {x y : Coord n} (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y)
    (e : A.chart i x = A.chart j y) :
    τ i x = star (Q.transition i j x y) * (τ j y * P.transition i j x y) := by
  rw [← hn i j x y hx hy e, ← mul_assoc, (Q.isRotation i j x y hx hy e).1, one_mul]

/-- **An isomorphism of the bundles over some charts extends to all charts.** -/
theorem exists_isBundleIso_part (hi : κ.Injective) {σ : FrameZeroForm (A.part hκ)}
    (hσ : (P.part hκ).IsBundleIso (Q.part hκ) σ) :
    ∃ τ : FrameZeroForm A, P.IsBundleIso Q τ ∧ τ ∘ κ = σ := by
  obtain ⟨τ, hτ, hn, rfl, -⟩ := exists_isNatural_part hi hσ.1 hσ.2.2
  refine ⟨τ, ⟨hτ, fun i x hx => isRotation_of_isFree (T := A.axes i) (A.isOpen_domain i)
    (hτ i).continuousOn (fun r hr hf => ?_) hx, hn⟩, rfl⟩
  have hz := hκ.isRegularPoint ⟨hr, hf⟩
  have hc := (hκ.point_spec (A.chart i r)).2.symm
  rw [hn.apply_eq ⟨hr, hf⟩ hz hc]
  exact isRotation_mul (isRotation_star (Q.isRotation _ _ _ _ ⟨hr, hf⟩ hz hc))
    (isRotation_mul (hσ.2.1 _ _ hz.1) (P.isRotation _ _ _ _ ⟨hr, hf⟩ hz hc))

/-- A section of the adjoint bundle commutes with the changes of frames. -/
theorem BifoldBundle.IsZeroForm.isNatural {σ : FrameZeroForm A} (hσ : P.IsZeroForm σ) :
    IsNatural P P σ := fun i j x y hx hy e => by
  obtain ⟨U, ψ, hU, hxU, hUd, rfl, hm, hψ, hc⟩ := A.exists_lift i j x hx.1 y hy.1 e
  exact (hσ.2.2.2 i j U ψ ⟨hU, hUd, hm, hψ, hc⟩ x hxU hx.2).symm

/-- A section of the adjoint bundle restricts to some charts. -/
theorem BifoldBundle.IsZeroForm.part (hκ : A.Covers κ) {σ : FrameZeroForm A} (hσ : P.IsZeroForm σ) :
    (P.part hκ).IsZeroForm (σ ∘ κ) :=
  ⟨fun j => hσ.1 (κ j), fun j => hσ.2.1 (κ j), fun j => hσ.2.2.1 (κ j),
    fun j k => hσ.2.2.2 (κ j) (κ k)⟩

/-- A section vanishes in a chart where it vanishes over the charts `κ j`. -/
theorem BifoldBundle.IsZeroForm.eq_zero_of_part (hκ : A.Covers κ) {σ : FrameZeroForm A}
    (hσ : P.IsZeroForm σ) {i : A.Index} {x : Coord n}
    (h : ∀ j, ∀ y ∈ A.domain (κ j), A.chart (κ j) y = A.chart i x → σ (κ j) y = 0) :
    σ i x = 0 := by
  by_cases hx : x ∈ A.domain i
  · obtain ⟨j, V, φ, k, hV, hk⟩ := exists_isFrameChange_part hκ P hx
    have h1 := hk.mul_zeroForm hσ hV
    rw [h j (φ x) (hk.isLift.2.2.1 hV) (hk.isLift.2.2.2.2 x hV), zero_mul] at h1
    rw [← one_mul (σ i x), ← (hk.isRotation hV).1, mul_assoc, ← h1, mul_zero]
  · exact hσ.2.1 i x hx

/-- **A section of the adjoint bundle over some charts extends to all charts.** -/
theorem exists_isZeroForm_part (hi : κ.Injective) {σ : FrameZeroForm (A.part hκ)}
    (hσ : (P.part hκ).IsZeroForm σ) : ∃ τ : FrameZeroForm A, P.IsZeroForm τ ∧ τ ∘ κ = σ := by
  obtain ⟨τ, hτ, hn, rfl, h0⟩ := exists_isNatural_part hi (P := P) (Q := P) hσ.1 hσ.isNatural
  have h0' : ∀ i, ∀ x ∉ A.domain i, τ i x = 0 := fun i x hx => by
    by_cases h : i ∈ range κ
    · obtain ⟨j, rfl⟩ := h
      exact hσ.2.1 j x hx
    · exact h0 i h x hx
  refine ⟨τ, ⟨hτ, h0', fun i x => ?_, fun i j U ψ hψ r hr hf => ?_⟩, rfl⟩
  · by_cases hx : x ∈ A.domain i
    · refine eqOn_of_isFree (T := A.axes i) (A.isOpen_domain i)
        (BifoldConnection.contDiff_star.continuous.comp_continuousOn (hτ i).continuousOn)
        (hτ i).continuousOn.neg (fun r hr hf => ?_) hx
      have hz := hκ.isRegularPoint ⟨hr, hf⟩
      have hc := (hκ.point_spec (A.chart i r)).2.symm
      show star (τ i r) = -τ i r
      rw [hn.apply_eq ⟨hr, hf⟩ hz hc, star_mul, star_mul, star_star,
        show star (τ _ _) = -τ _ _ from hσ.2.2.1 _ _, mul_neg_end3, neg_mul_end3, mul_assoc]
    · rw [h0' i x hx]
      exact (map_zero (starL' ℝ : End3 ≃L[ℝ] End3)).trans neg_zero.symm
  · exact (hn i j r (ψ r) ⟨hψ.2.1 hr, hf⟩ ⟨hψ.2.2.1 hr, (isFree_iff_of_isLift hψ hr).2 hf⟩
      (hψ.2.2.2.2 r hr).symm).symm

end InstantonWeb
