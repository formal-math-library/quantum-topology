/-
The bundles of marked connections before and after an excision.
-/
import Canon.Lemmas.FurtherProofs.Excision.CollaredBundle
import Canon.Lemmas.FurtherProofs.Excision.CutBoxes
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Marked
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwistedFibre
import Canon.Lemmas.FurtherProofs.Orbifold.Official.UnitLift

/-!
# Marked bundles before and after an excision

The bundle of a marked connection before an excision along tori is cut along the tori and glued
again crosswise, together with its lift.  The result is a bundle with a lift over the orbifold after
the excision.

## Main result

* `FarTopology.Excision.TorusExcision.exists_isMarkedCrossing`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Join FurtherProofs.Orbifold.Official

namespace FarTopology.Excision

attribute [local instance] plainSpace

namespace TorusExcision

variable {X X' : TwistedLink} {p : PositiveAtlas X.orientation X.link}
  {p' : PositiveAtlas X'.orientation X'.link} (g : BifoldMetric p.atlas)
  (hp : ∀ i, Convex ℝ (p.atlas.domain i)) (g' : BifoldMetric p'.atlas)
  (hp' : ∀ i, Convex ℝ (p'.atlas.domain i))
  {T : FurtherProofs.InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
  {G : QuaternionBundle (plainFrame T)}

/-- A map which is the identification off the tori keeps the link and the curve. -/
private theorem mem_iff_of_cut (D : TorusExcision X X') {h : X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y} {U : Set X.Y}
    (hh : ∀ y ∈ X.link ∪ X.curve ∪ U, h y = y) (hDU : D.tori ⊆ U) {Ψ : X.Y → X'.Y}
    (hΨ : ∀ y ∉ D.tori, Ψ (h y) = D.cut y)
    (hΨ' : ∀ i s, Ψ (D.collar i (s, 0)) = D.collar' i (s, 0)) (y : X.Y) :
    (Ψ y ∈ X'.link ↔ y ∈ X.link) ∧ (Ψ y ∈ X'.curve ↔ y ∈ X.curve) := by
  obtain ⟨x, hx⟩ := h.toEquiv.surjective y
  replace hx : h x = y := hx
  by_cases hxt : x ∈ D.tori
  · have h1 := hh x (.inr (hDU hxt))
    obtain ⟨i, s, h2⟩ := mem_iUnion.1 hxt
    have h3 := D.isCollarPair.mem_iff i (s, 0)
    have h4 := D.isCollarPair'.mem_iff i (s, 0)
    rw [← hx, h1, ← h2, hΨ']
    exact ⟨iff_of_false h4.1 h3.1, h4.2.trans h3.2.symm⟩
  · have h1 {A : Set X.Y} (hA : A ⊆ X.link ∪ X.curve) : y ∈ A ↔ x ∈ A :=
      ⟨fun h1 => h.injective (hx.trans (hh y (.inl (hA h1))).symm) ▸ h1,
        fun h1 => hx ▸ (hh x (.inl (hA h1))).symm ▸ h1⟩
    rw [h1 subset_union_left, h1 subset_union_right, ← hx, hΨ x hxt, D.cut_mem_curve_iff x hxt,
      ← D.image_link]
    refine ⟨⟨fun ⟨z, hz, h2⟩ => ?_, mem_image_of_mem _⟩, .rfl⟩
    rwa [← D.uncut_cut x hxt, ← h2, D.uncut_cut z (D.isCollarPair.notMem_coreTori_of_mem_link hz)]

/-- **Marked bundles before and after an excision**, for all short collars. -/
theorem exists_isMarkedCrossing (D : TorusExcision X X')
    (hT : ∀ z : ℝ × ℝ, ∃ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < A.det ∧ ∀ i,
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (fun z => (Circle.exp z.1, Circle.exp z.2)) z
        (![((1 : ℝ), (0 : ℝ)), (0, 1)] i) =
          ∑ j, A i j • T.frame j (Circle.exp z.1, Circle.exp z.2))
    (hG : ∀ x ∉ D.feet, ∀ q, G.IsSmoothAt (fun _ => q) x)
    (ho : ∀ x ∈ D.feet, G.IsOddAt (fun _ : Unit => (D.feet : Set (Circle × Circle))ᶜ)
      (fun _ _ => 1) x) {h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y} {U : Set X.Y}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.Y => h q.1 q.2) (hU : IsOpen U)
    (hDU : D.tori ⊆ U) (hhp : ∀ t, ∀ p ∈ X.link ∪ X.curve ∪ U, h t p = p)
    (h0 : ∀ t ≤ 0, ∀ p, h t p = p)
    (hD : ∀ y ∉ D.symm.tori, p'.atlas.IsIsoAt p.atlas (fun y => h 1 (D.uncut y)) y)
    (α : MarkedConnection p.atlas univ X.curve) :
    ∃ ε > 0, ∀ κ : ℝ → ℝ, ContDiff ℝ ∞ κ → (∀ x, 0 < deriv κ x) → κ 0 = 0 → (∀ x, |κ x| < ε) →
      ∃ (u : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold p.atlas))
        (v : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold p'.atlas))
        (Ψ : Bifold p.atlas ≃ Bifold p'.atlas)
        (F : QuaternionBundle (metricFrame g p.isOriented hp))
        (T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold p'.atlas) 3) (F' : QuaternionBundle T')
        (μ μ' : Type) (O : μ → Set (Bifold p.atlas)) (r : μ → Bifold p.atlas → ℍ[ℝ])
        (O' : μ' → Set (Bifold p'.atlas)) (r' : μ' → Bifold p'.atlas → ℍ[ℝ]),
        (∀ b q, u b q = D.collar (if b then 0 else 1) (q.2, κ q.1)) ∧
        (∀ b q, v b q = D.collar' (if b then 0 else 1) (q.2, κ q.1)) ∧
        (∀ y ∉ D.tori, Ψ (h 1 y) = D.cut y) ∧
        IsFrameCrossing (plainFrame T) (metricFrame g p.isOriented hp)
          (metricFrame g' p'.isOriented hp') u v Ψ ∧
        T'.IsIdentification (metricFrame g' p'.isOriented hp') (.refl (Bifold p'.atlas)) ∧
        IsMarkedCrossing G F F' u v Ψ D.feet (univ \ (X.link ∪ X.curve) : Set X.Y)
          (X.curve \ X.link : Set X.Y) O r O' r' ∧
        (∀ y ∈ X.link, F.IsTwistedAt y) ∧ (∀ y ∈ X'.link, F'.IsTwistedAt y) ∧
        ∀ y, (Ψ y ∈ X'.link ↔ y ∈ X.link) ∧ (Ψ y ∈ X'.curve ↔ y ∈ X.curve) := by
  have hP : IsClosed (D.feet : Set (Circle × Circle)) := D.feet.finite_toSet.isClosed
  obtain ⟨κ₀, O, r, hF, hFo⟩ := exists_isUnitLift g p.isOriented hp isOpen_univ X.isClosed_link α
  rw [inter_univ] at hFo
  choose f hf using fun b => D.exists_isConjugation g hp hT hG ho hF hFo b
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ x : ℝ, |x| < ε → ∀ s i, D.collar i (s, x) ∈ U := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ s ∈ (univ : Set (Circle × Circle)), ∀ i,
        D.collar i (s, x) ∈ U := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => eventually_all.2
        fun i => ?_
      have h2 : Continuous fun z : ℝ × Circle × Circle => D.collar i (z.2, z.1) :=
        (D.isCollarPair.1 i).1.continuous.comp continuous_swap
      exact h2.continuousAt.eventually_mem (hU.mem_nhds (hDU (mem_iUnion.2 ⟨i, s, rfl⟩)))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ε, hε, fun x hx s i => h2 (by simpa using hx) s (mem_univ s) i⟩
  refine ⟨min ε 1, lt_min hε one_pos, fun κ hκ hκ' hκ₀ hκε => ?_⟩
  obtain ⟨u, hu, hDu⟩ := D.isCollarPair.exists_isPair (p := p) hκ hκ'
  obtain ⟨v, hv, hDv⟩ := D.isCollarPair'.exists_isPair (p := p') hκ hκ'
  have hhu (b q) : h 1 (u b q) = u b q :=
    hhp 1 _ (.inr (hDu b q ▸ hεU _ ((hκε q.1).trans_le (min_le_left _ _)) _ _))
  obtain ⟨Ψ, hΨ, hc⟩ := D.exists_isFrameCrossing g hp g' hp' hu hv (strictMono_of_deriv_pos hκ')
    hκ₀ hDu hDv (fun b => isPositive_collar g hp hT D.isCollarPair hκ hκ' (hDu b))
    (fun b => isPositive_collar g' hp' hT D.isCollarPair' hκ hκ' (hDv b)) hh (h0 0 le_rfl) hhu hD
  have hκ₁ (x : ℝ) : |κ x| < 1 := (hκε x).trans_le (min_le_right _ _)
  have hf' (b) := hf b κ hκ hκ' hκ₁ (u b) (hu.source_eq b) (hDu b)
  obtain ⟨F₁, T₁, F', μ, μ', O₁, r₁, O', r', hT₁, ⟨R, hR⟩, hm⟩ := hc.exists_isMarkedCrossing
    (fun _ => mem_univ _) hP hG ho hF hFo (fun b q => hDu b q ▸ D.isCollarPair.mem_diff_iff _ _)
    (fun b q hq => (D.isCollarPair.mem_iff (if b then 0 else 1) (q.2, κ q.1)).2.1
      (hDu b q ▸ hq.1)) (fun b => (hf' b).1) fun b => (hf' b).2
  have hΨl (y) : (Ψ y ∈ X'.link ↔ y ∈ X.link) ∧ (Ψ y ∈ X'.curve ↔ y ∈ X.curve) := by
    refine D.mem_iff_of_cut (hhp 1) hDU hΨ (fun i s => ?_) y
    have h1 := hc.apply_of_nonpos (decide (i = 0)) 0 s le_rfl
    rw [hDu, hDv, hκ₀] at h1
    fin_cases i <;> exact h1
  have ht (y) (hy : y ∈ X.link) : F₁.IsTwistedAt y :=
    hR.isTwistedAt (mem_univ y) (isTwistedAt_quaternionBundle g p.isOriented hp α.isConnection hy)
  refine ⟨u, v, Ψ, F₁, T₁, F', μ, μ', O₁, r₁, O', r', hDu, hDv, hΨ, hc, hT₁, hm, ht,
    fun y hy => ?_, hΨl⟩
  obtain ⟨x, rfl⟩ := Ψ.surjective y
  have hx := (hΨl x).1.1 hy
  obtain ⟨j, hj, h1, h2⟩ := hm.agreesAt x fun b s hs =>
    (D.isCollarPair.mem_iff (if b then 0 else 1) (s, κ 0)).1 (hDu b (0, s) ▸ hs ▸ hx)
  rw [← h1.eq_of_nhds]
  exact h2.isCovered.symm.isTwistedAt (j.map_source hj) (by rw [j.left_inv hj]; exact ht x hx)

end TorusExcision

end FarTopology.Excision
