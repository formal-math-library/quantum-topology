/-
Marked bundles near the tori of an excision.
-/
import Canon.Lemmas.Analysis.IncreasingEmbedding
import Canon.Lemmas.FurtherProofs.Excision.CutCrossing
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.NearSurface

/-!
# Marked bundles near the tori of an excision

The bundle of a marked connection is a product in the collars of the tori of an excision, together
with its lift.

## Main results

* `FarTopology.Excision.IsCollarPair.exists_isPair`: short collars.
* `FarTopology.Excision.TorusExcision.exists_isConjugation`: the bundle in the collars.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Join FurtherProofs.Orbifold.Official

namespace FarTopology.Excision

attribute [local instance] plainSpace

variable {X X' : TwistedLink} {p : PositiveAtlas X.orientation X.link} {κ : ℝ → ℝ}

/-- The collars of two tori, made short. -/
theorem IsCollarPair.exists_isPair {P : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → X.Y} (hc : IsCollarPair X P c) (hκ : ContDiff ℝ ∞ κ)
    (hκ' : ∀ x, 0 < deriv κ x) :
    ∃ u : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold p.atlas),
      IsPair u ∧ ∀ b q, u b q = c (if b then 0 else 1) (q.2, κ q.1) := by
  obtain ⟨e, he, rfl, -⟩ := exists_openPartialHomeomorph_of_deriv_pos hκ hκ'
  let w (i : Fin 2) : OpenPartialHomeomorph TorusLine (Bifold p.atlas) :=
    (hc.1 i).1.toOpenPartialHomeomorph (c i)
  refine ⟨fun b => ((e.prod (.refl (Circle × Circle))).trans
    (Homeomorph.prodComm _ _).toOpenPartialHomeomorph).trans (w (if b then 0 else 1)),
    ⟨fun b => eq_univ_of_forall fun q => ?_, ?_⟩, fun b q => rfl⟩
  · exact ⟨⟨⟨he ▸ mem_univ q.1, mem_univ q.2⟩, mem_univ _⟩, mem_univ _⟩
  · have h1 (i : Fin 2) : (w i).target = range (c i) := image_univ
    exact Disjoint.mono (inter_subset_left.trans (h1 1).subset)
      (inter_subset_left.trans (h1 0).subset) hc.2.symm

/-- The link and the curve in the collars of two tori. -/
theorem IsCollarPair.mem_iff {P : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → X.Y} (hc : IsCollarPair X P c) (i : Fin 2) (q : TorusLine) :
    c i q ∉ X.link ∧ (c i q ∈ X.curve ↔ q.1 ∈ P) := by
  refine ⟨fun h => disjoint_left.1 (hc.1 i).2.2.2.1 (mem_range_self q) h, ?_⟩
  rw [← mem_preimage, (hc.1 i).2.2.2.2, mem_prod, Finset.mem_coe, and_iff_left (mem_univ _)]

/-- The part of the collars of two tori off the link and the curve. -/
theorem IsCollarPair.mem_diff_iff {P : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y}
    (hc : IsCollarPair X P c) (i : Fin 2) (q : TorusLine) :
    c i q ∈ (univ \ (X.link ∪ X.curve) : Set X.Y) ↔ q.1 ∉ P := by
  have h1 := hc.mem_iff i q
  simp [h1.1, h1.2]

namespace TorusExcision

variable (g : BifoldMetric p.atlas) (hp : ∀ i, Convex ℝ (p.atlas.domain i))
  {T : FurtherProofs.InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
  {G : QuaternionBundle (plainFrame T)}

/-- **Marked bundles in the collars of the tori** of an excision come from a bundle over the torus,
together with their lifts, for all short collars. -/
theorem exists_isConjugation (D : TorusExcision X X')
    (hT : ∀ z : ℝ × ℝ, ∃ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < A.det ∧ ∀ i,
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (fun z => (Circle.exp z.1, Circle.exp z.2)) z
        (![((1 : ℝ), (0 : ℝ)), (0, 1)] i) =
          ∑ j, A i j • T.frame j (Circle.exp z.1, Circle.exp z.2))
    (hG : ∀ x ∉ D.feet, ∀ q, G.IsSmoothAt (fun _ => q) x)
    (ho : ∀ x ∈ D.feet, G.IsOddAt (fun _ : Unit => (D.feet : Set (Circle × Circle))ᶜ)
      (fun _ _ => 1) x) {α : MarkedConnection p.atlas univ X.curve} {μ : Type}
    {O : μ → Set (Bifold p.atlas)} {r : μ → Bifold p.atlas → ℍ[ℝ]}
    (hF : (quaternionBundle g p.isOriented hp α.isConnection).IsUnitLift
      (univ \ (X.link ∪ X.curve) : Set X.Y) O r)
    (hFo : ∀ y ∈ (X.curve \ X.link : Set X.Y),
      (quaternionBundle g p.isOriented hp α.isConnection).IsOddAt O r y) (b : Bool) :
    ∃ f : ℝ × Circle × Circle → ℍ[ℝ], ∀ κ : ℝ → ℝ, ContDiff ℝ ∞ κ → (∀ x, 0 < deriv κ x) →
      (∀ x, |κ x| < 1) → ∀ u : OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold p.atlas),
        u.source = univ → (∀ q, u q = D.collar (if b then 0 else 1) (q.2, κ q.1)) →
          G.cylinder.IsConjugation (quaternionBundle g p.isOriented hp α.isConnection) u
            {q | q.2 ∉ D.feet} (fun q => f (κ q.1, q.2)) ∧
          ∀ k, ContinuousOn (fun q : ℝ × Circle × Circle => (r k (u q))⁻¹ * f (κ q.1, q.2))
            {q | q.2 ∉ D.feet ∧ u q ∈ O k} := by
  obtain ⟨u₀, hu₀, hDu₀⟩ := D.isCollarPair.exists_isPair (p := p) contDiff_id (by simp)
  obtain ⟨f, hf, hfr⟩ := QuaternionBundle.exists_isConjugation_cylinder
    (fun x hx => hx univ univ_mem Function.injective_id.injOn) (fun _ => mem_univ _)
    D.feet.finite_toSet hG ho (hu₀.source_eq b)
    (isPositive_collar g hp hT D.isCollarPair contDiff_id (by simp) (hDu₀ b)) hF
    (fun q => hDu₀ b q ▸ D.isCollarPair.mem_diff_iff _ _) fun q hq => hFo _ (by
      have h1 := D.isCollarPair.mem_iff (if b then 0 else 1) (q.2, id q.1)
      exact hDu₀ b q ▸ ⟨h1.2.2 hq, h1.1⟩)
  refine ⟨f, fun κ hκ hκ' hκ₁ u hus hu => ?_⟩
  have hu' (q) : u q = u₀ b (κ q.1, q.2) := (hu q).trans (hDu₀ b (κ q.1, q.2)).symm
  refine ⟨?_, fun k => ?_⟩
  · obtain ⟨e, he, rfl, -, he'⟩ := exists_openPartialHomeomorph_of_deriv_pos hκ hκ'
    have h1 : G.cylinder.IsConjugation G.cylinder (e.prod (.refl (Circle × Circle)))
        {q | q.2 ∉ D.feet} fun _ => 1 :=
      ⟨fun _ => norm_one, fun _ => .refl ℝ ℍ[ℝ],
        G.toMetricBundle.isIdentification_refl.isCovered.prod hκ.contDiffOn he', fun _ _ _ => rfl,
        fun _ _ _ => by simp⟩
    have h2 := (h1.trans hf fun q hq => hq.2).of_eqOn (i := u)
      (fun q _ => ⟨⟨he ▸ mem_univ q.1, mem_univ q.2⟩, hu₀.mem_source b _, abs_lt.1 (hκ₁ q.1),
        mem_univ q.2⟩) fun q _ => hu' q
    simpa using h2
  · simp only [hu']
    have h1 : Continuous fun q : ℝ × Circle × Circle => (κ q.1, q.2) :=
      (hκ.continuous.comp continuous_fst).prodMk continuous_snd
    exact (hfr k).comp h1.continuousOn fun q hq => ⟨hκ₁ q.1, hq⟩

end TorusExcision

end FarTopology.Excision
