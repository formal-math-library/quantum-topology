/-
Isomorphisms of bundles over a cylinder which are known off the middles of collars.
-/
import Canon.Lemmas.Analysis.IncreasingEmbedding
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CoveredAt
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.FurtherProofs.SingularForms.LinkGauge

/-!
# Isomorphisms of bundles off the middles of collars

A closed orbifold is often cut along the middles of the collars of two copies of `S`.  These have no
inner points.  So maps of the cylinder and isomorphisms of bundles over them are equal if they are
equal off the middles.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.agreesAt_time`: changes of the time of a cylinder.
* `FurtherProofs.Orbifold.MetricBundle.eqOn_of_isCoveredAt`: maps and isomorphisms which are equal
  over a dense set.
* `FurtherProofs.Orbifold.Join.IsPair.eqOn_of_isCoveredAt`: the same off the middles of collars.
* `FurtherProofs.Orbifold.Join.IsPair.eqOn_end`: ends of cobordisms in other orbifolds.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {n : ℕ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {T : MetricFrame I X n} {F : MetricBundle T V}

/-- **Changes of the time** of a cylinder. -/
theorem MetricBundle.agreesAt_time [FiniteDimensional ℝ V] (F : MetricBundle T V) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hd : ∀ s, 0 < _root_.deriv τ s) (p : ℝ × X) :
    F.cylinder.AgreesAt F.cylinder (fun q => (τ q.1, q.2)) p := by
  obtain ⟨σ, hσ, rfl, -, hσ'⟩ := exists_openPartialHomeomorph_of_deriv_pos hτ hd
  exact ((AgreesAlong.refl F).prod hτ.contDiffOn hσ' fun s _ => hd s).agreesAt
    ⟨hσ.ge (mem_univ _), mem_univ _⟩

/-- **Maps and isomorphisms over a dense set.**  Isomorphisms of bundles over maps of orbifolds are
equal at the regular points if they and the maps are equal over a dense set. -/
theorem MetricBundle.eqOn_of_isCoveredAt [T2Space X] {X' : Type*} [TopologicalSpace X']
    [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n} {F' : MetricBundle T' V} {f g : X' → X}
    {U R : X' → V ≃ₗᵢ[ℝ] V} {O D : Set X'} (hO : IsOpen O) (hD : Dense D)
    (hf : ∀ x ∈ O, F'.IsCoveredAt F f U x) (hg : ∀ x ∈ O, F'.IsCoveredAt F g R x)
    (h : ∀ x ∈ O, x ∈ D → f x = g x ∧ U x = R x) : EqOn f g O ∧ EqOnRegular I' U R O := by
  have h1 : EqOn f g O := fun x hx =>
    tendsto_nhds_unique_of_frequently_eq (hf x hx).continuousAt (hg x hx).continuousAt <|
      (mem_closure_iff_frequently.1 (hD x)).mp <| (hO.eventually_mem hx).mono fun y hy hyD =>
        (h y hy hyD).1
  refine ⟨h1, fun z hz hzO => ?_⟩
  obtain ⟨i, hi, hif, -, hU⟩ := hf _ hzO
  obtain ⟨j, hj, hjg, -, hR⟩ := hg _ hzO
  obtain ⟨s, hs, hso, hzs⟩ := eventually_nhds_iff.1 ((hO.eventually_mem hzO).and
    ((j.open_source.eventually_mem hj).and (hif.and hjg)))
  have h2 : F'.IsCovered F (i.restrOpen s hso) U :=
    .of_forall fun x hx => ⟨U, .rfl, i, hx.1, .rfl, hU⟩
  have h3 : F'.IsCovered F (i.restrOpen s hso) R := .of_forall fun x hx => by
    refine ⟨R, .rfl, j, (hs x hx.2).2.1, ?_, hR⟩
    filter_upwards [hso.mem_nhds hx.2] with y hy
    exact ((hs y hy).2.2.2.trans (h1 (hs y hy).1).symm).trans (hs y hy).2.2.1.symm
  exact h2.apply_eq_of_dense h3 (hD.preimage isOpenMap_proj)
    (fun x hx => (h x (hs x hx.1.2).1 hx.2).2) ⟨hi, hzs⟩ (lift_mem_regular_iff.2 hz)

/-- **Maps and isomorphisms off the middles of collars.** -/
theorem Join.IsPair.eqOn_of_isCoveredAt [T2Space X] {S Y : Type*} [TopologicalSpace S]
    [TopologicalSpace Y] [OrbifoldSpace I' Y] {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
    (hu : IsPair u) {T' : MetricFrame (𝓘(ℝ, ℝ).prod I') (ℝ × Y) n} {F' : MetricBundle T' V}
    {f g : ℝ × Y → X} {U R : ℝ × Y → V ≃ₗᵢ[ℝ] V} {O : Set (ℝ × Y)} (hO : IsOpen O)
    (hf : ∀ p ∈ O, F'.IsCoveredAt F f U p) (hg : ∀ p ∈ O, F'.IsCoveredAt F g R p)
    (h : ∀ p ∈ O, (∀ b s, u b (0, s) ≠ p.2) → f p = g p ∧ U p = R p) :
    EqOn f g O ∧ EqOnRegular (𝓘(ℝ, ℝ).prod I') U R O := by
  have h0 : Dense {y | ∀ b s, u b (0, s) ≠ y} := fun y => by
    by_cases hy : ∀ b s, u b (0, s) ≠ y
    · exact subset_closure hy
    push Not at hy
    obtain ⟨b, s, rfl⟩ := hy
    have h1 : (0, s) ∈ closure ({0}ᶜ ×ˢ univ : Set (ℝ × S)) :=
      ((dense_compl_singleton (0 : ℝ)).prod dense_univ) (0, s)
    exact ((u b).continuousAt (hu.mem_source b _)).continuousWithinAt.mem_closure h1
      fun p hp b' s' e => hp.1 (congrArg Prod.fst (hu.apply_eq_iff.1 e).2).symm
  exact MetricBundle.eqOn_of_isCoveredAt hO (h0.preimage isOpenMap_snd) hf hg h

/-- **Ends in other orbifolds.**  The map `e` and the isomorphisms `U` over it are known at an end
`a` if they are known there off the middles of the collars. -/
theorem Join.IsPair.eqOn_end [FiniteDimensional ℝ V] [T2Space X] {S Y M : Type*}
    [TopologicalSpace S] [TopologicalSpace Y] [OrbifoldSpace I' Y] [TopologicalSpace M] {E₄ : Type*}
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] {H₄ : Type*}
    [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄} [OrbifoldSpace I₄ M]
    {T : MetricFrame I X (n + 1)} {F : MetricBundle T V} {T' : MetricFrame I' Y n}
    {T₄ : MetricFrame I₄ M (n + 1)} {F' F₁ : MetricBundle T' V} {F₄ : MetricBundle T₄ V}
    {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} (hu : IsPair u) {r : Y → V ≃ₗᵢ[ℝ] V}
    (hr : F₁.IsCovered F' (.refl Y) r) {a : OpenPartialHomeomorph (ℝ × Y) M}
    (ha : F'.cylinder.AgreesAlong F₄ a) {c : OpenPartialHomeomorph (ℝ × Y) X}
    (hc : F₁.cylinder.AgreesAlong F c) {e : M → X} {U : M → V ≃ₗᵢ[ℝ] V}
    (he : ∀ x, F₄.IsCoveredAt F e U x) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hd : ∀ s, 0 < _root_.deriv τ s) {ε : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (haJ : ∀ s ∈ J, ∀ y, (s + ε, y) ∈ a.source) (hcJ : ∀ s ∈ J, ∀ y, (τ s, y) ∈ c.source)
    (h : ∀ s ∈ J, ∀ y, (∀ b s, u b (0, s) ≠ y) →
      e (a (s + ε, y)) = c (τ s, y) ∧ U (a (s + ε, y)) = (r y).symm) :
    (∀ s ∈ J, ∀ y, e (a (s + ε, y)) = c (τ s, y)) ∧ EqOnRegular (𝓘(ℝ, ℝ).prod I')
      (fun p : ℝ × Y => U (a (p.1 + ε, p.2))) (fun p => (r p.2).symm) {p | p.1 ∈ J} := by
  have h1 (s : ℝ) : 0 < _root_.deriv (fun s => s + ε) s := by
    rw [deriv_add_const, deriv_id'']
    exact one_pos
  have h2 := hu.eqOn_of_isCoveredAt (F := F) (F' := F'.cylinder)
    (f := fun p => e (a (p.1 + ε, p.2))) (g := fun p => c (τ p.1, p.2))
    (U := fun p => U (a (p.1 + ε, p.2))) (R := fun p => (r p.2).symm) (hJ.preimage continuous_fst)
    (fun p hp => ?_) (fun p hp => ?_) fun p hp hy => h _ hp _ hy
  · exact ⟨fun s hs y => h2.1 (show (s, y) ∈ Prod.fst ⁻¹' J from hs), h2.2⟩
  · have h3 := MetricBundle.AgreesAt.comp (f := a) (w := p) (a := fun p : ℝ × Y => (p.1 + ε, p.2))
      (ha.agreesAt (haJ _ hp _)) (F'.agreesAt_time (contDiff_id.add contDiff_const) h1 p)
    exact (he _).trans h3.isCoveredAt rfl
  · have h3 : F'.cylinder.IsCoveredAt F₁.cylinder (Prod.map id id) (fun p => (r p.2).symm) p :=
      (hr.symm.isCoveredAt (MetricBundle.AgreesAlong.refl F').isPositive (mem_univ p.2)).prodMap p.1
    exact (MetricBundle.AgreesAt.comp (f := c) (a := fun p => (τ p.1, p.2))
      (hc.agreesAt (hcJ _ hp _)) (F₁.agreesAt_time hτ hd p)).comp_isCoveredAt h3

end FurtherProofs.Orbifold
