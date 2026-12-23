/-
The bundles over the two halves of a join.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Join.InverseCrossing
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Halves

/-!
# Bundles over the halves of a join

A bundle over a join which comes from the cylinder and from the ring is restricted to the two halves
of the join.  These are standard cobordisms, and the bundles over them come from their parts.

## Main results

* `FurtherProofs.Orbifold.Join.IsJoin.exists_bundle_early`,
  `FurtherProofs.Orbifold.Join.IsJoin.exists_bundle_late`: by any clock.
* `FurtherProofs.Orbifold.Join.IsJoin.exists_earlyBundle`,
  `FurtherProofs.Orbifold.Join.IsJoin.exists_lateBundle`: by a clock which is given far out.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

open MetricBundle (AgreesAt AgreesAlong)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Y Y' : Type*}
  [TopologicalSpace Y] [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y'] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type*} [TopologicalSpace S]
  [OrbifoldSpace I' S] {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  [FiniteDimensional ℝ E₄] {H₄ : Type*} [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄}
  [I₄.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I₄ N] {Z : Type*}
  [TopologicalSpace Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod I) Z] {n : ℕ}
  {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)} {TS : MetricFrame I' S n}
  {TN : MetricFrame I₄ N (n + 2)} {TZ : MetricFrame (𝓘(ℝ, ℝ).prod I) Z (n + 2)}
  {G : QuaternionBundle TS} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F₀ : QuaternionBundle TZ} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ} {k : OpenPartialHomeomorph (ℝ × ℝ × S) N}

/-- A bundle over a join is restricted to a part of it. -/
private theorem IsJoin.exists_bundle (h : IsJoin u i r t)
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) {e : OpenPartialHomeomorph N Z}
    (he : e.source = univ) (heT : TN.IsPositive TZ e) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hd : ∀ s, 0 < deriv τ s) {j : OpenPartialHomeomorph (ℝ × Y') N} {ρ : Y' → Y}
    (hρ : ∀ q ∈ j.source, (∀ b s, u b (0, s) ≠ ρ q.2) ∧ F'.AgreesAt F.toMetricBundle ρ q.2)
    (hej : ∀ q ∈ j.source, e (j q) = i (τ q.1, ρ q.2)) {L : ℂ → ℂ}
    (hL : ∀ w, L w ≠ 0 ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L w ∧ 0 < (fderiv ℝ L w).det)
    (hek : ∀ p, e (k p) = r (planeMap L p)) :
    ∃ (T₄ : MetricFrame I₄ N (n + 2)) (F₄ : QuaternionBundle T₄),
      T₄.IsIdentification TN (.refl N) ∧ F₄.AgreesAlong F₀.toMetricBundle e ∧
      F'.cylinder.AgreesAlong F₄.toMetricBundle j ∧
      G.cylinder.cylinder.AgreesAlong F₄.toMetricBundle k := by
  obtain ⟨T₄, F₄, hT₄, h4⟩ := F₀.exists_carried heT.symm he
  obtain ⟨σ, hσ, rfl, -, hσ'⟩ := exists_openPartialHomeomorph_of_deriv_pos hτ hd
  have hes (x : N) : x ∈ e.source := he.ge trivial
  refine ⟨T₄, F₄, hT₄, h4.symm, .of_forall fun q hq => ?_, .of_forall fun p hp => ?_⟩
  · obtain ⟨h1, a, ha, h2, h3⟩ := hρ q hq
    have h5 : (σ.prod a) q ∈ i.source := by
      rw [h.source_left]
      rintro ⟨-, b, s, hs⟩
      exact h1 b s (hs.trans h2.eq_of_nhds)
    have h6 : i ((σ.prod a) q) ∈ e.target := by
      refine (congrArg (· ∈ e.target) ?_).mp (e.map_source (hes (j q)))
      exact (hej q hq).trans (congrArg (fun y => i (σ q.1, y)) h2.eq_of_nhds.symm)
    have h7 := (h3.prod (τ := σ) hτ.contDiffOn hσ' fun s _ => hd s).agreesAt
      (show q ∈ (σ.prod a).source from ⟨hσ ▸ mem_univ _, ha⟩)
    refine (AgreesAt.comp (f := e.symm) (a := i ∘ σ.prod a) (h4.agreesAt h6)
      (AgreesAt.comp (f := i) (a := σ.prod a) (hi.agreesAt h5) h7)).congr ?_
    filter_upwards [j.open_source.mem_nhds hq, continuous_snd.continuousAt.eventually h2]
      with z hz hz'
    have h8 : i ((σ.prod a) z) = e (j z) :=
      (congrArg (fun y => i (σ z.1, y)) hz').trans (hej z hz).symm
    exact ((congrArg e.symm h8).trans (e.left_inv (hes _))).symm
  · have h5 : planeMap L p ∈ r.source := h.source_right.ge (hL _).1
    have h6 : r (planeMap L p) ∈ e.target := hek p ▸ e.map_source (hes _)
    refine (AgreesAt.comp (f := e.symm) (a := r ∘ planeMap L) (h4.agreesAt h6)
      (AgreesAt.comp (f := r) (a := planeMap L) (hr.agreesAt h5)
        (G.toMetricBundle.agreesAt_planeMap (hL _).2.1 (hL _).2.2))).congr (.of_forall fun z => ?_)
    exact ((congrArg e.symm (hek z).symm).trans (e.left_inv (hes _))).symm

variable [Nonempty S]

/-- **The bundle over the half at negative times**, by any clock `τ`. -/
theorem IsJoin.exists_bundle_early (h : IsJoin u i r t) (hu : IsPair u)
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r)
    {j : OpenPartialHomeomorph (ℝ × Y) N} (hN : IsCobordism u j k) (hj : T.cylinder.IsPositive TN j)
    (hk : TS.cylinder.cylinder.IsPositive TN k) {τ : ℝ → ℝ} (hτ : IsClock τ) :
    ∃ (e : OpenPartialHomeomorph N Z) (T₄ : MetricFrame I₄ N (n + 2)) (F₄ : QuaternionBundle T₄),
      e.source = univ ∧ e.target = {z | t z < 0} ∧ (∀ q ∈ j.source, e (j q) = i (τ q.1, q.2)) ∧
      T₄.IsIdentification TN (.refl N) ∧ F₄.AgreesAlong F₀.toMetricBundle e ∧
      F.cylinder.AgreesAlong F₄.toMetricBundle j ∧
      G.cylinder.cylinder.AgreesAlong F₄.toMetricBundle k := by
  obtain ⟨e, he, het, heT, hej, L, hL, hek⟩ :=
    h.exists_early hu hi.isPositive hr.isPositive hN hj hk hτ
  obtain ⟨T₄, F₄, h2⟩ := h.exists_bundle hi hr he heT hτ.contDiff hτ.deriv_pos (ρ := id)
    (fun q hq => ⟨hN.source_left.le hq, (AgreesAlong.refl F.toMetricBundle).agreesAt trivial⟩)
      hej hL hek
  exact ⟨e, T₄, F₄, he, het, hej, h2⟩

/-- **The bundle over the half at positive times**, by any clock `τ`. -/
theorem IsJoin.exists_bundle_late (h : IsJoin u i r t)
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) (hΨ : IsCrossing G F F' u v Ψ)
    {j : OpenPartialHomeomorph (ℝ × Y') N} (hN : IsCobordism v j k)
    (hj : T'.cylinder.IsPositive TN j) (hk : TS.cylinder.cylinder.IsPositive TN k) {τ : ℝ → ℝ}
    (hτ : IsClock τ) :
    ∃ (e : OpenPartialHomeomorph N Z) (T₄ : MetricFrame I₄ N (n + 2)) (F₄ : QuaternionBundle T₄),
      e.source = univ ∧ e.target = {z | 0 < t z} ∧
      (∀ q ∈ j.source, e (j q) = i (-τ (-q.1), Ψ.symm q.2)) ∧ T₄.IsIdentification TN (.refl N) ∧
      F₄.AgreesAlong F₀.toMetricBundle e ∧ F'.cylinder.AgreesAlong F₄.toMetricBundle j ∧
      G.cylinder.cylinder.AgreesAlong F₄.toMetricBundle k := by
  have hΨ' : IsFrameCrossing TS T T' u v Ψ :=
    { isPair := hΨ.isPair
      isPair' := hΨ.isPair'
      apply_of_nonpos := hΨ.apply_of_nonpos
      apply_of_pos := hΨ.apply_of_pos
      isPositive := fun b => (hΨ.agreesAlong b).isPositive
      isPositive' := fun b => (hΨ.agreesAlong' b).isPositive
      exists_isPositive := fun y hy =>
        (hΨ.agreesAt y hy).imp fun _ h2 => ⟨h2.1, h2.2.1, h2.2.2.isPositive⟩ }
  obtain ⟨e, he, het, heT, hej, L, hL, hek⟩ :=
    h.exists_late hi.isPositive hr.isPositive hΨ' hN hj hk hτ
  have h3 (q : ℝ × Y') (hq : q ∈ j.source) (b : Bool) (s : S) : u b (0, s) ≠ Ψ.symm q.2 := fun hs =>
    hN.source_left.le hq b s
      ((hΨ.apply_of_nonpos b 0 s le_rfl).symm.trans (Ψ.eq_symm_apply.1 hs))
  obtain ⟨T₄, F₄, h4⟩ := h.exists_bundle hi hr he heT hτ.neg.1 hτ.neg.2.1
    (fun q hq => ⟨h3 q hq, hΨ.symm.agreesAt _ (hN.source_left.le hq)⟩) hej hL hek
  exact ⟨e, T₄, F₄, he, het, hej, h4⟩

/-- **The bundle over the half at negative times.** -/
theorem IsJoin.exists_earlyBundle (h : IsJoin u i r t) (hu : IsPair u)
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r)
    {j : OpenPartialHomeomorph (ℝ × Y) N} (hN : IsCobordism u j k) (hj : T.cylinder.IsPositive TN j)
    (hk : TS.cylinder.cylinder.IsPositive TN k) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ (e : OpenPartialHomeomorph N Z) (τ : ℝ → ℝ) (T₄ : MetricFrame I₄ N (n + 2))
      (F₄ : QuaternionBundle T₄), IsClock τ ∧ (∀ s ≤ 0, τ s = s - 1) ∧
      (∀ s, 1 + δ ≤ s → τ s = -(1 + (s - δ))⁻¹) ∧
      e.source = univ ∧ e.target = {z | t z < 0} ∧ (∀ q ∈ j.source, e (j q) = i (τ q.1, q.2)) ∧
      T₄.IsIdentification TN (.refl N) ∧ F₄.AgreesAlong F₀.toMetricBundle e ∧
      F.cylinder.AgreesAlong F₄.toMetricBundle j ∧
      G.cylinder.cylinder.AgreesAlong F₄.toMetricBundle k := by
  obtain ⟨τ, hτ, h0, h1⟩ := exists_isClock (r := 1 + δ) (by linarith)
  obtain ⟨e, T₄, F₄, h2⟩ := h.exists_bundle_early hu hi hr hN hj hk hτ
  exact ⟨e, τ, T₄, F₄, hτ, h0, fun s hs => (h1 s hs).trans (by ring_nf), h2⟩

/-- **The bundle over the half at positive times.** -/
theorem IsJoin.exists_lateBundle (h : IsJoin u i r t)
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) (hΨ : IsCrossing G F F' u v Ψ)
    {j : OpenPartialHomeomorph (ℝ × Y') N} (hN : IsCobordism v j k)
    (hj : T'.cylinder.IsPositive TN j) (hk : TS.cylinder.cylinder.IsPositive TN k) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ∃ (e : OpenPartialHomeomorph N Z) (τ : ℝ → ℝ) (T₄ : MetricFrame I₄ N (n + 2))
      (F₄ : QuaternionBundle T₄), IsClock (fun s => -τ (-s)) ∧ (∀ s, 0 ≤ s → τ s = s + 1) ∧
      (∀ s ≤ -1 - δ, τ s = (1 - (s + δ))⁻¹) ∧
      e.source = univ ∧ e.target = {z | 0 < t z} ∧
      (∀ q ∈ j.source, e (j q) = i (τ q.1, Ψ.symm q.2)) ∧ T₄.IsIdentification TN (.refl N) ∧
      F₄.AgreesAlong F₀.toMetricBundle e ∧ F'.cylinder.AgreesAlong F₄.toMetricBundle j ∧
      G.cylinder.cylinder.AgreesAlong F₄.toMetricBundle k := by
  obtain ⟨τ, hτ, h0, h1⟩ := exists_isClock (r := 1 + δ) (by linarith)
  obtain ⟨e, T₄, F₄, h2⟩ := h.exists_bundle_late hi hr hΨ hN hj hk hτ
  refine ⟨e, fun s => -τ (-s), T₄, F₄, ?_, fun s hs => ?_, fun s hs => ?_, h2⟩
  · simpa using hτ
  · beta_reduce
    rw [h0 _ (neg_nonpos.2 hs)]
    ring
  · beta_reduce
    rw [h1 _ (by linarith), neg_neg]
    ring_nf

end FurtherProofs.Orbifold.Join
