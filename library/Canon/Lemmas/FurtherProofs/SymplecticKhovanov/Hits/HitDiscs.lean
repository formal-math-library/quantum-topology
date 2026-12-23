/-
The discs with a small pole near a hit.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.HitResidue

/-!
# The discs with a small pole near a hit

Near a disc that meets the zeros of the first coordinate of a blow-down there is, for each small
residue, one disc with one pole that satisfies the conditions of the hit.  When the residue tends to
zero these discs converge off the hit.

## Main results

* `SeidelSmith.BlowDown.IsHitChart.eq_of_isPoleChange`: the solution determines the disc.
* `SeidelSmith.BlowDown.IsHitChart.tendstoOff`: the convergence.
* `SeidelSmith.BlowDown.IsHit.exists_discs`: the discs.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsSectionOf linearisation stripMap chartLead)

noncomputable section

namespace SeidelSmith.BlowDown

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X} {c : ℝ × ℝ} {r : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections d p}
  {v : C(closedBall (0 : ℂ) 1, X)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near the point the disc with a pole is given by the inverse of the blow-down. -/
theorem IsHitChart.stripForm_eq_inverse (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) {s : ℂ}
    {ζ : ℝ × ℝ → Fin d → ℂ} (hζ : ∀ q, ζ q ∈ ball (0 : Fin d → ℂ) ρ) {u : ℝ × ℝ → X}
    (hu : B.IsPoleChange Θ c r (poleCut c r) s (fun q => Φ (q, ζ q)) u) {q : ℝ × ℝ}
    (hq : StripRep.distFrom c q ≤ 3 * r) :
    u q = B.inverse (B.toFun (Φ (q, ζ q)) + (poleCut c r q * s) • B.vector) := by
  have h1 := hu.toFun_eq q hq
  rw [← h1]
  exact (B.inverse_toFun _ (hu.mem_source q hq) (h1 ▸ h.ne_zero_or hq (hζ q) hu.ne_zero)).symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **A disc with a small pole near a hit** is determined by the solution of the equation. -/
theorem IsHitChart.eq_of_isPoleChange (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) {s : ℂ}
    {ζ : ℝ × ℝ → Fin d → ℂ} (hζ : ∀ q, ζ q ∈ ball (0 : Fin d → ℂ) ρ)
    {u u' : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u)
    (hu' : IsWhitneyDisk Tα Tβ x y u')
    (h1 : B.IsPoleChange Θ c r (poleCut c r) s (fun q => Φ (q, ζ q)) (stripForm u))
    (h2 : B.IsPoleChange Θ c r (poleCut c r) s (fun q => Φ (q, ζ q)) (stripForm u')) : u = u' := by
  have hval : ∀ (w : C(closedBall (0 : ℂ) 1, X)) (p : ℝ × I),
      w (StripPath.stripPoint p) = stripForm w ((p.2 : ℝ), p.1) := fun w p =>
    StripPath.stripArc_eq_stripForm w _ _
  refine ContinuousMap.ext fun z => ?_
  rcases StripPath.eq_or_mem_range z with rfl | rfl | ⟨p, rfl⟩
  · exact (hu.1 _ rfl).trans (hu'.1 _ rfl).symm
  · exact (hu.2.1 _ rfl).trans (hu'.2.1 _ rfl).symm
  · rw [hval, hval]
    rcases le_total (2 * r) (StripRep.distFrom c ((p.2 : ℝ), p.1)) with h3 | h3
    · exact (h1.eq_outside _ ⟨p.2.2, mem_univ _⟩ h3).trans
        (h2.eq_outside _ ⟨p.2.2, mem_univ _⟩ h3).symm
    · have h4 : StripRep.distFrom c ((p.2 : ℝ), p.1) ≤ 3 * r := by linarith [h.pos]
      exact (h.stripForm_eq_inverse hζ h1 h4).trans (h.stripForm_eq_inverse hζ h2 h4).symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The discs with smaller and smaller poles** converge off the hit. -/
theorem IsHitChart.tendstoOff (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hv : IsDiscBetween Tα Tβ J x y v) (hξ : IsSectionOf Φ ρ ξ v)
    (hzero : ∀ q, StripRep.distFrom c q ≤ 3 * r → (B.fst (B.toFun (stripForm v q)) = 0 ↔ q = c))
    {b : ℕ → ℂ × StripSections d p} (hb : Tendsto b atTop (𝓝 (0, ξ)))
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} (hu : ∀ᶠ n in atTop, IsDiscBetween Tα Tβ J x y (u n) ∧
      B.IsPoleChange Θ c r (poleCut c r) (b n).1 (fun q => Φ (q, CR.rep (b n).2 q))
        (stripForm (u n))) {t : ℝ × I} (hc : ((t.2 : ℝ), t.1) = c) :
    TendstoOff u v (StripPath.stripPoint t) := by
  have hr := h.pos
  have hdom := (TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen (univ : Set ℂ))
    ρ).mem_nhds (show ((0 : ℂ), ξ) ∈ TR.stripDomain univ ρ from ⟨mem_univ _, hξ.1⟩)
  have hdisc : ∀ᶠ n in atTop, ∃ w : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y w ∧
      IsSectionOf Φ ρ (b n).2 w := by
    filter_upwards [hb.eventually hdom] with n hn
    obtain ⟨w, hw, hwf⟩ := GLUB.exists_whitneyDisk_of_isBallSection h.toIsDiscChart hv.left_mem
      hv.right_mem (TR.isBallSection_rep hp hp' hn.2)
    exact ⟨w, hw, hn.2, hwf⟩
  obtain ⟨w, hw⟩ := hdisc.choice
  have hwv : Tendsto w atTop (𝓝 v) := fun S hS => by
    have h1 := ((continuous_snd.tendsto _).comp hb).eventually
      (TR.eventually_forall_disc_mem h.toIsDiscChart hp hp' hv.isWhitneyDisk hξ hS)
    change ∀ᶠ n in atTop, w n ∈ S
    filter_upwards [hw, h1] with n h2 h3 using h3 _ h2.1 h2.2
  refine tendstoOff_of_change hwv (r := 2 * r) (by linarith) ?_ fun S hS hSc hSr T hT hST => ?_
  · filter_upwards [hu, hw] with n h1 h2
    refine ⟨(h1.1.isWhitneyDisk.1 _ rfl).trans (h2.1.1 _ rfl).symm,
      (h1.1.isWhitneyDisk.2.1 _ rfl).trans (h2.1.2.1 _ rfl).symm, fun q hq hqr => ?_⟩
    rw [hc] at hqr
    exact (h1.2.eq_outside q hq hqr).trans (h2.2.2 q hq).symm
  · rw [hc] at hSr
    obtain ⟨g, hg, hgu⟩ := MeanCondition.exists_continuous_eq_stripForm (X := X)
    have hev : ∀ᶠ a : ℂ × C(closedBall (0 : ℂ) 1, X) in 𝓝 (0, v), ∀ q ∈ S,
        B.inverse (B.toFun (g (a.2, q)) + (poleCut c r q * a.1) • B.vector) ∈ T := by
      refine hSc.eventually_forall_of_forall_eventually fun q hq => ?_
      have hq3 : StripRep.distFrom c q ≤ 3 * r := by linarith [(hSr q hq).2]
      have h1 : stripForm v q ∈ B.source := by
        rw [hξ.2 q (hS hq)]
        exact (h.mem_source hq3 (hξ.mem_ball q)).2
      have h2 : B.fst (B.toFun (stripForm v q)) ≠ 0 := fun h0 => (hSr q hq).1
        (hc.symm ▸ (hzero q hq3).1 h0)
      have h3 : IsOpen {y ∈ B.target | B.fst y ≠ 0 ∨ B.snd y ≠ 0} :=
        B.isOpen_target.inter ((isOpen_ne_fun B.fst.continuous continuous_const).union
          (isOpen_ne_fun B.snd.continuous continuous_const))
      have h4 : ContinuousAt (fun z : (ℂ × C(closedBall (0 : ℂ) 1, X)) × (ℝ × ℝ) =>
          B.toFun (g (z.1.2, z.2)) + (poleCut c r z.2 * z.1.1) • B.vector) ((0, v), q) := by
        refine ContinuousAt.add (ContinuousAt.comp (g := B.toFun)
          (f := fun z : (ℂ × C(closedBall (0 : ℂ) 1, X)) × (ℝ × ℝ) => g (z.1.2, z.2)) ?_
            (hg.comp (by fun_prop)).continuousAt) ?_
        · rw [hgu v q (hS hq)]
          exact B.contMDiffOn_toFun.continuousOn.continuousAt (B.isOpen_source.mem_nhds h1)
        · have h5 := (contDiff_poleCut c r).continuous
          fun_prop
      have h5 : B.toFun (g (v, q)) + ((poleCut c r q : ℂ) * 0) • B.vector =
          B.toFun (stripForm v q) := by
        rw [hgu v q (hS hq), mul_zero, zero_smul, add_zero]
      have h6 : ContinuousAt B.inverse (B.toFun (stripForm v q)) :=
        B.contMDiffOn_inverse.continuousOn.continuousAt (h3.mem_nhds ⟨B.mapsTo h1, .inl h2⟩)
      exact (ContinuousAt.comp (g := B.inverse) (h5.symm ▸ h6) h4).eventually (hT.mem_nhds (by
        change B.inverse (B.toFun (g (v, q)) + ((poleCut c r q : ℂ) * 0) • B.vector) ∈ T
        rw [h5, B.inverse_toFun _ h1 (.inl h2)]
        exact hST q hq))
    filter_upwards [hu, hw, (((continuous_fst.tendsto _).comp hb).prodMk_nhds hwv).eventually hev]
      with n h1 h2 h3 q hq
    have h4 := h3 q hq
    rw [hgu _ q (hS hq), h2.2.2 q (hS hq)] at h4
    rwa [h.stripForm_eq_inverse (fun q => h2.2.mem_ball q) h1.2 (by linarith [(hSr q hq).2])]

/-- **The discs with a given residue near a hit**: there is one solution of the equation with the
conditions and the height of the hit, for each small residue. -/
theorem IsHit.exists_discs (h : B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hs : Function.Surjective (linearisation Φ J ξ)) [FiniteDimensional ℝ (linearisation Φ J ξ).ker]
    {a m : StripSections d p → ℂ} (ha : B.IsZeroPlace c r Φ ξ a m) {g : MeanCondition d X k}
    (hg : g.IsDefinedAt (stripForm v)) {θ : MeanCondition d X 1} (hθ : θ.IsDefinedAt (stripForm v))
    (hb : Function.Bijective fun w : (linearisation Φ J ξ).ker =>
      (g.slope (stripForm v) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep w.1 q),
        hitHeight (B.fst ∘ B.toFun) (stripForm v) (Complex.equivRealProdCLM.symm c)
          (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep w.1 q)) +
        θ.slope (stripForm v) (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep w.1 q)) 0)) :
    ∃ (D : ℝ → C(closedBall (0 : ℂ) 1, X)) (b : ℝ → ℂ × StripSections d p),
      Tendsto b (𝓝[>] 0) (𝓝 (0, ξ)) ∧
      (∀ᶠ δ in 𝓝[>] 0, stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) (b δ) = 0 ∧
        hitMap Φ g θ a m (b δ) = ((hitMap Φ g θ a m (0, ξ)).1, (δ : ℂ)) ∧ (b δ).1 ≠ 0 ∧
        IsDiscBetween Tα Tβ J x y (D δ) ∧ B.IsPoleChange Θ c r (poleCut c r) (b δ).1
          (fun q => Φ (q, CR.rep (b δ).2 q)) (stripForm (D δ))) ∧
      ∀ᶠ b' in 𝓝 ((0 : ℂ), ξ), stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) b' = 0 →
        ∀ δ : ℝ, hitMap Φ g θ a m b' = ((hitMap Φ g θ a m (0, ξ)).1, (δ : ℂ)) → b' = b δ := by
  obtain ⟨⟨S, hS, hSz, hSu⟩, -⟩ := h.exists_coordinates hp hp' hT hJ hs ha hg hθ hb
  have h2 : (hitMap Φ g θ a m (0, ξ)).2 = 0 := zero_mul _
  have hz : Tendsto (fun δ : ℝ => ((hitMap Φ g θ a m (0, ξ)).1, (δ : ℂ))) (𝓝[>] 0)
      (𝓝 (hitMap Φ g θ a m (0, ξ))) := by
    have h3 : Tendsto (fun δ : ℝ => ((hitMap Φ g θ a m (0, ξ)).1, (δ : ℂ))) (𝓝 0)
        (𝓝 ((hitMap Φ g θ a m (0, ξ)).1, ((0 : ℝ) : ℂ))) :=
      tendsto_const_nhds.prodMk_nhds (Complex.continuous_ofReal.tendsto 0)
    rw [Complex.ofReal_zero, ← h2] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ δ : ℝ in 𝓝[>] 0, (S ((hitMap Φ g θ a m (0, ξ)).1, (δ : ℂ))).1 ≠ 0 := by
    filter_upwards [hz.eventually hSz, self_mem_nhdsWithin] with δ h3 h4 h5
    have h6 : (S ((hitMap Φ g θ a m (0, ξ)).1, (δ : ℂ))).1 * m _ = δ := congrArg Prod.snd h3.2
    rw [h5, zero_mul] at h6
    exact (mem_Ioi.1 h4).ne (Complex.ofReal_injective h6)
  have hdisc : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ u : C(closedBall (0 : ℂ) 1, X), IsDiscBetween Tα Tβ J x y u ∧
      B.IsPoleChange Θ c r (poleCut c r) (S ((hitMap Φ g θ a m (0, ξ)).1, (δ : ℂ))).1
        (fun q => Φ (q, CR.rep (S ((hitMap Φ g θ a m (0, ξ)).1, (δ : ℂ))).2 q)) (stripForm u) := by
    filter_upwards [hz.eventually hSz, hne, (hS.comp hz).eventually
      (h.eventually_exists_disc hp hp' hT hJ)] with δ h3 h4 h5 using h5 h3.1 h4
  obtain ⟨D, hD⟩ := hdisc.choice
  refine ⟨D, fun δ => S ((hitMap Φ g θ a m (0, ξ)).1, (δ : ℂ)), hS.comp hz, ?_, ?_⟩
  · filter_upwards [hz.eventually hSz, hne, hD] with δ h3 h4 h5 using ⟨h3.1, h3.2, h4, h5.1, h5.2⟩
  · filter_upwards [hSu] with b' h3 h4 δ h5
    rw [← h5, h3 h4]

end SeidelSmith.BlowDown
