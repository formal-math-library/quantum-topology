/-
Perturbations of slices on necks are smooth maps from pairs of class `L²_2` to values of class
`L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutSecondJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckHessian
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceCondition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SecondOrder.NeckCutoff
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CylinderMap
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Perturbations on necks

A tame perturbation of the slices acts on a neck, with a weight.  Near a pair which is constant far
out on the neck its values are smooth functions of pairs of class `L²_2`.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.exists_contDiff`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs

namespace InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {δ c : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {G : MetricBundle T W} {G' : MetricBundle T' W}

/-- **A smooth map over a manifold**, carried to another one by cut-offs. -/
private theorem exists_contDiff_cut (h : T'.IsSharedCutoff T j δ χ χ') (hc : T'.HasHessianBound χ c)
    (hF : F'.IsIdentification F j) {δ₂ : ℝ} {φ : N → ℝ} {φ' : M → ℝ}
    (h₂ : T'.IsSharedCutoff T j δ₂ φ φ') (hG : G'.IsIdentification G j) (B : ℝ)
    {Q : F'.secondJets → G'.jets} (hQ : ContDiff ℝ ∞ Q) {f : (N → V) → N → W}
    (hf : ∀ (J : F'.secondJets) v, F'.IsSecondJet J.1 v → G'.jetValue (Q J) =ᵐ[T'.volume] f v) :
    ∃ Q' : F.secondJets → G.jets, ContDiff ℝ ∞ Q' ∧ ∀ (J : F.secondJets) w, F.IsSecondJet J.1 w →
      G.jetValue (Q' J) =ᵐ[T.volume] j.target.indicator fun x =>
        (B * φ (j.symm x)) • f (fun p => χ p • w (j p)) (j.symm x) := by
  set A := B • h₂.symm.cutJets hG.symm
  refine ⟨fun J => A (Q (h.cutSecondJets (h.symm.hasHessianBound hc) hF J)),
    A.contDiff.comp (hQ.comp (h.cutSecondJets _ hF).contDiff), fun J w hJ => ?_⟩
  set K := h.cutSecondJets (h.symm.hasHessianBound hc) hF J
  have hK := hf K _ (h.isSecondJet_cutSecondJets (h.symm.hasHessianBound hc) hF hJ)
  have h1 : G.jetValue (A (Q K)) = B • h₂.symm.cutLp W (G'.jetValue (Q K)) :=
    (map_smul G.jetValue B _).trans (congrArg (B • ·) (h₂.symm.jetValue_cutJets hG.symm _))
  filter_upwards [Lp.coeFn_smul B (h₂.symm.cutLp W (G'.jetValue (Q K))),
    h₂.symm.coeFn_cutLp (G'.jetValue (Q K)), hG.symm.toIsIdentification.ae_comp hK]
    with x hx hx' hxK
  rw [h1, hx, Pi.smul_apply, hx', smul_smul]
  by_cases hxt : x ∈ j.target
  · rw [indicator_of_mem hxt, hxK hxt, ← h₂.apply_eq _ (j.map_target hxt), j.right_inv hxt]
  · rw [indicator_of_notMem hxt, h₂.symm.eq_zero hxt, mul_zero, zero_smul]

end InstantonKnot

namespace MonopoleKnot.SpincBundle.NeckTerm

open InstantonKnot InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (N : S.NeckTerm)
  {v : M → PairSpace}

/-- The weight is a multiple of a cut-off. -/
theorem exists_isSharedCutoff_weight (h₁ : EventuallyConst N.weight atTop)
    (h₂ : EventuallyConst N.weight atBot) : ∃ B : ℝ, B ≠ 0 ∧ ∃ c β,
      N.datum.metric.cylinder.IsSharedCutoff T N.map c
        (fun p : ℝ × N.datum.Slice => B⁻¹ * N.weight p.1) β := by
  obtain ⟨B, hB⟩ := exists_iteratedDeriv_le N.contDiff_weight h₁ h₂ 0
  have h0 : 0 < |B| + 1 := by positivity
  have h3 : tsupport (fun t => (|B| + 1)⁻¹ * N.weight t) = tsupport N.weight := by
    refine congrArg closure (Function.support_const_smul_of_ne_zero (|B| + 1)⁻¹ N.weight ?_)
    exact inv_ne_zero h0.ne'
  obtain ⟨c, β, h, -⟩ := N.exists_isSharedCutoff_of_eventuallyConst
    (φ := fun t => (|B| + 1)⁻¹ * N.weight t) (contDiff_const.mul N.contDiff_weight) (fun t => by
      have h4 := hB t
      rw [iteratedDeriv_zero] at h4
      rw [abs_mul, abs_inv, abs_of_pos h0]
      exact inv_mul_le_one_of_le₀ (h4.trans ((le_abs_self B).trans
          (le_add_of_nonneg_right zero_le_one))) h0.le)
    (h3 ▸ N.tsupport_weight_subset) (h3 ▸ N.isClosed_image) (h₁.comp _) (h₂.comp _)
  exact ⟨_, h0.ne', c, β, h⟩

/-- The slices of a pair that is cut off. -/
theorem slices_cut (χ : ℝ → ℝ) (w : M → PairSpace) (t : ℝ) :
    (N.datum.pathEquiv.symm fun p => χ p.1 • w (N.map p)).2 t = χ t • N.slice w t :=
  (SliceDatum.slices_congr (v := fun p => χ p.1 • w (N.map p))
    (v' := χ t • fun p => w (N.map p)) fun _ => rfl).trans
    (congrFun (congrArg Prod.snd (map_smul N.datum.pathLinear.symm (χ t) _)) t)

/-- Where the cut-off is one the perturbation is that on the cylinder. -/
private theorem pathEquiv_apply {χ : ℝ → ℝ} {p : ℝ × N.datum.Slice} (hp : χ p.1 = 1)
    (v w : M → PairSpace) : N.datum.pathEquiv (0, fun t => N.datum.perturbation (χ t • N.slice v t +
      (N.datum.pathEquiv.symm fun p => χ p.1 • w (N.map p)).2 t) -
        N.datum.perturbation (χ t • N.slice v t)) p =
      N.datum.pathEquiv (0, fun t => N.datum.perturbation (N.slice (v + w) t)) p -
        N.datum.pathEquiv (0, fun t => N.datum.perturbation (N.slice v t)) p := by
  refine Eq.trans ?_ (congrFun (map_sub (N.datum.pathLinear.toLinearMap ∘ₗ .inr ℝ _ _)
    (fun t => N.datum.perturbation (N.slice (v + w) t))
      fun t => N.datum.perturbation (N.slice v t)) p)
  refine congrArg (fun z => N.datum.pathEquiv (0, fun _ => z) p) ?_
  have h : N.slice (v + w) p.1 = N.slice v p.1 + N.slice w p.1 :=
    congrFun (congrArg Prod.snd (map_add N.datum.pathLinear.symm _ _)) p.1
  rw [slices_cut, hp, one_smul, one_smul, ← h]
  rfl

/-- The perturbation on the neck is that on the cylinder. -/
private theorem indicator_eq {χ : ℝ → ℝ} (hχ : ∀ t ∈ tsupport N.weight, χ t = 1) {B : ℝ}
    (hB : B ≠ 0) (v w : M → PairSpace) (x : M) :
    N.map.target.indicator (fun x => (B * (B⁻¹ * N.weight (N.map.symm x).1)) • N.datum.pathEquiv
      (0, fun t => N.datum.perturbation (χ t • N.slice v t +
        (N.datum.pathEquiv.symm fun p => χ p.1 • w (N.map p)).2 t) -
          N.datum.perturbation (χ t • N.slice v t)) (N.map.symm x)) x =
      N.term N.weight (v + w) x - N.term N.weight v x := by
  rw [Neck.term, Neck.term]
  by_cases hx : x ∈ N.map.target
  · rw [indicator_of_mem hx, if_pos hx, if_pos hx, mul_inv_cancel_left₀ hB]
    by_cases h : N.weight (N.map.symm x).1 = 0
    · rw [h, zero_smul, zero_smul, zero_smul, sub_zero]
    · rw [N.pathEquiv_apply (hχ _ (subset_tsupport _ h)), smul_sub]
  · rw [indicator_of_notMem hx, if_neg hx, if_neg hx, sub_zero]

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The perturbation on a neck** is a smooth map. -/
theorem exists_contDiff (hv : S.pairs.IsSmooth v) (h : N.IsConstantFarOut v) :
    ∃ Q : S.pairs.secondJets → S.targets.jets, ContDiff ℝ ∞ Q ∧
      ∀ (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w →
        S.targets.jetValue (Q J) =ᵐ[T.volume] fun x =>
          N.term N.weight (v + w) x - N.term N.weight v x := by
  by_contra h0
  obtain ⟨χ, hχ, h1, h2, h3, h4, h5⟩ := h.exists_cutoff
  obtain ⟨⟨hw₁, hχ₁, hb₁⟩, hw₂, hχ₂, hb₂⟩ := And.intro (h5 atTop (by simp)) (h5 atBot (by simp))
  obtain ⟨c, χ', hs, hc⟩ := N.exists_isSharedCutoff_of_eventuallyConst hχ h1 h3 h4 hχ₁ hχ₂
  obtain ⟨B, hB, c', β, hβ⟩ := N.exists_isSharedCutoff_weight hw₁ hw₂
  have hb : IsSmoothFamily fun t => χ t • N.slice v t := by
    have h6 := SliceDatum.isSmoothFamily_slices (hs.isSmooth_smul_comp N.isIdentification_pairs hv)
    rwa [funext (N.slices_cut χ v)] at h6
  have hF : N.datum.spinc.targets.IsIdentification S.targets N.map :=
    N.isIdentification_plus.toIsIdentification.trivial.values.prod N.isIdentification_minus
  obtain ⟨Q, hQ, hQ'⟩ := N.datum.exists_contDiff_cylinder N.datum.isTame hb hb₁ hb₂
  exact h0 ((exists_contDiff_cut hs hc N.isIdentification_pairs hβ hF B hQ hQ').imp fun Q' h =>
    ⟨h.1, fun J w hJ => (h.2 J w hJ).trans (ae_of_all _ (N.indicator_eq h2 hB v w))⟩)

end MonopoleKnot.SpincBundle.NeckTerm

end FurtherProofs
