/-
Countably many fields are near all monopoles on a four-manifold with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Centre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Convergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Decaying
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.LimitTransforms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.EndEquation

/-!
# Base fields

On a four-manifold with cylindrical ends every monopole is asymptotic to monopoles on the slices.
These have countably many gauge transforms, up to gauge transformations of the four-manifold.  So
countably many fields, which are constant far out, are near all solutions of the perturbed
equations, up to pairs which decay exponentially.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_countable_isConstantAfter`.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

namespace SpincBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

variable {κ : Type*} [Finite κ] {e : κ → S.End} {τ : M → ℝ}
  (he : IsEndSystem τ fun k => (e k).toMetricEnd) (hD : ∀ k, (e k).datum.IsRegular)
  (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
include he hD

/-- **Countably many fields** which are constant far out are near all solutions of the equations
with limits, up to gauge transformations and pairs which decay exponentially. -/
theorem exists_countable_isConstantAfter : ∃ V : Set (M → PairSpace), V.Countable ∧
    (∀ v ∈ V, S.pairs.IsSmooth v ∧ ∃ (a : ∀ k, (e k).datum.CriticalClass) (R : ℝ),
      ∀ k, (e k).IsConstantAfter v (a k) R) ∧
    ∀ P : S.Family Λ, P.HasEnds e → ∀ l u, S.pairs.IsSmooth u → ∀ a, u ∈ withLimits e a →
      (P.problem fun _ _ => (0 : ℝ)).equation (l, u) = 0 →
        ∃ v ∈ V, ∃ w, IsGaugeEquivalent T u (v + w) ∧ P.IsCentre (v + w) ∧
          (∃ J : S.pairs.secondJets, S.pairs.IsSecondJet J.1 w) ∧
          (∀ δ : ℝ, 0 < δ → ∃ R, ∀ k t y, R < (e k).sign * t → ‖w ((e k).map (t, y))‖ ≤ δ) ∧
          ∀ k, ∃ x, (e k).datum.IsGenerator x ∧
            ∃ r, ∃ δ > 0, (e k).IsAsymptotic (v + w) x r δ := by
  choose R hRc hRm hR using fun k => (hD k).exists_countable_isGenerator
  have h1 (x : ∀ k, MonopoleFloer.Field (e k).datum.Slice) : ∃ (v : M → PairSpace) (r : ℝ),
      (∀ k, x k ∈ R k) → S.pairs.IsSmooth v ∧
        ∀ k t, r < (e k).sign * t → (e k).time v t = 0 ∧ (e k).slice v t = x k := by
    by_cases hx : ∀ k, x k ∈ R k
    · obtain ⟨v, r, hv⟩ := exists_isSmooth_eq he fun k => (hRm k _ (hx k)).smooth
      exact ⟨v, r, fun _ => hv⟩
    · exact ⟨0, 0, fun h => absurd h hx⟩
  choose F r hF using h1
  have hc (x : ∀ k, MonopoleFloer.Field (e k).datum.Slice) (hx : ∀ k, x k ∈ R k) :
      ∃ a : ∀ k, (e k).datum.CriticalClass, ∀ k, (e k).IsConstantAfter (F x) (a k) (r x) := by
    choose a ha using fun k => (hRm k _ (hx k)).exists_isRepresentedBy
    exact ⟨a, fun k => ⟨x k, ha k, (hF x hx).2 k⟩⟩
  refine ⟨F '' {x | ∀ k, x k ∈ R k}, (countable_pi hRc).image F, ?_,
    fun P hP l u hu a hua heq => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hF x hx).1, (hc x hx).imp fun a ha => ⟨_, ha⟩⟩
  obtain ⟨R', -, hR'⟩ := hP.isAdapted.exists_equation_eq he
  obtain ⟨w, hw, s, δ, hδ, h2⟩ := exists_isAsymptotic_of_mem_withLimits he hD hu hua (R := R')
    fun k t y ht => by
      have h3 := hR' k l u ((e k).sign * t) y hu ht
      simp only [← mul_assoc, (e k).sign_mul_self, one_mul] at h3
      exact h3.symm.trans (congrFun heq _)
  choose x hx hxw using h2
  choose f hf hfR using fun k => hR k (x k) (hx k).isGenerator
  obtain ⟨ξ, hξ, hξf⟩ := exists_contMDiff_eq he hf
  have hexp : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => Complex.exp (ξ y * Complex.I) := hexp.comp_contMDiff hξ
  have hg1 (y : M) : ‖Complex.exp (ξ y * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hws : S.pairs.IsSmooth w := by
    obtain ⟨g, hg, hg1, rfl⟩ := hw
    exact isSmooth_gauge hu hg hg1
  have hgw : IsGaugeEquivalent T w _ := ⟨_, hg, hg1, rfl⟩
  have h3 (k : κ) := (hxw k).gauge hws (hx k).isMonopole.smooth hg (k := fun y =>
    Complex.exp (f k y * Complex.I)) ⟨hexp.comp_contMDiff (hf k), fun y =>
      Complex.norm_exp_ofReal_mul_I _⟩ fun t y ht => by rw [hξf k t y ht]
  set w' := gauge T (fun y => Complex.exp (ξ y * Complex.I)) w
  set x' : ∀ k, MonopoleFloer.Field (e k).datum.Slice := fun k => _
  refine ⟨F x', ⟨x', hfR, rfl⟩, w' - F x', ?_⟩
  have hws' : S.pairs.IsSmooth w' := isSmooth_gauge hws hg hg1
  obtain ⟨hv, hvr⟩ := hF x' hfR
  have h4 : ∀ k, ∃ r, ∃ δ > 0, (e k).IsAsymptotic (w' - F x') 0 r δ := fun k =>
    ⟨_, δ, hδ, End.IsAsymptotic.sub_of_eq (u := F x') (by rw [add_sub_cancel]; exact h3 k) (hvr k)⟩
  have h5 := exists_isSecondJet_of_isAsymptotic he (hws'.sub hv) h4
  have h6 (k : κ) := hRm k _ (hfR k)
  rw [add_sub_cancel]
  refine ⟨(equivalence_isGaugeEquivalent T).trans hw hgw, ⟨hws', fun m =>
    exists_orderSize_le_of_isAsymptotic he hws' (fun k => (h6 k).smooth)
      (fun k => ⟨_, δ, hδ, h3 k⟩) m, F x', hv, ?_, h5⟩, h5, fun η hη => ?_, fun k =>
        ⟨_, h6 k, _, δ, hδ, h3 k⟩⟩
  · obtain ⟨a, ha⟩ := hc x' hfR
    exact hP.isConstantFarOut ha
  · obtain ⟨ε, hε, h7⟩ := exists_orderSize_le_exp he (hws'.sub hv) h4
    obtain ⟨A, hA⟩ := h7 0
    have h8 : Tendsto (fun s => A * Real.exp (-ε * s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hε))).const_mul (A : ℝ)
    obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (h8.eventually_le_const hη)
    refine ⟨max r₀ 0, fun k t y ht => ?_⟩
    obtain ⟨ht, ht0⟩ := max_lt_iff.1 ht
    have h9 := hA ((e k).map (t, y))
    have h10 : τ ((e k).map (t, y)) = (e k).sign * t :=
      he.apply_map k _ (((e k).toMetricEnd.mem_source_map _).2 ht0)
    rw [h10, MetricBundle.orderSize_zero, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h9
    exact h9.trans (hr₀ _ ht.le)

end SpincBundle

end FurtherProofs.MonopoleKnot
