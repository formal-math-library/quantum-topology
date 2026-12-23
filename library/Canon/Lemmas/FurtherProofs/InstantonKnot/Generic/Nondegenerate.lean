/-
Critical connections for generic coefficients are non-degenerate.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.CompactClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.ConnectionSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CylinderTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.DetectingFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.NullParameters
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Quotients
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.MarkedUnique

/-!
# Generic coefficients

Let the derivatives of finitely many cylinder functions see the kernel of the extended Hessian at
the critical connections of their combinations.  Then for almost all coefficients all critical
connections are non-degenerate.

## Main results

* `FurtherProofs.InstantonKnot.exists_quotient_eval`: difference quotients of the functions along
  critical connections.
* `FurtherProofs.InstantonKnot.ae_forall_isNondegenerate`: almost all coefficients.
* `FurtherProofs.InstantonKnot.exists_ae_isNondegenerate`: almost all small combinations of
  finitely many functions in a given set.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (IsTransverseCurve)
open FurtherProofs.InstantonKnot.Official (exists_isBundleIso_of_isTransverseCurve)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {U w : Set M} {g : BifoldMetric A}

/-- Where functions see the kernel there are no parallel sections. -/
theorem Detects.hasNoParallel {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (∅ ∪ w))}
    {B : FrameOneForm A} {T : Set (CylinderDatum A U w)} (h : Detects g π L B T) :
    HasNoParallel P B := by
  intro γ hγ hpar
  refine congrArg Prod.fst (h (γ, 0) ⟨hγ, (pairForms P).zero_mem.2⟩ (fun i x hx => ⟨?_, ?_⟩)
    fun D _ => ?_)
  · have h1 (μ : Fin 3) : raised g (0 : FrameOneForm A) i μ = 0 := funext fun y => by simp [raised]
    show -covAdjoint g B 0 i x = 0
    simp [covAdjoint, h1, pderiv]
  · have h1 : covDeriv B γ i x = 0 := funext fun μ => hpar i x hx μ
    show starTwo g (covCurl B 0) i x + π.gradientDeriv g L B 0 i x - covDeriv B γ i x = 0
    rw [h1]
    refine funext fun μ => ?_
    simp [starTwo, covCurl, pderiv, InstantonWeb.Perturbation.gradientDeriv]
  · simp

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {s : Finset (Patch A)} {L : SpinLift P (U \ (∅ ∪ w))} {N : ℕ}
  (D : Fin N → CylinderDatum A U w)

include ho hA

/-- **Difference quotients** of the functions along critical connections, where the functions see
the kernel. -/
theorem exists_quotient_eval (hs : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))
    {c : ℕ → Fin N → ℝ} {c₀ : Fin N → ℝ} (hc : Tendsto c atTop (𝓝 c₀)) {B : ℕ → FrameOneForm A}
    {B₀ : FrameOneForm A} (hB₀ : B₀ ∈ criticalForms g (combination D c₀) L)
    (hdet : Detects g (combination D c₀) L B₀ (range D))
    (hB : ∀ n, B n ∈ criticalForms g (combination D (c n)) L)
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, IsFrameBound s (B n - B₀) ε)
    (hne : ∀ n, c n = c₀ → ∀ τ, P.IsBundleIso P τ → L.IsCompatible L (U \ (∅ ∪ w)) τ →
      Marking.carriedForm τ (B n) ≠ B₀) :
    ∃ (φ : ℕ → ℕ) (τ : ℕ → FrameZeroForm A) (δ : ℕ → ℝ) (K : ℝ) (m : Fin N → ℝ),
      ∃ u ∈ pairForms P, StrictMono φ ∧
      (∀ n, P.IsBundleIso P (τ n) ∧ L.IsCompatible L (U \ (∅ ∪ w)) (τ n)) ∧ (∀ n, 0 < δ n) ∧
      (∀ᶠ n in atTop, IsFrameBound s (Marking.carriedForm (τ n) (B (φ n)) - B₀) (K * δ n)) ∧
      Tendsto (fun n => (δ n)⁻¹ • (c (φ n) - c₀)) atTop (𝓝 m) ∧
      (∀ j, Tendsto (fun n => (δ n)⁻¹ * ((D j).eval L (B (φ n)) - (D j).eval L B₀)) atTop
        (𝓝 (deriv (fun t : ℝ => (D j).eval L (B₀ + t • u.2)) 0))) ∧
      (m = 0 → ∃ j, deriv (fun t : ℝ => (D j).eval L (B₀ + t • u.2)) 0 ≠ 0) ∧
      ∀ i, ∀ x ∈ A.domain i, (extendedHessian g (combination D c₀) L B₀ u).1 i x = 0 ∧
        (extendedHessian g (combination D c₀) L B₀ u).2 i x +
          ∑ j, m j • InstantonWeb.Perturbation.gradient [(1, D j)] g L B₀ i x = 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_isPatchBound s
  have htend : ∀ a ∈ s, ∀ μ, TendstoUniformlyOn (fun n => a.pullForm (B n) μ) (a.pullForm B₀ μ)
      atTop (cube 3 (1 / 2)) := fun a ha μ => Metric.tendstoUniformlyOn_iff.2 fun ε hε => by
    filter_upwards [hlim (ε / (C + 1)) (by positivity)] with n hn x hx
    have h1 := hC _ _ (by positivity) hn a ha x hx μ
    rw [a.pullForm_sub, ← dist_eq_norm, dist_comm] at h1
    refine h1.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨φ, τ, δ, m, b, hφ, hτ, hδ, hδ0, hm, hb, hnear, hmb, hbc, hlin⟩ :=
    exists_quotient_limit g D ho hs hc hB₀ hdet.hasNoParallel hB htend hne
  have hC' (n : ℕ) : P.IsConnection (Marking.carriedForm (τ n) (B (φ n))) :=
    Marking.isConnection_carriedForm (hτ n).1 (hB _).1
  obtain ⟨K, hK0, hK⟩ := exists_isFrameBound s hb
  have hu : ((0, b) : FramePair A) ∈ pairForms P := ⟨(pairForms P).zero_mem.1, hb⟩
  have hext : ∀ i, ∀ x ∈ A.domain i, (extendedHessian g (combination D c₀) L B₀ (0, b)).1 i x = 0 ∧
      (extendedHessian g (combination D c₀) L B₀ (0, b)).2 i x +
        ∑ j, m j • InstantonWeb.Perturbation.gradient [(1, D j)] g L B₀ i x = 0 := fun i x hx => by
    refine ⟨neg_eq_zero.2 (hbc i x hx), funext fun μ => Eq.trans ?_ (hlin i x hx μ)⟩
    simp [extendedHessian, covDeriv, pderiv, Finset.sum_apply]
  refine ⟨φ, τ, δ, K + 1, m, (0, b), hu, hφ, hτ, hδ, ?_, hm, fun j => ?_, fun hm0 => ?_, hext⟩
  · filter_upwards [eventually_isFrameBound_of_tendstoNear (s := s) hnear one_pos]
      with n hn a ha x hx μ
    have h1 := norm_smul (δ n)⁻¹ ((Marking.carriedForm (τ n) (B (φ n)) - B₀) a.index (a.toFun x) μ)
    rw [norm_inv, Real.norm_of_nonneg (hδ n).le] at h1
    rw [mul_comm, ← inv_mul_le_iff₀ (hδ n), ← h1]
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hK a ha x hx μ) (hn a ha x hx μ))
  · have h1 := tendsto_eval_slope g ho hA L [(1, D j)] hs hB₀.1 hb hC' hδ hδ0 fun ε hε =>
      eventually_isFrameBound_of_tendstoNear hnear hε
    simp only [eval_singleton] at h1
    exact h1.congr fun n => by rw [eval_carriedForm (hB _).1 (hτ n)]
  · by_contra! h0
    refine hmb hm0 (congrArg Prod.snd (hdet (0, b) hu (fun i x hx => ?_) (forall_mem_range.2 h0)))
    simpa [hm0] using hext i x hx

/-- **Generic coefficients**: for almost all combinations the critical connections where the
functions see the kernel are non-degenerate. -/
theorem ae_forall_isNondegenerate (L : SpinLift P (U \ (∅ ∪ w))) :
    ∀ᵐ c : Fin N → ℝ, ∀ B ∈ criticalForms g (combination D c) L,
      Detects g (combination D c) L B (range D) → IsNondegenerate g (combination D c) L B := by
  obtain ⟨s, hs⟩ := exists_finite_patches A
  -- the critical connections with their coefficients
  let V := EuclideanSpace ℝ (Fin N)
  let X := {x : V × ConnectionSpace P s // x.2.1 ∈ criticalForms g (combination D x.1) L}
  let c (x : X) : V := x.1.1
  let d (x : X) : V := WithLp.toLp 2 fun j => (D j).eval L x.1.2.1
  let R (x y : X) : Prop := c x = c y ∧ ∃ τ, P.IsBundleIso P τ ∧
    L.IsCompatible L (U \ (∅ ∪ w)) τ ∧ Marking.carriedForm τ x.1.2.1 = y.1.2.1
  choose W hW hWm using fun x : X => exists_isotropic g ho hA L D (c x) x.1.2.2
  let C : Set X := {x | Detects g (combination D (c x)) L x.1.2.1 (range D) ∧
    ¬IsNondegenerate g (combination D (c x)) L x.1.2.1}
  have key : volume (c '' C) = 0 := by
    refine measure_image_eq_zero (R := R) (d := d) volume (by fun_prop) ?_ W (fun x _ => hW x) ?_ ?_
    · rintro x y ⟨hc, τ, hτ, hτL, h⟩
      refine ⟨hc, congrArg (WithLp.toLp 2) (funext fun j => ?_)⟩
      rw [← h, eval_carriedForm x.1.2.2 ⟨hτ, hτL⟩]
    · rintro x ⟨hdet, hx⟩
      simp only [IsNondegenerate, not_forall] at hx
      obtain ⟨u, hu, hu', h, h0⟩ := hx
      refine ⟨_, fun hv => h0 (hdet u ⟨hu, hu'⟩ h (forall_mem_range.2 fun j => ?_)),
        hWm x 0 u ⟨hu, hu'⟩ fun i y hy => ⟨(h i y hy).1, ?_⟩⟩
      · exact congrFun (congrArg WithLp.ofLp hv) j
      · simpa using (h i y hy).2
    · rintro x ⟨hdet, -⟩ u hu hne
      have hu' := (Prod.tendsto_iff _ _).1 ((continuous_subtype_val.tendsto x).comp hu)
      obtain ⟨φ, τ, δ, K, m, v, hv, hφ, hτ, hδ, hK, hm, hd, hm0, hlin⟩ :=
        exists_quotient_eval ho hA D hs (((PiLp.continuous_ofLp 2 _).tendsto _).comp hu'.1)
          (B := fun n => (u n).1.2.1) x.2 hdet (fun n => (u n).2)
          (fun ε hε => (Metric.tendsto_nhds.1 hu'.2 ε hε).mono fun n hn =>
            (ConnectionSpace.dist_le_iff hε.le).1 hn.le) fun n hc τ hτ hτL h =>
              hne n ⟨WithLp.ofLp_injective 2 hc, τ, hτ, hτL, h⟩
      have hm' := ((PiLp.continuous_toLp 2 _).tendsto m).comp hm
      let y (n : ℕ) : X := ⟨(c (u (φ n)), ⟨_, Marking.isConnection_carriedForm (hτ n).1
        (u (φ n)).1.2.2⟩), mem_criticalSet_carriedForm (u (φ n)).2 (hτ n).1 (hτ n).2⟩
      refine ⟨φ, hφ, y, δ, max (‖WithLp.toLp 2 m‖ + 1) K, (WithLp.toLp 2 m, _), hWm x _ v hv hlin,
        fun h0 => ?_, ?_, hm', ?_⟩
      · obtain ⟨j, hj⟩ := hm0 (congrArg WithLp.ofLp (congrArg Prod.fst h0))
        exact hj (congrFun (congrArg WithLp.ofLp (congrArg Prod.snd h0)) j)
      · filter_upwards [hK, hm'.norm.eventually (gt_mem_nhds (lt_add_one _))] with n hn hn'
        refine ⟨⟨rfl, τ n, (hτ n).1, (hτ n).2, rfl⟩, hδ n, max_le ?_ ?_⟩
        · have h1 : ‖(δ n)⁻¹ • (c (u (φ n)) - c x)‖ < _ := hn'
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (hδ n).le, inv_mul_lt_iff₀ (hδ n),
            mul_comm] at h1
          rw [dist_eq_norm]
          exact h1.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hδ n).le)
        · have h1 := mul_le_mul_of_nonneg_right
            (le_max_right (‖(WithLp.toLp 2 m : V)‖ + 1) K) (hδ n).le
          refine (ConnectionSpace.dist_le_iff ?_).2 fun a ha z hz μ => (hn a ha z hz μ).trans h1
          exact mul_nonneg (le_max_of_le_left (by positivity)) (hδ n).le
      · exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 hd)
  filter_upwards [(PiLp.volume_preserving_toLp (Fin N)).quasiMeasurePreserving.ae
    (compl_mem_ae_iff.2 key)] with c₀ hc₀ B hB hdet
  by_contra hnd
  exact hc₀ ⟨⟨(WithLp.toLp 2 c₀, ⟨B, hB.1⟩), hB⟩, ⟨hdet, hnd⟩, rfl⟩

/-- **Generic combinations.**  Let the flat marked connections have no parallel sections, and let
the functions in `F` detect their coclosed one-forms.  Then for almost all small combinations of
finitely many functions in `F` all critical marked connections are non-degenerate. -/
theorem exists_ae_isNondegenerate {w : Set M} {θ : M → ℂ} (hwθ : IsTransverseCurve (𝓡 3) θ w)
    (h0 : ∀ c : MarkedConnection A univ w, c.form ∈ criticalForms g [] c.spin →
      HasNoParallel c.bundle c.form) {F : Set (CylinderDatum A univ w)}
    (hF : ∀ c : MarkedConnection A univ w, c.form ∈ criticalForms g [] c.spin →
      ∀ b, c.bundle.IsOneForm b → (∀ i, ∀ x ∈ A.domain i, covAdjoint g c.form b i x = 0) →
      (∀ D ∈ F, deriv (fun s : ℝ => D.eval c.spin (c.form + s • b)) 0 = 0) → b = 0) :
    ∃ (N : ℕ) (D : Fin N → CylinderDatum A univ w), (∀ j, D j ∈ F) ∧ ∃ r > 0,
      ∀ᵐ a : Fin N → ℝ, ‖a‖ ≤ r → ∀ c : MarkedConnection A univ w,
        c.form ∈ criticalForms g (combination D a) c.spin →
          IsNondegenerate g (combination D a) c.spin c.form := by
  rcases isEmpty_or_nonempty (MarkedConnection A univ w) with _ | ⟨⟨P, B₁, hB₁, L, hL⟩⟩
  · exact ⟨0, Fin.elim0, fun j => j.elim0, 1, one_pos, ae_of_all _ fun _ _ => isEmptyElim⟩
  obtain ⟨N, D, hD, r, hr, hdet⟩ := exists_detecting_combination ho hA hwθ hL
    (fun B hB => h0 ⟨P, B, hB.1, L, hL⟩ hB) fun B hB => hF ⟨P, B, hB.1, L, hL⟩ hB
  refine ⟨N, D, hD, r, hr, ?_⟩
  filter_upwards [ae_forall_isNondegenerate ho hA D L] with a ha har c hc
  obtain ⟨τ, hτ, hτL⟩ := exists_isBundleIso_of_isTransverseCurve hwθ c.isMarking hL
  have hB := mem_criticalSet_carriedForm hc hτ hτL
  exact isNondegenerate_of_carries g _ hτ (Marking.carries_carriedForm hτ) c.isConnection hB.1 hτL
    (ha _ hB (hdet a har _ hB))

end FurtherProofs.InstantonKnot
