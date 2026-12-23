/-
Solutions with a small term on long necks without a pole.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckMean
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OuterChains

/-!
# Long necks without a pole

Let a solution with a small term run along a neck, where the flow of the Hamiltonian field makes the
term disappear.  In the middle of a long neck it is near a point from which no strips start, if the
mean of the Hamiltonian over the first segment is less than its values at the other common points.

## Main results

* `SeidelSmith.IsExactPair.exists_subseq_long`: limits of strips on exhausting parts of the strip.
* `SeidelSmith.exists_forall_plain_neck`: **the middle of long necks**.
-/

open Set Metric Filter Function MeasureTheory HeegaardFloer EmbeddedKahler FloerAnalysis
  SymplecticKhovanov
open Topology (IsClosedEmbedding)
open scoped Manifold ContDiff InnerProductSpace Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

namespace IsExactPair

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {θ : W → W →L[ℝ] ℝ}
  {gα gβ : W → ℝ} {A : ℝ} (h : IsExactPair Tα Tβ J e θ gα gβ K)

include h

/-- **Limits of long strips.**  Strips with common bounds, which solve Floer's equation on
exhausting parts, have a subsequence that converges to a solution. -/
theorem exists_subseq_long
    {D : ℕ → Set (ℝ × ℝ)}
    (hD : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∃ ρ > 0, ∀ᶠ n in atTop, closedBall z ρ ⊆ D n)
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripIn Tα Tβ K J e A (D n) (v n)) :
    ∃ (ψ : ℕ → ℕ) (w : ℝ × ℝ → X), StrictMono ψ ∧ IsStripIn Tα Tβ K J e A univ w ∧
      TendstoLocallyUniformlyOn (fun n => e ∘ v (ψ n)) (e ∘ w) atTop (Icc (0 : ℝ) 1 ×ˢ univ) := by
  obtain ⟨C, hC0, hC⟩ := exists_taming_le h.contMDiff (h.contDiff_form.of_le (by simp))
    h.tamedPath.1 h.isCompact h.taming_pos
  obtain ⟨ψ, B, w, hψ, -, -, hw, hval, -, hconc, hE⟩ :=
    h.isStripTarget.exists_subseq_punctured_on (J := fun _ z => J z.1) (J' := fun z => J z.1)
      (fun a z hz b hb => h.tendsto_chartCoeff (J' := fun _ => J) (fun _ => h.tamedPath)
        tendsto_const_nhds a hz hb) (fun n => (hv n).isStripSolution) isOpen_univ
      ((Infinite.prod_right infinite_univ ⟨0, by simp⟩).mono fun z hz => ⟨mem_univ _, hz⟩)
      (fun z hz => hD z hz.2) (q := max A 0 + 1) (by positivity) (fun n => (hv n).dirichlet_le)
      fun k ρ hρ => (h.exists_deriv_bound_of_parts (J' := fun _ => J) (fun _ => h.tamedPath)
        tendsto_const_nhds hC0 (fun _ => hC) (fun n => (hv n).isStripSolution) (fun n => (hv n).mem)
        hρ k).imp fun C hC n z hz _ => hC n z hz
  obtain rfl : B = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨n, hn⟩ := (hconc z hz 1 one_pos).exists
    have h1 := hn.trans ((lintegral_mono_set inter_subset_left).trans (hv _).dirichlet_le)
    rw [ENNReal.ofReal_le_ofReal_iff'] at h1
    rcases h1 with h1 | h1
    · linarith [le_max_left A 0]
    · linarith [le_max_right A 0]
  rw [sdiff_empty, univ_inter] at hval
  rw [sdiff_empty] at hw
  rw [inter_univ] at hE
  refine ⟨ψ, w, hψ, ⟨hw, fun z hz => ?_, hE⟩, hval⟩
  obtain ⟨x, hx, hxw⟩ :=
    (h.isCompact.image h.isClosedEmbedding.continuous).isClosed.mem_of_tendsto
      (hval.tendsto_at hz) (Eventually.of_forall fun n => mem_image_of_mem e ((hv (ψ n)).mem z hz))
  exact h.isClosedEmbedding.injective hxw ▸ hx

/-- **Slices of long strips.**  If no strips start at `q₀`, then long strips are near `q₀` at the
time `0` or near another common point before. -/
theorem exists_slice_near_or {q₀ : X} (hq₀ : ∀ q u, IsDiscBetween Tα Tβ J q₀ q u → ∀ z, u z = q₀)
    (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ T > 1, ∀ w : ℝ × ℝ → X,
      IsStripSolution Tβ Tα (fun z => J z.1) (univ ×ˢ Ioo (-T) T) w →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-T) T, w z ∈ K) →
      dirichletIntegral (e ∘ w) (Ioo (-T) T) ≤ ENNReal.ofReal A →
      (q₀ ∈ Tα ∩ Tβ ∧ ∀ t ∈ Icc (0 : ℝ) 1, dist (e (w (t, 0))) (e q₀) < ε) ∨
        ∃ s ∈ Ioo (1 - T) 0, ∃ q ∈ Tα ∩ Tβ, q ≠ q₀ ∧
          ∀ t ∈ Icc (0 : ℝ) 1, dist (e (w (t, s))) (e q) < ε := by
  by_contra! H
  have hT (n : ℕ) : (1 : ℝ) < n + 2 := by linarith [n.cast_nonneg (α := ℝ)]
  choose w hw hwK hA h₀ hs using fun n : ℕ => H (n + 2) (hT n)
  have hvol (n : ℕ) :
      volume (frontier ((univ : Set ℝ) ×ˢ Ioo (-(n + 2 : ℝ)) (n + 2))) = 0 := by
    rw [frontier_univ_prod_eq, frontier_Ioo (by linarith [hT n]), Measure.volume_eq_prod,
      Measure.prod_prod, ((finite_singleton _).insert _).measure_zero volume, mul_zero]
  have hsub (n : ℕ) : Ioo (0 : ℝ) 1 ×ˢ univ ∩ univ ×ˢ Ioo (-(n + 2 : ℝ)) (n + 2) ⊆
      Ioo 0 1 ×ˢ Ioo (-(n + 2 : ℝ)) (n + 2) := fun z hz => ⟨hz.1.1, hz.2.2⟩
  have hext (n : ℕ) := exists_isStripIn (K := K) (e := e) (isOpen_univ.prod isOpen_Ioo) (hvol n)
    subset_rfl (hw n) (fun z hz => hwK n z ⟨hz.1.1, hz.2.2⟩) (z₀ := (0, 0))
    ⟨by simp, mem_univ _, by constructor <;> linarith [hT n]⟩ (A := A)
    ((lintegral_mono_set (hsub n)).trans (hA n))
  choose w' hww hw' using hext
  have hexh (N : ℝ) : ∀ᶠ n : ℕ in atTop, Icc (-N) N ⊆ Ioo (-(n + 2 : ℝ)) (n + 2) :=
    (eventually_ge_atTop ⌈N⌉₊).mono fun n hn t ht => by
      have h1 := Nat.ceil_le.1 hn
      constructor <;> linarith [ht.1, ht.2]
  obtain ⟨ψ, v, hψ, hv, hlim⟩ := h.exists_subseq_long (fun z _ => ⟨1, one_pos, by
    filter_upwards [hexh (|z.2| + 1)] with n hn y hy
    refine ⟨mem_univ _, hn ?_⟩
    have h1 := abs_le.1 ((le_max_right _ _).trans (mem_closedBall.1 hy))
    have h2 := abs_le.1 (le_refl |z.2|)
    constructor <;> linarith [h1.1, h1.2]⟩) hw'
  obtain ⟨x, y, u, hu, -, huv, hbot, -⟩ := h.exists_disc hv
  -- the slices converge
  have hslice (s : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, s ∈ Ioo (1 - (ψ n + 2 : ℝ)) (ψ n + 2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist (e (w (ψ n) (t, s))) (e (v (t, s))) < δ := by
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ {s}) := isCompact_Icc.prod isCompact_singleton
    have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcomp).1
      (hlim.mono (prod_mono_right (subset_univ _)))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif δ hδ,
      hψ.tendsto_atTop.eventually (hexh (|s| + 1))] with n hn1 hn2
    have h2 := abs_le.1 (le_refl |s|)
    have h3 := hn2 (show -(|s| + 1) ∈ _ from ⟨le_rfl, by linarith [abs_nonneg s]⟩)
    have h4 := hn2 (show |s| + 1 ∈ _ from ⟨by linarith [abs_nonneg s], le_rfl⟩)
    refine ⟨⟨by linarith [h3.1], by linarith [h4.2]⟩, fun t ht => ?_⟩
    have h5 : w' (ψ n) (t, s) = w (ψ n) (t, s) :=
      hww (ψ n) ⟨mem_univ _, by linarith [h3.1], by linarith [h4.2]⟩
    rw [← h5, dist_comm]
    exact hn1 (t, s) ⟨ht, rfl⟩
  by_cases hx : x = q₀
  · subst hx
    obtain ⟨n, -, hn⟩ := (hslice 0 hε).exists
    obtain ⟨t, ht, hfar⟩ := h₀ (ψ n) hu.left_mem
    have h1 : v (t, 0) = x := by
      rw [← huv (t, 0) ⟨ht, mem_univ _⟩, ← StripPath.stripArc_eq_stripForm u 0 ⟨t, ht⟩,
        StripPath.stripArc_apply]
      exact hq₀ y u hu _
    exact (hfar.trans_lt (h1 ▸ hn t ht)).false
  · obtain ⟨R, hR⟩ := hbot (ε / 2) (half_pos hε)
    obtain ⟨n, hn1, hn2⟩ := (hslice (-(|R| + 1)) (half_pos hε)).exists
    obtain ⟨t, ht, hfar⟩ := hs (ψ n) _ ⟨hn1.1, by linarith [abs_nonneg R]⟩ x hu.left_mem hx
    have h1 := hR (t, -(|R| + 1)) ⟨ht, by
      rw [mem_Iic]
      linarith [le_abs_self R]⟩
    linarith [hn2 t ht, dist_triangle (e (w (ψ n) (t, -(|R| + 1)))) (e (v (t, -(|R| + 1)))) (e x)]

omit [FiniteDimensional ℝ W] in
/-- The derivatives of long strips are bounded off their ends. -/
theorem exists_deriv_bound_slice (k : ℕ) : ∃ C : ℝ, ∀ (T : ℝ) (w : ℝ × ℝ → X),
    IsStripSolution Tβ Tα (fun z => J z.1) (univ ×ˢ Ioo (-T) T) w →
    (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-T) T, w z ∈ K) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (1 - T) (T - 1),
      ‖iteratedFDerivWithin ℝ k (e ∘ w) (Icc (0 : ℝ) 1 ×ˢ univ) (t, s)‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_taming_le h.contMDiff (h.contDiff_form.of_le (by simp))
    h.tamedPath.1 h.isCompact h.taming_pos
  let ι := {p : ℝ × (ℝ × ℝ → X) //
    IsStripSolution Tβ Tα (fun z => J z.1) (univ ×ˢ Ioo (-p.1) p.1) p.2 ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-p.1) p.1, p.2 z ∈ K}
  obtain ⟨B, hB⟩ := exists_deriv_bound_on_parts h.isStripTarget (h.contDiff_form.of_le (by simp))
    (h.contDiff_zero.of_le (WithTop.coe_le_coe.2 le_top))
    (h.contDiff_one.of_le (WithTop.coe_le_coe.2 le_top)) h.isPrimitiveOn_zero h.isPrimitiveOn_one
    ((h.straight.isStructureFamily (J := fun _ => J) (fun _ => h.tamedPath) h.tamedPath
      tendsto_const_nhds).comp fun _ : ι => 0) h.isCompact hC0
    (fun _ z hz x hx => hC z.1 hz.1 x hx) (v := fun i => i.1.2) (fun i => i.2.1)
    (fun i z hz => i.2.2 z ⟨hz.2.1, hz.1.2⟩) one_pos k
  refine ⟨B, fun T w hw hwK t ht s hs => hB ⟨(T, w), hw, hwK⟩ (t, s) ⟨ht, mem_univ _⟩
    fun z hz => ⟨mem_univ _, ?_⟩⟩
  have h1 := abs_le.1 ((le_max_right _ _).trans (mem_closedBall.1 hz))
  have h2 : z.2 - s ≤ 1 := h1.2
  have h3 : -1 ≤ z.2 - s := h1.1
  constructor <;> linarith [hs.1, hs.2]

end IsExactPair

variable {Y : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {F : ℝ → X → X} {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℝ W] {e : X → W} {h : X → ℝ}
  {V : Set X}

/-- **The middle of a long neck.**  Let no strips of the pair start at `q₀`.  If the mean of the
Hamiltonian over a short first segment, plus `δ`, is less than its values at the other common
points, then the solution is near `q₀` in the middle of the neck. -/
theorem exists_forall_plain_neck (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e)
    (hh : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ h)
    (hY : ∀ x (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      symplecticForm (derivAt e x (Y x)) (derivAt e x a) = derivAt h x a)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F))
    (hF0 : ∀ x, F 0 x = x) (hFadd : ∀ a b x, F (a + b) x = F a (F b x))
    (hFY : ∀ a x, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun b => F b x) a (1 : ℝ) = Y (F a x))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1)
    {B : Set X} {k : W → ℝ} {c δ : ℝ}
    (hk : IsSquarePrimitive k (e '' (V ∩ B)) c) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ κ₀ > 0, ∀ σ ∈ Ioc 0 κ₀, ∀ S, 0 ≤ S → S * σ ≤ κ₀ →
      ∀ {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ} {B' : Set X},
      IsConfinedPair (F (-σ) '' V) V K e θ gα gβ B' →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), a ≠ 0 →
        0 < taming e θ (K s x) a) →
      (∀ q ∈ F (-σ) '' V ∩ V, Y q = 0) → ∀ {q₀ : X},
      (∀ q u, IsDiscBetween (F (-σ) '' V) V K q₀ q u → ∀ z, u z = q₀) →
      ∀ (R A : ℝ) {ε : ℝ}, 0 < ε → ∃ T₀ > 0,
      ∀ {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
        {κ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} {T : ℝ},
        IsTermSolution V V J Y κ U v → S + 2 * T₀ ≤ T → timeRect 0 T ⊆ U →
        (∀ z ∈ timeRect 0 T, v z ∈ B) →
        (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc 0 T, |h (v z)| ≤ c ∧ |deriv χ z.1| ≤ c ∧
          ‖derivAt e (v z) (Y (v z))‖ ≤ c ∧
          |fderiv ℝ κ z (1, 0)| ≤ c * σ ∧ |fderiv ℝ κ z (0, 1)| ≤ c * σ ∧
          ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) (v z),
            ‖derivAt e (v z) (J z (v z) a)‖ ≤ c * ‖derivAt e (v z) a‖ ∧ ‖derivAt e (v z) a‖ ^ 2 ≤
              c * symplecticForm (derivAt e (v z) a) (derivAt e (v z) (J z (v z) a))) →
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici S, κ z = σ * χ z.1) →
        IsStripSolution V (F (-σ) '' V) (fun z => K z.1) (univ ×ˢ Ioo S T)
          (fun z => F (-(σ * χ z.1)) (v z)) →
        (∀ z ∈ timeRect S T, ‖e (F (-(σ * χ z.1)) (v z))‖ ≤ R) →
        dirichletIntegral (fun z => e (F (-(σ * χ z.1)) (v z))) (Ioo S T) ≤ ENNReal.ofReal A →
        ∫ s in (0 : ℝ)..1, ‖rectDeriv (e ∘ v) 0 T (1, 0) (s, 0)‖ ^ 2 ≤ κ₀ →
        (∀ q ∈ F (-σ) '' V ∩ V, q ≠ q₀ →
          (∫ s in (0 : ℝ)..1, deriv χ s * h (v (s, 0))) + δ < h q) →
        ∀ z ∈ timeRect (S + T₀) (T - T₀), dist (e (v z)) (e q₀) < ε := by
  obtain ⟨κ₀, hκ₀, hmean⟩ := exists_forall_le_mean he hh hY hF hF0 hFadd hFY hχ hχ0 hχ1 hk hc hδ
  refine ⟨κ₀, hκ₀, fun σ hσ S hS hSσ K θ gα gβ B' hconf htame hQY q₀ hq₀ R A ε hε => ?_⟩
  have hpair : IsExactPair (F (-σ) '' V) V K e θ gα gβ (e ⁻¹' closedBall 0 R) :=
    { hconf.isExactPair with
      isCompact := hconf.isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _)
      taming_pos := fun s hs x _ => htame s hs x }
  obtain ⟨C₂, hC₂⟩ := hpair.exists_deriv_bound_slice 2
  obtain ⟨η₁, hη₁, hslice⟩ := hmean σ hσ S hS hSσ hconf.isClosedEmbedding hconf.injective_mfderiv
    hconf.finite_inter hQY C₂
  obtain ⟨η₂, hη₂, hflow⟩ : ∃ η > 0, q₀ ∈ F (-σ) '' V ∩ V → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      dist (e x) (e q₀) < η → dist (e (F (σ * χ t) x)) (e q₀) < ε := by
    obtain ⟨Ψ, hΨ, hΨF⟩ := exists_contDiff_flow he hF hconf.isClosedEmbedding
      hconf.injective_mfderiv
    have hG : Continuous fun y : ℝ × W => Ψ (σ * χ y.1, y.2) :=
      hΨ.continuous.comp (((continuous_const.mul hχ.continuous).comp continuous_fst).prodMk
        continuous_snd)
    obtain ⟨η, hη, h⟩ := Metric.mem_uniformity_dist.1
      ((isCompact_Icc.prod isCompact_singleton : IsCompact (Icc (0 : ℝ) 1 ×ˢ {e q₀})
        ).uniformContinuousAt_of_continuousAt _ (fun x _ => hG.continuousAt)
          (Metric.dist_mem_uniformity hε))
    refine ⟨η, hη, fun hq t ht x hx => ?_⟩
    have h1 : dist (Ψ (σ * χ t, e q₀)) (Ψ (σ * χ t, e x)) < ε := h (a := (t, e q₀)) (b := (t, e x))
      (by rwa [Prod.dist_eq, dist_self, dist_comm, max_eq_right dist_nonneg]) ⟨ht, rfl⟩
    rwa [hΨF, hΨF, flow_eq_self_of_eq_zero he hF hconf.isClosedEmbedding.injective hF0 hFadd hFY
      (hQY q₀ hq), dist_comm] at h1
  obtain ⟨T₀, hT₀, hnear⟩ := hpair.exists_slice_near_or hq₀ A (lt_min hη₁ hη₂)
  refine ⟨T₀, by linarith, fun {J κ U v T} hv hT hTU hvB hbd hκ hw hwR hwA h0 hlow z hz => ?_⟩
  obtain ⟨hz1, hz2, hz3⟩ := hz
  set w : ℝ × ℝ → X := fun y => F (-(σ * χ y.1)) (v (y.1, y.2 + z.2)) with hwdef
  have hmaps : ∀ s ∈ Ioo (-T₀) T₀, s + z.2 ∈ Ioo S T := fun s hs => by
    constructor <;> linarith [hs.1, hs.2]
  have hw' : IsStripSolution V (F (-σ) '' V) (fun z => K z.1) (univ ×ˢ Ioo (-T₀) T₀) w := by
    have h1 := hw.translate_preimage z.2
    have h2 (y : ℝ × ℝ) : y + (0, z.2) = (y.1, y.2 + z.2) := by ext <;> simp
    simp only [h2] at h1
    exact h1.mono (isOpen_univ.prod isOpen_Ioo) fun y hy => ⟨mem_univ _, hmaps _ hy.2⟩
  have hwK : ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-T₀) T₀, w y ∈ e ⁻¹' closedBall 0 R := fun y hy =>
    mem_closedBall_zero_iff.2 (hwR (y.1, y.2 + z.2) ⟨hy.1, Ioo_subset_Icc_self (hmaps _ hy.2)⟩)
  have hwE : dirichletIntegral (e ∘ w) (Ioo (-T₀) T₀) ≤ ENNReal.ofReal A := by
    refine ((dirichletIntegral_shift (fun y => e (F (-(σ * χ y.1)) (v y))) z.2 _).trans_le
      (lintegral_mono_set (prod_mono_right ?_))).trans hwA
    rintro _ ⟨s, hs, rfl⟩
    exact hmaps s hs
  obtain ⟨hq, hn⟩ | ⟨s, hs, q, hq, hne, hn⟩ := hnear w hw' hwK hwE
  · have h1 := hflow hq z.1 hz1 _ ((hn z.1 hz1).trans_le (min_le_right _ _))
    rwa [hwdef, ← hFadd, add_neg_cancel, hF0, zero_add] at h1
  · have hs' : s ∈ Ioo (-T₀) T₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsT : s + z.2 ≤ T := (hmaps s hs').2.le
    have hrect : timeRect 0 (s + z.2) ⊆ timeRect 0 T := prod_mono_right (Icc_subset_Icc_right hsT)
    refine absurd (hlow q hq hne) (not_lt.2 (hslice hv (by linarith [hs.1]) (hrect.trans hTU)
      (fun y hy => hvB y (hrect hy)) (fun y hy => hbd y ⟨hy.1, Icc_subset_Icc_right hsT hy.2⟩) hκ
      (by linarith) h0 (fun _ => rfl) (fun t ht => ?_)
      (fun t ht => hC₂ T₀ w hw' hwK t ht s ⟨hs.1, by linarith [hs.2]⟩) q hq
      fun t ht => (hn t ht).trans_le (min_le_left _ _)))
    have h1 : (t, s) ∈ univ ×ˢ Ioo (-T₀) T₀ := ⟨mem_univ _, hs'⟩
    have h2 := (hw'.contMDiffOn (t, s) ⟨h1, ht, mem_univ _⟩).mono_of_mem_nhdsWithin
      (inter_comm _ _ ▸ inter_mem_nhdsWithin _ (hw'.isOpen.mem_nhds h1))
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1 ((he _).comp_contMDiffWithinAt (t, s) h2)).of_le
      (WithTop.coe_le_coe.2 le_top)

end SeidelSmith
