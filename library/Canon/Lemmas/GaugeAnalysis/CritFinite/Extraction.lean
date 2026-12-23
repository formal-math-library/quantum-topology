/-
Subsequences that converge with all derivatives of sequences with locally bounded derivatives.
-/
import Canon.Lemmas.Gauge.Patching.Extraction
import Canon.Lemmas.GaugeAnalysis.CritFinite.BoundedFamily
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Extraction from bounded families

A sequence of smooth maps between finite-dimensional spaces whose derivatives of each order are
bounded near every point of an open set has a subsequence that converges with all derivatives near
every point of the set.  The neighbourhood of the bound may depend on the order, as it does when
the bounds come from a bootstrap on shrinking cubes.

## Main results

* `GaugeAnalysis.exists_subseq_tendstoUniformlyOn`: the theorem of Arzelà and Ascoli in the form used.
* `GaugeAnalysis.exists_subseq_tendstoNear_ball`: the subsequence on a ball.
* `GaugeAnalysis.exists_subseq_tendstoNear`: the subsequence on an open set.
* `GaugeAnalysis.exists_subseq_tendstoNear_finite`: one subsequence for finitely many sequences.
-/

open Set Filter Metric SmoothConvergence
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Arzelà–Ascoli.**  A sequence of maps into a finite-dimensional space that are bounded with
their derivatives on a compact convex set has a subsequence converging uniformly there. -/
theorem exists_subseq_tendstoUniformlyOn [FiniteDimensional ℝ F] {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) {f : ℕ → E → F} {C : ℝ}
    (hd : ∀ n, ∀ x ∈ K, DifferentiableAt ℝ (f n) x) (h0 : ∀ n, ∀ x ∈ K, ‖f n x‖ ≤ C)
    (h1 : ∀ n, ∀ x ∈ K, ‖fderiv ℝ (f n) x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧
      TendstoUniformlyOn (fun n => f (φ n)) g atTop K := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : ProperSpace F := FiniteDimensional.proper_real F
  let Fn : ℕ → BoundedContinuousFunction K F := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun y : K => f n y,
      continuousOn_iff_continuous_domRestrict.1 fun x hx =>
        (hd n x hx).continuousAt.continuousWithinAt⟩
  have hcomp : IsCompact (closure (range Fn)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 C) (isCompact_closedBall _ _)
      (range Fn) ?_ ?_
    · rintro h y ⟨n, rfl⟩
      exact mem_closedBall_zero_iff.2 (h0 n y y.2)
    · refine UniformEquicontinuous.equicontinuous
        (uniformEquicontinuous_of_continuity_modulus (fun t => |C| * t) ?_ _ ?_)
      · simpa using (continuous_const.mul continuous_id).tendsto' (f := fun t : ℝ => |C| * t) 0 0
          (by simp)
      · rintro y z ⟨_, n, rfl⟩
        rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        exact hKc.norm_image_sub_le_of_norm_fderiv_le (hd n)
          (fun w hw => (h1 n w hw).trans (le_abs_self C)) z.2 y.2
  classical
  obtain ⟨G, -, φ, hφ, hG⟩ := hcomp.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨φ, fun y => if h : y ∈ K then G ⟨y, h⟩ else 0, hφ,
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hG ε hε] with n hn y hy
  simp only [dif_pos hy]
  calc dist (G ⟨y, hy⟩) (f (φ n) y) = dist (Fn (φ n) ⟨y, hy⟩) (G ⟨y, hy⟩) := dist_comm _ _
    _ ≤ dist (Fn (φ n)) G := BoundedContinuousFunction.dist_coe_le_dist _
    _ < ε := hn

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A sequence with derivatives of each order bounded on a closed ball has a subsequence that
converges with all derivatives near each point of the open ball. -/
theorem exists_subseq_tendstoNear_ball {x : E} {r : ℝ} {O : Set E} (hO : IsOpen O)
    (hrO : closedBall x r ⊆ O) {f : ℕ → E → F} (hf : ∀ n, ContDiffOn ℝ ∞ (f n) O)
    (hb : ∀ k, ∃ C, ∀ n, ∀ y ∈ closedBall x r, ‖iteratedFDeriv ℝ k (f n) y‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧
      ∀ y ∈ ball x r, TendstoNear atTop (fun n => f (φ n)) g y := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  choose C hC using hb
  have hfin : ∀ k, FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F) :=
    fun k => FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  have hdiff : ∀ n k, ∀ y ∈ closedBall x r, DifferentiableAt ℝ (iteratedFDeriv ℝ k (f n)) y :=
    fun n k y hy => (((hf n).contDiffAt (hO.mem_nhds (hrO hy))).differentiableAt_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top k))
  have hext : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ v, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (f ((φ ∘ ψ) n))) v atTop
        (closedBall x r) := by
    intro k φ _
    have := hfin k
    obtain ⟨ψ, v, hψ, hv⟩ := exists_subseq_tendstoUniformlyOn (isCompact_closedBall x r)
      (convex_closedBall x r) (f := fun n => iteratedFDeriv ℝ k (f (φ n)))
      (C := max (C k) (C (k + 1))) (fun n => hdiff (φ n) k)
      (fun n y hy => (hC k (φ n) y hy).trans (le_max_left _ _))
      (fun n y hy => by
        rw [norm_fderiv_iteratedFDeriv]
        exact (hC (k + 1) (φ n) y hy).trans (le_max_right _ _))
    exact ⟨ψ, hψ, v, hv⟩
  obtain ⟨φ, hφ, hall⟩ := exists_diagonal_subseq
    (P := fun k φ => ∃ v, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (f (φ n))) v atTop
      (closedBall x r)) hext (fun k φ φ' σ hv hσ he => by
        obtain ⟨v, hv⟩ := hv
        refine ⟨v, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
        filter_upwards [he, hσ.eventually (Metric.tendstoUniformlyOn_iff.1 hv ε hε)]
          with n hn hn'
        rw [hn]
        exact hn')
  choose v hv using hall
  have hsmall : ∀ n, ∀ y ∈ ball x r, ContDiffAt ℝ ∞ (f n) y := fun n y hy =>
    (hf n).contDiffAt (hO.mem_nhds (hrO (ball_subset_closedBall hy)))
  set g : E → F := fun y => (v 0 y).curry0
  have hpt : ∀ k, ∀ y ∈ ball x r,
      Tendsto (fun n => iteratedFDeriv ℝ k (f (φ n)) y) atTop (𝓝 (v k y)) := fun k y hy =>
    (hv k).tendsto_at (ball_subset_closedBall hy)
  have hT : HasFTaylorSeriesUpToOn ∞ g (fun y k => v k y) (ball x r) := by
    refine ⟨fun y _ => rfl, fun m _ y hy => HasFDerivAt.hasFDerivWithinAt ?_, fun m _ => ?_⟩
    · refine hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
        (f := fun n => iteratedFDeriv ℝ m (f (φ n)))
        (f' := fun n z => (iteratedFDeriv ℝ (m + 1) (f (φ n)) z).curryLeft)
        (g' := fun z => (v (m + 1) z).curryLeft) ?_ ?_ (hpt m) hy
      · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hv (m + 1)) ε hε] with n hn z hz
        exact (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).isometry
          ).dist_eq (v (m + 1) z) (iteratedFDeriv ℝ (m + 1) (f (φ n)) z)).trans_lt
            (hn z (ball_subset_closedBall hz))
      · intro n z hz
        have h := (hdiff (φ n) m z (ball_subset_closedBall hz)).hasFDerivAt
        rw [fderiv_iteratedFDeriv] at h
        exact h
    · exact ((hv m).mono ball_subset_closedBall).continuousOn
        (Eventually.of_forall fun n y hy =>
          (hdiff (φ n) m y (ball_subset_closedBall hy)).continuousAt.continuousWithinAt).frequently
  have hg : ContDiffOn ℝ ∞ g (ball x r) := hT.contDiffOn
  refine ⟨φ, g, hφ, fun y hy => ⟨ball x r, isOpen_ball, hy,
    Eventually.of_forall fun n z hz => (hsmall (φ n) z hz).contDiffWithinAt, hg,
    fun k j _ ε hε => ?_⟩⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hv j) ε hε] with n hn z hz
  have hgj : iteratedFDeriv ℝ j g z = v j z := by
    rw [← iteratedFDerivWithin_of_isOpen j isOpen_ball hz]
    exact (hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast le_top)
      isOpen_ball.uniqueDiffOn hz).symm
  rw [iteratedFDeriv_sub_apply ((hsmall (φ n) z hz).of_le (by exact_mod_cast le_top))
    ((hg.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast le_top)), hgj,
    ← dist_eq_norm, dist_comm]
  exact hn z (ball_subset_closedBall hz)

/-- **Extraction from bounded families.**  If near each point of the open set the derivatives of
each order are bounded, on a neighbourhood that may depend on the order, then a subsequence
converges with all derivatives near each point. -/
theorem exists_subseq_tendstoNear {U : Set E} (hU : IsOpen U) {f : ℕ → E → F}
    (hb : ∀ x ∈ U, ∀ k, ∃ V ∈ 𝓝 x, IsBoundedFamily k f V) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧
      ∀ x ∈ U, TendstoNear atTop (fun n => f (φ n)) g x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hsm : ∀ n, ContDiffOn ℝ ∞ (f n) U := fun n x hx => by
    obtain ⟨V, hV, hfV⟩ := hb x hx 0
    exact ((hfV.contDiffOn n).contDiffAt hV).contDiffWithinAt
  have hbound : ∀ K, IsCompact K → K ⊆ U → ∀ k, ∃ C, ∀ n, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ k (f n) y‖ ≤ C := by
    intro K hK hKU k
    refine hK.induction_on (p := fun s => ∃ C, ∀ n, ∀ y ∈ s, ‖iteratedFDeriv ℝ k (f n) y‖ ≤ C)
      ⟨0, fun _ _ h => absurd h (notMem_empty _)⟩
      (fun s t hst h => h.imp fun C hC n y hy => hC n y (hst hy)) ?_ fun y hy => ?_
    · rintro s t ⟨C, hC⟩ ⟨D, hD⟩
      exact ⟨max C D, fun n y hy => hy.elim (fun h => (hC n y h).trans (le_max_left _ _))
        fun h => (hD n y h).trans (le_max_right _ _)⟩
    · obtain ⟨V, hV, hfV⟩ := hb y (hKU hy) k
      obtain ⟨C, -, hC⟩ := hfV.exists_bound
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, C, fun n z hz => hC n k le_rfl z hz⟩
  have hr : ∀ x ∈ U, ∃ r > 0, closedBall x r ⊆ U := fun x hx =>
    Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  choose! r hr hrU using hr
  obtain ⟨t, htU, htc, htcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => ball x (r x)) (s := U)
    fun x hx => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x hx))
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨id, fun _ => 0, strictMono_id, fun x hx => ?_⟩
    simpa using htcov hx
  obtain ⟨c, rfl⟩ := htc.exists_eq_range hne
  have hcU : ∀ m, c m ∈ U := fun m => htU (mem_range_self m)
  obtain ⟨φ, hφ, hall⟩ := exists_diagonal_subseq
    (P := fun m φ => ∃ w, ∀ y ∈ ball (c m) (r (c m)),
      TendstoNear atTop (fun n => f (φ n)) w y)
    (fun m φ _ => by
      obtain ⟨ψ, w, hψ, hw⟩ := exists_subseq_tendstoNear_ball hU (hrU _ (hcU m))
        (f := fun n => f (φ n)) (fun n => hsm (φ n))
        (fun k => (hbound _ (isCompact_closedBall _ _) (hrU _ (hcU m)) k).imp
          fun C hC n => hC (φ n))
      exact ⟨ψ, hψ, w, hw⟩)
    (fun m φ φ' σ hw hσ he => by
      obtain ⟨w, hw⟩ := hw
      exact ⟨w, fun y hy => (hw y hy).comp_tendsto hσ (he.mono fun n hn => by rw [hn]; rfl)⟩)
  choose w hw using hall
  have hlim : ∀ m, ∀ y ∈ ball (c m) (r (c m)),
      Tendsto (fun n => f (φ n) y) atTop (𝓝 (w m y)) := by
    intro m y hy
    obtain ⟨W, hW, hyW, -, -, hd⟩ := hw m y hy
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [(hd 0).eventually_norm_sub_lt hε] with n hn
    rw [dist_eq_norm]
    exact hn y hyW
  refine ⟨φ, fun y => limUnder atTop fun n => f (φ n) y, hφ, fun x hx => ?_⟩
  obtain ⟨_, ⟨m, rfl⟩, hxm⟩ := mem_iUnion₂.1 (htcov hx)
  exact (hw m x hxm).congr (isOpen_ball.mem_nhds hxm)
    (Eventually.of_forall fun n z _ => rfl) fun z hz => (hlim m z hz).limUnder_eq

/-- One subsequence for finitely many sequences with locally bounded derivatives. -/
theorem exists_subseq_tendstoNear_finite {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {σ : Type*} [Finite σ] {U : σ → Set E} (hU : ∀ e, IsOpen (U e))
    (f : σ → ℕ → E → F)
    (hb : ∀ e, ∀ x ∈ U e, ∀ k, ∃ V ∈ 𝓝 x, IsBoundedFamily k (f e) V) :
    ∃ (φ : ℕ → ℕ) (g : σ → E → F), StrictMono φ ∧
      ∀ e, ∀ x ∈ U e, TendstoNear atTop (fun n => f e (φ n)) (g e) x := by
  classical
  have := Fintype.ofFinite σ
  suffices h : ∀ t : Finset σ, ∃ (φ : ℕ → ℕ) (g : σ → E → F), StrictMono φ ∧
      ∀ e ∈ t, ∀ x ∈ U e, TendstoNear atTop (fun n => f e (φ n)) (g e) x by
    obtain ⟨φ, g, hφ, hg⟩ := h Finset.univ
    exact ⟨φ, g, hφ, fun e => hg e (Finset.mem_univ e)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨id, fun _ _ => 0, strictMono_id, by simp⟩
  | insert c t hc ih =>
    obtain ⟨φ, g, hφ, hg⟩ := ih
    obtain ⟨ψ, gc, hψ, hgc⟩ := exists_subseq_tendstoNear (f := fun n => f c (φ n)) (hU c)
      fun x hx k => (hb c x hx k).imp fun V hV => ⟨hV.1, hV.2.comp_index φ⟩
    refine ⟨φ ∘ ψ, Function.update g c gc, hφ.comp hψ, fun e he x hx => ?_⟩
    rcases eq_or_ne e c with rfl | hne
    · rw [Function.update_self]
      exact hgc x hx
    · rw [Function.update_of_ne hne]
      exact (hg e ((Finset.mem_insert.1 he).resolve_left hne) x hx).comp_tendsto
        hψ.tendsto_atTop (Eventually.of_forall fun _ => rfl)

end GaugeAnalysis
