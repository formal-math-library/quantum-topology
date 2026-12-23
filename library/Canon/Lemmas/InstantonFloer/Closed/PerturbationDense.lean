/-
A dense sequence of cylinder data and the weights of a space of holonomy perturbations.
-/
import Canon.InstantonFloer.Closed.Perturbation
import Canon.Lemmas.FloerAnalysis.CPT.SmoothAscoli
import Canon.Lemmas.Gauge.Patching.SmoothConvergence
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Spaces of holonomy perturbations from bounds on single cylinder functions

On a closed manifold there is a sequence of cylinder data that is dense in the smooth topology:
the derivatives of the solid tori in a Euclidean embedding of `M`, of the functions of the
holonomies and of the densities on fixed compact sets place the data in a second countable space,
and composition with a smooth function near the image of `M` keeps convergence with all
derivatives.  Countably many sequences of constants are dominated, up to constants, by one
sequence of weights, so bounds for each cylinder function give a space of perturbations.

## Main results

* `InstantonFloer.Closed.exists_dense_cylinderData`: the dense sequence.
* `InstantonFloer.Closed.exists_perturbationSpace_of_bounds`: the space of perturbations.
-/

open scoped Manifold ContDiff Quaternion Topology Real
open Set Filter Metric MeasureTheory TopologicalSpace

noncomputable section

namespace InstantonFloer.Closed

/-- The plane of the disc. -/
private abbrev Disc : Type := EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Cylinder data exist: those without loops. -/
theorem nonempty_cylinderData : Nonempty (CylinderData M) := by
  let f : ContDiffBump (0 : Disc) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  exact ⟨{
    l := 0
    q := Fin.elim0
    h := fun _ => 0
    μ := f.normed volume
    contMDiff_q := fun j => j.elim0
    periodic_q := fun j => j.elim0
    immersion_q := fun j => j.elim0
    base_q := ⟨1, one_pos, fun j => j.elim0⟩
    contDiff_h := contDiff_const
    invariant_h := fun _ _ _ => rfl
    contDiff_μ := f.contDiff_normed
    nonneg_μ := f.nonneg_normed
    support_μ := ⟨1 / 2, by norm_num, fun y hy => by
      refine Function.notMem_support.1 fun h => ?_
      rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h
      exact absurd h hy.not_gt⟩
    integral_μ := f.integral_normed }⟩

/-- The derivatives of a density vanish off the closed unit disc. -/
theorem CylinderData.iteratedFDeriv_μ_eq_zero (D : CylinderData M) (i : ℕ) {y : Disc}
    (hy : 1 < ‖y‖) : iteratedFDeriv ℝ i D.μ y = 0 := by
  obtain ⟨r, hr, h⟩ := D.support_μ
  have hsub : tsupport D.μ ⊆ closedBall 0 r := closure_minimal (fun z hz => by
    rw [mem_closedBall_zero_iff]
    exact (not_le.1 fun hle => hz (h z hle)).le) isClosed_closedBall
  refine Function.notMem_support.1 fun hs => ?_
  have := mem_closedBall_zero_iff.1 (hsub (support_iteratedFDeriv_subset i hs))
  linarith

variable [IsManifold (𝓡 3) ∞ M]

/-- **A dense sequence of cylinder data** of a fixed number of loops: countably many data approach
every one with all derivatives. -/
theorem exists_countable_dense_cylinderData [CompactSpace M] [T2Space M] (l : ℕ) :
    ∃ s : Set (CylinderData M), s.Countable ∧ ∀ D : CylinderData M, D.l = l →
      ∀ (N : ℕ) (Φ : Fin N → M → ℝ), (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Φ n)) →
        ∀ k : ℕ, ∃ D' ∈ s, D.IsNear D' Φ k := by
  classical
  obtain ⟨m, ι, hι, hemb, hdι⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  let S := {D : CylinderData M // D.l = l}
  let tori : S → ℝ × Disc → Fin l → EuclideanSpace ℝ (Fin m) := fun x p j =>
    ι (x.1.q (Fin.cast x.2.symm j) p.1 p.2)
  let hfun : S → (Fin l → ℍ[ℝ]) → ℝ := fun x v => x.1.h fun j => v (Fin.cast x.2 j)
  have htori : ∀ x, ContDiff ℝ ∞ (tori x) := fun x => contDiff_pi.2 fun j =>
    contMDiff_iff_contDiff.1 (hι.comp (x.1.contMDiff_q (Fin.cast x.2.symm j)))
  have hhfun : ∀ x, ContDiff ℝ ∞ (hfun x) := fun x =>
    x.1.contDiff_h.comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℍ[ℝ] _)
  let K₁ : Set (ℝ × Disc) := Icc (-1) (2 * π + 1) ×ˢ closedBall 0 2
  let K₂ : Set (Fin l → ℍ[ℝ]) := closedBall 0 2
  let K₃ : Set Disc := closedBall 0 1
  have : CompactSpace K₁ :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_closedBall _ _))
  have : CompactSpace K₂ := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace K₃ := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hsc : ∀ (A B : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] (i : ℕ),
      SecondCountableTopology (A [×i]→L[ℝ] B) := by
    intro A B _ _ _ _ _ _ i
    have := FloerAnalysis.SmoothAscoli.finiteDimensional_cmm (E := A) (F := B) i
    have := FiniteDimensional.proper ℝ (A [×i]→L[ℝ] B)
    infer_instance
  have := hsc (ℝ × Disc) (Fin l → EuclideanSpace ℝ (Fin m))
  have := hsc (Fin l → ℍ[ℝ]) ℝ
  have := hsc Disc ℝ
  have hcont : ∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
      [NormedSpace ℝ B] {f : A → B}, ContDiff ℝ ∞ f → ∀ (K : Set A) (i : ℕ),
      Continuous (K.domRestrict (iteratedFDeriv ℝ i f)) := fun hf K i =>
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp continuous_subtype_val
  let Ψ : S → (i : ℕ) → C(K₁, (ℝ × Disc) [×i]→L[ℝ] (Fin l → EuclideanSpace ℝ (Fin m))) ×
      C(K₂, (Fin l → ℍ[ℝ]) [×i]→L[ℝ] ℝ) × C(K₃, Disc [×i]→L[ℝ] ℝ) := fun x i =>
    (⟨_, hcont (htori x) K₁ i⟩, ⟨_, hcont (hhfun x) K₂ i⟩, ⟨_, hcont x.1.contDiff_μ K₃ i⟩)
  let : TopologicalSpace S := .induced Ψ inferInstance
  have : SecondCountableTopology S := secondCountableTopology_induced _ _ Ψ
  obtain ⟨s, hsct, hsd⟩ := exists_countable_dense S
  refine ⟨Subtype.val '' s, hsct.image _, ?_⟩
  intro D hD N Φ hΦ k
  subst hD
  obtain ⟨u, hus, hu⟩ := mem_closure_iff_seq_limit.1 (hsd ⟨D, rfl⟩)
  have hlim : ∀ i, Tendsto (fun n => Ψ (u n) i) atTop (𝓝 (Ψ ⟨D, rfl⟩ i)) :=
    tendsto_pi_nhds.1 ((continuous_induced_dom.tendsto _).comp hu)
  have h1 : ∀ i, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (tori (u n)))
      (iteratedFDeriv ℝ i (tori ⟨D, rfl⟩)) atTop K₁ := fun i =>
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2
      (ContinuousMap.tendsto_iff_tendstoUniformly.1 (hlim i).fst_nhds)
  have h2 : ∀ i, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (hfun (u n)))
      (iteratedFDeriv ℝ i (hfun ⟨D, rfl⟩)) atTop K₂ := fun i =>
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2
      (ContinuousMap.tendsto_iff_tendstoUniformly.1 (hlim i).snd_nhds.fst_nhds)
  have h3 : ∀ i, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (u n).1.μ)
      (iteratedFDeriv ℝ i D.μ) atTop K₃ := fun i =>
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2
      (ContinuousMap.tendsto_iff_tendstoUniformly.1 (hlim i).snd_nhds.snd_nhds)
  have hε : (0 : ℝ) < 1 / (k + 1) := by positivity
  -- the derivatives of a smooth function along the tori converge near the fundamental domain
  have hq : ∀ (j : Fin D.l) (n : Fin N) (i : ℕ), TendstoUniformlyOn
      (fun a => iteratedFDeriv ℝ i
        fun p : ℝ × Disc => Φ n ((u a).1.q (Fin.cast (u a).2.symm j) p.1 p.2))
      (iteratedFDeriv ℝ i fun p : ℝ × Disc => Φ n (D.q j p.1 p.2)) atTop
      (Icc 0 (2 * π) ×ˢ closedBall 0 1) := by
    intro j n i
    have : Nonempty M := ⟨D.q j 0 0⟩
    obtain ⟨U, r, hU, hr, hmem, hinv⟩ :=
      Manifold.exists_smooth_retraction_of_embedding hι hemb.injective hdι
    let Θ : (Fin D.l → EuclideanSpace ℝ (Fin m)) → ℝ := fun v => Φ n (r (v j))
    have hΘ : ContDiffOn ℝ ∞ Θ ((fun v => v j) ⁻¹' U) :=
      (contMDiffOn_iff_contDiffOn.1 ((hΦ n).comp_contMDiffOn hr)).comp
        (contDiff_apply ℝ (EuclideanSpace ℝ (Fin m)) j).contDiffOn fun v hv => hv
    refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).1 fun W hW z hz => ?_
    have hV : IsOpen (Ioo (-1 : ℝ) (2 * π + 1) ×ˢ ball (0 : Disc) 2) :=
      isOpen_Ioo.prod isOpen_ball
    have hzV : z ∈ Ioo (-1 : ℝ) (2 * π + 1) ×ˢ ball (0 : Disc) 2 :=
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hz.2])⟩
    have hconv : SmoothConvergence.TendstoNear atTop (fun a => tori (u a)) (tori ⟨D, rfl⟩) z := by
      refine ⟨_, hV, hzV, Eventually.of_forall fun a => (htori _).contDiffOn,
        (htori _).contDiffOn, fun _ b _ δ hδ => ?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h1 b) δ hδ] with a ha p hp
      rw [iteratedFDeriv_sub_apply ((htori _).of_le (by exact_mod_cast le_top)).contDiffAt
        ((htori _).of_le (by exact_mod_cast le_top)).contDiffAt, ← dist_eq_norm, dist_comm]
      exact ha p (prod_mono Ioo_subset_Icc_self ball_subset_closedBall hp)
    obtain ⟨O, hO, hOc⟩ := (hconv.comp (hU.preimage (continuous_apply j)) hΘ
      (hmem _)).tendstoUniformlyOn_iteratedFDeriv
    refine ⟨O, mem_nhdsWithin_of_mem_nhds hO, ?_⟩
    simp only [tori, Θ, Function.comp_def, hinv, Fin.cast_refl, id_eq] at hOc
    exact hOc i W hW
  have hsmall : ∀ᶠ a in atTop, ∀ i ∈ Finset.range (k + 1),
      (∀ j n, ∀ p ∈ Icc 0 (2 * π) ×ˢ closedBall (0 : Disc) 1,
        dist (iteratedFDeriv ℝ i (fun p : ℝ × Disc => Φ n (D.q j p.1 p.2)) p)
          (iteratedFDeriv ℝ i
            (fun p : ℝ × Disc => Φ n ((u a).1.q (Fin.cast (u a).2.symm j) p.1 p.2)) p) <
            1 / (k + 1)) ∧
      (∀ w ∈ K₂, dist (iteratedFDeriv ℝ i (hfun ⟨D, rfl⟩) w)
        (iteratedFDeriv ℝ i (hfun (u a)) w) < 1 / (k + 1)) ∧
      ∀ y ∈ K₃, dist (iteratedFDeriv ℝ i D.μ y) (iteratedFDeriv ℝ i (u a).1.μ y) < 1 / (k + 1) :=
    (Finset.eventually_all _).2 fun i _ =>
      (eventually_all.2 fun j => eventually_all.2 fun n =>
        Metric.tendstoUniformlyOn_iff.1 (hq j n i) _ hε).and
      ((Metric.tendstoUniformlyOn_iff.1 (h2 i) _ hε).and
        (Metric.tendstoUniformlyOn_iff.1 (h3 i) _ hε))
  obtain ⟨a, ha⟩ := hsmall.exists
  refine ⟨(u a).1, mem_image_of_mem _ (hus a), (u a).2, fun i hi => ?_⟩
  obtain ⟨haq, hah, haμ⟩ := ha i (Finset.mem_range.2 (by omega))
  refine ⟨fun j n τ y hy => ?_, fun w hw => ?_, fun y => ?_⟩
  · rw [← dist_eq_norm]
    set τ₀ := toIcoMod Real.two_pi_pos 0 τ with hτ₀
    have hper : ∀ (F : ℝ × Disc → ℝ), (∀ (t : ℝ) (z : Disc), F (t + 2 * π, z) = F (t, z)) →
        iteratedFDeriv ℝ i F (τ, y) = iteratedFDeriv ℝ i F (τ₀, y) := by
      intro F hF
      have he : (fun p => F (p + ((toIcoDiv Real.two_pi_pos 0 τ : ℝ) * (2 * π), (0 : Disc)))) =
          F := funext fun p => by
        have hP : Function.Periodic (fun t => F (t, p.2)) (2 * π) := fun t => hF t p.2
        rw [show p + ((toIcoDiv Real.two_pi_pos 0 τ : ℝ) * (2 * π), (0 : Disc)) =
          (p.1 + (toIcoDiv Real.two_pi_pos 0 τ : ℝ) * (2 * π), p.2) from Prod.ext rfl (add_zero _)]
        exact hP.int_mul (toIcoDiv Real.two_pi_pos 0 τ) p.1
      have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) i
        (((toIcoDiv Real.two_pi_pos 0 τ : ℝ) * (2 * π), (0 : Disc))) (τ₀, y)
      rw [he, Prod.mk_add_mk, add_zero,
        show τ₀ + (toIcoDiv Real.two_pi_pos 0 τ : ℝ) * (2 * π) = τ by
          rw [← zsmul_eq_mul, hτ₀, toIcoMod_add_toIcoDiv_zsmul]] at h
      exact h.symm
    rw [hper _ (fun t z => congrArg (Φ n) (D.periodic_q j z t)),
      hper _ (fun t z => congrArg (Φ n) ((u a).1.periodic_q _ z t))]
    refine haq j n (τ₀, y) ⟨?_, mem_closedBall_zero_iff.2 hy⟩
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 τ
    exact ⟨hmem.1, by linarith [hmem.2]⟩
  · rw [← dist_eq_norm]
    exact hah w (mem_closedBall_zero_iff.2 hw)
  · rw [← dist_eq_norm]
    by_cases hy : ‖y‖ ≤ 1
    · exact haμ y (mem_closedBall_zero_iff.2 hy)
    · rw [D.iteratedFDeriv_μ_eq_zero i (not_le.1 hy),
        (u a).1.iteratedFDeriv_μ_eq_zero i (not_le.1 hy), dist_self]
      exact hε

/-- **Cylinder data have a dense sequence** in the smooth topology, with any data as its first
term. -/
theorem exists_dense_cylinderData [CompactSpace M] [T2Space M] (D₁ : CylinderData M) :
    ∃ D : ℕ → CylinderData M, D 0 = D₁ ∧ ∀ (D₀ : CylinderData M) (N : ℕ) (Φ : Fin N → M → ℝ),
      (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Φ n)) → ∀ k : ℕ, ∃ i, D₀.IsNear (D i) Φ k := by
  choose s hs hd using exists_countable_dense_cylinderData (M := M)
  obtain ⟨D, hD⟩ := ((countable_iUnion hs).insert D₁).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun i => Nat.casesOn i D₁ D, rfl, fun D₀ N Φ hΦ k => ?_⟩
  obtain ⟨D', hD', hnear⟩ := hd D₀.l D₀ rfl N Φ hΦ k
  obtain ⟨i, rfl⟩ : D' ∈ range D := hD ▸ Or.inr (mem_iUnion_of_mem _ hD')
  exact ⟨i + 1, hnear⟩

/-- One sequence of positive weights dominates countably many sequences, each up to a constant. -/
theorem exists_weight {κ : Type*} [Encodable κ] (c : κ → ℕ → ℝ) :
    ∃ w : ℕ → ℝ, (∀ i, 0 < w i) ∧ ∀ q, ∃ K, ∀ i, c q i ≤ K * w i := by
  let c' : ℕ → ℕ → ℝ := fun a i => ((Encodable.decode a : Option κ).elim 0 fun q => |c q i|)
  have hc' : ∀ a i, 0 ≤ c' a i := fun a i => by
    simp only [c']
    cases (Encodable.decode a : Option κ) <;> simp
  let w : ℕ → ℝ := fun i => 1 + ∑ a ∈ Finset.range (i + 1), c' a i
  have hw : ∀ i, 1 ≤ w i := fun i => le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hc' a i)
  refine ⟨w, fun i => one_pos.trans_le (hw i), fun q =>
    ⟨1 + ∑ i ∈ Finset.range (Encodable.encode q), c' (Encodable.encode q) i, fun i => ?_⟩⟩
  have hK : 1 ≤ 1 + ∑ i ∈ Finset.range (Encodable.encode q), c' (Encodable.encode q) i :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hc' _ a)
  have hle : c q i ≤ c' (Encodable.encode q) i := by simp [c', le_abs_self]
  refine hle.trans ?_
  by_cases hi : i < Encodable.encode q
  · refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans hK) (hw i))
    exact (Finset.single_le_sum (f := fun i => c' (Encodable.encode q) i) (fun a _ => hc' _ a)
      (Finset.mem_range.2 hi)).trans (le_add_of_nonneg_left zero_le_one)
  · refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans (hw i)) hK)
    exact (Finset.single_le_sum (f := fun a => c' a i) (fun a _ => hc' a i)
      (Finset.mem_range.2 (by omega))).trans (le_add_of_nonneg_left zero_le_one)

variable [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}
  (e : OrientedFrame o)

/-- The Sobolev norms are non-negative. -/
theorem sobolevNorm_nonneg (m : ℕ) (p : ℝ) (b : Form M) : 0 ≤ sobolevNorm e m p b :=
  Real.rpow_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _) _

/-- **A space of perturbations from bounds on single cylinder functions**: if each cylinder
function has a gradient that is smooth on finite-dimensional families and has bounds of the kinds
asked of a family, a dense sequence with dominating weights is a space of perturbations. -/
theorem exists_perturbationSpace_of_bounds [CompactSpace M] [T2Space M] (D₁ : CylinderData M)
    (h : ∀ D : CylinderData M, ∃ G : Form M → Form M,
      (∀ A, IsConnection A → IsGradient e (D.eval e) A (G A)) ∧
      (∀ (n : ℕ) (A : Form M) (b : Fin n → Form M), IsConnection A →
        (∀ k, IsConnection (b k)) →
          ContDiff ℝ ∞ (fun s : Fin n → ℝ => D.eval e (A + ∑ k, s k • b k)) ∧
            ∀ a, ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
              fun p : (Fin n → ℝ) × M => G (A + ∑ k, p.1 k • b k) a p.2) ∧
      (∀ j, ∃ K, ∀ A b, IsConnection A → IsConnection b → HasCBound e 0 1 b →
        |_root_.iteratedDeriv j (fun s : ℝ => D.eval e (A + s • b)) 0| ≤ K) ∧
      (∀ j m, ∃ K, ∀ A b R, IsConnection A → IsConnection b → 0 ≤ R →
        HasCBound e m R A → HasCBound e m 1 b →
          HasCBound e m (K * (1 + R) ^ m) (derivAlong G j A b)) ∧
      (∀ j m p : ℕ, 2 ≤ p → 2 < m * p → ∃ K, ∀ A b,
        IsConnection A → IsConnection b → sobolevNorm e m p b ≤ 1 →
          sobolevNorm e m p (derivAlong G j A b) ≤ K * (1 + sobolevNorm e m p A) ^ m) ∧
      ∃ K, ∀ (p : ℝ) (A A' : Form M), 1 ≤ p → IsConnection A → IsConnection A' →
        sobolevNorm e 0 p (G A - G A') ≤ K * sobolevNorm e 0 p (A - A')) :
    ∃ P : PerturbationSpace e, P.data 0 = D₁ := by
  obtain ⟨data, hdata0, hdense⟩ := exists_dense_cylinderData D₁
  choose G hgrad hsmooth heval hC hS hlip using fun i => h (data i)
  have hS' : ∀ i j m p : ℕ, ∃ K : ℝ, 2 ≤ p → 2 < m * p → ∀ A b,
      IsConnection A → IsConnection b → sobolevNorm e m p b ≤ 1 →
        sobolevNorm e m p (derivAlong (G i) j A b) ≤ K * (1 + sobolevNorm e m p A) ^ m := by
    intro i j m p
    by_cases hp : 2 ≤ p ∧ 2 < m * p
    · obtain ⟨K, hK⟩ := hS i j m p hp.1 hp.2
      exact ⟨K, fun _ _ => hK⟩
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hp⟩
  choose cE hcE using heval
  choose cC hcC using hC
  choose cS hcS using hS'
  choose cL hcL using hlip
  obtain ⟨w, hw, hdom⟩ := exists_weight (κ := ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ Unit) fun q i =>
    match q with
    | .inl j => cE i j
    | .inr (.inl (j, m)) => cC i j m
    | .inr (.inr (.inl (j, m, p))) => cS i j m p
    | .inr (.inr (.inr _)) => cL i
  refine ⟨{
    data := data
    weight := w
    grad := G
    compactSpace := inferInstance
    weight_pos := hw
    isGradient := hgrad
    smooth := hsmooth
    bound_eval := fun j => ?_
    bound_grad_smooth := fun j m => ?_
    bound_grad_sobolev := fun j m p hp hmp => ?_
    lipschitz_grad := ?_
    dense := hdense }, hdata0⟩
  · obtain ⟨K, hK⟩ := hdom (.inl j)
    exact ⟨K, fun i A b hA hb hb1 => (hcE i j A b hA hb hb1).trans (hK i)⟩
  · obtain ⟨K, hK⟩ := hdom (.inr (.inl (j, m)))
    refine ⟨K, fun i A b R hA hb hR hAR hb1 v hv a x => (hcC i j m A b R hA hb hR hAR hb1 v hv a
      x).trans (mul_le_mul_of_nonneg_right (hK i) (by positivity))⟩
  · obtain ⟨K, hK⟩ := hdom (.inr (.inr (.inl (j, m, p))))
    refine ⟨K, fun i A b hA hb hb1 => (hcS i j m p hp hmp A b hA hb hb1).trans
      (mul_le_mul_of_nonneg_right (hK i) (pow_nonneg ?_ _))⟩
    exact add_nonneg zero_le_one (sobolevNorm_nonneg e m p A)
  · obtain ⟨K, hK⟩ := hdom (.inr (.inr (.inr ())))
    exact ⟨K, fun i p A A' hp hA hA' => (hcL i p A A' hp hA hA').trans
      (mul_le_mul_of_nonneg_right (hK i) (sobolevNorm_nonneg e 0 p _))⟩

end InstantonFloer.Closed

end
