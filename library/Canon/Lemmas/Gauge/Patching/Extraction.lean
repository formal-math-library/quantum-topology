/-
Diagonal subsequences, and subsequences of solutions of an equation for the differential that
converge with all derivatives on an open set of a manifold.
-/
import Canon.Lemmas.Gauge.Patching.Bootstrap
import Canon.Lemmas.Gauge.Patching.ManifoldConvergence
import Mathlib.Topology.Bases

/-!
# Extraction of limits on a manifold

Local compactness from an equation for the differential gives, by a diagonal argument over a
countable cover, one subsequence that converges with all derivatives near every point of an open
set of a manifold.  Applied to the overlaps of the trivialising sets this gives the limit cocycle
in Uhlenbeck's compactness theorem.

## Main results

* `SmoothConvergence.exists_diagonal_subseq`: one subsequence for countably many properties.
* `SmoothConvergence.TendstoNearM.of_chart`: convergence in a chart around another point.
* `SmoothConvergence.TendstoNearM.comp_tendsto`: passing to a subsequence.
* `SmoothConvergence.exists_subseq_tendstoNearM_of_fderiv_eq`: the extraction.
-/

open Filter Set Metric
open scoped Topology ContDiff Manifold

namespace SmoothConvergence

/-- One subsequence has countably many properties, when each can be reached from any subsequence
by passing to a further one and is kept by passing to further ones and changing finitely many
terms. -/
theorem exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hext : ∀ m φ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P m (φ ∘ ψ))
    (hsub : ∀ m φ φ' σ, P m φ → Tendsto σ atTop atTop → φ' =ᶠ[atTop] φ ∘ σ → P m φ') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P m φ := by
  choose! ψ hψ hP using hext
  let Φ : ℕ → ℕ → ℕ := fun m => Nat.rec (ψ 0 id) (fun m φ => φ ∘ ψ (m + 1) φ) m
  have hmono : ∀ m, StrictMono (Φ m) := by
    intro m
    induction m with
    | zero => exact hψ 0 id strictMono_id
    | succ m ih => exact ih.comp (hψ (m + 1) _ ih)
  have hPm : ∀ m, P m (Φ m) := by
    intro m
    cases m with
    | zero => exact hP 0 id strictMono_id
    | succ m => exact hP (m + 1) _ (hmono m)
  have hfactor : ∀ m n, m ≤ n → ∃ τ : ℕ → ℕ, StrictMono τ ∧ Φ n = Φ m ∘ τ := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ n _ ih =>
      obtain ⟨τ, hτ, he⟩ := ih
      refine ⟨τ ∘ ψ (n + 1) (Φ n), hτ.comp (hψ (n + 1) _ (hmono n)), ?_⟩
      show Φ n ∘ ψ (n + 1) (Φ n) = Φ m ∘ (τ ∘ ψ (n + 1) (Φ n))
      rw [← Function.comp_assoc, ← he]
  choose! τ hτ hτe using hfactor
  refine ⟨fun n => Φ n n, strictMono_nat_of_lt_succ fun n => ?_, fun m => ?_⟩
  · show Φ n n < Φ n (ψ (n + 1) (Φ n) (n + 1))
    exact hmono n (lt_of_lt_of_le n.lt_succ_self ((hψ (n + 1) _ (hmono n)).id_le _))
  · refine hsub m (Φ m) _ (fun n => if m ≤ n then τ m n n else n) (hPm m) ?_ ?_
    · refine tendsto_atTop_mono (fun n => ?_) tendsto_id
      split_ifs with h
      · exact (hτ m n h).id_le n
      · exact le_refl n
    · filter_upwards [eventually_ge_atTop m] with n hn
      rw [Function.comp_apply, if_pos hn, hτe m n hn]
      rfl

variable {ι : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : ι → M → F} {g : M → F}

/-- Convergence in the chart at `x` around the image of `y` is convergence near `y`. -/
theorem TendstoNearM.of_chart [IsManifold I ∞ M] {x y : M} (hy : y ∈ (extChartAt I x).source)
    (h : TendstoNear l (fun i => f i ∘ (extChartAt I x).symm) (g ∘ (extChartAt I x).symm)
      (extChartAt I x y)) : TendstoNearM I l f g y := by
  set ex := extChartAt I x
  set ey := extChartAt I y
  set O : Set E := ey.target ∩ ey.symm ⁻¹' ex.source
  have hO : IsOpen O := (continuousOn_extChartAt_symm y).isOpen_inter_preimage
    (isOpen_extChartAt_target y) (isOpen_extChartAt_source x)
  have hyO : ey y ∈ O := ⟨mem_extChartAt_target y, by
    rw [mem_preimage, extChartAt_to_inv y]; exact hy⟩
  have hφ : ContDiffOn ℝ ∞ (ex ∘ ey.symm) O := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := x)).comp
      ((contMDiffOn_extChartAt_symm y).mono inter_subset_left) fun z hz => ?_)
    rw [← extChartAt_source I]
    exact hz.2
  have hpt : (ex ∘ ey.symm) (ey y) = ex y := by rw [Function.comp_apply, extChartAt_to_inv y]
  refine ((hpt.symm ▸ h).comp_right hO hyO hφ).congr (hO.mem_nhds hyO)
    (Eventually.of_forall fun i z hz => ?_) fun z hz => ?_
  · simp only [Function.comp_apply]
    rw [ex.left_inv hz.2]
  · simp only [Function.comp_apply]
    rw [ex.left_inv hz.2]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] in
/-- Convergence passes to subsequences, and to families that agree eventually. -/
theorem TendstoNearM.comp_tendsto {κ : Type*} {l' : Filter κ} {σ : κ → ι} {f' : κ → M → F}
    {x : M} (h : TendstoNearM I l f g x) (hσ : Tendsto σ l' l)
    (hf : ∀ᶠ k in l', f' k = f (σ k)) : TendstoNearM I l' f' g x := by
  obtain ⟨V, hV, hxV, hfV, hgV, hd⟩ := h
  refine ⟨V, hV, hxV, ?_, hgV, fun k j hj ε hε => ?_⟩
  · filter_upwards [hf, hσ.eventually hfV] with i hi hi'
    rw [hi]; exact hi'
  · filter_upwards [hf, hσ.eventually (hd k j hj ε hε)] with i hi hi'
    rw [hi]; exact hi'

variable [IsManifold I ∞ M] [SecondCountableTopology M] {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Extraction.**  Let the maps `u n` have values in a compact set on the open set `U` and
solve, in the chart at every point of `U`, an equation `du n = Φ (u n, p n)` with coefficients
that converge with all derivatives.  Then a subsequence converges with all derivatives near
every point of `U`. -/
theorem exists_subseq_tendstoNearM_of_fderiv_eq {U : Set M} {u : ℕ → M → F}
    {S : Set F} (hS : IsCompact S) {Φ : F × P → E →L[ℝ] F} (hΦ : ContDiff ℝ ∞ Φ)
    (hloc : ∀ x ∈ U, ∃ (O : Set E) (p : ℕ → E → P) (q : E → P), IsOpen O ∧
      extChartAt I x x ∈ O ∧ (∀ z ∈ O, TendstoNear atTop p q z) ∧
      ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (u n ∘ (extChartAt I x).symm) O ∧
        ∀ z ∈ O, u n ((extChartAt I x).symm z) ∈ S ∧
          _root_.fderiv ℝ (u n ∘ (extChartAt I x).symm) z =
            Φ (u n ((extChartAt I x).symm z), p n z)) :
    ∃ (φ : ℕ → ℕ) (v : M → F), StrictMono φ ∧
      ∀ x ∈ U, TendstoNearM I atTop (fun n => u (φ n)) v x := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  choose! O p q hO hxO hp hu using hloc
  have hr' : ∀ x ∈ U, ∃ r > 0, closedBall (extChartAt I x x) r ⊆ O x := fun x hx =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((hO x hx).mem_nhds (hxO x hx))
  choose! r hr hrO using hr'
  let N : M → Set M := fun x => (extChartAt I x).source ∩
    extChartAt I x ⁻¹' ball (extChartAt I x x) (r x)
  have hN : ∀ x ∈ U, N x ∈ 𝓝[U] x := fun x hx => mem_nhdsWithin_of_mem_nhds
    (inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ (hr x hx))))
  obtain ⟨t, htU, htc, htcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hN
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨id, fun _ => 0, strictMono_id, fun x hx => ?_⟩
    simpa using htcov hx
  obtain ⟨c, rfl⟩ := htc.exists_eq_range hne
  have hcU : ∀ m, c m ∈ U := fun m => htU (mem_range_self m)
  have hext : ∀ m (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ w : M → F, ∀ y ∈ N (c m), TendstoNearM I atTop (fun n => u ((φ ∘ ψ) n)) w y := by
    intro m φ hφ
    obtain ⟨ψ, w, hψ, hw⟩ := exists_subseq_tendstoNear_of_fderiv_eq (hO _ (hcU m))
      (hrO _ (hcU m)) hΦ hS
      (f := fun n => u (φ n) ∘ (extChartAt I (c m)).symm) (p := fun n => p (c m) (φ n))
      (q := q (c m))
      (fun z hz => by
        obtain ⟨V, hV, hzV, hpV, hqV, hd⟩ := hp _ (hcU m) z (hrO _ (hcU m) hz)
        exact ⟨V, hV, hzV, hφ.tendsto_atTop.eventually hpV, hqV,
          fun k j hj ε hε => hφ.tendsto_atTop.eventually (hd k j hj ε hε)⟩)
      (hφ.tendsto_atTop.eventually (hu _ (hcU m)))
    refine ⟨ψ, hψ, fun y => w (extChartAt I (c m) y), fun y hy => TendstoNearM.of_chart hy.1 ?_⟩
    refine (hw _ hy.2).congr ((isOpen_extChartAt_target (c m)).mem_nhds
      ((extChartAt I (c m)).map_source hy.1)) (Eventually.of_forall fun n z _ => rfl)
      fun z hz => ?_
    simp only [Function.comp_apply]
    rw [(extChartAt I (c m)).right_inv hz]
  obtain ⟨φ, hφ, hall⟩ := exists_diagonal_subseq
    (P := fun m φ => ∃ w, ∀ y ∈ N (c m), TendstoNearM I atTop (fun n => u (φ n)) w y) hext
    (fun m φ φ' σ hw hσ he => by
      obtain ⟨w, hw⟩ := hw
      exact ⟨w, fun y hy => (hw y hy).comp_tendsto hσ (he.mono fun n hn => by rw [hn]; rfl)⟩)
  choose w hw using hall
  have hlim : ∀ m, ∀ y ∈ N (c m), Tendsto (fun n => u (φ n) y) atTop (𝓝 (w m y)) := by
    intro m y hy
    obtain ⟨W, hW, hWε⟩ := (hw m y hy).exists_nhds_norm_sub_lt
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hWε ε hε] with n hn
    rw [dist_eq_norm]
    exact hn y (mem_of_mem_nhds hW)
  refine ⟨φ, fun y => limUnder atTop fun n => u (φ n) y, hφ, fun x hx => ?_⟩
  obtain ⟨_, ⟨m, rfl⟩, hxm⟩ := mem_iUnion₂.1 (htcov hx)
  have hopen : IsOpen (N (c m)) :=
    (continuousOn_extChartAt (c m)).isOpen_inter_preimage (isOpen_extChartAt_source _) isOpen_ball
  exact (hw m x hxm).congr (hopen.mem_nhds hxm) (Eventually.of_forall fun n z _ => rfl)
    fun z hz => (hlim m z hz).limUnder_eq

end SmoothConvergence
