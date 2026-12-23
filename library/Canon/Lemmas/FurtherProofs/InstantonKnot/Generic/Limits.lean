/-
Limits of connections on a marked bundle with bounds in axial gauges.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.CriticalLimit
import Canon.Lemmas.GaugeAnalysis.CritFinite.Isolation

/-!
# Limits of connections on a marked bundle

On a closed manifold let connections on one marked bundle be bounded with all derivatives in axial
gauges on finitely many patches that cover.  Then a subsequence converges with all derivatives after
automorphisms that are compatible with the marking.

## Main results

* `FurtherProofs.InstantonKnot.tendstoNear_carriedForm`: a fixed automorphism keeps limits.
* `FurtherProofs.InstantonKnot.carriedForm_carriedForm`: products of isomorphisms.
* `FurtherProofs.InstantonKnot.exists_limit_of_isBoundedFamily`: the limit.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb GaugeAnalysis SmoothConvergence
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A}

/-- **A fixed automorphism keeps limits with all derivatives.** -/
theorem tendstoNear_carriedForm {Q : BifoldBundle A} {σ : FrameZeroForm A} (hσ : P.IsBundleIso Q σ)
    {ι : Type*} {l : Filter ι} {B : ι → FrameOneForm A} {B₀ : FrameOneForm A} {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) {μ : Fin 3}
    (h : TendstoNear l (fun n y => B n i y μ) (fun y => B₀ i y μ) x) :
    TendstoNear l (fun n y => Marking.carriedForm σ (B n) i y μ)
      (fun y => Marking.carriedForm σ B₀ i y μ) x := by
  have hc := tendstoNear_const (l := l) (A.isOpen_domain i) hx (hσ.1 i)
  exact (tendstoNear_mul (tendstoNear_sub (tendstoNear_mul hc h)
    (tendstoNear_fderiv_apply hc (EuclideanSpace.single μ (1 : ℝ)))) (tendstoNear_star hc)).congr
      ((A.isOpen_domain i).mem_nhds hx)
      (Eventually.of_forall fun n y hy => if_pos hy) fun y hy => if_pos hy

/-- **A connection carried twice** is carried by the product. -/
theorem carriedForm_carriedForm {Q R : BifoldBundle A} {τ σ : FrameZeroForm A}
    (hτ : P.IsBundleIso Q τ) (hσ : Q.IsBundleIso R σ) (B : FrameOneForm A) :
    Marking.carriedForm σ (Marking.carriedForm τ B) =
      Marking.carriedForm (fun i x => σ i x * τ i x) B :=
  eq_carriedForm_of_carries (BifoldConnection.isBundleIso_trans hτ hσ).2.1
    (fun i x hx => funext fun μ => by simp [Marking.carriedForm, hx])
    (BifoldConnection.carries_trans hτ.1 hσ.1 (Marking.carries_carriedForm hτ)
      (Marking.carries_carriedForm hσ))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {U w : Set M}
  {L : SpinLift P (U \ (∅ ∪ w))} {s : Finset (Patch A)}

/-- **Limits of connections.**  Let the markings of the bundle fall in finitely many classes.  If
connections are bounded with all derivatives in axial gauges, a subsequence converges after
automorphisms compatible with the marking. -/
theorem exists_limit_of_isBoundedFamily (hcov : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))
    (hfin : ∃ t : Set (SpinLift P (U \ (∅ ∪ w))), t.Finite ∧ (∀ L ∈ t, L.IsMarking U w) ∧
      ∀ L : SpinLift P (U \ (∅ ∪ w)), L.IsMarking U w →
        ∃ L₀ ∈ t, L.IsCompatible L₀ (U \ (∅ ∪ w)) fun _ _ => 1)
    (hL : L.IsMarking U w) {B : ℕ → FrameOneForm A} (hB : ∀ n, P.IsConnection (B n))
    {u : ℕ → Patch A → Coord 3 → End3} (hu : ∀ n (a : Patch A), a.IsGauge (B n) (u n a))
    (hbd : ∀ k, ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n a) μ) (cube 3 r)) :
    ∃ (φ : ℕ → ℕ) (τ : ℕ → FrameZeroForm A) (B₀ : FrameOneForm A), StrictMono φ ∧
      (∀ n, P.IsBundleIso P (τ n) ∧ L.IsCompatible L (U \ (∅ ∪ w)) (τ n)) ∧ P.IsConnection B₀ ∧
      ∀ i μ, ∀ x ∈ A.domain i, TendstoNear atTop
        (fun n y => Marking.carriedForm (τ n) (B (φ n)) i y μ) (fun y => B₀ i y μ) x := by
  classical
  obtain ⟨φ, gch, hφ, hgch⟩ := exists_subseq_tendstoNear_frameChange
    (P := fun _ => P) hB (fun n b _ => hu n b) hbd
  obtain ⟨ψ, α, hψ, hα⟩ := exists_subseq_tendstoNear_finite (σ := s × Fin 3)
    (U := fun _ => cube 3 1) (fun _ => isOpen_cube 1)
    (fun e n => e.1.1.gaugedForm (B (φ n)) (u (φ n) e.1.1) e.2) fun e x hx k => by
      obtain ⟨r, hr, hxr⟩ := exists_lt_one_mem_cube hx
      exact ⟨cube 3 r, (isOpen_cube r).mem_nhds hxr, (hbd k e.1 e.1.2 e.2 r hr).comp_index φ⟩
  set φ₁ := φ ∘ ψ
  have hch : ∀ b ∈ s, ∀ d ∈ s, ∀ x ∈ (b.overlap d 1 le_rfl).set,
      TendstoNear atTop (fun n => b.frameChange d P (u (φ₁ n))) (gch b d) x :=
    fun b hb d hd x hx =>
      (hgch b hb d hd x hx).comp_tendsto hψ.tendsto_atTop (Eventually.of_forall fun _ => rfl)
  obtain ⟨ρ, hρ⟩ := exists_patchPartition s hcov
  have hframe : ∀ n, IsFrameField s (u n) := fun n b _ => ⟨(hu n b).1, (hu n b).2.1⟩
  -- gauges to which all late ones are close
  have hclose := eventually_frameChange_close (l := atTop ×ˢ atTop)
    (P := fun _ : ℕ × ℕ => P) (Q := fun _ => P)
    (u := fun ij => u (φ₁ ij.1)) (w := fun ij => u (φ₁ ij.2))
    (show (7 / 8 : ℝ) < 1 by norm_num)
    (fun b hb d hd x hx => ⟨gch b d,
      (hch b hb d hd x hx).comp_tendsto tendsto_fst (Eventually.of_forall fun _ => rfl),
      (hch b hb d hd x hx).comp_tendsto tendsto_snd (Eventually.of_forall fun _ => rfl)⟩)
    (half_pos retractionRadius_pos)
  rw [prod_atTop_atTop_eq, eventually_atTop] at hclose
  obtain ⟨⟨N₁, N₂⟩, hN⟩ := hclose
  set N := max N₁ N₂
  set v₁ := u (φ₁ N)
  have hcl : ∀ n, ∀ b ∈ s, ∀ d ∈ s, ∀ x ∈ (b.overlap d (7 / 8) (by norm_num)).set,
      ‖b.frameChange d P (u (φ₁ (N + n))) x - b.frameChange d P v₁ x‖ ≤ retractionRadius / 2 :=
    fun n => hN (N + n, N) ⟨(le_max_left _ _).trans (Nat.le_add_right N n), le_max_right _ _⟩
  choose τ hτ hτv using fun n => exists_isBundleIso_intertwiner hρ (hframe (φ₁ (N + n)))
    (hframe (φ₁ N)) (half_lt_self retractionRadius_pos) (hcl n)
  obtain ⟨θ, L₀, hθ, -, hcomp⟩ := exists_subseq_marking hfin (fun _ => L) (fun _ => hL) τ hτ
  set φ₂ : ℕ → ℕ := fun n => N + θ n
  have hφ₂ : StrictMono φ₂ := hθ.const_add N
  set C : ℕ → FrameOneForm A := fun n => Marking.carriedForm (τ (θ n)) (B (φ₁ (φ₂ n)))
  have hC : ∀ n, P.IsConnection (C n) := fun n =>
    Marking.isConnection_carriedForm (hτ (θ n)) (hB _)
  -- the limit
  have hpatch : ∀ b ∈ s, ∃ G : Fin 3 → Coord 3 → End3, ∀ μ, ∀ x ∈ cube 3 (3 / 4),
      TendstoNear atTop (fun n => b.pullForm (C n) μ) (G μ) x := by
    intro b hb
    obtain ⟨v₀, hv₀⟩ := b.exists_tendstoNear_intertwiner hρ hb (hframe (φ₁ N))
      (half_lt_self retractionRadius_pos) (P := fun _ => P)
      (u := fun n => u (φ₁ (φ₂ n))) (g := gch b) (fun n => hcl (θ n) b hb)
      fun d hd y hy => (hch b hb d hd y (b.overlap_mono d (by norm_num) le_rfl hy)).comp_tendsto
        hφ₂.tendsto_atTop (Eventually.of_forall fun _ => rfl)
    exact b.exists_tendstoNear_pullForm (fun n => hτ (θ n))
      (fun n => Marking.carries_carriedForm (hτ (θ n))) (fun n => (hu _ b).1)
      (fun n => (hu _ b).2.1) (hu (φ₁ N) b).1 (hu (φ₁ N) b).2.1
      (fun n y hy => hτv (θ n) b hb y hy) hv₀
      (α := fun μ => α (⟨b, hb⟩, μ)) fun μ x hx =>
        (hα (⟨b, hb⟩, μ) x (cube_mono (by norm_num) hx)).comp_tendsto hφ₂.tendsto_atTop
          (Eventually.of_forall fun _ => rfl)
  obtain ⟨C₀, hC₀, hnear⟩ := exists_connection_limit hC
    fun i μ x hx => exists_tendstoNear_component hcov hC hpatch i μ hx
  -- back to the marking
  have hσ := isBundleIso_star (hτ (θ 0))
  have hσL := BifoldConnection.isCompatible_symm (hτ (θ 0)) (hcomp 0)
  refine ⟨φ₁ ∘ φ₂, fun n i x => star (τ (θ 0) i x) * τ (θ n) i x, Marking.carriedForm _ C₀,
    (hφ.comp hψ).comp hφ₂, fun n => ⟨BifoldConnection.isBundleIso_trans (hτ (θ n)) hσ,
      BifoldConnection.isCompatible_trans hσ subset_rfl (hcomp n) hσL⟩,
    Marking.isConnection_carriedForm hσ hC₀, fun i μ x hx => ?_⟩
  refine (tendstoNear_carriedForm hσ hx (hnear i μ x hx)).congr univ_mem
    (Eventually.of_forall fun n y _ => ?_) fun y _ => rfl
  exact (congrFun (congrFun (congrFun (carriedForm_carriedForm (hτ (θ n)) hσ _) i) y) μ).symm

end FurtherProofs.InstantonKnot

end
