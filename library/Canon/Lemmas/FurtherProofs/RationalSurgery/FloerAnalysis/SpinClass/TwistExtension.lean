/-
The transition on one side between lifts of one field that leave out two tuples.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.BandTwist
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerExtension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Compactness.Paracompact

/-!
# One side of two tuples

Let two spinor fields lift one gradient-like field on the level off a disc and off rectangles
about one tuple, respectively another tuple, of points of the circles, and turn along the edges
of the bands as lifts over the caps do.  Their factor is a function of the handlebody without zeros
times an exponential times the exponential of the turning functions of the two tuples.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_twist_extension`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands

open _root_.FloerAnalysis.SpinClass _root_.FloerAnalysis.SpinClass.LowerFlow
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : Bands F L)

omit [CompactSpace M] in
/-- The open band is open in the level and holds the circle. -/
theorem exists_openBand (i : Fin g) (hC : IsCompact (F.circle i)) (hne : (F.circle i).Nonempty) :
    ∃ W, IsOpen W ∧ F.openBand i (B.R i) (B.ε i) = W ∩ F.level ∧ F.circle i ⊆ W := by
  obtain ⟨-, -, ⟨W, hW, hWe⟩, hb0, -⟩ := F.exists_band_disc i (B.isRadius i) (B.ε_pos i)
    (B.ε_le i) (B.crossing i) (B.inj i) (θ₀ := 0) one_pos (by linarith [Real.pi_gt_three])
  refine ⟨W, hW, hWe, fun q hq => ?_⟩
  obtain ⟨θ, rfl⟩ := (mem_circle_iff (B.isRadius i) hC hne).1 hq
  exact (hWe.le (hb0 θ)).1

omit [CompactSpace M] [T2Space M] in
/-- Off the open band of its band the turning function vanishes. -/
theorem turn_of_notMem_openBand (θp θq : Fin g → ℝ) {q : M}
    (h : ∀ i, q ∉ F.openBand i (B.R i) (B.ε i)) : B.turn θp θq q = 0 := by
  by_cases hb : ∃ i, q ∈ B.band i
  · obtain ⟨i, ⟨δ, θ⟩, hp, rfl⟩ := hb
    show B.turn θp θq (B.param i (δ, θ)) = 0
    rw [B.turn_param i θp θq hp, bandTurn_edge _ _ _ _ (B.ε_pos i)]
    by_contra hne
    exact h i ⟨(δ, θ), ⟨abs_lt.1 (lt_of_le_of_ne (abs_le.2 hp.1) hne), mem_univ _⟩, rfl⟩
  · exact B.turn_of_forall_notMem θp θq fun i hi => hb ⟨i, hi⟩

/-- **One side of two tuples.** -/
theorem exists_twist_extension (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) (hC : ∀ i, IsCompact (F.circle i))
    (hne : ∀ i, (F.circle i).Nonempty) {O : Set M} (hO : ∃ U, IsOpen U ∧ O = U ∩ F.level)
    (hOb : ∀ i, Disjoint O (B.band i))
    (hext : ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ i, F.circle i ⊆ W) →
      ContinuousOn q (F.level \ O) → (∀ p ∈ F.level \ O, q p ≠ 0) →
      (∀ p ∈ (F.level \ O) ∩ W, q p = 1) →
      ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
        ∀ p ∈ F.level \ O, A p = q p)
    {η : ℝ} (hη0 : 0 < η) (hη : η < π) (θp θq : Fin g → ℝ)
    {s t : M → ℂ × ℂ} (hs : ContinuousOn s (F.level \ (O ∪ ⋃ i, B.openRect i (θp i) η)))
    (ht : ContinuousOn t (F.level \ (O ∪ ⋃ i, B.openRect i (θq i) η)))
    (hsp : ∀ q ∈ F.level \ (O ∪ ⋃ i, B.openRect i (θp i) η),
      IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0)
    (htp : ∀ q ∈ F.level \ (O ∪ ⋃ i, B.openRect i (θq i) η),
      IsSpinor (L q (w q)) (t q) ∧ t q ≠ 0)
    (hse : ∀ i, B.HasEdgeTurns i s) (hte : ∀ i, B.HasEdgeTurns i t) :
    ∃ A h : M → ℂ, ContinuousOn A F.below ∧ (∀ q ∈ F.below, A q ≠ 0) ∧
      ContinuousOn h (F.level \ (O ∪ ⋃ i, (B.openRect i (θp i) η ∪ B.openRect i (θq i) η))) ∧
      ∀ q ∈ F.level \ (O ∪ ⋃ i, (B.openRect i (θp i) η ∪ B.openRect i (θq i) η)),
        spinorFactor (s q) (t q) =
          A q * Complex.exp (h q) * Complex.exp (2 * π * Complex.I * B.turn θp θq q) := by
  classical
  set P := F.level \ (O ∪ ⋃ i, (B.openRect i (θp i) η ∪ B.openRect i (θq i) η))
  set X : Fin g → Set M := fun i =>
    B.band i \ (B.openRect i (θp i) η ∪ B.openRect i (θq i) η)
  have hbl : ∀ i, B.band i ⊆ F.level := fun i => (B.band_spec i (θ := 0) hη0 hη).2.1
  have hsub : ∀ i θ, B.openRect i θ η ⊆ F.openBand i (B.R i) (B.ε i) := fun i θ =>
    image_mono (Set.prod_mono le_rfl (subset_univ _))
  have hoc : ∀ i, F.openBand i (B.R i) (B.ε i) ⊆ B.band i := fun i =>
    image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl)
  have hbrest : ∀ (θ : Fin g → ℝ) i, ∀ q ∈ B.band i, q ∉ B.openRect i (θ i) η →
      q ∈ F.level \ (O ∪ ⋃ j, B.openRect j (θ j) η) := fun θ i q hq hqi => ⟨hbl i hq, fun h => by
    rcases h with h | h
    · exact disjoint_left.1 (hOb i) h hq
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      by_cases e : i = j
      exacts [hqi (e ▸ hj), disjoint_left.1 (B.disjoint e) hq (hoc j (hsub j _ hj))]⟩
  choose l hlc hle using fun i => B.exists_log_twist i hLc hLi hη0 hη θp θq
    (hs.mono fun q hq => hbrest θp i q hq.1 hq.2) (fun q hq => hsp q (hbrest θp i q hq.1 hq.2))
    (hse i) (ht.mono fun q hq => hbrest θq i q hq.1 hq.2)
    (fun q hq => htp q (hbrest θq i q hq.1 hq.2)) (hte i)
  have hXcl : ∀ i, IsClosed (X i) := fun i => by
    simp only [X]
    rw [← sdiff_inter_sdiff]
    exact (B.band_spec i hη0 hη).2.2.2.inter (B.band_spec i hη0 hη).2.2.2
  have hXd : ∀ {i j : Fin g} {q : M}, q ∈ X i → q ∈ X j → i = j := fun {i j q} hi hj =>
    not_ne_iff.1 fun e => disjoint_left.1 (B.disjoint e) hi.1 hj.1
  let H₀ : M → ℂ := fun q => if h : ∃ i, q ∈ X i then l h.choose q else 0
  have hH₀ : ∀ i, ∀ q ∈ X i, H₀ q = l i q := fun i q hq => by
    have h : ∃ i', q ∈ X i' := ⟨i, hq⟩
    simp only [H₀, dif_pos h]
    rw [hXd h.choose_spec hq]
  obtain ⟨H, hH, hHe⟩ := exists_continuous_eqOn (isClosed_iUnion_of_finite hXcl)
    ((locallyFinite_of_finite X).continuousOn_iUnion hXcl fun i => (hlc i).congr (hH₀ i))
  set μ : M → ℂ := fun q => spinorFactor (s q) (t q)
  have hHμ : ∀ i, ∀ q ∈ X i,
      μ q = Complex.exp (H q) * Complex.exp (2 * π * Complex.I * B.turn θp θq q) := fun i q hq => by
    rw [hHe (mem_iUnion.2 ⟨i, hq⟩), hH₀ i q hq, ← hle i q hq]
  choose W hWo hWe hCW using fun i => B.exists_openBand i (hC i) (hne i)
  have hmemW : ∀ {q : M}, q ∈ F.level → q ∈ ⋃ i, W i →
      ∃ i, q ∈ F.openBand i (B.R i) (B.ε i) := fun {q} hq h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact ⟨i, (hWe i).ge ⟨hi, hq⟩⟩
  have hbW : ∀ i, F.openBand i (B.R i) (B.ε i) ⊆ W i := fun i q hq => ((hWe i).le hq).1
  have hout : ∀ {q : M}, q ∉ ⋃ i, W i → ∀ i, q ∉ F.openBand i (B.R i) (B.ε i) := fun {q} h i hi =>
    h (mem_iUnion.2 ⟨i, hbW i hi⟩)
  let q₁ : M → ℂ := fun q => if q ∈ ⋃ i, W i then 1 else μ q / Complex.exp (H q)
  have hoP : ∀ q ∈ F.level \ O, q ∉ ⋃ i, W i → q ∈ P := fun q hq hqW => ⟨hq.1, fun h => by
    rcases h with h | h
    · exact hq.2 h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hout hqW i (hi.elim (fun a => hsub i _ a) fun a => hsub i _ a)⟩
  have hPsub : ∀ θ : Fin g → ℝ, (∀ i, B.openRect i (θ i) η ⊆
      B.openRect i (θp i) η ∪ B.openRect i (θq i) η) →
      P ⊆ F.level \ (O ∪ ⋃ i, B.openRect i (θ i) η) := fun θ hθ q hq =>
    ⟨hq.1, fun h => hq.2 (h.imp id fun h => iUnion_mono hθ h)⟩
  have hPp := hPsub θp fun i => subset_union_left
  have hPq := hPsub θq fun i => subset_union_right
  have hμc : ContinuousOn μ P :=
    continuousOn_spinorFactor (hs.mono hPp) (ht.mono hPq) fun q hq => (hsp q (hPp hq)).2
  have hμ0 : ∀ q ∈ P, μ q ≠ 0 := fun q hq e => by
    obtain ⟨h1, h2⟩ := hsp q (hPp hq)
    obtain ⟨h3, h4⟩ := htp q (hPq hq)
    have hv : L q (w q) ≠ 0 := fun e =>
      F.ne_zero_of_level hq.1 (hLi q (e.trans (map_zero _).symm))
    exact h4 (by rw [eq_spinorFactor hv h1 h2 h3, show spinorFactor _ _ = 0 from e]; simp)
  have hedge : ∀ i, ∀ q ∈ B.band i, q ∉ ⋃ j, W j → μ q = Complex.exp (H q) := fun i q hq hqW => by
    rw [hHμ i q ⟨hq, fun h => hout hqW i (h.elim (fun a => hsub i _ a) fun a => hsub i _ a)⟩,
      B.turn_of_notMem_openBand θp θq (hout hqW)]
    simp
  have hq₁ : ContinuousOn q₁ (F.level \ O) := by
    have hcl : IsClosed (F.level \ O) := by
      obtain ⟨U, hU, e⟩ := hO
      rw [e, show F.level \ (U ∩ F.level) = F.level \ U by ext q; simp]
      exact F.isClosed_level.sdiff hU
    have hbcl : IsClosed (⋃ i, B.band i) := isClosed_iUnion_of_finite fun i =>
      ((B.band_spec i (θ := 0) hη0 hη).1).isClosed
    refine (ContinuousOn.union_of_isClosed (t := ⋃ i, B.band i) ?_ ?_
      (hcl.sdiff (isOpen_iUnion hWo)) hbcl).mono
      (fun q hq => (em (q ∈ ⋃ i, W i)).elim (fun h => ?_) fun h => Or.inl ⟨hq, h⟩)
    · refine ((hμc.mono fun q hq => hoP q hq.1 hq.2).div
        (Complex.continuous_exp.comp hH).continuousOn fun q _ => Complex.exp_ne_zero _).congr
        fun q hq => if_neg hq.2
    · refine (continuousOn_const (c := (1 : ℂ))).congr fun q hq => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      show (if q ∈ ⋃ i, W i then 1 else _) = 1
      split_ifs with hqW
      · rfl
      · rw [hedge i q hi hqW, div_self (Complex.exp_ne_zero _)]
    · obtain ⟨i, hi⟩ := hmemW hq.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, hoc i hi⟩)
  have hq₁0 : ∀ q ∈ F.level \ O, q₁ q ≠ 0 := fun q hq => by
    show (if q ∈ ⋃ i, W i then (1 : ℂ) else _) ≠ 0
    split_ifs with h
    exacts [one_ne_zero, div_ne_zero (hμ0 q (hoP q hq h)) (Complex.exp_ne_zero _)]
  obtain ⟨A, hA, hA0, hAq⟩ := hext q₁ (⋃ i, W i) (isOpen_iUnion hWo)
    (fun i => (hCW i).trans (subset_iUnion W i)) hq₁ hq₁0 fun q hq => if_pos hq.2
  refine ⟨A, H, hA, hA0, hH.continuousOn, fun q hq => ?_⟩
  rw [hAq q ⟨hq.1, fun h => hq.2 (Or.inl h)⟩]
  show μ q = (if q ∈ ⋃ i, W i then 1 else _) * _ * _
  split_ifs with h
  · obtain ⟨i, hi⟩ := hmemW hq.1 h
    rw [one_mul]
    exact hHμ i q ⟨hoc i hi, fun h' => hq.2 (Or.inr (mem_iUnion.2 ⟨i, h'⟩))⟩
  · rw [B.turn_of_notMem_openBand θp θq (hout h), div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
    simp

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands
