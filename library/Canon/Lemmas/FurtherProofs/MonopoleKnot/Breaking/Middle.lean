/-
Broken limits of monopole trajectories between two places.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Main
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Moves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Transform

/-!
# Trajectories between two places

Trajectories with bounded energy, on longer and longer intervals, which converge near the first
time, and near the last time after gauge transformations, have a subsequence which tends to a broken
path.  The gauge transformations converge, too.

## Main result

* `FurtherProofs.MonopoleKnot.IsMorse.exists_tendsToBroken_between`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Set Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  [ConnectedSpace Y] (hM : IsMorse he u q Ω) {A t₀ : ℝ} {ℓ : ℕ → ℝ} (hℓ : Tendsto ℓ atTop atTop)
  {z : ℕ → ℝ → MonopoleFloer.Field Y}
  (hz : ∀ n, IsFlowIn he u q Ω (Icc (t₀ - 2) (ℓ n - t₀ + 3)) (z n))
  (hE : ∀ n, ∫ t in (t₀ - 2)..(ℓ n - t₀ + 3), fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ A)
include hu hu0 hq hM hℓ hz hE

/-- Broken limits between two places, after gauge transformations. -/
private theorem exists_tendsToBroken_gaugeField :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ (N : ℕ) (τ : Fin N → ℕ → ℝ) (w : Fin N → ℝ → MonopoleFloer.Field Y)
        (x : Fin (N + 1) → MonopoleFloer.Field Y),
        (∀ i, IsSmoothFamily (w i)) ∧ (∀ i, IsSmoothField (x i)) ∧ (∃ i, ∀ n, τ i n = t₀) ∧
        (∃ i, ∀ n, τ i n = ℓ (φ n) - t₀) ∧
        TendsToBroken e (fun n => Icc t₀ (ℓ (φ n) - t₀)) τ
          (fun n s => gaugeField he u (g n) (z (φ n) s)) w x := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hℓ.eventually_ge_atTop (2 * t₀))
  have hle (n : ℕ) : t₀ ≤ ℓ (n + n₀) - t₀ := by linarith [hn₀ (n + n₀) (Nat.le_add_left ..)]
  have hℓ' : Tendsto (fun n => |ℓ (n + n₀) - t₀ - t₀|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_right _ _ (hℓ.comp (tendsto_add_atTop_nat n₀))))
  obtain ⟨φ, hφ, g, hg, N, τ, w, x, hw, hx, hτ, hlim⟩ := hM.exists_tendsToBroken hu hu0 hq
    (I := fun n => Icc t₀ (ℓ (n + n₀) - t₀)) (fun _ => ordConnected_Icc) (fun _ => isClosed_Icc)
    (fun n => nonempty_Icc.2 (hle n)) (z := fun n => z (n + n₀)) (E := A)
    (fun n a ha b hb hab => IsFlowBetween.mono ⟨hz _, hE _⟩ (by linarith [ha.1]) (by linarith)
      (by linarith [hb.2])) (σ := ![fun _ => t₀, fun n => ℓ (n + n₀) - t₀]) (fun i n => by
        fin_cases i
        · exact left_mem_Icc.2 (hle n)
        · exact right_mem_Icc.2 (hle n)) fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simpa [abs_sub_comm] using hℓ'
        · simpa using hℓ'
        · exact absurd rfl hij
  choose j hj using hτ
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (eventually_all.2 hj)
  refine ⟨fun n => φ (n + n₁) + n₀, fun a b hab => Nat.add_lt_add_right
    (hφ (Nat.add_lt_add_right hab n₁)) n₀, fun n => g (n + n₁), fun n => hg _, N,
    fun i n => τ i (n + n₁), w, x, hw, hx, ⟨j 0, fun n => hn₁ _ (Nat.le_add_left ..) 0⟩,
    ⟨j 1, fun n => hn₁ _ (Nat.le_add_left ..) 1⟩,
    hlim.comp (tendsto_add_atTop_nat n₁) fun i s h => ?_⟩
  rwa [← map_add_atTop_eq_nat n₁]

/-- **Trajectories between two places.** -/
theorem IsMorse.exists_tendsToBroken_between {w w' : ℝ → MonopoleFloer.Field Y}
    (hw : IsSmoothFamily w) (hw' : IsSmoothFamily w')
    (h : TendsToPath e (Icc 0 1) (fun n s => z n (t₀ + s)) w) {g : ℕ → Y → ℂ}
    (hg : ∀ n, g n ∈ gaugeGroup Y)
    (h' : TendsToPath e (Icc (-1) 0) (fun n s => gaugeField he u (g n) (z n (ℓ n - t₀ + s))) w') :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (τ : Fin (m + 2) → ℕ → ℝ) (v : Fin (m + 2) → ℝ → MonopoleFloer.Field Y)
      (x : Fin (m + 3) → MonopoleFloer.Field Y) (k : Y → ℂ), StrictMono ψ ∧
      TendsToBroken e (fun n => Icc t₀ (ℓ (ψ n) - t₀)) τ (fun n => z (ψ n)) v x ∧
      (∀ i, IsSmoothFamily (v i)) ∧ (∀ i, IsSmoothField (x i)) ∧ (∀ n, τ 0 n = t₀) ∧
      (∀ n, τ (Fin.last _) n = ℓ (ψ n) - t₀) ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last _ → ∃ s, v i s ≠ v i 0) ∧ k ∈ gaugeGroup Y ∧
      ∀ j, IsSupClose e univ j atTop (fun n => g (ψ n)) fun _ => k := by
  obtain ⟨φ, hφ, f, hf, N, τ, v, x, hv, hx, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩, h1⟩ :=
    exists_tendsToBroken_gaugeField hu hu0 hq hM hℓ hz hE
  have hzs (n : ℕ) : IsSmoothFamily (z n) := (hz n).1.1
  -- the times of the pieces are at the two places or far from them
  have hfirst (i : Fin N) : i₀ ≤ i := by
    by_contra! hi
    obtain ⟨n, hn⟩ := ((h1.tendsto_sub i i₀ hi).eventually_gt_atTop 0).exists
    linarith [(h1.mem i n).1, hi₀ n]
  have hlast (i : Fin N) : i ≤ i₁ := by
    by_contra! hi
    obtain ⟨n, hn⟩ := ((h1.tendsto_sub i₁ i hi).eventually_gt_atTop 0).exists
    linarith [(h1.mem i n).2, hi₁ n]
  have hlow {i : Fin N} (hi : i₀ ≠ i) (s : ℝ) : ∀ᶠ n in atTop, t₀ ≤ τ i n + s :=
    ((h1.tendsto_sub i₀ i ((hfirst i).lt_of_ne hi)).eventually_ge_atTop (-s)).mono fun n hn => by
      linarith [hi₀ n]
  have hup {i : Fin N} (hi : i ≠ i₁) (s : ℝ) : ∀ᶠ n in atTop, τ i n + s ≤ ℓ (φ n) - t₀ :=
    ((h1.tendsto_sub i i₁ ((hlast i).lt_of_ne hi)).eventually_ge_atTop s).mono fun n hn => by
      linarith [hi₁ n]
  have hJ (i : Fin N) (s : ℝ) (hs : ∃ᶠ n in atTop, τ i n + s ∈ Icc t₀ (ℓ (φ n) - t₀)) :
      ∀ᶠ n in atTop, τ i n + s ∈ Icc t₀ (ℓ (φ n) - t₀) := by
    obtain ⟨n, hn⟩ := hs.exists
    refine Eventually.and ?_ ?_
    · rcases eq_or_ne i₀ i with rfl | hi
      · exact .of_forall fun m => by linarith [hn.1, hi₀ n, hi₀ m]
      · exact hlow hi s
    · rcases eq_or_ne i i₁ with rfl | hi
      · exact .of_forall fun m => by linarith [hn.2, hi₁ n, hi₁ m]
      · exact hup hi s
  have hne : i₀ ≠ i₁ := by
    rintro rfl
    obtain ⟨n, hn⟩ := ((hℓ.comp hφ.tendsto_atTop).eventually_gt_atTop (t₀ + t₀)).exists
    linarith [hi₀ n, hi₁ n, show t₀ + t₀ < ℓ (φ n) from hn]
  obtain ⟨χ, hχ, k₀, hk₀, h2⟩ := exists_tendsToBroken_of_gaugeField he hv hx hu hu0 hf
    (fun n => hzs _) h1 hJ (i := i₀) zero_lt_one (fun s hs => Eventually.and
      (.of_forall fun n => by linarith [hi₀ n, hs.1]) (hup hne s)) hw
        (by simpa only [hi₀] using h.comp hφ.tendsto_atTop)
  have hv' (i : Fin N) : IsSmoothFamily fun s => gaugeField he u k₀ (v i s) :=
    isSmoothFamily_gaugeField he hu hu0 (hv i) (G := fun _ => k₀) (hk₀.1.comp contMDiff_snd)
      fun _ => hk₀.2
  -- the gauge transformations converge
  have h3 : TendsToPath e (Icc (-1) 0) (fun n s => z (φ (χ n)) (ℓ (φ (χ n)) - t₀ + s))
      fun s => gaugeField he u k₀ (v i₁ s) := by
    have h4 (s : ℝ) (hs : s ∈ Icc (-1) 0) : ∀ᶠ n in atTop, τ i₁ n + s ∈ Icc t₀ (ℓ (φ n) - t₀) :=
      (hlow hne s).and (.of_forall fun n => by linarith [hi₁ n, hs.2])
    simpa only [Function.comp_apply, hi₁] using
      (h2.tendsToPath i₁).mono fun s hs => hχ.tendsto_atTop.eventually (h4 s hs)
  obtain ⟨χ', hχ', k, hk, hlim⟩ := exists_subseq_isSupClose he hu hu0
    (show (-1 : ℝ) < 0 by norm_num) (fun n => by
      simpa only [add_comm] using isSmoothFamily_shift (hzs (φ (χ n))) (ℓ (φ (χ n)) - t₀)) (hv' i₁)
    hw' (fun n => hg (φ (χ n))) h3 (h'.comp (hφ.comp hχ).tendsto_atTop)
  -- pieces which do not move
  have h4 := h2.comp hχ'.tendsto_atTop fun i s hs => hχ.tendsto_atTop.eventually
    (hJ i s ((hχ.comp hχ').tendsto_atTop.frequently hs.frequently))
  obtain ⟨m, ι, y, hι, hy, h5, hmove, hrange⟩ := h4.exists_moves he (fun n => hzs _) hv' fun i =>
    isSmoothField_gaugeField (SeibergWitten.contMDiff_direction he u hu hu0) hk₀ (hx i)
  obtain ⟨a, ha⟩ := hrange i₀ ⟨-1, Frequently.of_forall fun n hn => by
    have h6 : t₀ ≤ τ i₀ (χ (χ' n)) + -1 := hn.1
    linarith [hi₀ (χ (χ' n))]⟩
  obtain ⟨b, hb⟩ := hrange i₁ ⟨1, Frequently.of_forall fun n hn => by
    have h6 : τ i₁ (χ (χ' n)) + 1 ≤ ℓ (φ (χ (χ' n))) - t₀ := hn.2
    linarith [hi₁ (χ (χ' n))]⟩
  have hab : a ≠ b := by
    rintro rfl
    exact hne (ha.symm.trans hb)
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  have h6 : ι 0 = i₀ := le_antisymm ((hι.monotone (Fin.zero_le a)).trans_eq ha) (hfirst _)
  have h7 : ι (Fin.last _) = i₁ :=
    le_antisymm (hlast _) (hb.symm.trans_le (hι.monotone (Fin.le_last b)))
  refine ⟨fun n => φ (χ (χ' n)), m, _, _, y, k, hφ.comp (hχ.comp hχ'), h5, fun i => hv' _, hy,
    fun n => ?_, fun n => ?_, fun i hi hi' => hmove i fun s => ?_, hk, hlim⟩
  · exact (congrFun (congrArg τ h6) _).trans (hi₀ _)
  · exact (congrFun (congrArg τ h7) _).trans (hi₁ _)
  · exact (hχ.comp hχ').tendsto_atTop.eventually ((hlow (h6 ▸ hι.injective.ne hi.symm) s).and
      (hup (h7 ▸ hι.injective.ne hi') s))

end FurtherProofs.MonopoleKnot
