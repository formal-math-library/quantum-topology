/-
Bounded paths of monopole fields have subsequences that converge.
-/
import Canon.Lemmas.Analysis.CountableSubsequence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Rellich
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Bounded paths have convergent subsequences

Functions on a framed manifold that are bounded in square mean with all derivatives have a
subsequence that converges with all derivatives over compact sets inside.

## Main results

* `FurtherProofs.MonopoleKnot.exists_subseq_forall_sobolevSize`: functions on a manifold.
* `FurtherProofs.MonopoleKnot.exists_subseq_tendsToPath`: paths of fields.
-/

open scoped Manifold ContDiff NNReal Topology Quaternion
open Set Manifold Filter MonopoleFloer
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Framed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x} {K K' : Set M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ V] in
/-- Norms of all orders tend to zero if those of order zero of all derivatives do. -/
theorem tendsto_sobolevSize_of_foldr {α : Type*} {l : Filter α} {f : α → M → V}
    (h : ∀ w : List ι, Tendsto (fun a => sobolevSize e K 0 (w.foldr (frameDeriv e) (f a))) l (𝓝 0))
    (k : ℕ) : Tendsto (fun a => sobolevSize e K k (f a)) l (𝓝 0) := by
  induction k generalizing f with
  | zero => exact h []
  | succ k ih =>
    have h1 := tendsto_finsetSum Finset.univ fun i _ => ih (f := fun a => frameDeriv e i (f a))
      fun w => by simpa using h (w ++ [i])
    simpa [sobolevSize_succ] using (ih h).add h1

/-- **Functions that are bounded with all derivatives** have a subsequence that is a Cauchy sequence
with all derivatives inside. -/
theorem exists_subseq_forall_sobolevSize [SigmaCompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hK : IsCompact K) (hK' : IsCompact K') (h : K ⊆ interior K') {f : ℕ → M → V}
    (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n))
    (hD : ∀ k, ∃ D : ℝ≥0, ∀ n, sobolevSize e K' k (f n) ≤ D) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      Tendsto (fun p : ℕ × ℕ => sobolevSize e K k (f (φ p.1) - f (φ p.2))) atTop (𝓝 0) := by
  have hd (w : List ι) (n : ℕ) : ContMDiff I 𝓘(ℝ, V) ∞ (w.foldr (frameDeriv e) (f n)) :=
    contMDiff_foldr_frameDeriv he (hf n) w
  let p (w : List ι) (φ : ℕ → ℕ) : Prop := Tendsto (fun p : ℕ × ℕ => sobolevSize e K 0
    (w.foldr (frameDeriv e) (f (φ p.1)) - w.foldr (frameDeriv e) (f (φ p.2)))) atTop (𝓝 0)
  obtain ⟨φ, hφ, hp⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ w, p w φ := by
    refine FarTopology.InstantonClosed.exists_subseq_forall (fun w φ Φ ψ hφ hψ hΦ => ?_)
      fun w φ hφ => ?_
    · refine (hφ.comp (hψ.prod_atTop hψ)).congr' ?_
      have h1 := hΦ.prod_mk hΦ
      rw [prod_atTop_atTop_eq] at h1
      filter_upwards [h1] with p hp
      simp [hp.1, hp.2]
    · obtain ⟨D, hD⟩ := hD (1 + w.length)
      exact exists_subseq_sobolevSize (f := fun n => w.foldr (frameDeriv e) (f (φ n))) he hK hK' h
        (fun n => hd w (φ n)) fun n => (sobolevSize_foldr_le K' 1 w _).trans (hD (φ n))
  refine ⟨φ, hφ, tendsto_sobolevSize_of_foldr fun w => ?_⟩
  simpa only [foldr_frameDeriv_sub he (hf _) (hf _)] using hp w

end Framed

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- **Bounded paths have subsequences that converge** with all derivatives. -/
theorem exists_subseq_tendsToPath {a b : ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsSmoothFamily (z n))
    (h : ∀ k, ∃ C : ℝ≥0, ∀ n, sobolevSize (cylinderFrame e)
      (Icc (a - 1) (b + 1) ×ˢ univ) k (slabField 0 (z n)) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w, IsSmoothFamily w ∧
      TendsToPath e (Icc a b) (fun n => z (φ n)) w := by
  have hc := isLocalFrameOn_cylinderFrame he
  have hf (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace) ∞ (slabField 0 (z n)) :=
    contMDiff_slabField contMDiff_const (hz n)
  have hi {a b a' b' : ℝ} (ha : a' < a) (hb : b < b') :
      Icc a b ×ˢ (univ : Set Y) ⊆ interior (Icc a' b' ×ˢ univ) := by
    rw [interior_prod_eq, interior_Icc, interior_univ]
    exact prod_mono (Icc_subset_Ioo ha hb) subset_rfl
  obtain ⟨φ, hφ, hp⟩ := exists_subseq_forall_sobolevSize hc
    (isCompact_Icc.prod isCompact_univ) (isCompact_Icc.prod isCompact_univ)
    (hi (a := a - 1 / 2) (b := b + 1 / 2) (sub_lt_sub_left (by norm_num) _)
        (add_lt_add_of_le_of_lt le_rfl (by norm_num))) hf h
  obtain ⟨g, hg, hlim⟩ := exists_limit_of_isSupCauchy hc (fun n => hf (φ n))
    (isOpen_interior (s := Icc (a - 1 / 2) (b + 1 / 2) ×ˢ (univ : Set Y)))
    (isClosed_Icc.prod isClosed_univ) (hi (a := a) (b := b) (sub_lt_self _ (by norm_num))
        (lt_add_of_pos_right _ (by norm_num)))
    fun k K hKU hK => isSupCauchy_of_sobolevSize hc (fun n => hf (φ n)) hK hKU (hp _)
  have hg' := pairToField.contMDiff.comp hg
  have hw : IsSmoothFamily fun t => (fun y => (pairToField (g (t, y))).1,
      fun y => (pairToField (g (t, y))).2) :=
    ⟨(ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]).contMDiff.comp hg',
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]).contMDiff.comp hg'⟩
  exact ⟨φ, hφ, _, hw, tendsToPath_of_isSupClose he (fun n => hz (φ n)) hw fun a' ha' b' hb' k =>
    (hlim k _ (prod_mono (Icc_subset_Icc ha'.1 hb'.2) subset_rfl)
      (isCompact_Icc.prod isCompact_univ)).clm hc (fun n => hf (φ n)) (fun _ => hg) pairToField⟩

end FurtherProofs.MonopoleKnot
