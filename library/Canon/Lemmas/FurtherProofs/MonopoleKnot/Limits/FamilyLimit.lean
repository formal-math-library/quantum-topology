/-
Solutions of the equations of smooth families on framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.BoundedPart
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Path

/-!
# Limits for equations of a smooth family

The coefficients of quadratic equations are smooth in a parameter and the point together.  When the
parameters converge, so do the coefficients with all derivatives on compact sets, and solutions
which are bounded in square mean and partly bounded have a limit.

## Main results

* `FurtherProofs.MonopoleKnot.isSupClose_of_contMDiff`: smooth families of functions.
* `FurtherProofs.MonopoleKnot.exists_subseq_of_isSupCauchy`: convergence of a subsequence.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {e : Fin 4 → (x : M) → TangentSpace I x} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-- **Smooth families of functions** depend continuously on the parameter, with all derivatives on
compact sets. -/
theorem isSupClose_of_contMDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (he : IsLocalFrameOn I E ∞ e univ) {f : Λ × M → V}
    (hf : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, V) ∞ f) {α : Type*} {a : Filter α} {l : α → Λ} {l₀ : Λ}
    (hl : Tendsto l a (𝓝 l₀)) {K : Set M} (hK : IsCompact K) (k : ℕ) :
    IsSupClose e K k a (fun n x => f (l n, x)) fun _ x => f (l₀, x) := by
  induction k generalizing f with
  | zero =>
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    have h : ∀ᶠ l in 𝓝 l₀, ∀ x ∈ K, ‖f (l, x) - f (l₀, x)‖ₑ < ε :=
      hK.eventually_forall_of_forall_eventually fun x _ => by
        have h1 : Continuous fun z : Λ × M => ‖f (z.1, z.2) - f (l₀, z.2)‖ₑ :=
          (hf.continuous.sub (hf.continuous.comp (by fun_prop))).enorm
        exact h1.continuousAt.eventually_lt_const (by simpa using hε)
    filter_upwards [hl.eventually h] with n hn
    exact iSup₂_le fun x hx => (hn x hx).le
  | succ k ih =>
    have h1 := Tendsto.add (ih hf) (tendsto_finsetSum Finset.univ fun i _ =>
      ih (PropertyP.contMDiff_frameDeriv_family he i hf))
    simp only [Finset.sum_const_zero, add_zero] at h1
    refine h1.congr fun n => congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    have hc (l : Λ) : ContMDiff I 𝓘(ℝ, V) ∞ fun x => f (l, x) :=
      hf.comp (contMDiff_const.prodMk contMDiff_id)
    exact congrArg (supSize e K k) (foldr_frameDeriv_sub he (hc (l n)) (hc l₀) [i]).symm

/-- Functions of a smooth family are a Cauchy sequence if the parameters converge. -/
theorem isSupCauchy_of_contMDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (he : IsLocalFrameOn I E ∞ e univ) {f : Λ × M → V}
    (hf : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, V) ∞ f) {l : ℕ → Λ} {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀))
    {K : Set M} (hK : IsCompact K) (k : ℕ) : IsSupCauchy e K k fun n x => f (l n, x) := by
  have h1 (l : Λ) : ContMDiff I 𝓘(ℝ, V) ∞ fun x => f (l, x) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  exact (isSupClose_of_contMDiff he hf hl hK k).isSupCauchy he (fun n => h1 (l n)) (h1 l₀)

/-- The negatives of a Cauchy sequence. -/
theorem IsSupCauchy.neg (he : IsLocalFrameOn I E ∞ e univ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : ℕ → M → V} (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n)) {K : Set M} {k : ℕ}
    (h : IsSupCauchy e K k f) : IsSupCauchy e K k fun n x => -f n x := by
  have h1 := IsSupCauchy.clm (W := V) he hf (-ContinuousLinearMap.id ℝ V) h
  simpa only [neg_apply, ContinuousLinearMap.id_apply] using h1

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

set_option maxSynthPendingDepth 3 in
/-- **Solutions of the equations of a smooth family** with right sides which are a Cauchy sequence,
whose first order part becomes one of Dirac type: if they are bounded in square mean and partly
bounded, a subsequence converges in every order. -/
theorem exists_subseq_of_isSupCauchy (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    {γ : Fin 4 → V →L[ℝ] W} (hγ : IsDiracSymbol γ) {O : Set M} (hO : IsOpen O)
    {A : Λ → Fin 4 → M → V →L[ℝ] W} {Z : Λ → M → V →L[ℝ] W} {q : Λ → M → V →L[ℝ] V →L[ℝ] W}
    (hA : ∀ i, ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, V →L[ℝ] W) ∞ fun z : Λ × M => A z.1 i z.2)
    (hZ : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, V →L[ℝ] W) ∞ fun z : Λ × M => Z z.1 z.2)
    (hq : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ fun z : Λ × M => q z.1 z.2)
    {r : ℕ → M → W} (hr : ∀ n, ContMDiff I 𝓘(ℝ, W) ∞ (r n))
    (hr' : ∀ j, ∀ L ⊆ O, IsCompact L → IsSupCauchy e L j r) {l : ℕ → Λ} {l₀ : Λ}
    (hl : Tendsto l atTop (𝓝 l₀)) (hA₀ : ∀ i x, A l₀ i x = γ i) {P : V →L[ℝ] V}
    (hP : ∀ p, P (P p) = P p) (hPq : ∀ l x p p', P p = 0 → P p' = 0 → q l x p p' = 0)
    {w : ℕ → M → V} (hw : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (w n))
    (h : ∀ n, ∀ x ∈ O, ∑ i, A (l n) i x (frameDeriv e i (w n) x) + Z (l n) x (w n x) +
      q (l n) x (w n x) (w n x) = r n x) {C : ℝ≥0} (hC : ∀ n, ∀ x ∈ O, ‖P (w n x)‖₊ ≤ C)
    (h₀ : ∀ K ⊆ O, IsCompact K → ∃ D : ℝ≥0, ∀ n, sobolevSize e K 0 (w n) ≤ D) {K : Set M}
    (hK : IsCompact K) (hKO : K ⊆ O) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      Tendsto (fun p : ℕ × ℕ => sobolevSize e K k (w (φ p.1) - w (φ p.2))) atTop (𝓝 0) := by
  have hc {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Λ → M → F}
      (hf : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, F) ∞ fun z : Λ × M => f z.1 z.2) (l : Λ) :
      ContMDiff I 𝓘(ℝ, F) ∞ (f l) := hf.comp (contMDiff_const.prodMk contMDiff_id)
  refine exists_subseq_of_moving hE he hγ hO (A := fun n => A (l n))
    (fun n i => hc (f := fun l => A l i) (hA i) (l n)) (fun n => hc hZ (l n))
    (fun n => hc hq (l n)) (fun j L _ hL i => ?_)
    (fun j L _ hL => isSupCauchy_of_contMDiff he hZ hl hL j)
    (fun j L _ hL => isSupCauchy_of_contMDiff he hq hl hL j) hP (fun n => hPq (l n)) hw
    (fun n x => rfl) (fun j L hLO hL => ?_) (fun L hLO _ => ⟨C, fun n x hx => hC n x (hLO hx)⟩) h₀
    hK hKO
  · have h1 := isSupClose_of_contMDiff he (hA i) hl hL j
    simp only [hA₀] at h1
    exact h1
  · obtain ⟨C', hC'⟩ := exists_sobolevSize_le he hL j W
    refine tendsto_zero_of_le_mul (C := C') ENNReal.coe_ne_top (hr' j L hLO hL)
      (Eventually.of_forall fun p => ?_)
    refine (sobolevSize_congr_of_subset hL.measurableSet hO hLO (fun x hx => ?_) j).trans_le
      (hC' _ ((hr p.1).sub (hr p.2)))
    exact congrArg₂ (· - ·) (h p.1 x hx) (h p.2 x hx)

end FurtherProofs.MonopoleKnot
