/-
Bounds for quotients of differences of two bounded families by scalars.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.BoundedFamily
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quotients of differences

For two bounded families `f`, `f'` and scalars `c` the quotients `c (f' - f)` pass through
products, smooth maps and changes of gauge as the derivatives do.

## Main results

* `GaugeAnalysis.IsBoundedFamily.mul_sub`: products.
* `GaugeAnalysis.IsBoundedFamily.comp_left_sub`: smooth maps.
* `GaugeAnalysis.IsBoundedFamily.of_gaugeChange_sub`: changes of gauge.
-/

open Set Filter Module
open scoped ContDiff Topology

namespace GaugeAnalysis.IsBoundedFamily

universe u

variable {ι : Type*} {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}
  {U : Set E}

/-- Quotients of differences of products. -/
theorem mul_sub {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {f f' g g' : ι → E → 𝔸}
    (hf : IsBoundedFamily k f U) (hg' : IsBoundedFamily k g' U) (c : ι → ℝ)
    (hdf : IsBoundedFamily k (fun a x => c a • (f' a x - f a x)) U)
    (hdg : IsBoundedFamily k (fun a x => c a • (g' a x - g a x)) U) :
    IsBoundedFamily k (fun a x => c a • (f' a x * g' a x - f a x * g a x)) U :=
  ((hdf.mul hg').add (hf.mul hdg)).congr fun a x _ => by
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, _root_.mul_sub,
      sub_add_sub_cancel]

/-- **Quotients of differences of values of a smooth map.**  The values of both families lie in a
convex compact set near which the map is smooth. -/
theorem comp_left_sub : ∀ {k : ℕ} {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f f' : ι → E → F} {W K : Set F} {Φ : F → G},
    IsBoundedFamily k f U → IsBoundedFamily k f' U → IsOpen W → ContDiffOn ℝ ∞ Φ W →
    IsCompact K → Convex ℝ K → K ⊆ W → (∀ a, MapsTo (f a) U K) → (∀ a, MapsTo (f' a) U K) →
    ∀ c : ι → ℝ, IsBoundedFamily k (fun a x => c a • (f' a x - f a x)) U →
      IsBoundedFamily k (fun a x => c a • (Φ (f' a x) - Φ (f a x))) U := by
  intro k
  induction k with
  | zero =>
    intro G _ _ f f' W K Φ hf hf' hW hΦ hK hKc hKW hfK hfK' c hd
    have hdΦ : ∀ z ∈ K, DifferentiableAt ℝ Φ z := fun z hz =>
      (hΦ.contDiffAt (hW.mem_nhds (hKW hz))).differentiableAt (by simp)
    obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn
      (((hΦ.fderiv_of_isOpen hW (m := ∞) (by simp)).continuousOn).mono hKW)
    obtain ⟨C, -, hC⟩ := hd.exists_norm_le
    refine .of_norm_le hf.isOpen (fun a => (((hΦ.comp (hf'.contDiffOn a) fun x hx =>
      hKW (hfK' a hx))).sub (hΦ.comp (hf.contDiffOn a) fun x hx => hKW (hfK a hx))).const_smul
        (c a)) (C := |L| * C) fun a x hx => ?_
    have h := hKc.norm_image_sub_le_of_norm_fderiv_le hdΦ
      (fun z hz => (hL z hz).trans (le_abs_self L)) (hfK a hx) (hfK' a hx)
    have hc := mul_le_mul_of_nonneg_left (hC a x hx) (abs_nonneg L)
    rw [norm_smul] at hc ⊢
    refine le_trans ?_ hc
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  | succ k ih =>
    intro G _ _ f f' W K Φ hf hf' hW hΦ hK hKc hKW hfK hfK' c hd
    have hdΦ : ∀ z ∈ K, DifferentiableAt ℝ Φ z := fun z hz =>
      (hΦ.contDiffAt (hW.mem_nhds (hKW hz))).differentiableAt (by simp)
    have hk := k.le_succ
    have h0 := ih (hf.of_le hk) (hf'.of_le hk) hW hΦ hK hKc hKW hfK hfK' c (hd.of_le hk)
    obtain ⟨C, -, hC⟩ := h0.exists_norm_le
    have hΦ' := hΦ.fderiv_of_isOpen hW (m := ∞) (by simp)
    refine of_fderiv hf.isOpen h0.contDiffOn hC
      ((((ih (hf.of_le hk) (hf'.of_le hk) hW hΦ' hK hKc hKW hfK hfK' c (hd.of_le hk)).bilinear
        hf'.fderiv (ContinuousLinearMap.compL ℝ E F G)).add
          (((hf.of_le hk).comp_left hW hΦ' hK hKW hfK).bilinear hd.fderiv
            (ContinuousLinearMap.compL ℝ E F G))).congr fun a x hx => ?_)
    have hfd : DifferentiableAt ℝ (f a) x := (hf.contDiffAt a hx).differentiableAt (by simp)
    have hfd' : DifferentiableAt ℝ (f' a) x := (hf'.contDiffAt a hx).differentiableAt (by simp)
    have h1 : DifferentiableAt ℝ (fun z => Φ (f a z)) x := (hdΦ _ (hfK a hx)).comp x hfd
    have h2 : DifferentiableAt ℝ (fun z => Φ (f' a z)) x := (hdΦ _ (hfK' a hx)).comp x hfd'
    beta_reduce
    rw [fderiv_fun_const_smul (h2.fun_sub h1), fderiv_fun_sub h2 h1,
      fderiv_fun_const_smul (hfd'.fun_sub hfd), fderiv_fun_sub hfd' hfd,
      show (fun z => Φ (f a z)) = Φ ∘ f a from rfl, fderiv_comp x (hdΦ _ (hfK a hx)) hfd,
      show (fun z => Φ (f' a z)) = Φ ∘ f' a from rfl, fderiv_comp x (hdΦ _ (hfK' a hx)) hfd']
    ext v
    simp [smul_sub]

/-- **Quotients of differences of changes of gauge.**  With `∂ₑ g = g a' - a g` and likewise for
`g₁`, bounds of order `k` for the forms and their quotients and of order `0` for the quotients of
the changes give bounds of order `k + 1`. -/
theorem of_gaugeChange_sub {σ : Type*} [Fintype σ] [FiniteDimensional ℝ E] (b : Basis σ ℝ E)
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {g g₁ : ι → E → 𝔸}
    {a a' a₁ a₁' : σ → ι → E → 𝔸}
    (hg : IsBoundedFamily (k + 1) g U) (hg₁ : IsBoundedFamily (k + 1) g₁ U) (c : ι → ℝ)
    (ha : ∀ e, IsBoundedFamily k (a e) U) (ha₁' : ∀ e, IsBoundedFamily k (a₁' e) U)
    (hda : ∀ e, IsBoundedFamily k (fun t x => c t • (a₁ e t x - a e t x)) U)
    (hda' : ∀ e, IsBoundedFamily k (fun t x => c t • (a₁' e t x - a' e t x)) U)
    (heq : ∀ t e, ∀ x ∈ U, _root_.fderiv ℝ (g t) x (b e) = g t x * a' e t x - a e t x * g t x)
    (heq₁ : ∀ t e, ∀ x ∈ U,
      _root_.fderiv ℝ (g₁ t) x (b e) = g₁ t x * a₁' e t x - a₁ e t x * g₁ t x)
    (hd : IsBoundedFamily 0 (fun t x => c t • (g₁ t x - g t x)) U) :
    IsBoundedFamily (k + 1) (fun t x => c t • (g₁ t x - g t x)) U := by
  obtain ⟨C, -, hC⟩ := hd.exists_norm_le
  have key : ∀ j ≤ k, IsBoundedFamily j (fun t x => c t • (g₁ t x - g t x)) U →
      IsBoundedFamily (j + 1) (fun t x => c t • (g₁ t x - g t x)) U := fun j hj hj' => by
    refine of_fderiv_apply b hd.isOpen hd.contDiffOn hC fun e => ((mul_sub
      (hg.of_le (by omega)) ((ha₁' e).of_le hj) c hj' ((hda' e).of_le hj)).sub (mul_sub
        ((ha e).of_le hj) (hg₁.of_le (by omega)) c ((hda e).of_le hj) hj')).congr fun t x hx => ?_
    have hgd : DifferentiableAt ℝ (g t) x := (hg.contDiffAt t hx).differentiableAt (by simp)
    have hgd₁ : DifferentiableAt ℝ (g₁ t) x := (hg₁.contDiffAt t hx).differentiableAt (by simp)
    beta_reduce
    rw [fderiv_fun_const_smul (hgd₁.fun_sub hgd), fderiv_fun_sub hgd₁ hgd]
    simp only [_root_.smul_apply, _root_.sub_apply, heq t e x hx, heq₁ t e x hx, ← smul_sub]
    congr 1
    abel
  have hall : ∀ j, j ≤ k + 1 → IsBoundedFamily j (fun t x => c t • (g₁ t x - g t x)) U := fun j => by
    induction j with
    | zero => exact fun _ => hd
    | succ j ih => exact fun hj => key j (by omega) (ih (by omega))
  exact hall (k + 1) le_rfl

end GaugeAnalysis.IsBoundedFamily
