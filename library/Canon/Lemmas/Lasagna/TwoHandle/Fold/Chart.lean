/-
Coordinates in a handle chart in which a fold of a surface over the cocores is a paraboloid.
-/
import Canon.Lemmas.Analysis.MorseLemma
import Canon.Lemmas.Analysis.TipChart
import Canon.Lemmas.Lasagna.TwoHandle.Fold.GenericShear
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Patch
import Canon.Lemmas.Lasagna.TwoHandle.FoldModel

/-!
# Charts of folds

Let a patch of a surface in a handle chart meet the disc over `q₀` non-transversely at a point at
which, in the coordinates `u + iv = (w - q₀)/d`, the height `v` is regular and `u` has a
nondegenerate critical point on `v = 0`.  Then small coordinates about the point turn the surface
into the paraboloid of the model of a fold, and the discs over the line through `q₀` in the
direction `d` into the planes `x₀ = c`, `x₁ = 0`.

## Main results

* `Lasagna.Fold.exists_chart_sq`: the parametrised Morse normal form of the two functions.
* `Lasagna.HandleChart.IsPatch.exists_paraboloid_chart`: the chart.
* `Lasagna.Fold.eq_disc_iff`: the planes of the cocores in the chart.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Lasagna

namespace Fold

open GenericShear

/-- Where `v` is regular and `u` has a nondegenerate critical point on a level line of `v`, the
two functions are `(ψ y ± X², y)` in suitable coordinates `(X, y)`. -/
theorem exists_chart_sq {u v : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v O) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ O)
    (hu0 : u p₀ = 0) (hv0 : v p₀ = 0) (hdv : fderiv ℝ v p₀ ≠ 0)
    (h1 : fderiv ℝ u p₀ (kernelVector (fderiv ℝ v p₀)) = 0)
    (h2 : fderiv ℝ (fun p => fderiv ℝ u p (kernelVector (fderiv ℝ v p))) p₀
      (kernelVector (fderiv ℝ v p₀)) ≠ 0) :
    ∃ (κ : ℝ) (ψ : ℝ → ℝ) (P : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      (κ = 1 ∨ κ = -1) ∧ ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ 0 ∈ P.source ∧ P 0 = p₀ ∧
      P.target ⊆ O ∧ ContDiffOn ℝ ∞ P P.source ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
      ∀ q ∈ P.source, u (P q) = ψ q.2 + κ * q.1 ^ 2 ∧ v (P q) = q.2 := by
  set k : ℝ × ℝ → ℝ × ℝ := fun p => kernelVector (fderiv ℝ v p) with hk
  set k₀ : ℝ × ℝ := kernelVector (fderiv ℝ v p₀) with hk₀
  have hk₀0 : k₀ ≠ 0 := fun h => hdv (kernelVector_eq_zero h)
  have hn : 0 < k₀.1 * k₀.1 + k₀.2 * k₀.2 := by
    rcases eq_or_ne k₀.1 0 with e | e
    · have : k₀.2 ≠ 0 := fun e' => hk₀0 (Prod.ext e e')
      nlinarith [mul_self_pos.2 this]
    · nlinarith [mul_self_pos.2 e, mul_self_nonneg k₀.2]
  let ℓ : ℝ × ℝ →L[ℝ] ℝ := (k₀.1 * k₀.1 + k₀.2 * k₀.2)⁻¹ •
    (k₀.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + k₀.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hℓv : ∀ x, ℓ x = (k₀.1 * k₀.1 + k₀.2 * k₀.2)⁻¹ * (k₀.1 * x.1 + k₀.2 * x.2) :=
    fun x => rfl
  have hℓ : ℓ k₀ = 1 := by rw [hℓv, inv_mul_cancel₀ hn.ne']
  have hdv' : HasFDerivAt v (fderiv ℝ v p₀) p₀ :=
    ((hv.contDiffAt (hO.mem_nhds hp₀)).differentiableAt (by simp)).hasFDerivAt
  set Φ : ℝ × ℝ → ℝ × ℝ := fun p => (ℓ (p - p₀), v p) with hΦ
  have hΦs : ContDiffOn ℝ ∞ Φ O :=
    (ℓ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn.prodMk hv
  have hΦd : ∀ p ∈ O, HasFDerivAt Φ (ℓ.prod (fderiv ℝ v p)) p := fun p hp => by
    have h : HasFDerivAt (fun p => ℓ (p - p₀)) (ℓ.comp (ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
      ℓ.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p₀)
    rw [ContinuousLinearMap.comp_id] at h
    exact h.prodMk ((hv.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hLinj : Injective (ℓ.prod (fderiv ℝ v p₀)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e1 : ℓ x = 0 := congrArg Prod.fst hx
    have e2 : fderiv ℝ v p₀ x = 0 := congrArg Prod.snd hx
    set a := fderiv ℝ v p₀ (1, 0) with ha
    set b := fderiv ℝ v p₀ (0, 1) with hb
    have hx' : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by simp
    rw [hx', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e2
    have hk1 : k₀.1 = -b := rfl
    have hk2 : k₀.2 = a := rfl
    have e1' : k₀.1 * x.1 + k₀.2 * x.2 = 0 := by
      rw [hℓv, mul_eq_zero] at e1
      exact e1.resolve_left (inv_ne_zero hn.ne')
    rw [hk1, hk2] at e1' hn
    have h3 : (b * b + a * a) * x.1 = 0 := by linear_combination (-b) * e1' + a * e2
    have h4 : (b * b + a * a) * x.2 = 0 := by linear_combination a * e1' + b * e2
    refine Prod.ext ((mul_eq_zero.1 h3).resolve_left ?_) ((mul_eq_zero.1 h4).resolve_left ?_) <;>
      · intro h; nlinarith
  let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofInjectiveEndo
    (ℓ.prod (fderiv ℝ v p₀) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hLinj).toContinuousLinearEquiv
  have hL : (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) = ℓ.prod (fderiv ℝ v p₀) :=
    ContinuousLinearMap.ext fun x => rfl
  obtain ⟨e, he0, heO, he, hes, het⟩ := MorseLemma.exists_openPartialHomeomorph hO hp₀ hΦs
    (e := L) (by rw [hL]; exact hΦd p₀ hp₀)
  have hep₀ : e p₀ = 0 := by simp [he, hΦ, hv0]
  have h0t : (0 : ℝ × ℝ) ∈ e.target := hep₀ ▸ e.map_source he0
  have hesymm0 : e.symm 0 = p₀ := hep₀ ▸ e.left_inv he0
  set G : ℝ × ℝ → ℝ := fun q => u (e.symm q) with hG
  have hGs : ContDiffOn ℝ ∞ G e.target :=
    hu.comp het fun q hq => heO (e.map_target hq)
  have hG1s : ContDiffOn ℝ ∞ (fun q => fderiv ℝ G q (1, 0)) e.target :=
    (hGs.fderiv_of_isOpen e.open_target le_rfl).clm_apply contDiffOn_const
  -- the derivative of `u` along the level lines
  have hkey : ∀ p ∈ e.source, fderiv ℝ u p (k p) = ℓ (k p) * fderiv ℝ G (Φ p) (1, 0) := by
    intro p hp
    have heq : u =ᶠ[𝓝 p] G ∘ Φ := by
      filter_upwards [e.open_source.mem_nhds hp] with x hx
      simp [hG, ← he, e.left_inv hx]
    have hGd : HasFDerivAt G (fderiv ℝ G (Φ p)) (Φ p) :=
      ((hGs.contDiffAt (e.open_target.mem_nhds (by rw [← he]; exact e.map_source hp))
        ).differentiableAt (by simp)).hasFDerivAt
    rw [heq.fderiv_eq, (hGd.comp p (hΦd p (heO hp))).fderiv]
    have : (ℓ.prod (fderiv ℝ v p)) (k p) = ℓ (k p) • ((1, 0) : ℝ × ℝ) := by
      simp [hk, apply_kernelVector]
    rw [ContinuousLinearMap.comp_apply, this, map_smul, smul_eq_mul]
  have hks : ContDiffOn ℝ ∞ k O := by
    have hd := hv.fderiv_of_isOpen hO (m := ∞) le_rfl
    exact ((hd.clm_apply contDiffOn_const).neg).prodMk (hd.clm_apply contDiffOn_const)
  have hg0 : fderiv ℝ G 0 (1, 0) = 0 := by
    have := hkey p₀ he0
    rw [show Φ p₀ = 0 from (he p₀).symm.trans hep₀, show k p₀ = k₀ from rfl, hℓ, one_mul] at this
    rw [← this]
    exact h1
  have hg1 : fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) 0 (1, 0) ≠ 0 := by
    intro hz
    refine h2 ?_
    have heq : (fun p => fderiv ℝ u p (k p)) =ᶠ[𝓝 p₀]
        fun p => ℓ (k p) * fderiv ℝ G (Φ p) (1, 0) := by
      filter_upwards [e.open_source.mem_nhds he0] with p hp using hkey p hp
    have hA : HasFDerivAt (fun p => ℓ (k p)) (ℓ.comp (fderiv ℝ k p₀)) p₀ :=
      ℓ.hasFDerivAt.comp p₀
        ((hks.contDiffAt (hO.mem_nhds hp₀)).differentiableAt (by simp)).hasFDerivAt
    have hΦ0 : Φ p₀ = 0 := (he p₀).symm.trans hep₀
    have hB : HasFDerivAt (fun p => fderiv ℝ G (Φ p) (1, 0))
        ((fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) 0).comp (ℓ.prod (fderiv ℝ v p₀))) p₀ := by
      have := ((hG1s.contDiffAt (e.open_target.mem_nhds h0t)).differentiableAt
        (by simp)).hasFDerivAt
      rw [← hΦ0] at this
      have h' := this.comp p₀ (hΦd p₀ hp₀)
      rwa [hΦ0] at h'
    show fderiv ℝ (fun p => fderiv ℝ u p (k p)) p₀ k₀ = 0
    have hAB : HasFDerivAt (fun p => ℓ (k p) * fderiv ℝ G (Φ p) (1, 0)) _ p₀ := hA.mul hB
    rw [heq.fderiv_eq, hAB.fderiv]
    have hLk : (ℓ.prod (fderiv ℝ v p₀)) k₀ = (1, 0) := Prod.ext hℓ (apply_kernelVector _)
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, hLk, hz, hΦ0, hg0, mul_zero, zero_mul, add_zero]
  -- a globally smooth copy of `G`, read as a family
  obtain ⟨G', hG', hGG⟩ := MorseLemma.exists_contDiff_eventuallyEq (g := G) (y₀ := 0)
    (by filter_upwards [e.open_target.mem_nhds h0t] with q hq using
      hGs.contDiffAt (e.open_target.mem_nhds hq))
  set H : ℝ → ℝ → ℝ := fun y x => G' (x, y) with hH
  have hHs : ContDiff ℝ ∞ (uncurry H) := hG'.comp (contDiff_snd.prodMk contDiff_fst)
  have hH1 : ∀ y x, deriv (H y) x = fderiv ℝ G' (x, y) (1, 0) := fun y x =>
    (((hG'.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv
  have hGG1 : (fun q => fderiv ℝ G' q (1, 0)) =ᶠ[𝓝 0] fun q => fderiv ℝ G q (1, 0) := by
    filter_upwards [hGG.eventuallyEq_nhds] with q hq
    rw [hq.fderiv_eq]
  have hH10 : deriv (H 0) 0 = 0 := by
    rw [hH1]
    exact hGG1.self_of_nhds.trans hg0
  have hH20 : deriv (deriv (H 0)) 0 ≠ 0 := by
    have hf : deriv (H 0) = fun x => fderiv ℝ G' (x, 0) (1, 0) := funext (hH1 0)
    have hd : HasFDerivAt (fun q => fderiv ℝ G' q (1, 0))
        (fderiv ℝ (fun q => fderiv ℝ G q (1, 0)) 0) (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) :=
      ((hG1s.contDiffAt (e.open_target.mem_nhds h0t)).differentiableAt
        (by simp)).hasFDerivAt.congr_of_eventuallyEq hGG1
    have hl : HasDerivAt (fun x : ℝ => ((x, (0 : ℝ)) : ℝ × ℝ)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))
    have hc : HasDerivAt (fun x : ℝ => fderiv ℝ G' (x, 0) (1, 0)) _ 0 :=
      hd.comp_hasDerivAt_of_eq 0 hl rfl
    rw [hf, hc.deriv]
    exact hg1
  -- the moving critical point
  have hD : ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (H q.1) q.2 :=
    Reidemeister.Smooth.contDiff_deriv_moving (γ := H) hHs
  obtain ⟨τ, ε₁, δ₁, hε₁, -, -, hτ, hτ0, hτz⟩ :=
    ParametricMorse.exists_contDiff_implicit (Φ := fun q : ℝ × ℝ => deriv (H q.1) q.2) hD
      (p₀ := (0 : ℝ)) (y₀ := 0) hH10 hH20 one_pos
  have hcrit : ∀ᶠ y in 𝓝 (0 : ℝ), deriv (H y) (τ y) = 0 :=
    Metric.eventually_nhds_iff.2 ⟨ε₁, hε₁, fun y hy => (hτz y hy).2.1⟩
  obtain ⟨κ, w, ε, δ, hκ, hε, hδ, hw, hwk⟩ := ParametricMorse.exists_tipChart hHs hτ hcrit
    (by rw [hτ0]; exact hH20) one_pos
  have hw0 : 0 < w 0 0 := (hwk 0 ⟨by linarith, by linarith⟩ 0 ⟨by linarith, hδ⟩).1
  set B : ℝ × ℝ → ℝ × ℝ := fun q => (τ q.2 + q.1 * w q.2 q.1, q.2) with hB
  have hBs : ContDiff ℝ ∞ B :=
    ((hτ.comp contDiff_snd).add (contDiff_fst.mul
      (hw.comp (contDiff_snd.prodMk contDiff_fst)))).prodMk contDiff_snd
  have hB0 : B 0 = 0 := by
    show (τ 0 + 0 * w 0 0, (0 : ℝ)) = 0
    simp [hτ0]
  set B₀ : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((w 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (deriv τ 0) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hB₀
  have hBd : HasFDerivAt B B₀ 0 := by
    have hwd : HasFDerivAt (fun q : ℝ × ℝ => w q.2 q.1)
        (fderiv ℝ (fun q : ℝ × ℝ => w q.2 q.1) 0) 0 :=
      ((hw.comp (contDiff_snd.prodMk contDiff_fst)).differentiable (by simp) 0).hasFDerivAt
    have hτd : HasFDerivAt (fun q : ℝ × ℝ => τ q.2)
        ((deriv τ 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
      ((hτ.differentiable (by simp) 0).hasDerivAt).comp_hasFDerivAt (0 : ℝ × ℝ) hasFDerivAt_snd
    have := (hτd.add (hasFDerivAt_fst.mul hwd)).prodMk hasFDerivAt_snd
    refine this.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp [hB₀]
    ring
  have hB₀i : Injective B₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e2 : x.2 = 0 := congrArg Prod.snd hx
    have e1 : w 0 0 * x.1 + deriv τ 0 * x.2 = 0 := congrArg Prod.fst hx
    rw [e2, mul_zero, add_zero, mul_eq_zero] at e1
    exact Prod.ext (e1.resolve_left hw0.ne') e2
  let LB : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo (B₀ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hB₀i).toContinuousLinearEquiv
  obtain ⟨eB, heB0, -, heB, heBs, heBt⟩ := MorseLemma.exists_openPartialHomeomorph isOpen_univ
    (mem_univ (0 : ℝ × ℝ)) hBs.contDiffOn (e := LB)
    (by rw [show (LB : ℝ × ℝ →L[ℝ] ℝ × ℝ) = B₀ from ContinuousLinearMap.ext fun x => rfl]
        exact hBd)
  obtain ⟨N, hNG, hN, h0N⟩ := _root_.eventually_nhds_iff.1 hGG
  let U : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo (-ε) ε ∩ B ⁻¹' N
  have hU : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).inter (hN.preimage hBs.continuous)
  refine ⟨κ, fun y => H y (τ y), (eB.trans e.symm).restrOpen U hU, hκ,
    hHs.comp (contDiff_id.prodMk hτ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show G' (τ 0, 0) = 0
    rw [hτ0, Prod.mk_zero_zero, hNG _ h0N]
    simp [hG, hesymm0, hu0]
  · refine ⟨⟨heB0, ?_⟩, ⟨⟨neg_lt_zero.2 hδ, hδ⟩, neg_lt_zero.2 hε, hε⟩, ?_⟩
    · show eB 0 ∈ e.target
      rw [heB, hB0]
      exact h0t
    · show B 0 ∈ N
      rw [hB0]
      exact h0N
  · show e.symm (eB 0) = p₀
    rw [heB, hB0, hesymm0]
  · exact fun q hq => heO hq.1.1
  · intro q hq
    exact ((het.contDiffAt (e.open_target.mem_nhds hq.1.2)).comp q
      (heBs.contDiffAt (eB.open_source.mem_nhds hq.1.1))).contDiffWithinAt
  · intro q hq
    exact ((heBt.contDiffAt (eB.open_target.mem_nhds hq.1.2)).comp q
      (hes.contDiffAt (e.open_source.mem_nhds hq.1.1))).contDiffWithinAt
  · rintro q ⟨⟨-, hq2⟩, ⟨hqX, hqy⟩, hqN⟩
    have hq2' : B q ∈ e.target := by
      have : eB q ∈ e.target := hq2
      rwa [heB] at this
    have hval : (eB.trans e.symm).restrOpen U hU q = e.symm (B q) := congrArg e.symm (heB q)
    rw [hval]
    refine ⟨?_, ?_⟩
    · calc u (e.symm (B q)) = G' (B q) := (hNG _ hqN).symm
        _ = H q.2 (τ q.2 + q.1 * w q.2 q.1) := rfl
        _ = _ := (hwk q.2 (by simpa using hqy) q.1 hqX).2.2
    · have := congrArg Prod.snd (e.right_inv hq2')
      rwa [he] at this

/-- In a chart as in `HandleChart.IsPatch.exists_paraboloid_chart` the plane `x₀ = c`, `x₁ = 0`
is the whole preimage of a disc over a point of the line through `q₀` in the direction `d`. -/
theorem eq_disc_iff {q₀ d : ℂ} (hd : d ≠ 0) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {ψ : ℝ → ℝ}
    (hψ : ψ 0 = 0) (x : FoldModel.Space) (c : ℝ) :
    q₀ + d * (((α * (x 0 - 13 / 5) + ψ (β * x 1) : ℝ) : ℂ) + ((β * x 1 : ℝ) : ℂ) * Complex.I) =
        q₀ + d * ((α * (c - 13 / 5) : ℝ) : ℂ) ↔ x 0 = c ∧ x 1 = 0 := by
  rw [add_right_inj, mul_right_inj' hd, Complex.ext_iff]
  simp [hβ]
  intro h
  simp [h, hψ, hα]

end Fold

namespace HandleChart.IsPatch

open Fold GenericShear

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {i : Fin m} {S : Surface (𝓡∂ 4) W} {O : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℂ × ℂ}

/-- The linear map `x ↦ x i`. -/
private abbrev pr (i : Fin 4) : FoldModel.Space →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i

/-- Unscaled coordinates at a fold: in them the surface is `x₃ = 0`, `x₀ = -5 (x₁² + x₂²)`. -/
theorem exists_fold_coordinates (h : H.IsPatch i S O f) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ O) {q₀ d : ℂ}
    (hd : d ≠ 0) (hq₀ : (f p₀).1 = q₀)
    (hfold : fderiv ℝ (fun p => (((f p).1 - q₀) / d).re) p₀
      (kernelVector (fderiv ℝ (fun p => (((f p).1 - q₀) / d).im) p₀)) = 0)
    (hnd : ¬ Degenerate (fun p => (((f p).1 - q₀) / d).re) (fun p => (((f p).1 - q₀) / d).im)
      (fun p => (f p).2.re) (fun p => (f p).2.im) 0 p₀)
    {N : Set (ℂ × ℂ)} (hN : N ∈ 𝓝 (f p₀)) :
    ∃ (κ : ℝ) (ψ : ℝ → ℝ) (M : FoldModel.Space → ℂ × ℂ) (U : Set FoldModel.Space),
      (κ = 1 ∨ κ = -1) ∧ ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ M U ∧
      InjOn M U ∧ (∀ p ∈ U, Bijective (fderiv ℝ M p)) ∧ MapsTo M U (N ∩ handleDomain) ∧
      M 0 = f p₀ ∧
      (∀ p, (M p).1 = q₀ + d * (((-κ / 5 * p 0 + ψ (p 1) - κ * p 1 ^ 2 : ℝ) : ℂ) +
        (p 1 : ℂ) * Complex.I)) ∧
      ∀ p ∈ U, M p ∈ H.handlePart i S.carrier ↔ p 3 = 0 ∧ p 0 = -5 * (p 1 ^ 2 + p 2 ^ 2) := by
  set u : ℝ × ℝ → ℝ := fun p => (((f p).1 - q₀) / d).re with hu_def
  set v : ℝ × ℝ → ℝ := fun p => (((f p).1 - q₀) / d).im with hv_def
  have hT : ContDiffOn ℝ ∞ (fun p => ((f p).1 - q₀) / d) O :=
    (h.contDiffOn.fst.sub contDiffOn_const).div_const d
  have hu : ContDiffOn ℝ ∞ u O := Complex.reCLM.contDiff.comp_contDiffOn hT
  have hv : ContDiffOn ℝ ∞ v O := Complex.imCLM.contDiff.comp_contDiffOn hT
  have hu0 : u p₀ = 0 := by simp [hu_def, hq₀]
  have hv0 : v p₀ = 0 := by simp [hv_def, hq₀]
  have hdeg := not_and.1 hnd (by simp [hv0])
  have hlev : levelDeriv u v (fun p => (f p).2.re) (fun p => (f p).2.im)
      (0 : Coeff).1 (0 : Coeff).2.2 = fun p => fderiv ℝ u p (kernelVector (fderiv ℝ v p)) := by
    funext p
    simp [levelDeriv, dHeight]
  have hdh : dHeight v (fun p => (f p).2.re) (fun p => (f p).2.im) (0 : Coeff).1 p₀ =
      fderiv ℝ v p₀ := by
    simp [dHeight]
  rw [hlev, hdh, not_or, not_and] at hdeg
  obtain ⟨κ, ψ, P, hκ, hψ, hψ0, hP0, hPp, hPO, hPs, hPt, hPuv⟩ :=
    exists_chart_sq h.isOpen hu hv hp₀ hu0 hv0 hdeg.1 hfold (hdeg.2 hfold)
  have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  -- the patch in the new parameters
  set F : ℝ × ℝ → ℂ × ℂ := fun q => f (P q) with hF
  have hFs : ContDiffOn ℝ ∞ F P.source :=
    h.contDiffOn.comp hPs fun q hq => hPO (P.map_source hq)
  have hF0 : F 0 = f p₀ := by simp [hF, hPp]
  have hF1 : ∀ q ∈ P.source,
      (F q).1 = q₀ + d * (((ψ q.2 + κ * q.1 ^ 2 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I) := by
    intro q hq
    obtain ⟨e1, e2⟩ := hPuv q hq
    have : ((F q).1 - q₀) / d = ((ψ q.2 + κ * q.1 ^ 2 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I := by
      refine Complex.ext ?_ ?_
      · simpa [hF, hu_def, ← Complex.ofReal_pow] using e1
      · simpa [hF, hv_def, ← Complex.ofReal_pow] using e2
    rw [← this]
    field_simp
    ring
  set Z : ℝ × ℝ → ℂ := fun q => (F q).2 with hZdef
  have hZs : ContDiffOn ℝ ∞ Z P.source := hFs.snd
  have hFd : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    ((hFs.contDiffAt (P.open_source.mem_nhds hP0)).differentiableAt (by simp)).hasFDerivAt
  have hZd : HasFDerivAt Z ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ F 0)) 0 :=
    hasFDerivAt_snd.comp 0 hFd
  -- the fold direction moves only in the second coordinate
  have hPd : Injective (fderiv ℝ P 0) := by
    have hid : (P.symm ∘ P) =ᶠ[𝓝 0] id := by
      filter_upwards [P.open_source.mem_nhds hP0] with q hq using P.left_inv hq
    have hP' : HasFDerivAt P (fderiv ℝ P 0) 0 :=
      ((hPs.contDiffAt (P.open_source.mem_nhds hP0)).differentiableAt (by simp)).hasFDerivAt
    have hS' : HasFDerivAt P.symm (fderiv ℝ P.symm (P 0)) (P 0) :=
      ((hPt.contDiffAt (P.open_target.mem_nhds (P.map_source hP0))).differentiableAt
        (by simp)).hasFDerivAt
    have := ((hS'.comp 0 hP').congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id 0)
    intro x y hxy
    have h1 := DFunLike.congr_fun this x
    have h2 := DFunLike.congr_fun this y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hxy] at h1 h2
    exact h1.symm.trans h2
  have hFinj : Injective (fderiv ℝ F 0) := by
    have hf' : HasFDerivAt f (fderiv ℝ f (P 0)) (P 0) := ((h.contDiffOn.contDiffAt
      (h.isOpen.mem_nhds (hPO (P.map_source hP0)))).differentiableAt (by simp)).hasFDerivAt
    have hP' : HasFDerivAt P (fderiv ℝ P 0) 0 :=
      ((hPs.contDiffAt (P.open_source.mem_nhds hP0)).differentiableAt (by simp)).hasFDerivAt
    have hc : HasFDerivAt F ((fderiv ℝ f (P 0)).comp (fderiv ℝ P 0)) 0 := hf'.comp 0 hP'
    rw [hc.fderiv]
    exact (h.injective_fderiv _ (hPO (P.map_source hP0))).comp hPd
  set Z₁ : ℂ := (fderiv ℝ F 0 (1, 0)).2 with hZ₁
  have hF10 : (fderiv ℝ F 0 (1, 0)).1 = 0 := by
    have hl : HasDerivAt (fun t : ℝ => ((t, (0 : ℝ)) : ℝ × ℝ)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))
    have hc := (hasFDerivAt_fst.comp (0 : ℝ × ℝ) hFd).comp_hasDerivAt_of_eq 0 hl rfl
    have hev : (fun t : ℝ => (F (t, 0)).1) =ᶠ[𝓝 0]
        fun t : ℝ => q₀ + d * (((κ * t ^ 2 : ℝ)) : ℂ) := by
      have : ∀ᶠ t : ℝ in 𝓝 0, ((t, 0) : ℝ × ℝ) ∈ P.source :=
        hl.continuousAt.preimage_mem_nhds (P.open_source.mem_nhds hP0)
      filter_upwards [this] with t ht
      rw [hF1 _ ht]
      simp [hψ0]
    have hz : HasDerivAt (fun t : ℝ => q₀ + d * (((κ * t ^ 2 : ℝ)) : ℂ)) 0 0 := by
      simpa using (((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul κ).ofReal_comp).const_mul
        d).const_add q₀
    exact hc.unique (hz.congr_of_eventuallyEq hev)
  have hZ₁0 : Z₁ ≠ 0 := by
    intro hz
    have : fderiv ℝ F 0 (1, 0) = fderiv ℝ F 0 0 := by
      rw [map_zero]
      exact Prod.ext hF10 hz
    simpa using congrArg Prod.fst (hFinj this)
  -- the map of the model coordinates
  set M : FoldModel.Space → ℂ × ℂ := fun p =>
    (q₀ + d * (((-κ / 5 * p 0 + ψ (p 1) - κ * p 1 ^ 2 : ℝ) : ℂ) + (p 1 : ℂ) * Complex.I),
      Z (p 2, p 1) + (p 3 : ℂ) * (Complex.I * Z₁)) with hM
  have hsw : ContDiff ℝ ∞ fun p : FoldModel.Space => ((p 2, p 1) : ℝ × ℝ) :=
    (pr 2).contDiff.prodMk (pr 1).contDiff
  set UM : Set FoldModel.Space := (fun p => ((p 2, p 1) : ℝ × ℝ)) ⁻¹' P.source with hUM
  have hUMo : IsOpen UM := P.open_source.preimage hsw.continuous
  have hMs : ContDiffOn ℝ ∞ M UM := by
    refine (contDiff_const.add (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp ?_).add
      ((Complex.ofRealCLM.contDiff.comp (pr 1).contDiff).mul contDiff_const)))).contDiffOn.prodMk
      ((hZs.comp hsw.contDiffOn fun p hp => hp).add
        ((Complex.ofRealCLM.contDiff.comp (pr 3).contDiff).mul contDiff_const).contDiffOn)
    exact ((contDiff_const.mul (pr 0).contDiff).add (hψ.comp (pr 1).contDiff)).sub
      (contDiff_const.mul ((pr 1).contDiff.pow 2))
  have h0UM : (0 : FoldModel.Space) ∈ UM := by
    show (((0 : FoldModel.Space) 2, (0 : FoldModel.Space) 1) : ℝ × ℝ) ∈ P.source
    simpa [Prod.mk_zero_zero] using hP0
  have hMd : HasFDerivAt M (fderiv ℝ M 0) 0 :=
    ((hMs.contDiffAt (hUMo.mem_nhds h0UM)).differentiableAt (by simp)).hasFDerivAt
  have hMinj : Injective (fderiv ℝ M 0) := by
    have h1 : HasFDerivAt (fun p : FoldModel.Space => -κ / 5 * p 0 + ψ (p 1) - κ * p 1 ^ 2)
        ((-κ / 5) • pr 0 + (deriv ψ 0) • pr 1) 0 := by
      have hψd : HasFDerivAt (fun p : FoldModel.Space => ψ (p 1)) ((deriv ψ 0) • pr 1) 0 :=
        HasDerivAt.comp_hasFDerivAt_of_eq (0 : FoldModel.Space)
          ((hψ.differentiable (by simp) 0).hasDerivAt) (pr 1).hasFDerivAt (by simp)
      have := (((pr 0).hasFDerivAt (x := 0)).const_mul (-κ / 5)).add hψd |>.sub
        (((pr 1).hasFDerivAt (x := 0)).pow 2 |>.const_mul κ)
      refine this.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
      simp
    have h2 : HasFDerivAt (fun p : FoldModel.Space => Z (p 2, p 1))
        (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ F 0)).comp ((pr 2).prod (pr 1))) 0 :=
      HasFDerivAt.comp (0 : FoldModel.Space) (g := Z)
        (f := ⇑((pr 2).prod (pr 1))) (by rw [map_zero]; exact hZd) ((pr 2).prod (pr 1)).hasFDerivAt
    have hfst := ((Complex.ofRealCLM.hasFDerivAt.comp (0 : FoldModel.Space) h1).add
      ((Complex.ofRealCLM.hasFDerivAt.comp (0 : FoldModel.Space)
        (pr 1).hasFDerivAt).mul_const Complex.I)).const_mul d |>.const_add q₀
    have hsnd := h2.add ((Complex.ofRealCLM.hasFDerivAt.comp (0 : FoldModel.Space)
      (pr 3).hasFDerivAt).mul_const (Complex.I * Z₁))
    have hMd' : HasFDerivAt M _ 0 := hfst.prodMk hsnd
    rw [hMd'.fderiv, injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hx
    have e1' : d * (((-κ / 5 * x 0 + deriv ψ 0 * x 1 : ℝ) : ℂ) + (x 1 : ℂ) * Complex.I) = 0 := by
      simp at e1
      push_cast
      linear_combination e1
    rw [mul_eq_zero, or_iff_right hd, Complex.ext_iff] at e1'
    simp at e1'
    clear e1
    rename' e1' => e1
    obtain ⟨e10, e11⟩ := e1
    rw [e11, mul_zero, add_zero, mul_eq_zero] at e10
    have hx0 : x 0 = 0 := e10.resolve_left (by simp [hκ0])
    have e2' : (fderiv ℝ F 0 (x 2, x 1)).2 + (x 3 : ℂ) * (Complex.I * Z₁) = 0 := by
      simp at e2
      linear_combination e2
    rw [e11, show ((x 2, 0) : ℝ × ℝ) = x 2 • (1, 0) by simp, map_smul, Prod.smul_snd, ← hZ₁,
      Complex.real_smul, ← mul_assoc, ← add_mul, mul_eq_zero] at e2'
    have h23 := Complex.ext_iff.1 (e2'.resolve_right hZ₁0)
    simp at h23
    ext j
    fin_cases j <;> simp [hx0, e11, h23.1, h23.2]
  let LM : FoldModel.Space ≃L[ℝ] ℂ × ℂ := (LinearMap.linearEquivOfInjective
    (fderiv ℝ M 0 : FoldModel.Space →ₗ[ℝ] ℂ × ℂ) hMinj
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  obtain ⟨eM, heM0, heMU, heM, heMs, heMt⟩ := MorseLemma.exists_openPartialHomeomorph hUMo h0UM
    hMs (e := LM) (by
      rw [show (LM : FoldModel.Space →L[ℝ] ℂ × ℂ) = fderiv ℝ M 0 from
        ContinuousLinearMap.ext fun x => rfl]
      exact hMd)
  -- the model parametrisation of the surface
  set pm : ℝ × ℝ → FoldModel.Space := fun q => !₂[-5 * (q.2 ^ 2 + q.1 ^ 2), q.2, q.1, 0]
    with hpm
  have hpmc : Continuous pm := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j <;> simp <;> fun_prop
  have hpm0 : pm 0 = 0 := by
    ext j
    fin_cases j <;> simp [hpm]
  have hMpm : ∀ q ∈ P.source, M (pm q) = F q := fun q hq => by
    refine Prod.ext ?_ ?_
    · rw [hF1 q hq]
      simp [hM, hpm]
      left
      ring
    · simp [hM, hpm, hZdef]
  set B : Set (ℝ × ℝ) := P.source ∩ pm ⁻¹' eM.source with hBdef
  have hB : IsOpen B := P.open_source.inter (eM.open_source.preimage hpmc)
  have h0B : (0 : ℝ × ℝ) ∈ B := ⟨hP0, by rw [mem_preimage, hpm0]; exact heM0⟩
  obtain ⟨Ω, hΩ, hΩe⟩ := h.exists_open (P '' B) ((image_mono inter_subset_left).trans
    ((P.image_source_eq_target).subset.trans hPO))
    (P.isOpen_image_of_subset_source hB inter_subset_left)
  have hfΩ : f p₀ ∈ Ω := by
    have : f p₀ ∈ f '' (P '' B) := ⟨p₀, ⟨0, h0B, hPp⟩, rfl⟩
    exact (hΩe.subset this).1
  have hM0 : M 0 = f p₀ := by rw [← hpm0, hMpm 0 hP0, hF0]
  have hdom : IsOpen handleDomain := isOpen_domain
  set U₁ : Set FoldModel.Space := eM.source ∩ (fun p => ((p 2, p 1) : ℝ × ℝ)) ⁻¹' B ∩
    eM.source ∩ (eM.source ∩ M ⁻¹' (interior N ∩ Ω ∩ handleDomain)) with hU₁
  have hU₁o : IsOpen U₁ := by
    refine ((eM.open_source.inter (hB.preimage hsw.continuous)).inter eM.open_source).inter ?_
    exact (hMs.mono heMU).continuousOn.isOpen_inter_preimage eM.open_source
      ((isOpen_interior.inter hΩ).inter hdom)
  have h0U₁ : (0 : FoldModel.Space) ∈ U₁ := by
    refine ⟨⟨⟨heM0, ?_⟩, heM0⟩, heM0, ?_⟩
    · show (((0 : FoldModel.Space) 2, (0 : FoldModel.Space) 1) : ℝ × ℝ) ∈ B
      simpa [Prod.mk_zero_zero] using h0B
    · rw [mem_preimage, hM0]
      exact ⟨⟨mem_interior_iff_mem_nhds.2 hN, hfΩ⟩, h.mapsTo hp₀⟩
  have hiff : ∀ p ∈ U₁, M p ∈ H.handlePart i S.carrier ↔
      p 3 = 0 ∧ p 0 = -5 * (p 1 ^ 2 + p 2 ^ 2) := by
    rintro p ⟨⟨⟨-, hpB⟩, -⟩, hpe, ⟨-, hpΩ⟩, hpd⟩
    refine ⟨fun hp => ?_, fun ⟨h3, h0⟩ => ?_⟩
    · obtain ⟨y, ⟨q, hqB, rfl⟩, hy⟩ := hΩe.superset ⟨hpΩ, hp⟩
      have hpq : p = pm q := eM.injOn hpe hqB.2 (by rw [heM, heM, hMpm q hqB.1]; exact hy.symm)
      rw [hpq]
      simp [hpm]
    · have hpq : p = pm (p 2, p 1) := by
        ext j
        fin_cases j <;> simp [hpm, h3, h0]
      rw [hpq, hMpm _ hpB.1]
      exact ⟨h.mapsTo (hPO (P.map_source hpB.1)), h.apply_mem (hPO (P.map_source hpB.1))⟩
  refine ⟨κ, ψ, M, U₁, hκ, hψ, hψ0, hU₁o, h0U₁, hMs.mono fun p hp => heMU hp.1.2, ?_, ?_,
    fun p hp => ⟨interior_subset hp.2.2.1.1, hp.2.2.2⟩, hM0, fun p => rfl, hiff⟩
  · intro x hx y hy e
    exact eM.injOn hx.1.2 hy.1.2 (by rw [heM, heM]; exact e)
  · intro p hp
    have hsrc := hp.1.2
    have hM' : HasFDerivAt M (fderiv ℝ M p) p :=
      ((hMs.contDiffAt (hUMo.mem_nhds (heMU hsrc))).differentiableAt (by simp)).hasFDerivAt
    have hid : (eM.symm ∘ M) =ᶠ[𝓝 p] id := by
      filter_upwards [eM.open_source.mem_nhds hsrc] with p hp
      rw [comp_apply, ← heM, eM.left_inv hp]
      rfl
    have hs : HasFDerivAt eM.symm (fderiv ℝ eM.symm (M p)) (M p) :=
      ((heMt.contDiffAt (eM.open_target.mem_nhds (by rw [← heM]; exact eM.map_source hsrc))
        ).differentiableAt (by simp)).hasFDerivAt
    have := ((hs.comp _ hM').congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id _)
    have hinj : Injective (fderiv ℝ M p) := fun a b hab => by
      have h1 := DFunLike.congr_fun this a
      have h2 := DFunLike.congr_fun this b
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hab] at h1 h2
      exact h1.symm.trans h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).1 hinj⟩

/-- **The chart of a fold**: about a nondegenerate fold of a patch, as small as wanted, with the
surface the paraboloid of the model and the discs over the line in the direction `d` the planes
`x₀ = c`, `x₁ = 0`. -/
theorem exists_paraboloid_chart (h : H.IsPatch i S O f) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ O) {q₀ d : ℂ}
    (hd : d ≠ 0) (hq₀ : (f p₀).1 = q₀)
    (hfold : fderiv ℝ (fun p => (((f p).1 - q₀) / d).re) p₀
      (kernelVector (fderiv ℝ (fun p => (((f p).1 - q₀) / d).im) p₀)) = 0)
    (hnd : ¬ Degenerate (fun p => (((f p).1 - q₀) / d).re) (fun p => (((f p).1 - q₀) / d).im)
      (fun p => (f p).2.re) (fun p => (f p).2.im) 0 p₀)
    {N : Set (ℂ × ℂ)} (hN : N ∈ 𝓝 (f p₀)) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : FoldModel.Space → ℂ × ℂ) (α β : ℝ) (ψ : ℝ → ℝ), α ≠ 0 ∧ |α| ≤ δ ∧ β ≠ 0 ∧
      ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ ContDiffOn ℝ ∞ K (ball 0 R) ∧ InjOn K (ball 0 R) ∧
      (∀ x ∈ ball (0 : FoldModel.Space) R, Bijective (fderiv ℝ K x)) ∧
      MapsTo K (ball 0 R) (N ∩ handleDomain) ∧
      (∀ x ∈ ball (0 : FoldModel.Space) R, (K x).1 = q₀ + d *
        (((α * (x 0 - 13 / 5) + ψ (β * x 1) : ℝ) : ℂ) + ((β * x 1 : ℝ) : ℂ) * Complex.I)) ∧
      K (EuclideanSpace.single 0 (13 / 5)) = f p₀ ∧
      ∀ x ∈ ball (0 : FoldModel.Space) R,
        K x ∈ H.handlePart i S.carrier ↔ x ∈ FoldModel.paraboloid := by
  obtain ⟨κ, ψ, M, U₁, hκ, hψ, hψ0, hU₁o, h0U₁, hMs, hMi, hMb, hMm, hM0, hM1, hiff⟩ :=
    h.exists_fold_coordinates hp₀ hd hq₀ hfold hnd hN
  have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU₁o 0 h0U₁
  obtain ⟨t, ht0, ht1, htr, htδ⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * (|R| + 3) < r ∧ t ≤ δ := by
    refine ⟨min (min 1 δ) (r / (2 * (|R| + 3))), lt_min (lt_min one_pos hδ) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), ?_, (min_le_left _ _).trans (min_le_right _ _)⟩
    calc min (min 1 δ) (r / (2 * (|R| + 3))) * (|R| + 3)
        ≤ r / (2 * (|R| + 3)) * (|R| + 3) := by gcongr; exact min_le_right _ _
      _ = r / 2 := by field_simp
      _ < r := half_lt_self hr
  set D : FoldModel.Space →L[ℝ] FoldModel.Space := t • ContinuousLinearMap.id ℝ FoldModel.Space +
    (t ^ 2 - t) • (pr 0).smulRight (EuclideanSpace.single 0 (1 : ℝ)) with hD
  set c : FoldModel.Space := EuclideanSpace.single 0 (13 / 5) with hc
  set S' : FoldModel.Space → FoldModel.Space := fun x => D (x - c) with hS'
  have hS0 : ∀ x, S' x 0 = t ^ 2 * (x 0 - 13 / 5) := fun x => by simp [hS', hD, hc]; ring
  have hSj : ∀ x, S' x 1 = t * x 1 ∧ S' x 2 = t * x 2 ∧ S' x 3 = t * x 3 := fun x => by
    simp [hS', hD, hc]
  have hDinj : Injective D := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e : ∀ j, D x j = 0 := fun j => by simp [hx]
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
    simp [hD, ht0.ne'] at e0 e1 e2 e3
    have hx0 : x 0 = 0 := by
      rcases eq_or_ne (x 0) 0 with h | h
      · exact h
      · exact absurd (mul_right_cancel₀ h (show t ^ 2 * x 0 = 0 * x 0 by linarith)) (by positivity)
    ext j
    fin_cases j <;> simp [hx0, e1, e2, e3]
  have hSU : MapsTo S' (ball 0 R) U₁ := by
    intro x hx
    refine hrU ?_
    rw [mem_ball_zero_iff] at hx ⊢
    have hbound : ‖S' x‖ ≤ t * ‖x - c‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, FoldModel.norm_sq, FoldModel.norm_sq, hS0, (hSj x).1, (hSj x).2.1, (hSj x).2.2]
      simp only [hc, PiLp.sub_apply, PiLp.single_apply]
      simp
      have : t ^ 2 * t ^ 2 ≤ t ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le ht1) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (x 0 - 13 / 5))]
    have hxc : ‖x - c‖ < |R| + 3 := by
      refine (norm_sub_le _ _).trans_lt ?_
      have : ‖c‖ = 13 / 5 := by simp [hc]
      linarith [le_abs_self R]
    calc ‖S' x‖ ≤ t * ‖x - c‖ := hbound
      _ ≤ t * (|R| + 3) := by gcongr
      _ < r := htr
  have hS's : ContDiff ℝ ∞ S' := D.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨M ∘ S', -κ * t ^ 2 / 5, t, fun y => ψ y - κ * y ^ 2, ?_, ?_, ht0.ne',
    hψ.sub (contDiff_const.mul (contDiff_id.pow 2)), by simp [hψ0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hκ0, ht0.ne']
  · have h5 : |(-κ * t ^ 2 / 5)| = t ^ 2 / 5 := by
      rcases hκ with rfl | rfl <;> simp [abs_div]
    rw [h5]
    nlinarith
  · exact hMs.comp hS's.contDiffOn hSU
  · intro x hx y hy e
    exact sub_left_injective (hDinj (hMi (hSU hx) (hSU hy) e))
  · intro x hx
    have hM' : HasFDerivAt M (fderiv ℝ M (S' x)) (S' x) :=
      ((hMs.contDiffAt (hU₁o.mem_nhds (hSU hx))).differentiableAt (by simp)).hasFDerivAt
    have hS'd : HasFDerivAt S' D x := by
      have h' : HasFDerivAt S' (D.comp (ContinuousLinearMap.id ℝ FoldModel.Space)) x :=
        D.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
      rwa [ContinuousLinearMap.comp_id] at h'
    rw [(hM'.comp x hS'd).fderiv]
    have hinj' : Injective ((fderiv ℝ M (S' x)).comp D) := (hMb _ (hSU hx)).1.comp hDinj
    exact ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).1 hinj'⟩
  · exact fun x hx => hMm (hSU hx)
  · intro x _
    simp only [comp_apply, hM1, hS0, (hSj x).1]
    congr 4
    ring
  · show M (D (c - c)) = f p₀
    rw [sub_self, map_zero, hM0]
  · intro x hx
    rw [comp_apply, hiff _ (hSU hx), hS0, (hSj x).1, (hSj x).2.1, (hSj x).2.2]
    simp only [FoldModel.paraboloid, mem_ofPred_eq, mul_eq_zero, ht0.ne', false_or]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
    have : t ^ 2 * (x 0 - 13 / 5 + 5 * (x 1 ^ 2 + x 2 ^ 2)) = 0 := by linear_combination h
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]

end HandleChart.IsPatch

end Lasagna

end
