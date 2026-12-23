/-
Coordinates at a transversal crossing of a moving strand with the axis of a tube.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Inverse
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Transfer
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Coordinates at a crossing

Near a transversal crossing of a moving strand with the axis of a tube there are coordinates of
space in which the axis is the first coordinate axis and the moving strand sweeps the coordinate
plane normal to it, and in which the first axis can serve as framing of the strand.

## Main results

* `LatticeConjectures.Removal.exists_crossing_coordinates`: the coordinates.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

noncomputable section

namespace LatticeConjectures.Removal

/-- An injective linear map of space has a Jacobian different from zero. -/
theorem det3_ne_zero_of_injective (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (hL : Injective L) :
    det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) ≠ 0 := by
  intro h
  have hsurj := LinearMap.injective_iff_surjective.1
    (show Injective (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) from hL)
  obtain ⟨u, hu⟩ := hsurj (1, 0, 0)
  obtain ⟨v, hv⟩ := hsurj (0, 1, 0)
  obtain ⟨w, hw⟩ := hsurj (0, 0, 1)
  have key := det3_map L u v w
  simp only [ContinuousLinearMap.coe_coe] at hu hv hw
  rw [hu, hv, hw, h, zero_mul] at key
  simp [det3] at key

/-- Coordinates at a crossing: a curve plus a moving curve. -/
def sumMap (a : ℝ → ℝ × ℝ × ℝ) (γ : ℝ × ℝ → ℝ × ℝ × ℝ) (u w z₀ t₀ s₀ : ℝ) (y : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  a (z₀ + u * y.1) + γ (t₀ + w * y.2.1, s₀ + y.2.2) - γ (t₀, s₀)

/-- The coordinates at a crossing are smooth. -/
theorem contDiff_sumMap {a : ℝ → ℝ × ℝ × ℝ} {γ : ℝ × ℝ → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a)
    (hγ : ContDiff ℝ ∞ γ) (u w z₀ t₀ s₀ : ℝ) : ContDiff ℝ ∞ (sumMap a γ u w z₀ t₀ s₀) :=
  ((ha.comp (contDiff_const.add (contDiff_const.mul contDiff_fst))).add
    (hγ.comp ((contDiff_const.add (contDiff_const.mul contDiff_snd.fst)).prodMk
      (contDiff_const.add contDiff_snd.snd)))).sub contDiff_const

/-- The differential of the coordinates at a crossing. -/
theorem fderiv_sumMap {a : ℝ → ℝ × ℝ × ℝ} {γ : ℝ × ℝ → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a)
    (hγ : ContDiff ℝ ∞ γ) (u w z₀ t₀ s₀ : ℝ) (y v : ℝ × ℝ × ℝ) :
    fderiv ℝ (sumMap a γ u w z₀ t₀ s₀) y v = (u * v.1) • deriv a (z₀ + u * y.1) +
      ((w * v.2.1) • fderiv ℝ γ (t₀ + w * y.2.1, s₀ + y.2.2) (1, 0) +
        v.2.2 • fderiv ℝ γ (t₀ + w * y.2.1, s₀ + y.2.2) (0, 1)) := by
  have h1 := ((hasFDerivAt_fst (p := y) (𝕜 := ℝ)).const_mul u).const_add z₀
  have h2 := ((hasFDerivAt_fst (p := y.2) (𝕜 := ℝ)).comp y (hasFDerivAt_snd (p := y))).const_mul w
    |>.const_add t₀
  have h3 := ((hasFDerivAt_snd (p := y.2) (𝕜 := ℝ)).comp y (hasFDerivAt_snd (p := y))).const_add s₀
  have ha' : HasFDerivAt (fun z : ℝ × ℝ × ℝ => a (z₀ + u * z.1)) _ y :=
    (ha.differentiable (by simp) (z₀ + u * y.1)).hasDerivAt.hasFDerivAt.comp y h1
  have hγ' : HasFDerivAt (fun z : ℝ × ℝ × ℝ => γ (t₀ + w * z.2.1, s₀ + z.2.2)) _ y :=
    (hγ.differentiable (by simp) (t₀ + w * y.2.1, s₀ + y.2.2)).hasFDerivAt.comp y (h2.prodMk h3)
  have hd' : HasFDerivAt (sumMap a γ u w z₀ t₀ s₀) _ y := (ha'.add hγ').sub_const (γ (t₀, s₀))
  rw [hd'.fderiv]
  simp only [_root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', _root_.smul_apply, smul_eq_mul]
  rw [← map_smul, ← map_smul, ← map_add]
  congr 2
  simp

/-- Of two independent vectors `e`, `-e` off a line, one joins to a third vector off the line
without meeting it. -/
theorem exists_sign_segment {T ν e : ℝ × ℝ × ℝ} (hν : LinearIndependent ℝ ![T, ν])
    (he : LinearIndependent ℝ ![T, e]) :
    ∃ u : ℝ, (u = 1 ∨ u = -1) ∧
      ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![T, (1 - l) • ν + l • u • e] := by
  by_contra! hcon
  obtain ⟨l, hl, hl'⟩ := hcon 1 (.inl rfl)
  obtain ⟨k, hk, hk'⟩ := hcon (-1) (.inr rfl)
  simp only [LinearIndependent.pair_iff, not_forall] at hl' hk'
  obtain ⟨p, q, hpq, hne⟩ := hl'
  obtain ⟨p', q', hpq', hne'⟩ := hk'
  rw [LinearIndependent.pair_iff] at hν he
  have hT : ∀ r : ℝ, r • T = 0 → r = 0 := fun r hr => (hν r 0 (by simp [hr])).1
  have hq : q ≠ 0 := fun h => hne ⟨hT p (by simpa [h] using hpq), h⟩
  have hq' : q' ≠ 0 := fun h => hne' ⟨hT p' (by simpa [h] using hpq'), h⟩
  have key : ((1 - k) * q' * p - (1 - l) * q * p') • T +
      (q * q' * (l * (1 - k) + k * (1 - l))) • e = 0 := by
    have := congrArg₂ (fun a b => ((1 - k) * q') • a - ((1 - l) * q) • b) hpq hpq'
    simp only [smul_zero, sub_zero] at this
    rw [← this]
    module
  have h0 : l * (1 - k) + k * (1 - l) = 0 :=
    ((mul_eq_zero.1 (he _ _ key).2).resolve_left (mul_ne_zero hq hq'))
  have a1 : l * (1 - k) = 0 := by
    nlinarith [mul_nonneg hl.1 (sub_nonneg.2 hk.2), mul_nonneg hk.1 (sub_nonneg.2 hl.2)]
  have a2 : k * (1 - l) = 0 := by linarith
  rcases mul_eq_zero.1 a1 with rfl | hk1
  · exact hne (hν p q (by simpa using hpq))
  · have hk0 : k = 1 := by linarith
    subst hk0
    have hl1 : l = 1 := by linarith
    subst hl1
    exact hne (he p q (by simpa using hpq))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} {m : ℕ} {σ : Fin m → ℝ × ℝ × ℝ → M} {A : Set M}

omit [CompleteSpace E] in
/-- The axis of a tube is a smooth curve. -/
theorem contMDiff_axis {σ : ℝ × ℝ × ℝ → M} (hσ : IsSpaceChart o σ univ) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ fun z : ℝ => σ (0, 0, z) :=
  (contMDiffOn_univ.1 hσ.contMDiffOn).comp
    (contMDiff_iff_contDiff.2 (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))

/-- **The crossing coordinates are regular.** If the three velocities are independent, for one
sign of the time the coordinates at a crossing have positive Jacobian at the crossing. -/
theorem exists_det3_sumMap_pos {a : ℝ → ℝ × ℝ × ℝ} {γ : ℝ × ℝ → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a)
    (hγ : ContDiff ℝ ∞ γ) {u z₀ t₀ s₀ : ℝ} (hu0 : u ≠ 0)
    (hli : LinearIndependent ℝ ![fderiv ℝ γ (t₀, s₀) (1, 0), fderiv ℝ γ (t₀, s₀) (0, 1),
      deriv a z₀]) :
    ∃ w : ℝ, (w = 1 ∨ w = -1) ∧ 0 < det3 (fderiv ℝ (sumMap a γ u w z₀ t₀ s₀) 0 (1, 0, 0))
      (fderiv ℝ (sumMap a γ u w z₀ t₀ s₀) 0 (0, 1, 0))
      (fderiv ℝ (sumMap a γ u w z₀ t₀ s₀) 0 (0, 0, 1)) := by
  have hinj : Injective (fderiv ℝ (sumMap a γ u 1 z₀ t₀ s₀) 0) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [fderiv_sumMap ha hγ] at hv
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, one_mul] at hv
    have h := Fintype.linearIndependent_iff.1 hli ![v.2.1, v.2.2, u * v.1] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hv]; abel)
    exact Prod.ext ((mul_eq_zero.1 (h 2)).resolve_left hu0) (Prod.ext (h 0) (h 1))
  rcases (det3_ne_zero_of_injective _ hinj).lt_or_gt with h | h
  · refine ⟨-1, .inr rfl, ?_⟩
    simp only [fderiv_sumMap ha hγ, det3, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
      mul_one, zero_smul, zero_add, one_smul, neg_smul, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linarith
  · exact ⟨1, .inl rfl, h⟩

/-- Near a point of positive Jacobian a smooth map of space is injective with positive
Jacobian. -/
theorem exists_nhds_injOn_det3_pos {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    {x : ℝ × ℝ × ℝ} (hx : 0 < det3 (fderiv ℝ Ψ x (1, 0, 0)) (fderiv ℝ Ψ x (0, 1, 0))
      (fderiv ℝ Ψ x (0, 0, 1))) :
    ∃ U ∈ 𝓝 x, InjOn Ψ U ∧ ∀ y ∈ U, 0 < det3 (fderiv ℝ Ψ y (1, 0, 0))
      (fderiv ℝ Ψ y (0, 1, 0)) (fderiv ℝ Ψ y (0, 0, 1)) := by
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
    (LinearEquiv.ofBijective (fderiv ℝ Ψ x : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
      (bijective_fderiv_of_det3_pos hx)).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt Ψ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) x := by
    rw [show (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) = fderiv ℝ Ψ x from
      ContinuousLinearMap.ext fun _ => rfl]
    exact hΨ.contDiffAt.hasStrictFDerivAt (by simp)
  have hopen : IsOpen {y : ℝ × ℝ × ℝ | 0 < det3 (fderiv ℝ Ψ y (1, 0, 0))
      (fderiv ℝ Ψ y (0, 1, 0)) (fderiv ℝ Ψ y (0, 0, 1))} := by
    have hc : ∀ v, Continuous fun y => fderiv ℝ Ψ y v := fun v =>
      (hΨ.continuous_fderiv (by simp)).clm_apply continuous_const
    refine isOpen_lt continuous_const ?_
    simp only [det3]
    have a1 := hc (1, 0, 0)
    have a2 := hc (0, 1, 0)
    have a3 := hc (0, 0, 1)
    fun_prop
  let e₀ := hs.toOpenPartialHomeomorph Ψ
  have he₀ := e₀.injOn
  rw [hs.toOpenPartialHomeomorph_coe] at he₀
  exact ⟨_, inter_mem (e₀.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source)
    (hopen.mem_nhds hx), he₀.mono inter_subset_left, fun y hy => hy.2⟩

/-- **Coordinates at a crossing.** -/
theorem exists_crossing_coordinates (hψ : IsSpaceChart o ψ N)
    (hσ : ∀ j, IsSpaceChart o (σ j) univ)
    (hdisj : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    (hA : A = ⋃ j, range fun z : ℝ => σ j (0, 0, z)) {γ : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) {t₀ s₀ z₀ : ℝ} {j : Fin m} (hN : γ (t₀, s₀) ∈ N)
    (hz : σ j (0, 0, z₀) = ψ (γ (t₀, s₀)))
    (hli : LinearIndependent ℝ ![fderiv ℝ γ (t₀, s₀) (1, 0), fderiv ℝ γ (t₀, s₀) (0, 1),
      deriv (invFunOn ψ N ∘ fun z : ℝ => σ j (0, 0, z)) z₀])
    {ν : ℝ × ℝ × ℝ} (hν : LinearIndependent ℝ ![fderiv ℝ γ (t₀, s₀) (0, 1), ν]) :
    ∃ (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Ω : Set (ℝ × ℝ × ℝ)) (w : ℝ) (e : ℝ × ℝ × ℝ),
      (w = 1 ∨ w = -1) ∧ ContDiff ℝ ∞ Ψ ∧ IsOpen Ω ∧ 0 ∈ Ω ∧ InjOn Ψ Ω ∧
      (∀ y ∈ Ω, 0 < det3 (fderiv ℝ Ψ y (1, 0, 0)) (fderiv ℝ Ψ y (0, 1, 0))
        (fderiv ℝ Ψ y (0, 0, 1))) ∧
      MapsTo Ψ Ω N ∧ (∀ v h, Ψ (0, v, h) = γ (t₀ + w * v, s₀ + h)) ∧
      (∀ y ∈ Ω, ψ (Ψ y) ∈ A ↔ y.2 = 0) ∧ (∀ v h, fderiv ℝ Ψ (0, v, h) (1, 0, 0) = e) ∧
      ∀ l ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![fderiv ℝ γ (t₀, s₀) (0, 1), (1 - l) • ν + l • e] := by
  set axis := fun z : ℝ => σ j (0, 0, z) with haxis
  set a := invFunOn ψ N ∘ axis with ha_def
  set O := axis ⁻¹' (ψ '' N) with hO_def
  have hO : IsOpen O := hψ.inverse.1.preimage (contMDiff_axis (hσ j)).continuous
  have ha : ContDiffOn ℝ ∞ a O :=
    contMDiffOn_iff_contDiffOn.1 (hψ.inverse.2.comp (contMDiff_axis (hσ j)).contMDiffOn Subset.rfl)
  have hzO : z₀ ∈ O := show axis z₀ ∈ _ from hz ▸ mem_image_of_mem ψ hN
  have ha₀ : a z₀ = γ (t₀, s₀) := by
    simp only [ha_def, Function.comp_apply, haxis, hz, hψ.injOn.leftInvOn_invFunOn hN]
  obtain ⟨a', ha', haeq⟩ := exists_contDiff_eventuallyEq hO isCompact_singleton
    (singleton_subset_iff.2 hzO) ha
  rw [nhdsSet_singleton] at haeq
  rw [← Filter.EventuallyEq.deriv_eq haeq] at hli
  set T := fderiv ℝ γ (t₀, s₀) (0, 1) with hT
  set P := fderiv ℝ γ (t₀, s₀) (1, 0) with hP
  set D := deriv a' z₀ with hD
  have hTD : LinearIndependent ℝ ![T, D] := by
    refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
    have h := Fintype.linearIndependent_iff.1 hli ![0, p, q] (by
      simp [Fin.sum_univ_three, hpq])
    exact ⟨h 1, h 2⟩
  obtain ⟨u, hu, hseg⟩ := exists_sign_segment hν hTD
  have hu0 : u ≠ 0 := by rcases hu with rfl | rfl <;> norm_num
  obtain ⟨w, hw, hdet⟩ := exists_det3_sumMap_pos ha' hγ hu0 hli
  set Ψ := sumMap a' γ u w z₀ t₀ s₀ with hΨdef
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_sumMap ha' hγ u w z₀ t₀ s₀
  have hΨplane : ∀ v h, Ψ (0, v, h) = γ (t₀ + w * v, s₀ + h) := fun v h => by
    simp only [hΨdef, sumMap, mul_zero, add_zero, haeq.self_of_nhds, ha₀, add_sub_cancel_left]
  have hΨ0 : Ψ 0 = γ (t₀, s₀) := by
    rw [show (0 : ℝ × ℝ × ℝ) = (0, 0, 0) from rfl, hΨplane]
    simp
  obtain ⟨U, hU, hUinj, hUdet⟩ := exists_nhds_injOn_det3_pos hΨ hdet
  -- the axis in the coordinates
  set Ωj := N ∩ ψ ⁻¹' (σ j '' univ) with hΩj
  obtain ⟨hΩjo, hg⟩ := contDiffOn_chartChange hψ (hσ j)
  set g := invFunOn (σ j) univ ∘ ψ with hg_def
  have hx₀ : γ (t₀, s₀) ∈ Ωj := ⟨hN, (0, 0, z₀), mem_univ _, hz⟩
  have hgx₀ : g (γ (t₀, s₀)) = (0, 0, z₀) := by
    simp only [hg_def, Function.comp_apply, ← hz,
      (hσ j).injOn.leftInvOn_invFunOn (mem_univ (((0, 0, z₀)) : ℝ × ℝ × ℝ))]
  set back := fun x => (((g x).2.2 - z₀) / u, (0 : ℝ), (0 : ℝ)) with hback
  have hback0 : back (γ (t₀, s₀)) = 0 := by simp [hback, hgx₀]
  have hev1 : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ × ℝ), y ∈ U ∧ Ψ y ∈ Ωj ∧
      a' (z₀ + u * y.1) = a (z₀ + u * y.1) ∧ z₀ + u * y.1 ∈ O := by
    have hz' : Tendsto (fun y : ℝ × ℝ × ℝ => z₀ + u * y.1) (𝓝 0) (𝓝 z₀) := by
      have := (continuous_const.add (continuous_const.mul continuous_fst)).tendsto
        (x := (0 : ℝ × ℝ × ℝ)) (f := fun y : ℝ × ℝ × ℝ => z₀ + u * y.1)
      simpa using this
    filter_upwards [hU,
      hΨ.continuous.continuousAt.preimage_mem_nhds (hΩjo.mem_nhds (hΨ0.symm ▸ hx₀)),
      hz'.eventually haeq, hz'.eventually (hO.mem_nhds hzO)] with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨Ω₁, hΩ₁, hΩ₁o, hΩ₁0⟩ := eventually_nhds_iff.1 hev1
  have hev2 : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ × ℝ), back (Ψ y) ∈ Ω₁ := by
    have hb : ContinuousAt (fun y => back (Ψ y)) 0 := by
      refine ContinuousAt.comp (g := back) ?_ hΨ.continuous.continuousAt
      rw [hΨ0]
      have hgc := hg.continuousOn.continuousAt (hΩjo.mem_nhds hx₀)
      exact ((hgc.snd.snd.sub continuousAt_const).div_const u).prodMk continuousAt_const
    exact hb.eventually (hΩ₁o.mem_nhds (by simpa [hΨ0, hback0] using hΩ₁0))
  obtain ⟨Ω₂, hΩ₂, hΩ₂o, hΩ₂0⟩ := eventually_nhds_iff.1 hev2
  refine ⟨Ψ, Ω₁ ∩ Ω₂, w, u • D, hw, hΨ, hΩ₁o.inter hΩ₂o, ⟨hΩ₁0, hΩ₂0⟩,
    hUinj.mono fun y hy => (hΩ₁ y hy.1).1, fun y hy => hUdet y (hΩ₁ y hy.1).1,
    fun y hy => (hΩ₁ y hy.1).2.1.1, hΨplane, fun y hy => ?_, fun v h => ?_, hseg⟩
  · obtain ⟨hy1, ⟨hyN, hyσ⟩, hya, hyO⟩ := hΩ₁ y hy.1
    constructor
    · intro hmem
      obtain ⟨i, zi, hzi⟩ := mem_iUnion.1 (hA ▸ hmem)
      obtain rfl : i = j := by
        by_contra hne
        obtain ⟨p, -, hp⟩ := hyσ
        exact disjoint_left.1 (hdisj hne) ⟨_, hzi⟩ ⟨p, hp⟩
      have hgy : g (Ψ y) = (0, 0, zi) := by
        simp only [hg_def, Function.comp_apply, ← hzi,
          (hσ i).injOn.leftInvOn_invFunOn (mem_univ (((0, 0, zi)) : ℝ × ℝ × ℝ))]
      have hb : back (Ψ y) = ((zi - z₀) / u, 0, 0) := by simp [hback, hgy]
      obtain ⟨hy'1, -, hy'a, -⟩ := hΩ₁ _ (hb ▸ hΩ₂ y hy.2)
      have heq : Ψ ((zi - z₀) / u, 0, 0) = Ψ y := by
        have e1 : z₀ + u * ((zi - z₀) / u) = zi := by field_simp; ring
        have e2 : a zi = Ψ y := by
          simp only [ha_def, Function.comp_apply, haxis, hzi, hψ.injOn.leftInvOn_invFunOn hyN]
        simp only [e1] at hy'a
        simp only [hΨdef, sumMap, e1, hy'a, mul_zero, add_zero, add_sub_cancel_right]
        exact e2
      rw [← hUinj hy'1 hy1 heq]
      rfl
    · intro h2
      have e : Ψ y = a (z₀ + u * y.1) := by
        simp only [hΨdef, sumMap, h2, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
          add_sub_cancel_right, hya]
      rw [e, hA]
      exact mem_iUnion.2 ⟨j, z₀ + u * y.1, (invFunOn_eq hyO).symm⟩
  · rw [hΨdef, fderiv_sumMap ha' hγ]
    simp [hD]

end LatticeConjectures.Removal
