/-
Paths in the slices of a product part of a framed four-manifold, lifted to the product part.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.BasePoint
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductForm

/-!
# Paths in slices

Let a part of a framed four-manifold be the product of an interval of times with a closed manifold.
Paths in a slice from a base point are lifted to the part: first the time moves to that of the end
of the path, then the path runs in the slice of its end.  Weights are functions on the product.  The
sum of the transports of a connection is then that of the restriction of the connection to a slice,
up to a unit quaternion.

## Main definitions

* `FurtherProofs.PropertyP.IsProductPart.liftPaths`: the lifted paths.
* `FurtherProofs.PropertyP.liftWeight`: their weights.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isTransportWeight_liftPaths`: the weights are smooth.
* `FurtherProofs.PropertyP.IsProductPart.exists_transportSum_liftPaths`: the sums in the slices.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The time of a lifted path stays between two bounds. -/
private theorem time_mem {a b t₀ t s : ℝ} (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hs : s ∈ Icc (0 : ℝ) 1) : t₀ + s * (t - t₀) ∈ Ioo a b :=
  (convex_Ioo a b).add_smul_sub_mem ht₀ ht hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {S : Set ℝ}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductPart

variable (h : IsProductPart G f e S τ R j)
include h

/-- The velocity of a path in a product part, in the frame of the manifold. -/
theorem hasVelocityAt {c : ℝ → ℝ} {c' s : ℝ} {p : ℝ → N} {v : Fin 3 → ℝ} (hs : c s ∈ S)
    (hc : HasDerivAt c c' s) (hp : HasVelocityAt f p v s) :
    HasVelocityAt e (fun r => j (c r, p r))
      (fun k => c' * R (p s) 0 k + ∑ i, v i * R (p s) i.succ k) s := by
  have h1 := ((h.contMDiffAt (p := (c s, p s)) hs).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
    (hc.hasFDerivAt.hasMFDerivAt.prodMk hp)
  have h2 : ∀ w : Fin 3 → E', ((1 : ℝ) • c', (1 : ℝ) • ∑ i, v i • w i) =
      c' • ((1 : ℝ), (0 : E')) + ∑ i, v i • ((0 : ℝ), w i) := fun w => by
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  have h3 : ∀ u : Fin 4 → E, c' • ∑ k, R (p s) 0 k • u k + ∑ i, v i • ∑ k, R (p s) i.succ k • u k =
      ∑ k, (c' * R (p s) 0 k + ∑ i, v i * R (p s) i.succ k) • u k := fun u => by
    simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
  let D : ℝ × E' →L[ℝ] E := mfderiv (𝓘(ℝ, ℝ).prod J) I j (c s, p s)
  refine h1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine (congrArg D (h2 fun i => f i (p s))).trans (Eq.trans ?_ (one_smul ℝ _).symm)
  rw [map_add, map_smul, map_sum]
  simp only [map_smul]
  exact (congrArg₂ (fun x y : E => x + y) (congrArg (c' • ·) (h.mfderiv_eq (c s, p s) 0 hs))
    (Finset.sum_congr rfl fun i _ => congrArg (v i • ·) (h.mfderiv_eq (c s, p s) i.succ hs))).trans
      (h3 fun k => e k (j (c s, p s)))

variable {a b t₀ : ℝ} {y₀ : N}

/-- The coordinates of a product part are smooth. -/
theorem contMDiffAt_symm {p : ℝ × N} (hp : p.1 ∈ S) :
    ContMDiffAt I (𝓘(ℝ, ℝ).prod J) ∞ j.symm (j p) :=
  h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds (j.map_source (h.mem_source hp)))

/-- The time is a smooth function on a product part. -/
theorem contMDiffAt_fst_symm {p : ℝ × N} (hp : p.1 ∈ S) (s : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => (j.symm z.2).1) (s, j p) :=
  contMDiffAt_fst.comp (s, j p) ((h.contMDiffAt_symm hp).comp (s, j p) contMDiffAt_snd)

/-- A family of maps of a slice is a family of maps of a product part. -/
theorem contMDiffAt_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*}
    [TopologicalSpace K] {L : ModelWithCorners ℝ F K} {P : Type*} [TopologicalSpace P]
    [ChartedSpace K P] {U : Set N} (hU : IsOpen U) {g : ℝ × N → P}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod J) L ∞ g (univ ×ˢ U)) {p : ℝ × N} (hp : p.1 ∈ S) (hpU : p.2 ∈ U)
    (s : ℝ) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) L ∞ (fun z : ℝ × M => g (lastStep z.1, (j.symm z.2).2))
      (s, j p) := by
  refine ContMDiffAt.comp (g := g) (s, j p) (hg.contMDiffAt ((isOpen_univ.prod hU).mem_nhds ?_))
    ((contDiff_lastStep.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk
      (contMDiffAt_snd.comp (s, j p) ((h.contMDiffAt_symm hp).comp (s, j p) contMDiffAt_snd)))
  rw [j.left_inv (h.mem_source hp)]
  exact ⟨mem_univ _, hpU⟩

/-- Paths in the slices, lifted to a product part: first the time moves from `t₀` to that of the end
of the path, then the path runs in the slice of its end. -/
def liftPaths (hS : Ioo a b ⊆ S) (ht₀ : t₀ ∈ Ioo a b) (γ : PathSystem f G y₀) :
    PathSystem e G (j (t₀, y₀)) where
  source := j '' (Ioo a b ×ˢ γ.source)
  element := γ.element
  point z := j (t₀ + firstStep z.1 * ((j.symm z.2).1 - t₀),
    γ.point (lastStep z.1, (j.symm z.2).2))
  velocity k z := deriv firstStep z.1 * ((j.symm z.2).1 - t₀) *
    R (γ.point (lastStep z.1, (j.symm z.2).2)) 0 k +
      ∑ i, deriv lastStep z.1 * γ.velocity i (lastStep z.1, (j.symm z.2).2) *
        R (γ.point (lastStep z.1, (j.symm z.2).2)) i.succ k
  isOpen_source := j.isOpen_image_of_subset_source (isOpen_Ioo.prod γ.isOpen_source)
    fun p hp => h.mem_source (hS hp.1)
  contMDiffOn_point := by
    rintro ⟨s, _⟩ ⟨-, p, hp, rfl⟩
    have hpS := hS hp.1
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M =>
        t₀ + firstStep z.1 * ((j.symm z.2).1 - t₀)) (s, j p) :=
      contMDiffAt_const.add ((contDiff_firstStep.contMDiff.comp contMDiff_fst).contMDiffAt.mul
        ((h.contMDiffAt_fst_symm hpS s).sub contMDiffAt_const))
    refine (ContMDiffAt.comp (g := j) (s, j p) (h.contMDiffAt (hS ?_)) (h1.prodMk
      (h.contMDiffAt_comp_symm γ.isOpen_source γ.contMDiffOn_point hpS hp.2 s))).contMDiffWithinAt
    rw [j.left_inv (h.mem_source hpS)]
    exact time_mem ht₀ hp.1 (firstStep_mem s)
  contMDiffOn_velocity k := by
    rintro ⟨s, _⟩ ⟨-, p, hp, rfl⟩
    have hpS := hS hp.1
    have hR : ∀ i, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => R (γ.point (lastStep z.1, (j.symm z.2).2)) i k) (s, j p) := fun i =>
      (h.contMDiff_turn i k _).comp (s, j p)
        (h.contMDiffAt_comp_symm γ.isOpen_source γ.contMDiffOn_point hpS hp.2 s)
    have hd : ∀ {σ : ℝ → ℝ}, ContDiff ℝ ∞ σ → ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => deriv σ z.1) (s, j p) := fun hσ =>
      (hσ.deriv'.contMDiff.comp contMDiff_fst).contMDiffAt
    exact (ContMDiffAt.add (((hd contDiff_firstStep).mul
      ((h.contMDiffAt_fst_symm hpS s).sub contMDiffAt_const)).mul (hR 0))
      (contMDiffAt_finsetSum fun i _ => ((hd contDiff_lastStep).mul (h.contMDiffAt_comp_symm
        γ.isOpen_source (γ.contMDiffOn_velocity i) hpS hp.2 s)).mul
          (hR i.succ))).contMDiffWithinAt
  hasVelocityAt := by
    rintro _ ⟨p, hp, rfl⟩ s
    simp only [j.left_inv (h.mem_source (hS hp.1))]
    exact h.hasVelocityAt (c := fun r => t₀ + firstStep r * (p.1 - t₀))
      (hS (time_mem ht₀ hp.1 (firstStep_mem s)))
      (((contDiff_firstStep.differentiable (by simp) s).hasDerivAt.mul_const _).const_add t₀)
      ((γ.hasVelocityAt hp.2 _).comp (contDiff_lastStep.differentiable (by simp) s))
  point_zero := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [j.left_inv (h.mem_source (hS hp.1)), firstStep_zero, zero_mul, add_zero,
      lastStep_eq_zero (show (0 : ℝ) ≤ 2 / 3 by norm_num), γ.point_zero hp.2]
  point_one := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [j.left_inv (h.mem_source (hS hp.1)), lastStep_one, γ.point_one hp.2, one_mul,
      firstStep_eq_one (show (1 : ℝ) / 3 ≤ 1 by norm_num), add_sub_cancel]
    exact h.smul _ _ _ (hS hp.1)

variable {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}

/-- **The transport along a lifted path** is that in the slice of the end of the path, up to a unit
quaternion which depends on the slice only. -/
theorem exists_holonomy_liftPaths (hS : Ioo a b ⊆ S) (ht₀ : t₀ ∈ Ioo a b) (hA : IsConnection I q A)
    {t : ℝ} (ht : t ∈ Ioo a b) : ∃ v : ℍ[ℝ], ‖v‖ = 1 ∧ ∀ (γ : PathSystem f G y₀), ∀ y ∈ γ.source,
      (h.liftPaths hS ht₀ γ).holonomy q A (j (t, y)) =
        γ.holonomy q (fun i y => productForm R j A i.succ (t, y)) y * v := by
  have hAc := fun k => (hA k).1
  have hre : ∀ i p, (productForm R j A i p).re = 0 := fun i p =>
    Finset.sum_induction _ (fun z : ℍ[ℝ] => z.re = 0) (fun a b ha hb => by simp [ha, hb]) rfl
      fun k _ => by simp [(hA k).2.1]
  have hpr : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (projIcc 0 1 zero_le_one s : ℝ) = s := fun hs =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
  let c : ℝ → ℝ × N := fun r => (t₀ + (projIcc 0 1 zero_le_one r : ℝ) * (t - t₀), y₀)
  have hc : Continuous c := (continuous_const.add ((continuous_subtype_val.comp
    continuous_projIcc).mul continuous_const)).prodMk continuous_const
  let α : ℝ → ℍ[ℝ] := fun r => (t - t₀) • productForm R j A 0 (c r)
  have hα' : Continuous fun r => productForm R j A 0 (c r) := continuous_iff_continuousAt.2 fun r =>
    (h.contMDiffAt_productForm (p := c r) (hS (time_mem ht₀ ht (projIcc 0 1 zero_le_one r).2)) hAc
      0).continuousAt.comp hc.continuousAt
  have hα : IsImaginaryPath α := ⟨hα'.const_smul (t - t₀), fun r => by simp [α, hre]⟩
  refine ⟨transport α 1, hα.norm_transport 1, fun γ y hy => ?_⟩
  have hsl : ∀ i : Fin 3, Continuous fun y => productForm R j A i.succ (t, y) := fun i =>
    continuous_iff_continuousAt.2 fun y => (h.contMDiffAt_productForm (p := (t, y)) (hS ht) hAc
      i.succ).continuousAt.comp (f := fun y => (t, y)) (by fun_prop)
  have hβ := PathSystem.isImaginaryPath_along hsl (fun i y => hre i.succ (t, y)) hy
  set β := γ.along (fun i y => productForm R j A i.succ (t, y)) y with hβ'
  have hL := PathSystem.isImaginaryPath_along (γ := h.liftPaths hS ht₀ γ) (x := j (t, y))
    (fun k => (hAc k).continuous) (fun k => (hA k).2.1) ⟨(t, y), ⟨ht, hy⟩, rfl⟩
  have hLs : ∀ s, (h.liftPaths hS ht₀ γ).along A (j (t, y)) s = deriv firstStep s • (t - t₀) •
      productForm R j A 0 (t₀ + firstStep s * (t - t₀), γ.point (lastStep s, y)) +
        deriv lastStep s • ∑ i, γ.velocity i (lastStep s, y) •
          productForm R j A i.succ (t₀ + firstStep s * (t - t₀), γ.point (lastStep s, y)) :=
    fun s => by
      simp only [PathSystem.along, liftPaths, j.left_inv (h.mem_source (p := (t, y)) (hS ht)),
        productForm, add_smul, Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
  have h1 := hL.eq_transport_mul
    (u := fun s => transport β (lastStep s) * transport α (firstStep s)) (fun s => by
      have h2 := (hasDerivAt_transport hα.continuous (firstStep s)).scomp s
        (contDiff_firstStep.differentiable (by simp) s).hasDerivAt
      have h3 := (hasDerivAt_transport hβ.continuous (lastStep s)).scomp s
        (contDiff_lastStep.differentiable (by simp) s).hasDerivAt
      refine (h3.mul h2).congr_deriv ?_
      simp only [Function.comp_apply, hLs]
      rcases lt_or_ge s (2 / 3) with hs | hs
      · rw [deriv_lastStep hs, lastStep_eq_zero hs.le, transport_zero hβ.continuous,
          γ.point_zero hy]
        simp [α, c, hpr (firstStep_mem s)]
      · have hs' : 1 / 3 < s := by linarith
        rw [deriv_firstStep hs', firstStep_eq_one hs'.le, one_mul, add_sub_cancel]
        simp [hβ', PathSystem.along, mul_assoc]) 1
  have h2 : lastStep 0 = 0 := lastStep_eq_zero (by norm_num)
  rw [lastStep_one, firstStep_eq_one (by norm_num), h2, firstStep_zero,
    transport_zero hβ.continuous, transport_zero hα.continuous, mul_one, mul_one] at h1
  rw [PathSystem.holonomy, PathSystem.holonomy, ← h1, mul_assoc]
  rfl

end IsProductPart

/-- A function on the product, as a function on the part of the manifold. -/
def liftWeight (j : OpenPartialHomeomorph (ℝ × N) M) (w : ℝ × N → ℝ) : M → ℝ :=
  j.target.indicator fun x => w (j.symm x)

theorem liftWeight_apply {w : ℝ × N → ℝ} {p : ℝ × N} (hp : p ∈ j.source) :
    liftWeight j w (j p) = w p := by
  rw [liftWeight, indicator_of_mem (j.map_source hp), j.left_inv hp]

namespace IsProductPart

variable {κ : Type*} (h : IsProductPart G f e S τ R j) {a b t₀ : ℝ} {y₀ : N}
  {γ : κ → PathSystem f G y₀} {w : κ → ℝ × N → ℝ}
include h

/-- **Smooth functions on the product** which vanish off compact sets are weights for the lifted
paths. -/
theorem isTransportWeight_liftPaths [T2Space M] (hS : Ioo a b ⊆ S) (ht₀ : t₀ ∈ Ioo a b)
    {K : κ → Set (ℝ × N)} (hK : ∀ k, IsCompact (K k) ∧ K k ⊆ Ioo a b ×ˢ (γ k).source)
    (hw : ∀ k, ∀ p ∈ K k, ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ (w k) p)
    (hw0 : ∀ k, ∀ p ∉ K k, w k p = 0) :
    IsTransportWeight (fun k => h.liftPaths hS ht₀ (γ k)) (fun k => liftWeight j (w k)) ∧
      ∀ k, (h.liftPaths hS ht₀ (γ k)).RunsIn (j '' (Ioo a b ×ˢ univ)) ∧
        HasCompactSupport (liftWeight j (w k)) ∧
        tsupport (liftWeight j (w k)) ⊆ j '' (Ioo a b ×ˢ univ) := by
  have hKj : ∀ k, IsCompact (j '' K k) := fun k =>
    (hK k).1.image_of_continuousOn (j.continuousOn.mono fun p hp =>
      h.mem_source (hS ((hK k).2 hp).1))
  have h0 : ∀ k, ∀ x ∉ j '' K k, liftWeight j (w k) x = 0 := fun k x hx => by
    by_contra h1
    have hxj := mem_of_indicator_ne_zero h1
    rw [← j.right_inv hxj, liftWeight_apply (j.map_target hxj)] at h1
    exact hx ⟨j.symm x, not_not.1 fun h2 => h1 (hw0 k _ h2), j.right_inv hxj⟩
  have hvK : ∀ k, tsupport (liftWeight j (w k)) ⊆ j '' K k := fun k =>
    closure_minimal (fun x hx => by_contra fun h => hx (h0 k x h)) (hKj k).isClosed
  refine ⟨⟨fun k => contMDiff_of_tsupport fun x hx => ?_,
    fun k => (hvK k).trans (image_mono (hK k).2)⟩, fun k => ⟨?_,
      HasCompactSupport.intro (hKj k) (h0 k), (hvK k).trans (image_mono ((hK k).2.trans
        (prod_mono_right (subset_univ _))))⟩⟩
  · obtain ⟨p, hp, rfl⟩ := hvK k hx
    have hpS := hS ((hK k).2 hp).1
    have h1 := hw k p hp
    rw [← j.left_inv (h.mem_source hpS)] at h1
    refine (h1.comp (j p) (h.contMDiffAt_symm hpS)).congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.mem_nhds (j.map_source (h.mem_source hpS))] with x hx
    exact indicator_of_mem hx _
  · rintro _ ⟨p, hp, rfl⟩ s
    refine mem_image_of_mem j ⟨time_mem ht₀ ?_ (firstStep_mem s), mem_univ _⟩
    rw [j.left_inv (h.mem_source (hS hp.1))]
    exact hp.1

/-- **Sums of transports along lifted paths** are those in the slice, up to a unit quaternion. -/
theorem exists_transportSum_liftPaths [Fintype κ] (hS : Ioo a b ⊆ S) (ht₀ : t₀ ∈ Ioo a b)
    {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ v : ℍ[ℝ], ‖v‖ = 1 ∧ ∀ y, (∀ k, w k (t, y) ≠ 0 → y ∈ (γ k).source) →
      transportSum q (fun k => h.liftPaths hS ht₀ (γ k)) (fun k => liftWeight j (w k)) A
        (j (t, y)) = transportSum q γ (fun k y => w k (t, y))
          (fun i y => productForm R j A i.succ (t, y)) y * v := by
  obtain ⟨v, hv, hv'⟩ := h.exists_holonomy_liftPaths (y₀ := y₀) hS ht₀ hA ht
  refine ⟨v, hv, fun y hy => ?_⟩
  rw [transportSum, transportSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [liftWeight_apply (h.mem_source (p := (t, y)) (hS ht)), smul_mul_assoc]
  by_cases hk : w k (t, y) = 0
  · rw [hk, zero_smul, zero_smul]
  · rw [hv' (γ k) y (hy k hk)]

end IsProductPart

end FurtherProofs.PropertyP
