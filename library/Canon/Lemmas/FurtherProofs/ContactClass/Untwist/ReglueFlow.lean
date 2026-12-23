/-
Flows on reglued manifolds.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Regluing
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FamilyVelocity

/-!
# Flows on reglued manifolds

A flow that commutes with the gluing map of a regluing gives a flow on the reglued manifold.  As
long as an orbit of the given flow stays in one of the two pieces, it is an orbit of the new flow.

## Main results

* `FurtherProofs.ContactClass.isLocalDiffeomorphAt_mk`,
  `FurtherProofs.ContactClass.isLocalDiffeomorphAt_mk_σ`: the two pieces are open submanifolds.
* `FurtherProofs.ContactClass.exists_regluedFlow`: the flow.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- A map that is a local diffeomorphism after a local diffeomorphism is one. -/
theorem isLocalDiffeomorphAt_of_comp {E' H' E'' H'' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I'' : ModelWithCorners ℝ E'' H''} {X Y Z : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
    [TopologicalSpace Z] [ChartedSpace H'' Z] {f : X → Y} {g : Y → Z} {x : X}
    (hf : IsLocalDiffeomorphAt I I' ∞ f x) (hgf : IsLocalDiffeomorphAt I I'' ∞ (g ∘ f) x) :
    IsLocalDiffeomorphAt I' I'' ∞ g (f x) := by
  have hx : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq (f := (g ∘ f) ∘ hf.localInverse)
    (hf.localInverse_isLocalDiffeomorphAt.comp _ _ (by rw [hx]; exact hgf)) ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source] with y hy
  exact congrArg g (hf.localInverse_right_inv hy)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {D : Manifold.Regluing Y}

/-- At the points of the first piece the map onto the reglued space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_mk (hD : D.IsSmooth I ∞) {y : Y} (hy : y ∈ D.U) :
    IsLocalDiffeomorphAt I I ∞ (Regluing.Space.mk : Y → D.Space) y :=
  isLocalDiffeomorphAt_of_comp (f := (Subtype.val : D.U → Y)) (x := ⟨y, hy⟩)
    (isLocalDiffeomorph_subtype_val D.U ⟨y, hy⟩)
    (isLocalDiffeomorphAt_comp_inl_iff.2 (Regluing.isLocalDiffeomorph_proj hD (Sum.inl ⟨y, hy⟩)))

/-- At the points of the second piece the gluing map is a local diffeomorphism onto the reglued
space. -/
theorem isLocalDiffeomorphAt_mk_σ (hD : D.IsSmooth I ∞) {y : Y} (hy : y ∈ D.Z) :
    IsLocalDiffeomorphAt I I ∞ (fun z => (⟨D.σ z⟩ : D.Space)) y :=
  isLocalDiffeomorphAt_of_comp (f := (Subtype.val : D.Z → Y)) (x := ⟨y, hy⟩)
    (isLocalDiffeomorph_subtype_val D.Z ⟨y, hy⟩)
    (isLocalDiffeomorphAt_comp_inr_iff.2 (Regluing.isLocalDiffeomorph_proj hD (Sum.inr ⟨y, hy⟩)))

/-- An open interval about `0` and `t` on which an open condition still holds. -/
theorem exists_Ioo_of_forall_uIcc {O : Set ℝ} (hO : IsOpen O) {t : ℝ} (h : uIcc 0 t ⊆ O) :
    ∃ a b : ℝ, 0 ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Ioo a b ⊆ O := by
  obtain ⟨ε, hε, hεO⟩ := isCompact_uIcc.exists_thickening_subset_open hO h
  refine ⟨min 0 t - ε, max 0 t + ε, ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩,
    ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩, fun s hs => hεO ?_⟩
  refine Metric.mem_thickening_iff.2 ⟨max (min 0 t) (min s (max 0 t)), ⟨le_max_left _ _,
    max_le (min_le_max) (min_le_right _ _)⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  rcases le_total s (max 0 t) with h1 | h1 <;> rcases le_total (min 0 t) s with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2, min_le_max] <;>
    constructor <;> linarith [hs.1, hs.2]

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **The flow on a reglued manifold.**  A flow that commutes with the gluing map gives a flow on
the reglued manifold, if this is compact.  Its orbits are those of the given flow in each of the
two pieces. -/
theorem exists_regluedFlow (hD : D.IsSmooth I ∞) [T2Space D.Space] [CompactSpace D.Space]
    {Θ : ℝ → Y → Y} (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × Y => Θ p.1 p.2)
    (h0 : ∀ y, Θ 0 y = y) (hadd : ∀ s t y, Θ (s + t) y = Θ s (Θ t y))
    (hσ : ∀ y ∈ D.U, y ∈ D.Z → ∀ᶠ t in 𝓝 0, D.σ (Θ t y) = Θ t (D.σ y)) :
    ∃ Ψ : ℝ → D.Space → D.Space,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × D.Space => Ψ p.1 p.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ s t x, Ψ (s + t) x = Ψ s (Ψ t x)) ∧
      (∀ y t, (∀ s ∈ uIcc 0 t, Θ s y ∈ D.U) → Ψ t ⟨y⟩ = ⟨Θ t y⟩) ∧
      ∀ y t, (∀ s ∈ uIcc 0 t, Θ s y ∈ D.Z) → Ψ t ⟨D.σ y⟩ = ⟨D.σ (Θ t y)⟩ := by
  classical
  have : IsManifold I ∞ D.Space := Regluing.isManifold hD
  have hΘy : ∀ y, Continuous fun t => Θ t y := fun y =>
    hΘ.continuous.comp (continuous_id.prodMk continuous_const)
  -- the orbits near time zero, and their velocities
  let c : D.Space → ℝ → D.Space := fun x t =>
    if x.val ∈ D.U then ⟨Θ t x.val⟩ else ⟨D.σ (Θ t x.val)⟩
  let v : (x : D.Space) → TangentSpace I x := fun x =>
    (show E from mfderiv 𝓘(ℝ, ℝ) I (fun t => c x t) 0 (1 : ℝ))
  have hcU : ∀ {y}, y ∈ D.U → ∀ t, c ⟨y⟩ t = ⟨Θ t y⟩ := fun hy t => if_pos hy
  have hcZ : ∀ {z}, z ∈ D.Z → ∀ᶠ t in 𝓝 0, c ⟨D.σ z⟩ t = ⟨D.σ (Θ t z)⟩ := fun {z} hz => by
    by_cases hzU : D.σ z ∈ D.U
    · filter_upwards [hσ z (D.mem_U_of_σ_mem hzU) hz] with t ht
      rw [hcU hzU, ht]
    · have hz' : D.σ z = z := D.σ_of_notMem z fun h => hzU (D.σ_mem z h.1 h.2).1
      refine Eventually.of_forall fun t => ?_
      show ite _ _ _ = _
      rw [if_neg hzU, hz']
  -- in a piece the velocity is the one of the given flow
  have hvel : ∀ {f : Y → D.Space} {y : Y}, (∀ᶠ t in 𝓝 0, c (f y) t = f (Θ t y)) →
      (v (f y) : E) = mfderiv 𝓘(ℝ, ℝ) I (fun t => f (Θ t y)) 0 (1 : ℝ) := fun {f y} h =>
    congrArg (fun L : ℝ →L[ℝ] E => L 1) (EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I) h)
  have hsm : ∀ {f : Y → D.Space} {y : Y}, IsLocalDiffeomorphAt I I ∞ f y →
      (∀ᶠ z in 𝓝 y, ∀ᶠ t in 𝓝 0, c (f z) t = f (Θ t z)) →
      ContMDiffAt I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I D.Space)) (f y) := by
    intro f y hf hfc
    have hy : hf.localInverse (f y) = y := hf.localInverse_left_inv hf.localInverse_mem_target
    have hg : ContMDiffAt I I ∞ hf.localInverse (f y) := hf.localInverse_contMDiffAt
    have hF : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
        (fun p : ℝ × D.Space => f (Θ p.1 (hf.localInverse p.2))) (0, f y) := by
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
          (fun p : ℝ × D.Space => Θ p.1 (hf.localInverse p.2)) (0, f y) :=
        (hΘ.contMDiffAt (x := ((0 : ℝ), hf.localInverse (f y)))).comp (0, f y)
          (contMDiffAt_fst.prodMk (hg.comp (0, f y) contMDiffAt_snd))
      refine ContMDiffAt.comp (g := f) (0, f y) ?_ h1
      rw [h0, hy]
      exact hf.contMDiffAt
    have hev : ∀ᶠ x in 𝓝 (f y), f (hf.localInverse x) = x := hf.localInverse_eventuallyEq_right
    refine (contMDiffAt_velocity (G := fun t x => f (Θ t (hf.localInverse x))) hF
      ?_).congr_of_eventuallyEq ?_
    · filter_upwards [hev] with x hx
      rw [h0, hx]
    · have hc := hg.continuousAt.tendsto
      rw [hy] at hc
      filter_upwards [hev, hc.eventually hfc] with x hx hxc
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      have h := hvel hxc
      rwa [hx] at h
  have hv : ContMDiff I I.tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle I D.Space) := by
    rintro ⟨y⟩
    by_cases hy : y ∈ D.U
    · refine hsm (isLocalDiffeomorphAt_mk hD hy) ?_
      filter_upwards [D.U.isOpen.mem_nhds hy] with z hz using Eventually.of_forall (hcU hz)
    · have hyZ : y ∈ D.Z := (D.cover y).resolve_left hy
      have h := hsm (isLocalDiffeomorphAt_mk_σ hD hyZ) (by
        filter_upwards [D.Z.isOpen.mem_nhds hyZ] with z hz using hcZ hz)
      rwa [D.σ_of_notMem y fun h => hy h.1] at h
  -- the orbits in a piece are integral curves
  have hcurve : ∀ {f : Y → D.Space} {y : Y} {a b : ℝ},
      (∀ s ∈ Ioo a b, IsLocalDiffeomorphAt I I ∞ f (Θ s y) ∧
        ∀ᶠ t in 𝓝 0, c (f (Θ s y)) t = f (Θ t (Θ s y))) →
      IsMIntegralCurveOn (fun s => f (Θ s y)) v (Ioo a b) := by
    intro f y a b h s hs
    obtain ⟨h1, h2⟩ := h s hs
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t => f (Θ t (Θ s y))) 0 := by
      refine MDifferentiableAt.comp (g := f) (0 : ℝ) ?_
        (((hΘ.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt (x := (0 : ℝ))
          ).mdifferentiableAt (by simp))
      rw [h0]
      exact h1.contMDiffAt.mdifferentiableAt (by simp)
    have hd' : ∀ r : ℝ, r = 0 → HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t => f (Θ t (Θ s y))) r
        (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I (fun t => f (Θ t (Θ s y))) 0) := by
      rintro r rfl
      exact hd.hasMFDerivAt
    have h3 := HasMFDerivAt.comp (f := fun r : ℝ => id r - s) s (hd' (id s - s) (sub_self s))
      ((hasFDerivAt_id s).sub_const s).hasMFDerivAt
    rw [show (fun t => f (Θ t (Θ s y))) ∘ (fun r => id r - s) = fun r => f (Θ r y) from
      funext fun r => by rw [comp_apply, ← hadd, id, sub_add_cancel]] at h3
    refine (h3.congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring ?_
    show (mfderiv 𝓘(ℝ, ℝ) I (fun t => f (Θ t (Θ s y))) 0 (1 : ℝ) : E) =
      (1 : ℝ) • (v (f (Θ s y)) : E)
    rw [one_smul, hvel h2]
  obtain ⟨Ψ, hΨ, hΨ0, -, hΨadd, -, -, hΨu⟩ := exists_contMDiff_flow hv isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  refine ⟨Ψ, hΨ, hΨ0, hΨadd, fun y t h => ?_, fun y t h => ?_⟩
  · obtain ⟨a, b, ha, ht, hab⟩ := exists_Ioo_of_forall_uIcc
      (D.U.isOpen.preimage (hΘy y)) (t := t) h
    have h1 := hΨu _ a b ha (hcurve (f := Regluing.Space.mk) (y := y) fun s hs =>
      ⟨isLocalDiffeomorphAt_mk hD (hab hs), Eventually.of_forall (hcU (hab hs))⟩) t ht
    rw [h0] at h1
    exact h1.symm
  · obtain ⟨a, b, ha, ht, hab⟩ := exists_Ioo_of_forall_uIcc
      (D.Z.isOpen.preimage (hΘy y)) (t := t) h
    have h1 := hΨu _ a b ha (hcurve (f := fun z => ⟨D.σ z⟩) (y := y) fun s hs =>
      ⟨isLocalDiffeomorphAt_mk_σ hD (hab hs), hcZ (hab hs)⟩) t ht
    rw [h0] at h1
    exact h1.symm

end FurtherProofs.ContactClass
