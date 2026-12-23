/-
The zeros near a regular zero of a smooth map with a kernel of finite dimension.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Charts of the zeros of a smooth map

Let a smooth map between Banach spaces vanish at `0`, with a derivative which is onto and has a
kernel of dimension `k`.  Then its zeros near `0` are the image of a ball in Euclidean space of
dimension `k` under a smooth injective map with injective derivatives.

## Main definition

* `FurtherProofs.InstantonKnot.IsZeroChart Z N r j`: parametrisations of the elements near zero
  with a property.

## Main results

* `FurtherProofs.InstantonKnot.exists_chart_zeros`: the zeros near a regular zero.
* `FurtherProofs.InstantonKnot.exists_contDiff_zeros`: the same with a whole space in place of the
  ball.
* `FurtherProofs.InstantonKnot.exists_isZeroChart`: the same in a larger space.
-/

open Function Metric Module Set Filter
open scoped ContDiff Topology

namespace FurtherProofs.InstantonKnot

/-- **The zeros near a regular zero** are parametrised by a ball. -/
theorem exists_chart_zeros {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {Φ : X → Y} (hΦ : ContDiff ℝ ∞ Φ)
    (h0 : Φ 0 = 0) (hs : Surjective (fderiv ℝ Φ 0)) [FiniteDimensional ℝ (fderiv ℝ Φ 0).ker] {k : ℕ}
    (hk : finrank ℝ (fderiv ℝ Φ 0).ker = k) {N : Set X} (hN : N ∈ 𝓝 0) :
    ∃ r > 0, ∃ g : EuclideanSpace ℝ (Fin k) → X, g 0 = 0 ∧ ContDiffOn ℝ ∞ g (ball 0 r) ∧
      InjOn g (ball 0 r) ∧ (∀ s ∈ ball 0 r, g s ∈ N ∧ Φ (g s) = 0 ∧ Injective (fderiv ℝ g s)) ∧
        ∀ U ∈ 𝓝 0, ∀ᶠ x in 𝓝 0, Φ x = 0 → x ∈ g '' U := by
  set L := fderiv ℝ Φ 0 with hL
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional L.ker
  let Ψ (x : X) : Y × L.ker := (Φ x, P x)
  have hΨ : ContDiff ℝ ∞ Ψ := hΦ.prodMk P.contDiff
  have hΨ0 : Ψ 0 = (0, 0) := Prod.ext h0 (map_zero P)
  let e₀ : X ≃L[ℝ] Y × L.ker := .ofBijective (L.prod P) (LinearMap.ker_eq_bot'.2 fun v hv => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hv
      simpa using congrArg Subtype.val ((hP ⟨v, h1⟩).symm.trans h2)) <|
    LinearMap.range_eq_top.2 fun y => by
      obtain ⟨v, hv⟩ := hs y.1
      refine ⟨v + (y.2 - P v : L.ker), Prod.ext ?_ ?_⟩
      · have h1 : L (y.2 - P v : L.ker) = 0 := (y.2 - P v).2
        exact (map_add L _ _).trans (by rw [hv, h1, add_zero])
      · exact (map_add P _ _).trans (by rw [hP, add_sub_cancel])
  have he₀ : HasFDerivAt Ψ (e₀ : X →L[ℝ] Y × L.ker) 0 :=
    ((hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt).prodMk P.hasFDerivAt
  let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] L.ker := .ofFinrankEq (by simp [hk])
  set f := hΨ.contDiffAt.toOpenPartialHomeomorph Ψ he₀ (by simp)
  have hf0 : (0 : X) ∈ f.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ he₀ _
  have hf1 : ((0 : Y), (0 : L.ker)) ∈ f.target := hΨ0 ▸ f.map_source hf0
  have hf2 : f.symm (0, 0) = 0 := by
    rw [← hΨ0]
    exact f.left_inv hf0
  have h1 : ∀ᶠ x in 𝓝 0, x ∈ N ∧
      fderiv ℝ Ψ x ∈ range ((↑) : (X ≃L[ℝ] Y × L.ker) → X →L[ℝ] Y × L.ker) :=
    Filter.Eventually.and hN ((hΨ.continuous_fderiv (by simp)).continuousAt.eventually_mem
      (ContinuousLinearEquiv.isOpen.mem_nhds (by rw [he₀.fderiv]; exact mem_range_self e₀)))
  have h2 : ∀ᶠ y in 𝓝 ((0 : Y), (0 : L.ker)), y ∈ f.target ∧ f.symm y ∈ N ∧
      fderiv ℝ Ψ (f.symm y) ∈ range ((↑) : (X ≃L[ℝ] Y × L.ker) → X →L[ℝ] Y × L.ker) :=
    Filter.Eventually.and (f.open_target.mem_nhds hf1)
      ((f.continuousAt_symm hf1).eventually (by rwa [hf2]))
  have h3 : Tendsto (fun s => ((0 : Y), e s)) (𝓝 0) (𝓝 (0, 0)) :=
    (by fun_prop : Continuous fun s => ((0 : Y), e s)).tendsto' 0 _ (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h3.eventually h2)
  have h4 (s) (hs : s ∈ ball 0 r) : Ψ (f.symm (0, e s)) = (0, e s) := f.right_inv (hball s hs).1
  have h5 : ContDiffOn ℝ ∞ (fun s => f.symm (0, e s)) (ball 0 r) := fun s hs => by
    obtain ⟨e', he'⟩ := (hball s hs).2.2
    have h6 := (hΨ.differentiable (by simp)).differentiableAt.hasFDerivAt (x := f.symm (0, e s))
    rw [← he'] at h6
    exact ((f.contDiffAt_symm (hball s hs).1 h6 hΨ.contDiffAt).comp s
      (contDiffAt_const.prodMk e.contDiff.contDiffAt)).contDiffWithinAt
  refine ⟨r, hr, fun s => f.symm (0, e s), by simp [hf2], h5, fun s hs t ht hst => ?_,
    fun s hs => ⟨(hball s hs).2.1, congrArg Prod.fst (h4 s hs), ?_⟩, fun U hU => ?_⟩
  · exact e.injective (congrArg Prod.snd ((h4 s hs).symm.trans ((congrArg Ψ hst).trans (h4 t ht))))
  · have h6 := ((h5.contDiffAt (isOpen_ball.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
    have h7 := (P.hasFDerivAt.comp s h6).unique (e.hasFDerivAt.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hs) fun t ht => congrArg Prod.snd (h4 t ht)))
    refine Function.Injective.of_comp (f := P) ?_
    rw [← ContinuousLinearMap.coe_comp, h7]
    exact e.injective
  · have h6 : Tendsto (fun x => e.symm (P x)) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun x => e.symm (P x)).tendsto' 0 0 (by simp)
    filter_upwards [h6.eventually_mem hU, f.open_source.mem_nhds hf0]
      with x hx hxf hΦx
    refine ⟨_, hx, ?_⟩
    have h7 : ((0 : Y), e (e.symm (P x))) = f x := Prod.ext hΦx.symm (e.apply_symm_apply _)
    exact (congrArg f.symm h7).trans (f.left_inv hxf)

/-- **The small zeros near a regular zero** are parametrised by a space of finite dimension. -/
theorem exists_contDiff_zeros {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {G : X → Y}
    (hG : ContDiff ℝ ∞ G) (h0 : G 0 = 0) (hs : Surjective (fderiv ℝ G 0))
    (hk : FiniteDimensional ℝ (fderiv ℝ G 0).ker) {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (γ : (Fin k → ℝ) → X), finrank ℝ (fderiv ℝ G 0).ker = k ∧ ContDiff ℝ ∞ γ ∧
      (∀ s, G (γ s) = 0 ∧ ‖γ s‖ ≤ r) ∧ γ 0 = 0 ∧ Injective (fderiv ℝ γ 0) ∧
        ∀ U ∈ 𝓝 0, ∀ᶠ x in 𝓝 0, G x = 0 → x ∈ γ '' U := by
  obtain ⟨ρ, hρ, g, hg0, hg, -, hgN, hg'⟩ :=
    exists_chart_zeros hG h0 hs rfl (closedBall_mem_nhds 0 hr)
  let k := finrank ℝ (fderiv ℝ G 0).ker
  let e := EuclideanSpace.equiv (Fin k) ℝ
  let b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin k)) ρ
  have hb (s) : b (e.symm s) ∈ ball 0 ρ :=
    (OpenPartialHomeomorph.univBall_target 0 hρ).subset (b.map_source (by simp [b]))
  have hb0 : b 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 ρ
  have hb1 (s) : b.symm (b s) = s := b.left_inv (by simp [b])
  have h1 : DifferentiableAt ℝ b 0 :=
    OpenPartialHomeomorph.contDiff_univBall.differentiable (n := ∞) (by simp) 0
  have h2 : ContDiffAt ℝ ∞ b.symm 0 :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (ball_mem_nhds 0 hρ)
  refine ⟨_, fun s => g (b (e.symm s)), rfl, hg.comp_contDiff
    (OpenPartialHomeomorph.contDiff_univBall.comp e.symm.contDiff) hb,
    fun s => ⟨(hgN _ (hb s)).2.1, by simpa using (hgN _ (hb s)).1⟩, by simp [hb0, hg0], ?_,
    fun U hU => ?_⟩
  · have h3 := ((hg.contDiffAt (ball_mem_nhds 0 hρ)).differentiableAt (by simp)).hasFDerivAt
    have h4 := (hb0.symm ▸ h2.differentiableAt (by simp) : DifferentiableAt ℝ b.symm (b 0))
    have h5 := (h4.hasFDerivAt.comp 0 h1.hasFDerivAt).unique
      ((hasFDerivAt_id 0).congr_of_eventuallyEq (.of_forall hb1))
    have h6 : Injective (fderiv ℝ b 0) := fun v w h => by
      have h7 := congrArg (fderiv ℝ b.symm (b 0)) h
      exact (congr($h5 v).symm.trans h7).trans congr($h5 w)
    have h7 : HasFDerivAt (fun s => b (e.symm s)) (fderiv ℝ b 0 ∘L e.symm) 0 :=
      HasFDerivAt.comp (f := e.symm) 0 (by simpa using h1.hasFDerivAt) e.symm.hasFDerivAt
    have h8 : HasFDerivAt (fun s => g (b (e.symm s))) (fderiv ℝ g 0 ∘L fderiv ℝ b 0 ∘L e.symm) 0 :=
      HasFDerivAt.comp (g := g) 0 (by rwa [map_zero, hb0]) h7
    rw [h8.fderiv]
    exact (hgN 0 (mem_ball_self hρ)).2.2.comp (h6.comp e.symm.injective)
  · have h3 : Tendsto (fun y => e (b.symm y)) (𝓝 0) (𝓝 0) := by
      have h4 := (e.continuous.tendsto _).comp h2.continuousAt.tendsto
      rwa [← hb0, hb1, map_zero, hb0] at h4
    filter_upwards [hg' _ ((h3.eventually_mem hU).and (ball_mem_nhds 0 hρ))] with x hx hGx
    obtain ⟨y, ⟨hyU, hy⟩, rfl⟩ := hx hGx
    exact ⟨e (b.symm y), hyU, congrArg g ((congrArg b (e.symm_apply_apply _)).trans
      (b.right_inv ((OpenPartialHomeomorph.univBall_target 0 hρ).superset hy)))⟩

/-- The map `j` on the ball with the radius `r` parametrises the elements near zero with the
property `Z`, and it is smooth, with injective derivatives and values in `N`. -/
structure IsZeroChart {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (Z : X → Prop)
    (N : Set X) (r : ℝ) {k : ℕ} (j : EuclideanSpace ℝ (Fin k) → X) : Prop where
  apply_zero : j 0 = 0
  contDiffOn : ContDiffOn ℝ ∞ j (ball 0 r)
  injOn : InjOn j (ball 0 r)
  mem {s} : s ∈ ball 0 r → j s ∈ N
  apply {s} : s ∈ ball 0 r → Z (j s)
  injective_fderiv {s} : s ∈ ball 0 r → Injective (fderiv ℝ j s)
  eventually_mem_image {U} : U ∈ 𝓝 0 → ∀ᶠ x in 𝓝 0, Z x → x ∈ j '' U

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Z : X → Prop} {N : Set X} {r : ℝ}
  {k : ℕ} {j : EuclideanSpace ℝ (Fin k) → X}

/-- Parametrisations by smaller balls. -/
theorem IsZeroChart.mono (h : IsZeroChart Z N r j) {r' : ℝ} (hr' : r' ≤ r) :
    IsZeroChart Z N r' j where
  apply_zero := h.apply_zero
  contDiffOn := h.contDiffOn.mono (ball_subset_ball hr')
  injOn := h.injOn.mono (ball_subset_ball hr')
  mem hs := h.mem (ball_subset_ball hr' hs)
  apply hs := h.apply (ball_subset_ball hr' hs)
  injective_fderiv hs := h.injective_fderiv (ball_subset_ball hr' hs)
  eventually_mem_image := h.eventually_mem_image

/-- Rotations of the parameters. -/
theorem IsZeroChart.comp_isometry (h : IsZeroChart Z N r j)
    (R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsZeroChart Z N r (j ∘ R) := by
  have hR {s} (hs : s ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r) : R s ∈ ball 0 r := by
    rwa [mem_ball_zero_iff, R.norm_map, ← mem_ball_zero_iff]
  refine ⟨(congrArg j R.map_zero).trans h.apply_zero, h.contDiffOn.comp R.contDiff.contDiffOn
    fun s => hR, h.injOn.comp R.injective.injOn fun s => hR, fun hs => h.mem (hR hs),
    fun hs => h.apply (hR hs), fun {s} hs => ?_, fun {U} hU => ?_⟩
  · rw [← R.coe_toContinuousLinearEquiv, R.toContinuousLinearEquiv.comp_right_fderiv]
    exact (h.injective_fderiv (hR hs)).comp R.injective
  · filter_upwards [h.eventually_mem_image (R.symm.continuous.continuousAt.preimage_mem_nhds
      (t := U) (by rwa [R.symm.map_zero]))] with x hx hx0
    obtain ⟨s, hs, rfl⟩ := hx hx0
    exact ⟨R.symm s, hs, congrArg j (R.apply_symm_apply s)⟩

end

/-- **The zeros near a regular zero** are parametrised by a ball, also in a larger space in which
small zeros are small ones of the smaller space. -/
theorem exists_isZeroChart {X X' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {Φ : X → Y} (hΦ : ContDiff ℝ ∞ Φ) {ι : X →L[ℝ] X'}
    (hι : Injective ι) {Z : X' → Prop} (hZ : ∀ x, Φ x = 0 ↔ Z (ι x)) (hZ0 : Z 0)
    (hsmall : ∀ U ∈ 𝓝 (0 : X), ∀ᶠ x in 𝓝 0, Z x → x ∈ ι '' U) (hs : Surjective (fderiv ℝ Φ 0))
    [FiniteDimensional ℝ (fderiv ℝ Φ 0).ker] {k : ℕ} (hk : finrank ℝ (fderiv ℝ Φ 0).ker = k)
    {N : Set X'} (hN : N ∈ 𝓝 0) :
    ∃ r > 0, ∃ j : EuclideanSpace ℝ (Fin k) → X', IsZeroChart Z N r j := by
  obtain ⟨r, hr, g, hg0, hg, hgi, hgU, hgc⟩ := exists_chart_zeros hΦ
    ((hZ 0).2 (by rwa [map_zero])) hs hk
      (ι.continuous.continuousAt.preimage_mem_nhds (t := N) (by rwa [map_zero]))
  refine ⟨r, hr, fun s => ι (g s), by simp [hg0], ι.contDiff.comp_contDiffOn hg,
    fun s hs t ht h => hgi hs ht (hι h), fun hs => (hgU _ hs).1, fun hs => (hZ _).1 (hgU _ hs).2.1,
    fun {s} hs => ?_, fun {U} hU => ?_⟩
  · have h2 := ((hg.contDiffAt (isOpen_ball.mem_nhds hs)).differentiableAt (by simp))
    have h3 : fderiv ℝ (fun s => ι (g s)) s = ι ∘L fderiv ℝ g s :=
      (ι.hasFDerivAt.comp s h2.hasFDerivAt).fderiv
    rw [h3]
    exact hι.comp (hgU s hs).2.2
  · filter_upwards [hsmall _ (hgc U hU)] with x hx hxZ
    obtain ⟨L, hL, rfl⟩ := hx hxZ
    obtain ⟨s, hs, rfl⟩ := hL ((hZ L).2 hxZ)
    exact ⟨s, hs, rfl⟩

end FurtherProofs.InstantonKnot
