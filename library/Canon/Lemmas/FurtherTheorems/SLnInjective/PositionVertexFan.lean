/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionVertexMove
import Canon.Lemmas.Skein.SLnCut.FanTangle
import Canon.Lemmas.Skein.SLnCut.VertexAngles

/-!
# The standard fan at a vertex

Every configuration in general position is joined by a path of such configurations to the standard
fan: `n` velocities with evenly spaced slopes and upward framing.  Hence the edges
at a vertex become, by an isotopy near the vertex, the straight lines of the standard fan.

## Main definitions

* `FurtherTheorems.SLnInjective.fanVec`: the velocities of the standard fan.

## Main results

* `FurtherTheorems.SLnInjective.exists_path_fan`: the slopes become those of the fan.
* `FurtherTheorems.SLnInjective.exists_isEdgeMove_fan`: the edges at a vertex become a standard fan.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.SLnCut Skein.KRel Skein.Fibred Skein.WallTangle Skein.WebPicture

/-- The velocity of the `j`-th edge of the standard fan. -/
def fanVec (n : ℕ) (j : Fin n) : Coords :=
  !₂[1, strandPos n j, 0]

section Path

variable {κ : Type*} {Y : Set κ} {n : ℕ}

/-- The elements of a finite set can be numbered in the order of the values of an injective
function. -/
theorem exists_order_bijOn [Finite κ] (hn : Y.ncard = n) (hY : Y.Nonempty) {t : κ → ℝ}
    (ht : InjOn t Y) :
    ∃ σ : κ → Fin n, BijOn σ Y univ ∧ ∀ y ∈ Y, ∀ z ∈ Y, t y < t z → σ y < σ z := by
  classical
  have hfin : (t '' Y).Finite := Y.toFinite.image t
  have hcard : hfin.toFinset.card = n := by
    rw [← ncard_eq_toFinset_card _ hfin, ht.ncard_image, hn]
  obtain ⟨y₀, hy₀⟩ := hY
  have hmem : ∀ y ∈ Y, t y ∈ hfin.toFinset := fun y hy => by simpa using ⟨y, hy, rfl⟩
  set ι := hfin.toFinset.orderIsoOfFin hcard
  set σ : κ → Fin n := fun y =>
    if h : t y ∈ hfin.toFinset then ι.symm ⟨t y, h⟩ else ι.symm ⟨t y₀, hmem y₀ hy₀⟩
  have hσ : ∀ y (hy : y ∈ Y), σ y = ι.symm ⟨t y, hmem y hy⟩ := fun y hy => dif_pos (hmem y hy)
  refine ⟨σ, ⟨fun y _ => mem_univ _, fun y hy z hz h => ht hy hz ?_, fun j _ => ?_⟩,
    fun y hy z hz h => ?_⟩
  · rw [hσ y hy, hσ z hz] at h
    exact congrArg Subtype.val (ι.symm.injective h)
  · obtain ⟨y, hy, hyj⟩ := (hfin.mem_toFinset.1 (ι j).2)
    refine ⟨y, hy, ?_⟩
    rw [hσ y hy]
    exact (congrArg ι.symm (Subtype.ext hyj)).trans (ι.symm_apply_apply j)
  · rw [hσ y hy, hσ z hz]
    exact ι.symm.lt_iff_lt.2 h

/-- Velocities with positive first coordinates and different slopes are in general position for a
vertical framing. -/
theorem isVertexConfig_of_slope {a : ℝ} (ha : a ≠ 0) {v : κ → Coords} {t : κ → ℝ}
    (hv : ∀ y ∈ Y, 0 < v y 0 ∧ v y 1 = t y * v y 0) (ht : InjOn t Y) :
    IsVertexConfig Y (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) v := by
  refine (isVertexConfig_polarVec ha (r := fun y => v y 0 * √(1 + t y ^ 2))
    (θ := fun y => Real.arctan (t y)) (h := fun y => v y 2)
    (fun y hy => mul_pos (hv y hy).1 (by positivity)) fun y hy z hz hzy =>
      ⟨fun h => hzy (ht hz hy (Real.arctan_injective h)), ?_⟩).congr fun y hy => ?_
  · rw [abs_lt]
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (t y), Real.arctan_lt_pi_div_two (t y),
      Real.neg_pi_div_two_lt_arctan (t z), Real.arctan_lt_pi_div_two (t z)]
  · have h1 : √(1 + t y ^ 2) ≠ 0 := by positivity
    ext k
    fin_cases k <;> simp [polarVec, Real.cos_arctan, Real.sin_arctan, (hv y hy).2] <;> field_simp

/-- **The slopes become those of the standard fan**, along a path in general position. -/
theorem exists_path_fan [Finite κ] (hn : Y.ncard = n) (hY : Y.Nonempty) {a : ℝ} (ha : a ≠ 0)
    {v : κ → Coords} (hv : ∀ y ∈ Y, 0 < v y 0)
    (hdet : ∀ y ∈ Y, ∀ z ∈ Y, z ≠ y → planeDet 1 (v y) (v z) ≠ 0) :
    ∃ (σ : κ → Fin n) (p : ℝ → κ → Coords), BijOn σ Y univ ∧ Continuous p ∧
      (∀ y ∈ Y, p 0 y = v y) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        IsVertexConfig Y (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (p u)) ∧
      ∀ y, p 1 y = fanVec n (σ y) := by
  set t : κ → ℝ := fun y => v y 1 / v y 0
  have hvt : ∀ y ∈ Y, v y 1 = t y * v y 0 := fun y hy => (div_mul_cancel₀ _ (hv y hy).ne').symm
  have ht : InjOn t Y := fun y hy z hz h => by
    by_contra hne
    refine hdet y hy z hz (Ne.symm hne) ?_
    rw [planeDet, hvt y hy, hvt z hz, h]
    ring
  obtain ⟨σ, hσ, hmono⟩ := exists_order_bijOn hn hY ht
  refine ⟨σ, fun u y => !₂[(1 - u) * v y 0 + u,
    ((1 - u) * t y + u * strandPos n (σ y)) * ((1 - u) * v y 0 + u), (1 - u) * v y 2], hσ, ?_,
    fun y hy => ?_, fun u hu => ?_, fun y => ?_⟩
  · refine continuous_pi fun y => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  · ext k
    fin_cases k <;> simp [hvt y hy]
  · refine isVertexConfig_of_slope ha (t := fun y => (1 - u) * t y + u * strandPos n (σ y))
      (fun y hy => ⟨?_, by simp⟩) fun y hy z hz h => ?_
    · simp only [Matrix.cons_val_zero]
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using hv y hy
      · nlinarith [hv y hy, hu.2]
    · have hlt : ∀ y ∈ Y, ∀ z ∈ Y, t y < t z →
          (1 - u) * t y + u * strandPos n (σ y) < (1 - u) * t z + u * strandPos n (σ z) :=
        fun y hy z hz hyz => by
          have h1 := strandPos_lt (hmono y hy z hz hyz)
          rcases hu.1.eq_or_lt with rfl | h0
          · simpa using hyz
          · nlinarith [hu.2]
      by_contra hne
      rcases lt_or_gt_of_ne (fun h' => hne (ht hy hz h')) with h' | h'
      · exact (hlt y hy z hz h').ne h
      · exact (hlt z hz y hy h').ne' h
  · ext k
    fin_cases k <;> simp [fanVec]

end Path

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {q F : Coords} {v v' : Fin nE × Bool → Coords} {Y : Set (Fin nE × Bool)} {x : Fin nE × Bool}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Only the velocities at the vertex matter. -/
theorem HasStar.congr (h : HasStar ψ q e Y F v) (hv : ∀ y ∈ Y, v' y = v y) :
    HasStar ψ q e Y F v' :=
  ⟨h.endsAt_eq, h.framing, fun y hy => hv y hy ▸ h.velocity y hy⟩

/-- **The edges at a vertex of a web** leave it in general position. -/
theorem exists_hasStar (hψ : IsWallChart o A ch ψ) (hA : IsClosed A) (h : IsWebParam n c e)
    (hx : (endFrame e x).proj = ψ q) :
    ∃ F v, HasStar ψ q e (endsAt e (ψ q)) F v ∧ IsVertexConfig (endsAt e (ψ q)) F v := by
  have hF := hψ.isFibreChart
  have hw : IsSweepWindow o A ch ψ 0 ∅ ∅ :=
    ⟨hψ, contDiff_const, .zero, isOpen_empty, by simp, isCompact_empty, by simp, hA⟩
  refine ⟨_, outCoord ψ e, ⟨rfl, fun y hy => ?_, fun y hy => ?_⟩,
    ((hw.isVertexConfig h hx).smul (endSign_ne_zero x.2)).congr fun y hy => ?_⟩
  · rw [← (hw.eq_of_mem_endsAt h hx hy).2, endField, depth_zero]
    rfl
  · have hb : endTime y.2 ∈ Icc (0 : ℝ) 1 := endTime_mem_Icc y.2
    have h1 := hasDerivWithinAt_fibreInv hF (γ := e y.1) (s := Icc 0 1) (t := endTime y.2)
      (((h.2.1 y.1).1.1 _ hb).mdifferentiableWithinAt (by simp)) ⟨q, Eq.symm hy⟩
    rw [← depth_zero] at h1
    have h2 := h1.scomp 0 (hasDerivAt_depth_endSign y.2 0).hasDerivWithinAt
      fun u hu => depth_mem hu
    refine h2.congr_deriv ?_
    rw [depth_zero]
    rfl
  · rw [outCoord, (hw.eq_of_mem_endsAt h hx hy).1]

/-- **The edges at a vertex become a standard fan** by an isotopy near the vertex. -/
theorem exists_isEdgeMove_fan [T2Space S] (hψ : IsWallChart o A ch ψ) (hA : IsClosed A)
    (h : IsWebParam n c e) (hx : (endFrame e x).proj = ψ q) {O : Set (S × ℝ)} (hO : IsOpen O)
    (hqO : ψ q ∈ O) :
    ∃ (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (a : ℝ)
      (σ : Fin nE × Bool → Fin n), IsEdgeMove n c O e e' ∧ 0 < a ∧
        BijOn σ (endsAt e (ψ q)) univ ∧ IsLinearAt ψ q e' (endsAt e (ψ q))
          (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) fun y => fanVec n (σ y) := by
  set Y := endsAt e (ψ q)
  have hxY : x ∈ Y := hx
  have hn : Y.ncard = n := by
    have h1 := (h.2.2.2.2.2.2.2 x (hx ▸ fst_mem_interior hψ q)).1
    rwa [hx] at h1
  obtain ⟨F, v, hs, hconf⟩ := exists_hasStar hψ hA h hx
  -- the framing becomes vertical
  set α := -Complex.arg ⟨F 0, F 1⟩
  set F₁ := planeRotation 0 1 α F
  set β := -Complex.arg ⟨F₁ 2, F₁ 0⟩
  set L : ℝ → Coords →ₗ[ℝ] Coords := fun u =>
    planeRotation 2 0 (u * β) ∘ₗ planeRotation 0 1 (u * α)
  have hL : ∀ u, Injective (L u) := fun u =>
    (injective_planeRotation (by decide) _).comp (injective_planeRotation (by decide) _)
  have hLc : ∀ w, Continuous fun u => L u w := fun w => by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp [planeRotation_apply] <;> fun_prop
  obtain ⟨e₁, hm₁, hl₁⟩ := exists_isEdgeMove_path (p := fun u => (L u F, fun y => L u (v y))) hψ
    hxY ((hLc F).prodMk (continuous_pi fun y => hLc (v y))).continuousOn
    (fun u _ => hconf.map (L u) (hL u)) h (by simpa [L, planeRotation_zero] using hs) hO hqO
  obtain ⟨h20, h22⟩ := planeRotation_arg (by decide : (2 : Fin 3) ≠ 0) F₁
  set a := ‖(⟨F₁ 2, F₁ 0⟩ : ℂ)‖
  have hLF : L 1 F = a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    have h1 : L 1 F = planeRotation 2 0 β F₁ := by simp [L, F₁]
    rw [h1]
    ext k
    fin_cases k
    · simpa using h20
    · show planeRotation 2 0 _ F₁ 1 = _
      rw [planeRotation_apply]
      simpa using (planeRotation_arg (by decide : (0 : Fin 3) ≠ 1) F).1
    · simpa using h22
  have hconf₁ := hconf.map (L 1) (hL 1)
  rw [hLF] at hconf₁ hl₁
  have ha : 0 < a := lt_of_le_of_ne (norm_nonneg _) fun h0 => (hconf₁ x hxY).1.ne_zero 1 (by
    show a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = 0
    rw [← h0, zero_smul])
  -- the velocities point forward
  obtain ⟨p, hp, hp0, hpc, hpf, hpa⟩ := hconf₁.exists_path_standard ha
  obtain ⟨e₂, hm₂, hl₂⟩ := exists_isEdgeMove_path
    (p := fun u => (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), p u)) hψ hxY
    (continuous_const.prodMk hp).continuousOn hpc hm₁.isWebParam ((hl₁.hasStar hψ).congr hp0) hO hqO
  -- the slopes become those of the fan
  obtain ⟨σ, p', hσ, hp', hp0', hpc', hp1'⟩ := exists_path_fan hn ⟨x, hxY⟩ ha.ne'
    (fun y hy => (hpf y hy).pos) fun y hy z hz hzy h0 => by
      have h1 := hpa y hy z hz hzy
      rw [IsAscending, h0] at h1
      nlinarith [sq_nonneg (planeDet 2 (p 1 y) (p 1 z))]
  obtain ⟨e₃, hm₃, hl₃⟩ := exists_isEdgeMove_path
    (p := fun u => (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), p' u)) hψ hxY
    (continuous_const.prodMk hp').continuousOn hpc' hm₂.isWebParam ((hl₂.hasStar hψ).congr hp0') hO
    hqO
  refine ⟨e₃, a, σ, (hm₁.trans hm₂).trans hm₃, ha, hσ, ?_⟩
  rw [show (fun y => fanVec n (σ y)) = p' 1 from funext fun y => (hp1' y).symm]
  exact hl₃

end FurtherTheorems.SLnInjective
