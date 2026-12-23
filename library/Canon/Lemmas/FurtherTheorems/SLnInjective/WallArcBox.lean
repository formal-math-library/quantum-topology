/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PortCoords
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallTurn

/-!
# Removing an arc in a box in front of a wall

Let a web show in a box in front of a wall only an arc that turns back.  In other coordinates of the
half-disc the box is the standard half-ball, so the arc can be removed, for boxes of any size.

## Main definitions

* `FurtherTheorems.SLnInjective.wallBox`: a box in front of the wall.

## Main results

* `FurtherTheorems.SLnInjective.exists_smul_of_arc_in_wallBox`: the removal of the arc.
-/

open scoped Manifold ContDiff
open Set Function Skein Skein.WebPicture Skein.FramedWeb

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- A box in front of the wall, with distances up to `τ`, places in `[y₀, y₁]` and heights in
`[h₀, h₁]`. -/
def wallBox (τ y₀ y₁ h₀ h₁ : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 0 ≤ τ ∧ p.1.1 1 ∈ Icc y₀ y₁ ∧ p.2 ∈ Icc h₀ h₁}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {v : Rˣ} {ψ : EuclideanHalfSpace 2 → S}
  {φ : ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- A half-disc in other coordinates. -/
theorem isOrientedHalfDisc_comp_affine (hψ : IsOrientedHalfDisc o ψ) (hψ' : Injective ψ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (β₀ : ℝ) :
    IsOrientedHalfDisc o fun x => ψ (halfPoint (α * x.1 0) (β * x.1 1 + β₀)) := by
  set σ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
    fun x => halfPoint (α * x.1 0) (β * x.1 1 + β₀)
  have hα1 : ContDiff ℝ ∞ fun x : ℝ => α * x := contDiff_const.mul contDiff_id
  have hα2 : ∀ y, 0 < deriv (fun x : ℝ => α * x) y := fun y => by simpa using hα
  have hβ1 : ContDiff ℝ ∞ fun y : ℝ => β * y + β₀ :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hβ2 : ∀ y, 0 < deriv (fun y : ℝ => β * y + β₀) y := fun y => by simpa using hβ
  have hσc : ∀ x, (σ x).1 = !₂[α * x.1 0, β * x.1 1 + β₀] := fun x =>
    coe_halfPoint (mul_nonneg hα.le x.2) _
  have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ σ := contMDiff_halfPoint_affine hα.le β β₀
  have hσo : halfPlaneOrientation.Preserves halfPlaneOrientation σ := by
    refine (Manifold.Orientation.preserves_ofModel_iff _ hs.continuous
      ((contDiff_gridMap hα1 hβ1).differentiable (by simp)) ?_).2
      fun _ => det_fderiv_gridMap_pos hα1 hα2 hβ1 hβ2 _
    rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    exact hσc x
  obtain ⟨h1, h2, -, h4⟩ := hψ
  refine ⟨h1.comp hs, fun x => (h2 _).comp (hσo x) (h1.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)), ?_, fun x => ?_⟩
  · intro x _ y _ h
    have h5 : (σ x).1 = (σ y).1 := congrArg Subtype.val (hψ' h)
    rw [hσc, hσc] at h5
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hα.ne' (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h5)
    · exact mul_left_cancel₀ hβ.ne'
        (add_right_cancel (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h5))
  · refine (h4 (σ x)).trans ?_
    rw [hσc]
    simp [hα.ne']

/-- The velocity of a curve in front of a wall. -/
theorem hasDerivAt_modelVec {X Y Z : ℝ → ℝ} {x y z t : ℝ} (hX : HasDerivAt X x t)
    (hY : HasDerivAt Y y t) (hZ : HasDerivAt Z z t) :
    HasDerivAt (fun t => ((!₂[X t, Y t], Z t) : ModelVec)) (!₂[x, y], z) t := by
  refine HasDerivAt.prodMk ?_ hZ
  have h : HasDerivAt (fun u => ![X u, Y u]) ![x, y] t :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨hX, hY⟩)
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- The framed points of an arc in front of a wall. -/
theorem mem_oriented_halfCurve_iff {X Y Z X' Y' Z' : ℝ → ℝ} (hX : ∀ t, HasDerivAt X (X' t) t)
    (hY : ∀ t, HasDerivAt Y (Y' t) t) (hZ : ∀ t, HasDerivAt Z (Z' t) t) {t₀ t₁ : ℝ} (h01 : t₀ < t₁)
    (hX0 : ∀ t ∈ Icc t₀ t₁, 0 ≤ X t) {b : Bool}
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} :
    z ∈ oriented b (framedPoints (halfCurve X Y Z) (Icc t₀ t₁)) ↔
      ∃ t ∈ Icc t₀ t₁, z ∈ upPairs (!₂[X t, Y t], Z t)
        ((bif b then (1 : ℝ) else -1) • (!₂[X' t, Y' t], Z' t)) := by
  have h1 : framedPoints (halfCurve X Y Z) (Icc t₀ t₁) = ⋃ t ∈ Icc t₀ t₁,
      upPairs (!₂[X t, Y t], Z t) (!₂[X' t, Y' t], Z' t) :=
    framedPoints_modelCurve_up (g := fun t => (!₂[X t, Y t], Z t))
      (fun t _ => (hasDerivAt_modelVec (hX t) (hY t) (hZ t)).hasDerivWithinAt) hX0
      (uniqueDiffOn_Icc h01)
  rw [h1, mem_oriented_iff]
  simp only [mem_iUnion, ← mem_oriented_iff, oriented_upPairs, exists_prop]

/-- **Removing an arc that turns back in front of a wall**, in a box of any size of a half-disc.
Let a web consist in the box of one arc with both ends on the wall, which moves in one direction
along the wall and turns back once, and let it have no other end on this wall at these heights.
Then its class is a multiple of that of the web without the arc, and zero unless the states at the
ends are conjugate. -/
theorem exists_smul_of_arc_in_wallBox [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hψ' : Injective ψ) (hφ : IsHeightChange φ) {W : FramedWeb I S n} {X Y Z : ℝ → ℝ}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) {t₀ t₁ : ℝ} (h01 : t₀ < t₁)
    {τ y₀ y₁ h₀ h₁ σ : ℝ}
    (hlt : ∀ t ∈ Icc t₀ t₁, X t < τ ∧ Y t ∈ Ioo y₀ y₁ ∧ Z t ∈ Ioo h₀ h₁)
    (hpos : ∀ t ∈ Ioo t₀ t₁, 0 < X t) (hX₀ : X t₀ = 0) (hX₁ : X t₁ = 0) (hσ : σ ≠ 0)
    (ht : ∀ t ∈ Icc t₀ t₁, IsTurning σ (t - (t₀ + t₁) / 2) (deriv X t) (deriv Y t))
    (hne : Z t₀ ≠ Z t₁) {b : Bool} {s₀ s₁ : Fin n}
    -- in the box the web consists of the arc
    (hfr : ∀ z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
      z.1 ∈ wallBox τ y₀ y₁ h₀ h₁ → (tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) z ∈
        W.frames ↔ z ∈ oriented b (framedPoints (halfCurve X Y Z) (Icc t₀ t₁))))
    (hv : ∀ p ∈ wallBox τ y₀ y₁ h₀ h₁, Prod.map ψ φ p ∉ W.vertices)
    (hs₀ : Prod.map ψ φ (halfPoint 0 (Y t₀), Z t₀) ∈ W.states s₀)
    (hs₁ : Prod.map ψ φ (halfPoint 0 (Y t₁), Z t₁) ∈ W.states s₁)
    -- there are no other ends on this wall at these heights
    (hcons : ∀ p ∈ W.carrier, p.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) (ψ 0) →
      p.2 ∈ φ '' Icc h₀ h₁ → p ∈ Prod.map ψ φ '' wallBox τ y₀ y₁ h₀ h₁) :
    ∃ X : FramedWeb I S n,
      X.frames = W.frames \ pairsOver (Prod.map ψ φ '' wallBox τ y₀ y₁ h₀ h₁) ∧
      X.vertices = W.vertices \ Prod.map ψ φ '' wallBox τ y₀ y₁ h₀ h₁ ∧
      (∀ l, X.states l = W.states l \ Prod.map ψ φ '' wallBox τ y₀ y₁ h₀ h₁) ∧
      ∃ a : R, (s₁ ≠ Fin.rev s₀ → a = 0) ∧
        StatedSLnSkein.mk o R v W = a • StatedSLnSkein.mk o R v X := by
  obtain ⟨e1, e2, e3⟩ := hlt t₀ (left_mem_Icc.2 h01.le)
  rw [hX₀] at e1
  have hX0 : ∀ t ∈ Icc t₀ t₁, 0 ≤ X t := fun t h => by
    rcases h.1.eq_or_lt with rfl | h1
    · exact hX₀.ge
    · rcases h.2.eq_or_lt with rfl | h2
      exacts [hX₁.ge, (hpos t ⟨h1, h2⟩).le]
  -- the box in the scale of the half-ball
  obtain ⟨α, hα, hα'⟩ : ∃ α : ℝ, 0 < α ∧ τ = 3 * α := ⟨τ / 3, by linarith, by ring⟩
  obtain ⟨β, β₀, hβ, rfl, rfl⟩ : ∃ β β₀ : ℝ, 0 < β ∧ y₀ = β₀ - 3 * β ∧ y₁ = β₀ + 3 * β :=
    ⟨(y₁ - y₀) / 6, (y₀ + y₁) / 2, by linarith [e2.1.trans e2.2], by ring, by ring⟩
  obtain ⟨γ, γ₀, hγ, rfl, rfl⟩ : ∃ γ γ₀ : ℝ, 0 < γ ∧ h₀ = γ₀ - 3 * γ ∧ h₁ = γ₀ + 3 * γ :=
    ⟨(h₁ - h₀) / 6, (h₀ + h₁) / 2, by linarith [e3.1.trans e3.2], by ring, by ring⟩
  subst hα'
  set Q := wallBox (3 * α) (β₀ - 3 * β) (β₀ + 3 * β) (γ₀ - 3 * γ) (γ₀ + 3 * γ)
  let L₁ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
    fun x => halfPoint (α * x.1 0) (β * x.1 1 + β₀)
  let L₂ : ℝ → ℝ := fun h => γ * h + γ₀
  have hL₁ : ∀ x, (L₁ x).1 = !₂[α * x.1 0, β * x.1 1 + β₀] := fun x =>
    coe_halfPoint (mul_nonneg hα.le x.2) _
  have hL₁s : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ L₁ := contMDiff_halfPoint_affine hα.le β β₀
  have hL₂s : ContDiff ℝ ∞ L₂ := (contDiff_const.mul contDiff_id).add contDiff_const
  have hψL : IsOrientedHalfDisc o (ψ ∘ L₁) := isOrientedHalfDisc_comp_affine hψ hψ' hα hβ β₀
  have hφL : IsHeightChange (φ ∘ L₂) := by
    refine ⟨hφ.1.comp hL₂s, fun h => ?_⟩
    have h1 : HasDerivAt L₂ γ h :=
      (((hasDerivAt_id h).const_mul γ).add_const γ₀).congr_deriv (mul_one γ)
    rw [((hφ.1.differentiable (by simp) _).hasDerivAt.comp h h1).deriv]
    exact mul_pos (hφ.2 _) hγ
  have hIcc : ∀ {c : ℝ}, 0 < c → ∀ x c₀ : ℝ,
      c * x + c₀ ∈ Icc (c₀ - 3 * c) (c₀ + 3 * c) ↔ x ∈ Icc (-3 : ℝ) 3 := fun {c} hc x c₀ => by
    rw [mem_Icc, mem_Icc, ← mul_le_mul_iff_right₀ hc (b := -3), ← mul_le_mul_iff_right₀ hc (b := x)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hbox : ∀ p, Prod.map L₁ L₂ p ∈ Q ↔ p ∈ standardHalfBall := fun p => by
    show ((L₁ p.1).1 0 ≤ _ ∧ (L₁ p.1).1 1 ∈ _ ∧ γ * p.2 + γ₀ ∈ _) ↔
      (∀ k, |p.1.1 k| ≤ 3) ∧ p.2 ∈ Icc (-3 : ℝ) 3
    rw [hL₁, Fin.forall_fin_two, abs_of_nonneg p.1.2, abs_le, ← and_assoc, hIcc hγ]
    refine and_congr_left' (and_congr ?_ (hIcc hβ _ _))
    show α * p.1.1 0 ≤ 3 * α ↔ _
    rw [mul_comm 3, mul_le_mul_iff_right₀ hα]
  have hsurj : ∀ q, ∃ p, Prod.map L₁ L₂ p = q := fun q => by
    refine ⟨(halfPoint (q.1.1 0 / α) ((q.1.1 1 - β₀) / β), (q.2 - γ₀) / γ), Prod.ext ?_ ?_⟩
    · refine Subtype.ext ?_
      rw [Prod.map_fst, hL₁, coe_halfPoint (div_nonneg q.1.2 hα.le)]
      ext i
      fin_cases i
      · exact mul_div_cancel₀ _ hα.ne'
      · show β * ((q.1.1 1 - β₀) / β) + β₀ = _
        rw [mul_div_cancel₀ _ hβ.ne', sub_add_cancel]
        rfl
    · show γ * ((q.2 - γ₀) / γ) + γ₀ = _
      rw [mul_div_cancel₀ _ hγ.ne', sub_add_cancel]
  have himg : Prod.map (ψ ∘ L₁) (φ ∘ L₂) '' standardHalfBall = Prod.map ψ φ '' Q := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Prod.map L₁ L₂ p, (hbox p).2 hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, rfl⟩ := hsurj q
      exact ⟨p, (hbox p).1 hq, rfl⟩
  -- the arc in this scale
  have hXd : ∀ t, HasDerivAt X (deriv X t) t := fun t =>
    (hX.differentiable (by simp) t).hasDerivAt
  have hYd : ∀ t, HasDerivAt Y (deriv Y t) t := fun t =>
    (hY.differentiable (by simp) t).hasDerivAt
  have hZd : ∀ t, HasDerivAt Z (deriv Z t) t := fun t =>
    (hZ.differentiable (by simp) t).hasDerivAt
  have hXd' : ∀ t, HasDerivAt (fun t => X t / α) (deriv X t / α) t := fun t => (hXd t).div_const α
  have hYd' : ∀ t, HasDerivAt (fun t => (Y t - β₀) / β) (deriv Y t / β) t := fun t =>
    ((hYd t).sub_const β₀).div_const β
  have hZd' : ∀ t, HasDerivAt (fun t => (Z t - γ₀) / γ) (deriv Z t / γ) t := fun t =>
    ((hZd t).sub_const γ₀).div_const γ
  have hX0' : ∀ t ∈ Icc t₀ t₁, 0 ≤ X t / α := fun t h => div_nonneg (hX0 t h) hα.le
  have hG : ∀ {r c c₀ d d₀ : ℝ}, 0 < r → 0 < c → 0 < d →
      IsUpCoords (portCoords r (fun _ y => c * y + c₀) (fun h => d * h + d₀) fun _ _ => 0) :=
    fun {r c c₀ d d₀} hr hc hd => isUpCoords_portCoords hr
      ((contDiff_const.mul contDiff_snd).add contDiff_const) (fun _ y => by simpa using hc)
      ⟨(contDiff_const.mul contDiff_id).add contDiff_const, fun h => by simpa using hd⟩
      contDiff_const
  have hfr' : ∀ z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
      z.1 ∈ standardHalfBall → (tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ))
        (Prod.map (ψ ∘ L₁) (φ ∘ L₂)) z ∈ W.frames ↔ z ∈ oriented b (framedPoints
          (halfCurve (fun t => X t / α) (fun t => (Y t - β₀) / β) fun t => (Z t - γ₀) / γ)
            (Icc t₀ t₁))) := fun z hz => by
    have h1 := hfr (tangentPairMap (Prod.map L₁ L₂) z) ((hbox z.1).2 hz)
    rw [← tangentPairMap_comp_apply ((hψ.1.prodMap hφ.1.contMDiff).mdifferentiable (by simp) _)
      ((hL₁s.prodMap hL₂s.contMDiff).mdifferentiable (by simp) _)] at h1
    refine h1.trans ?_
    rw [mem_oriented_halfCurve_iff hXd hYd hZd h01 hX0,
      mem_oriented_halfCurve_iff hXd' hYd' hZd' h01 hX0']
    refine exists_congr fun t => and_congr_right fun ht => ?_
    have h2 : HasDerivAt (portCoords 1 (fun _ y => 1 * y + 0) (fun h => 1 * h + 0) (fun _ _ => 0) ∘
        fun t => (!₂[X t, Y t], Z t)) !₂[deriv X t, deriv Y t, deriv Z t] t := by
      refine (EuclideanSurface.hasDerivAt_vec3 (hXd t) (hYd t) (hZd t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
      simp [portCoords]
    have h3 : (portCoords 1 (fun _ y => 1 * y + 0) (fun h => 1 * h + 0) (fun _ _ => 0) ∘
        fun t => (!₂[X t, Y t], Z t)) = portCoords α (fun _ y => β * y + β₀) (fun h => γ * h + γ₀)
          (fun _ _ => 0) ∘ fun t => (!₂[X t / α, (Y t - β₀) / β], (Z t - γ₀) / γ) := by
      funext t
      simp [portCoords, mul_div_cancel₀ _ hα.ne', mul_div_cancel₀ _ hβ.ne',
        mul_div_cancel₀ _ hγ.ne']
    rw [← (hG one_pos one_pos one_pos).mem_upRay_iff
      (hasDerivAt_modelVec (hXd t) (hYd t) (hZd t)) (hX0 t ht) h2,
      ← (hG hα hβ hγ).mem_upRay_iff
      (hasDerivAt_modelVec (hXd' t) (hYd' t) (hZd' t)) (hX0' t ht) (h3 ▸ h2)]
    have h4 : (fun p : EuclideanHalfSpace 2 × ℝ => portCoords 1 (fun _ y => 1 * y + 0)
        (fun h => 1 * h + 0) (fun _ _ => 0) (p.1.1, p.2)) ∘ Prod.map L₁ L₂ = fun p => portCoords α
          (fun _ y => β * y + β₀) (fun h => γ * h + γ₀) (fun _ _ => 0) (p.1.1, p.2) := by
      funext p
      simp [portCoords, hL₁, L₂]
    rw [← tangentPairMap_comp_apply
      (hasMFDerivAt_comp_coe (hG one_pos one_pos one_pos).contDiff _).mdifferentiableAt
      ((hL₁s.prodMap hL₂s.contMDiff).mdifferentiable (by simp) _), h4]
    exact iff_of_eq (congrArg (fun q => _ ∈ upRay q _) (congrFun h3 t))
  -- the picture of the web in the half-ball
  have hpt : ∀ t, Prod.map (ψ ∘ L₁) (φ ∘ L₂) (halfPoint 0 ((Y t - β₀) / β), (Z t - γ₀) / γ) =
      Prod.map ψ φ (halfPoint 0 (Y t), Z t) := fun t => by
    refine Prod.ext (congrArg ψ ?_) (congrArg φ ?_)
    · show halfPoint (α * (halfPoint 0 _).1 0) (β * (halfPoint 0 _).1 1 + β₀) = _
      rw [coe_halfPoint le_rfl]
      simp [mul_div_cancel₀ _ hβ.ne']
    · show γ * ((Z t - γ₀) / γ) + γ₀ = _
      rw [mul_div_cancel₀ _ hγ.ne', sub_add_cancel]
  have hfrB := inter_pairsOver_of_mem_iff (fun p _ =>
    (KRel.bijective_mfderiv_prodMap hψL hφL p).surjective) hfr'
  have hpic : W.HasPicture (Prod.map (ψ ∘ L₁) (φ ∘ L₂)) standardHalfBall
      (oriented b (framedPoints (halfCurve (fun t => X t / α) (fun t => (Y t - β₀) / β)
        fun t => (Z t - γ₀) / γ) (Icc t₀ t₁))) ∅ fun l => {p |
          s₀ = l ∧ p = (halfPoint 0 ((Y t₀ - β₀) / β), (Z t₀ - γ₀) / γ) ∨
          s₁ = l ∧ p = (halfPoint 0 ((Y t₁ - β₀) / β), (Z t₁ - γ₀) / γ)} := by
    refine ⟨hfrB, ?_, fun l => Subset.antisymm ?_ ?_⟩
    · rw [himg, empty_inter, image_empty]
      exact eq_empty_of_forall_notMem fun x ⟨hx, q, hq, he⟩ => hv q hq (he ▸ hx)
    · rintro _ ⟨hx, p, hp, rfl⟩
      obtain ⟨⟨w, hw, hwp⟩, hb⟩ := W.states_subset hx
      obtain ⟨z, ⟨hz, hzB⟩, rfl⟩ := hfrB.subset ⟨hw, p, hp, hwp.symm⟩
      obtain rfl : z.1 = p := KRel.injOn_prodMap hψL hφL hzB hp hwp
      obtain ⟨t, htI, hzt⟩ := (mem_oriented_halfCurve_iff hXd' hYd' hZd' h01 hX0').1 hz
      have h1 := fst_of_mem_upPairs hzt
      have h2 : X t = 0 := by
        have h3 := (hψL.2.2.2 z.1.1).1 hb
        rw [h1, show (modelPoint _).1.1 = _ from congrArg Prod.fst (coe_modelPoint (hX0' t htI))]
          at h3
        exact (div_eq_zero_iff.1 h3).resolve_right hα.ne'
      have h3 : z.1 = (halfPoint 0 ((Y t - β₀) / β), (Z t - γ₀) / γ) := by
        rw [h1, h2, zero_div]
        rfl
      have h4 : ∀ s, Prod.map ψ φ (halfPoint 0 (Y t), Z t) ∈ W.states s → s = l := fun s hs =>
        (W.existsUnique_states (W.states_subset hx).1 hb).unique (by rwa [h3, hpt]) hx
      refine ⟨z.1, ⟨?_, hzB⟩, rfl⟩
      rcases htI.1.eq_or_lt with rfl | h5
      · exact .inl ⟨h4 _ hs₀, h3⟩
      · rcases htI.2.eq_or_lt with rfl | h6
        · exact .inr ⟨h4 _ hs₁, h3⟩
        · exact absurd h2 (hpos t ⟨h5, h6⟩).ne'
    · rintro _ ⟨p, ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hp⟩, rfl⟩
      exacts [⟨(hpt t₀).symm ▸ hs₀, _, hp, rfl⟩, ⟨(hpt t₁).symm ▸ hs₁, _, hp, rfl⟩]
  have hdiv : ∀ {c : ℝ}, 0 < c → ∀ {x c₀ : ℝ}, x ∈ Ioo (c₀ - 3 * c) (c₀ + 3 * c) →
      |(x - c₀) / c| < 3 := fun {c} hc {x c₀} hx => by
    rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have key := exists_smul_of_hasPicture_arc (R := R) (v := v) hψL hφL (hX.div_const α)
    ((hY.sub contDiff_const).div_const β) ((hZ.sub contDiff_const).div_const γ) h01
    (fun t h => ⟨by rw [div_lt_iff₀ hα]; exact (hlt t h).1, hdiv hβ (hlt t h).2.1,
      hdiv hγ (hlt t h).2.2⟩) (fun t h => div_pos (hpos t h) hα) (by simp [hX₀]) (by simp [hX₁]) hσ
    (fun t h => ?_) (fun h => hne ?_) hpic fun p hp hb hc => ?_
  · rwa [himg] at key
  · obtain ⟨h1, h2⟩ := ht t h
    rw [(hXd' t).deriv, (hYd' t).deriv]
    refine ⟨?_, fun h0 => ?_⟩
    · rw [← mul_div_assoc]
      exact div_nonneg h1 hβ.le
    · rw [← mul_div_assoc]
      exact div_neg_of_neg_of_pos (h2 ((div_eq_zero_iff.1 h0).resolve_right hβ.ne')) hα
  · exact sub_left_injective ((div_left_inj' hγ.ne').1 h)
  · rintro ⟨h, hh, he⟩
    have h0 : (L₁ 0).1 0 = 0 := by
      rw [hL₁]
      exact mul_zero α
    exact hp.2 (himg ▸ hcons p hp.1 hb (hc.trans (connectedComponentIn_eq
      (hψ.mem_connectedComponentIn_boundary h0)).symm) ⟨L₂ h, (hIcc hγ h γ₀).2 hh, he⟩)

end FurtherTheorems.SLnInjective
