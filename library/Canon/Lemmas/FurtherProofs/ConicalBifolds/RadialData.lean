/-
Radial data along the seams of a foam.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Seams

/-!
# Radial data along seams

Radial vector fields about the seams of a foam, with inner products on the normal spaces, exist near
every compact set.  They form a convex set, also with coefficients which are smooth functions, so
one may go through a finite cover and change them by and by.

## Main definition

* `FoamBifolds.IsSeamModel`: coordinates in which a seam is standard, with their inverse.

## Main results

* `FoamBifolds.IsRadialData.convex`: radial data are convex.
* `FoamBifolds.exists_isRadialData`: radial data exist and may be prescribed near a closed set.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace FoamBifolds

variable {S S' Z K C : Set SpaceTime} {z p v w : SpaceTime} {E E' : SpaceTime → SpaceTime}
  {G G' : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ}

namespace IsTangentAt

/-- Sums of tangent vectors. -/
theorem add (hv : IsTangentAt S p v) (hw : IsTangentAt S p w) : IsTangentAt S p (v + w) :=
  fun g hg h => by rw [map_add, hv g hg h, hw g hg h, add_zero]

/-- Multiples of tangent vectors. -/
theorem smul (c : ℝ) (hv : IsTangentAt S p v) : IsTangentAt S p (c • v) :=
  fun g hg h => by rw [map_smul, hv g hg h, smul_zero]

/-- Velocities of curves in a set are tangent to it. -/
theorem of_hasDerivAt {c : ℝ → SpaceTime} (hc : HasDerivAt c v 0) (hS : ∀ᶠ t in 𝓝 0, c t ∈ S) :
    IsTangentAt S (c 0) v := fun g hg h => by
  have h1 := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc
  refine h1.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [hS, hc.continuousAt.eventually h] with t h2 h3 using h3 h2

/-- Smooth maps carry tangent vectors to tangent vectors. -/
theorem map (h : IsTangentAt S p v) {l : SpaceTime → SpaceTime} (hl : ContDiffAt ℝ ∞ l p)
    (hS : ∀ᶠ x in 𝓝 p, x ∈ S → l x ∈ S') : IsTangentAt S' (l p) (fderiv ℝ l p v) :=
  fun g hg h1 => by
    have h2 := h _ (hg.comp p hl) (by
      filter_upwards [hS, hl.continuousAt.eventually h1] with x h3 h4 h5 using h4 (h3 h5))
    rwa [fderiv_comp _ (hg.differentiableAt (by simp)) (hl.differentiableAt (by simp))] at h2

end IsTangentAt

/-- Radial data are radial data at the points near by. -/
theorem IsRadialData.eventually (h : IsRadialData S Z E G z) :
    ∀ᶠ p in 𝓝 z, IsRadialData S Z E G p := by
  filter_upwards [h.smooth.eventually_nhds, h.eq_zero.eventually_nhds,
    h.isTangentAt.eventually_nhds, h.inner.eventually_nhds] with p h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Radial data are only seen near the point. -/
theorem IsRadialData.congr (h : IsRadialData S Z E G z)
    (hE : ∀ᶠ p in 𝓝 z, E' p = E p ∧ G' p = G p) : IsRadialData S Z E' G' z := by
  have h1 : ∀ᶠ p in 𝓝 z, E' =ᶠ[𝓝 p] E ∧ G' =ᶠ[𝓝 p] G :=
    hE.eventually_nhds.mono fun p hp => ⟨hp.mono fun _ h => h.1, hp.mono fun _ h => h.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h.smooth, h1] with p h2 h3
    exact ⟨h2.1.congr_of_eventuallyEq h3.1, h2.2.congr_of_eventuallyEq h3.2⟩
  · filter_upwards [h.eq_zero, h1] with p h2 h3
    rwa [h3.1.eq_of_nhds, h3.1.fderiv_eq]
  · filter_upwards [h.isTangentAt, h1] with p h2 h3
    rwa [h3.1.eq_of_nhds]
  · filter_upwards [h.inner, h1] with p h2 h3
    rwa [h3.2.eq_of_nhds]

/-- **Radial data are convex**, also with coefficients which are smooth functions. -/
theorem IsRadialData.convex (h : IsRadialData S Z E G z) (h' : IsRadialData S Z E' G' z)
    {β : SpaceTime → ℝ} (hβ : ∀ᶠ p in 𝓝 z, ContDiffAt ℝ ∞ β p ∧ β p ∈ Icc (0 : ℝ) 1) :
    IsRadialData S Z (fun p => E p + β p • (E' p - E p)) (fun p => G p + β p • (G' p - G p)) z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h.smooth, h'.smooth, hβ] with p h1 h2 ⟨h3, _⟩
    exact ⟨h1.1.add (h3.smul (h2.1.sub h1.1)), h1.2.add (h3.smul (h2.2.sub h1.2))⟩
  · filter_upwards [h.eq_zero, h'.eq_zero, h.smooth, h'.smooth, hβ] with p h1 h2 h3 h4 ⟨hβ, _⟩ hp
    obtain ⟨h5, h6⟩ := h1 hp
    obtain ⟨h7, h8⟩ := h2 hp
    refine ⟨by simp [h5, h7], fun v => ?_⟩
    have h9 := (h3.1.differentiableAt (by simp)).hasFDerivAt
    have h10 := (h4.1.differentiableAt (by simp)).hasFDerivAt
    have h11 := h9.add ((hβ.differentiableAt (by simp)).hasFDerivAt.smul (h10.sub h9))
    rw [show (fun p => E p + β p • (E' p - E p)) = E + β • (E' - E) from rfl, h11.fderiv]
    convert ((h6 v).smul (1 - β p)).add ((h8 v).smul (β p)) using 1
    simp [h5, h7]
    module
  · filter_upwards [h.isTangentAt, h'.isTangentAt] with p h1 h2 hp
    convert ((h1 hp).smul (1 - β p)).add ((h2 hp).smul (β p)) using 1
    module
  · filter_upwards [h.inner, h'.inner, hβ] with p h1 h2 ⟨_, h0⟩ hp
    obtain ⟨h3, h4⟩ := h1 hp
    obtain ⟨h5, h6⟩ := h2 hp
    refine ⟨fun v w => by simp [h3 v w, h5 v w], fun v => ?_⟩
    have h7 : (G p + β p • (G' p - G p)) v v = (1 - β p) * G p v v + β p * G' p v v := by
      simp
      ring
    have h8 := mul_nonneg (sub_nonneg.2 h0.2) (h4 v).1
    have h9 := mul_nonneg h0.1 (h6 v).1
    rw [h7]
    refine ⟨add_nonneg h8 h9, fun h => ?_, fun h => ?_⟩
    · rw [add_eq_zero_iff_of_nonneg h8 h9] at h
      obtain h10 | h10 := mul_eq_zero.1 h.1
      · exact (h6 v).2.1 ((mul_eq_zero.1 h.2).resolve_left (by linarith))
      · exact (h4 v).2.1 h10
    · rw [(h4 v).2.2 h, (h6 v).2.2 h, mul_zero, mul_zero, add_zero]

/-- Vectors which are tangent to the line `0`. -/
theorem isTangentAt_line_iff (hp : p.2 = 0) :
    IsTangentAt {q : SpaceTime | q.2 = 0} p v ↔ v.2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let g : SpaceTime →L[ℝ] ℝ := innerSL ℝ v.2 ∘L .snd ℝ ℝ Space
    have h1 := h g g.contDiff.contDiffAt (.of_forall fun q hq => by simp [g, show q.2 = 0 from hq])
    rw [g.fderiv] at h1
    simpa [g] using h1
  · have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    simpa using IsTangentAt.of_hasDerivAt (S := {q : SpaceTime | q.2 = 0}) h1
      (.of_forall fun t => by simp [hp, h])

/-- Near `p` the map `κ` is a local diffeomorphism with the inverse `l`, and it carries the seam `Z`
to the line `0` and `S` to the half-planes in the directions `d`. -/
structure IsSeamModel (S Z : Set SpaceTime) (κ l : SpaceTime → SpaceTime) (d : Fin 3 → Space)
    (p : SpaceTime) : Prop where
  isLocalDiffeomorphAt : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ κ p
  left_inv : ∀ᶠ x in 𝓝 p, l (κ x) = x
  mem_iff : ∀ᶠ x in 𝓝 p, (x ∈ S ↔ (κ x).2 ∈ rays d) ∧ (x ∈ Z ↔ (κ x).2 = 0)

/-- Points of a seam have models. -/
theorem IsSeamAt.exists_isSeamModel (hz : IsSeamAt S Z z) :
    ∃ (κ l : SpaceTime → SpaceTime) (d : Fin 3 → Space), κ z = 0 ∧ (∀ i, d i ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧ ∀ᶠ p in 𝓝 z, IsSeamModel S Z κ l d p := by
  obtain ⟨κ, d, hκz, hd, hd', hκ, hS⟩ := hz
  refine ⟨κ, hκ.localInverse, d, hκz, hd, hd', ?_⟩
  obtain ⟨Φ, hzΦ, hΦ⟩ := id hκ
  filter_upwards [Φ.open_source.mem_nhds hzΦ, hκ.localInverse_eventuallyEq_left.eventually_nhds,
    hS.eventually_nhds] with p h1 h2 h3
  exact ⟨⟨Φ, h1, hΦ⟩, h2, h3⟩

namespace IsSeamModel

variable {κ l : SpaceTime → SpaceTime} {d : Fin 3 → Space} (h : IsSeamModel S Z κ l d p)
include h

/-- The inverse at the point itself. -/
theorem apply_eq : l (κ p) = p := h.left_inv.self_of_nhds

/-- The coordinates are smooth. -/
theorem contDiffAt : ContDiffAt ℝ ∞ κ p := h.isLocalDiffeomorphAt.contMDiffAt.contDiffAt

/-- The inverse is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inverse :
    IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ l (κ p) :=
  Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h.isLocalDiffeomorphAt
    ((Diffeomorph.refl 𝓘(ℝ, SpaceTime) SpaceTime ∞).isLocalDiffeomorph p) h.left_inv

/-- The inverse is smooth. -/
theorem contDiffAt_inverse : ContDiffAt ℝ ∞ l (κ p) :=
  h.isLocalDiffeomorphAt_inverse.contMDiffAt.contDiffAt

/-- What holds near the point holds near its image. -/
theorem eventually_inverse {P : SpaceTime → Prop} (hP : ∀ᶠ x in 𝓝 p, P x) :
    ∀ᶠ q in 𝓝 (κ p), κ (l q) = q ∧ P (l q) := by
  rw [← h.isLocalDiffeomorphAt.map_nhds_eq', eventually_map]
  filter_upwards [h.left_inv, hP] with x h1 h2
  rw [h1]
  exact ⟨rfl, h2⟩

/-- The derivatives are inverse to each other. -/
theorem fderiv_fderiv (v : SpaceTime) : fderiv ℝ l (κ p) (fderiv ℝ κ p v) = v := by
  have h1 := (h.contDiffAt_inverse.differentiableAt (by simp)).hasFDerivAt.comp p
    (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_id p).congr_of_eventuallyEq h.left_inv)) v

/-- The derivatives are inverse to each other, in the model. -/
theorem fderiv_fderiv_inverse (v : SpaceTime) : fderiv ℝ κ p (fderiv ℝ l (κ p) v) = v := by
  have h1 := h.contDiffAt
  rw [← h.apply_eq] at h1
  have h2 := (h1.differentiableAt (by simp)).hasFDerivAt.comp (κ p)
    (h.contDiffAt_inverse.differentiableAt (by simp)).hasFDerivAt
  rw [h.apply_eq] at h2
  exact DFunLike.congr_fun (h2.unique ((hasFDerivAt_id _).congr_of_eventuallyEq
    ((h.eventually_inverse h.left_inv).mono fun q hq => hq.1))) v

/-- Vectors which are tangent to the seam. -/
theorem isTangentAt_iff (hp : p ∈ Z) : IsTangentAt Z p v ↔ (fderiv ℝ κ p v).2 = 0 := by
  rw [← isTangentAt_line_iff (h.mem_iff.self_of_nhds.2.1 hp)]
  refine ⟨fun h1 => h1.map h.contDiffAt (h.mem_iff.mono fun x hx => hx.2.1), fun h1 => ?_⟩
  simpa only [h.apply_eq, h.fderiv_fderiv] using h1.map (S' := Z) h.contDiffAt_inverse
    ((h.eventually_inverse h.mem_iff).mono fun q hq h2 => hq.2.2.2 (hq.1.symm ▸ h2))

end IsSeamModel

/-- Pull-backs of bilinear forms depend smoothly on the forms and the maps. -/
theorem contDiffAt_bilinearComp {W V U : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {g : W → V →L[ℝ] V →L[ℝ] ℝ} {A : W → U →L[ℝ] V} {x : W} (hg : ContDiffAt ℝ ∞ g x)
    (hA : ContDiffAt ℝ ∞ A x) : ContDiffAt ℝ ∞ (fun x => (g x).bilinearComp (A x) (A x)) x :=
  (ContinuousLinearMap.flipₗᵢ ℝ U U ℝ).contDiff.comp_contDiffAt x
    (((ContinuousLinearMap.flipₗᵢ ℝ U V ℝ).contDiff.comp_contDiffAt x
      (hg.clm_comp hA)).clm_comp hA)

/-- Near a point of a seam there are radial data. -/
theorem IsSeamAt.exists_isRadialData (hz : IsSeamAt S Z z) : ∃ E G, IsRadialData S Z E G z := by
  obtain ⟨κ, l, d, -, -, -, hk⟩ := hz.exists_isSeamModel
  let A (p : SpaceTime) : SpaceTime →L[ℝ] Space := .snd ℝ ℝ Space ∘L fderiv ℝ κ p
  refine ⟨fun p => fderiv ℝ l (κ p) (0, (κ p).2), fun p => (innerSL ℝ).bilinearComp (A p) (A p),
    ?_, ?_, ?_, ?_⟩
  · filter_upwards [hk] with p h
    have h1 : ContDiffAt ℝ ∞ A p := contDiffAt_const.clm_comp (h.contDiffAt.fderiv_right (by simp))
    exact ⟨((h.contDiffAt_inverse.fderiv_right (by simp)).comp p h.contDiffAt).clm_apply
      (contDiffAt_const.prodMk (contDiffAt_snd.comp p h.contDiffAt)),
        contDiffAt_bilinearComp contDiffAt_const h1⟩
  · filter_upwards [hk] with p h hp
    have hp2 := h.mem_iff.self_of_nhds.2.1 hp
    refine ⟨by rw [hp2, Prod.mk_zero_zero, map_zero], fun v => (h.isTangentAt_iff hp).2 ?_⟩
    have h1 := (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have h2 := (((h.contDiffAt_inverse.fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt.comp p h1).clm_apply ((hasFDerivAt_const (0 : ℝ) p).prodMk
        (hasFDerivAt_snd.comp p h1))
    have h3 : fderiv ℝ (fun p => fderiv ℝ l (κ p) (0, (κ p).2)) p v =
        fderiv ℝ l (κ p) (0, (fderiv ℝ κ p v).2) := by
      refine (DFunLike.congr_fun h2.fderiv v).trans ?_
      simp only [hp2, Function.comp_apply, Prod.mk_zero_zero, map_zero, add_zero]
      rfl
    rw [h3, map_sub, h.fderiv_fderiv_inverse]
    exact sub_self _
  · filter_upwards [hk] with p h hpS
    have h1 : IsTangentAt {q | q.2 ∈ rays d} (κ p) (0, (κ p).2) := by
      have h2 : HasDerivAt (fun t : ℝ => κ p + t • ((0 : ℝ), (κ p).2)) (0, (κ p).2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (κ p).2)).const_add (κ p)
      obtain ⟨i, t, ht, hi⟩ := h.mem_iff.self_of_nhds.1.1 hpS
      simpa using IsTangentAt.of_hasDerivAt (S := {q | q.2 ∈ rays d}) h2 (by
        filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by simp)] with s hs
        exact ⟨i, (1 + s) * t, mul_nonneg (by linarith) ht, by simp [hi, add_smul, mul_smul]⟩)
    simpa only [h.apply_eq] using h1.map (S' := S) h.contDiffAt_inverse
      ((h.eventually_inverse h.mem_iff).mono fun q hq h2 => hq.2.1.2 (hq.1.symm ▸ h2))
  · filter_upwards [hk] with p h hp
    refine ⟨fun v w => real_inner_comm (A p w) (A p v), fun v => ?_⟩
    rw [h.isTangentAt_iff hp]
    exact ⟨real_inner_self_nonneg (x := A p v), inner_self_eq_zero (𝕜 := ℝ) (x := A p v)⟩

/-- **Radial data along seams exist**, near a compact set.  They may be prescribed near a closed
set. -/
theorem exists_isRadialData (hZ : IsClosed Z) (hK : IsCompact K) (hC : IsClosed C)
    (hs : ∀ z ∈ Z ∩ K, IsSeamAt S Z z) (h : ∀ z ∈ Z ∩ K ∩ C, IsRadialData S Z E G z) :
    ∃ E' G', (∀ z ∈ Z ∩ K, IsRadialData S Z E' G' z) ∧
      ∀ z ∈ Z ∩ K ∩ C, ∀ᶠ p in 𝓝 z, E' p = E p ∧ G' p = G p := by
  let R (E₁ : SpaceTime → SpaceTime) (G₁ : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) :=
    (∀ z ∈ Z ∩ K, IsRadialData S Z E G z → IsRadialData S Z E₁ G₁ z) ∧
      ∀ z ∈ Z ∩ K ∩ C, ∀ᶠ p in 𝓝 z, E₁ p = E p ∧ G₁ p = G p
  have key : ∀ E₁ G₁, R E₁ G₁ → ∃ E₂ G₂, R E₂ G₂ ∧
      ∀ z ∈ Z ∩ K, z ∈ Z ∩ K ∨ IsRadialData S Z E₁ G₁ z → IsRadialData S Z E₂ G₂ z := by
    refine (hK.inter_left hZ).induction_on (p := fun T => ∀ E₁ G₁, R E₁ G₁ → ∃ E₂ G₂, R E₂ G₂ ∧
      ∀ z ∈ Z ∩ K, z ∈ T ∨ IsRadialData S Z E₁ G₁ z → IsRadialData S Z E₂ G₂ z) ?_ ?_ ?_ ?_
    · exact fun E₁ G₁ h1 => ⟨E₁, G₁, h1, fun z hz h2 => h2.resolve_left (notMem_empty z)⟩
    · intro T T' hT hT' E₁ G₁ h1
      obtain ⟨E₂, G₂, h2, h3⟩ := hT' E₁ G₁ h1
      exact ⟨E₂, G₂, h2, fun z hz h4 => h3 z hz (h4.imp_left fun h => hT h)⟩
    · intro T T' hT hT' E₁ G₁ h1
      obtain ⟨E₂, G₂, h2, h3⟩ := hT E₁ G₁ h1
      obtain ⟨E₃, G₃, h4, h5⟩ := hT' E₂ G₂ h2
      refine ⟨E₃, G₃, h4, fun z hz h6 => h5 z hz ?_⟩
      obtain (h6 | h6) | h6 := h6
      exacts [.inr (h3 z hz (.inl h6)), .inl h6, .inr (h3 z hz (.inr h6))]
    · intro z hz
      by_cases hzC : z ∈ C
      · refine ⟨_, nhdsWithin_le_nhds (h z ⟨hz, hzC⟩).eventually, fun E₁ G₁ h1 => ⟨E₁, G₁, h1, ?_⟩⟩
        exact fun p hp h2 => h2.elim (h1.1 p hp) id
      obtain ⟨E', G', h'⟩ := (hs z hz).exists_isRadialData
      obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        (inter_mem h'.eventually (hC.isOpen_compl.mem_nhds hzC))
      let β : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
      have hβ (p) (hp : p ∉ Metric.closedBall z r) : β =ᶠ[𝓝 p] 0 := by
        rw [← notMem_tsupport_iff_eventuallyEq]
        rwa [β.tsupport_eq]
      refine ⟨Metric.ball z (r / 2), nhdsWithin_le_nhds (Metric.ball_mem_nhds z (half_pos hr)),
        fun E₁ G₁ h1 => ⟨fun p => E₁ p + β p • (E' p - E₁ p), fun p => G₁ p + β p • (G' p - G₁ p),
          ?_⟩⟩
      have h2 (p) (hp : IsRadialData S Z E₁ G₁ p) : IsRadialData S Z
          (fun p => E₁ p + β p • (E' p - E₁ p)) (fun p => G₁ p + β p • (G' p - G₁ p)) p := by
        by_cases hpr : p ∈ Metric.closedBall z r
        · exact hp.convex (hrb hpr).1 (.of_forall fun p => ⟨β.contDiffAt, β.nonneg, β.le_one⟩)
        · refine hp.congr ?_
          filter_upwards [hβ p hpr] with x hx
          simp [hx]
      refine ⟨⟨fun p hp h3 => h2 p (h1.1 p hp h3), fun p hp => ?_⟩, fun p hp h3 => ?_⟩
      · filter_upwards [hβ p fun h3 => (hrb h3).2 hp.2, h1.2 p hp] with x hx h3
        simpa [hx] using h3
      · refine h3.elim (fun h4 => ?_) (h2 p)
        refine (hrb (Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (half_le_self hr.le) h4))).1.congr ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds h4] with x hx
        simp [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  obtain ⟨E₂, G₂, h1, h2⟩ := key E G ⟨fun z hz h => h, fun z hz => .of_forall fun p => ⟨rfl, rfl⟩⟩
  exact ⟨E₂, G₂, fun z hz => h2 z hz (.inl hz), h1.2⟩

end FoamBifolds
