import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Signature.Proofs.FourBound.HandleEnds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.LevelBicollar.LevelManifold

/-!
# The band of the handles of a surgery

The points of the handles of a surgery with height between `-1 / 2` and `1 / 2` form a bordism
from the manifold to the surgered one, whose collars are the levels near the bottom and the
points over the surgered manifold near the top.

## Main definitions

* `FloerTheory.NegativeDefinite.Trace.IsBand g V ι δ`: the map `ι` is the inclusion of such a band.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.exists_isBand`: it exists.
-/

open scoped Manifold ContDiff Topology

open Set Function Filter Manifold BordismPresentation.Signature
  FurtherProofs.DInvariant.BordismPresentation.Signature
  BordismPresentation.Signature.HandleCobordism
  FurtherProofs.DInvariant.BordismPresentation.Signature.HandleCobordism

open Canon (IsFramedSurgeryGluing coreCircle differential)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

variable {N N' : BordismB.ClosedOrientedManifold 3} {ι₀ : Type}
  {τ : ι₀ → Circle × ℂ → N.carrier} {σ : ι₀ → Circle × ℂ → N'.carrier}
  {ψ : N.carrier → N'.carrier}
  (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)
  [Nonempty N.carrier]

/-- The map `ι` shows the bordism `V` as the band of heights between `-1 / 2` and `1 / 2`, the
collars of width `δ` being the levels at the bottom and the points over `N'` at the top. -/
structure IsBand (V : BordismB N N') (ι : V.carrier → Carrier g) (δ : ℝ) : Prop where
  contMDiff : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ ι
  injective : Injective ι
  range_eq : range ι = height g ⁻¹' Icc (-(1 / 2)) (1 / 2)
  bijective : ∀ w, Bijective (differential (𝓡∂ 4) (𝓡 4) ι w)
  isLocalDiffeomorphAt : ∀ w, height g (ι w) ∈ Ioo (-(1 / 2)) (1 / 2) →
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ ι w
  preservesAt : ∀ w, height g (ι w) ∈ Ioo (-(1 / 2)) (1 / 2) →
    V.orientation.PreservesAt (orientation g) ι w
  width_pos : 0 < δ
  width_le : δ ≤ 1 / 8
  inCollar : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < δ →
    ι (V.inCollar p) = level g (p.1.1 0 - 1 / 2, p.2)
  outCollar : ∀ p : EuclideanHalfSpace 1 × N'.carrier, p.1.1 0 < δ →
    ι (V.outCollar p) = topPoint g (1 / 2 - p.1.1 0, p.2)

/-- The level map shifted to the bottom. -/
def lowMap (q : ℝ × N.carrier) : Carrier g := level g (q.1 - 1 / 2, q.2)

/-- The points over the surgered manifold, shifted to the top. -/
def highMap (q : ℝ × N'.carrier) : Carrier g := topPoint g (1 / 2 + q.1, q.2)

omit [Nonempty N.carrier] in
/-- The bottom map near the middle lies over the domain. -/
theorem lowMap_mem {q : ℝ × N.carrier} (hq : |q.1| < 1 / 4) :
    (q.1 - 1 / 2, q.2) ∈ levelDomain g :=
  .inl (show q.1 - 1 / 2 < 0 by linarith [(abs_lt.1 hq).2])

/-- The bottom map is a local diffeomorphism which preserves orientation. -/
theorem lowMap_spec {q : ℝ × N.carrier} (hq : |q.1| < 1 / 4) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (lowMap g) q ∧
      (Manifold.lineOrientation.prod N.orientation).PreservesAt (orientation g) (lowMap g) q ∧
      height g (lowMap g q) = q.1 - 1 / 2 := by
  have hm := lowMap_mem g hq
  have hs : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (fun t : ℝ => t - 1 / 2) (id : N.carrier → N.carrier)) q :=
    (Manifold.isLocalDiffeomorph_sub_const (1 / 2) q.1).prodMap
      ((Diffeomorph.refl (𝓡 3) N.carrier ∞).isLocalDiffeomorph q.2)
  refine ⟨hs.comp (g := level g) _ _ (isLocalDiffeomorphAt_level g hm),
    (preservesAt_level g hm).comp (f := Prod.map (fun t : ℝ => t - 1 / 2) id) ?_
      ((isLocalDiffeomorphAt_level g hm).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)), height_level g hm⟩
  exact (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
    ((hasDerivAt_id q.1).sub_const (1 / 2)) one_pos _).prodMap
      (Manifold.Orientation.preservesAt_id _ q.2)
      ((hasDerivAt_id q.1).sub_const (1 / 2)).differentiableAt.mdifferentiableAt
      mdifferentiableAt_id

/-- The top map is a local diffeomorphism which preserves orientation. -/
theorem highMap_spec {q : ℝ × N'.carrier} (hq : |q.1| < 1 / 4) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (highMap g) q ∧
      (Manifold.lineOrientation.prod N'.orientation).PreservesAt (orientation g) (highMap g) q ∧
      height g (highMap g q) = 1 / 2 + q.1 := by
  have hm : (0 : ℝ) < 1 / 2 + q.1 := by linarith [(abs_lt.1 hq).1]
  have hd : HasDerivAt (fun t : ℝ => 1 / 2 + t) 1 q.1 := (hasDerivAt_id q.1).const_add _
  have hs : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (fun t : ℝ => 1 / 2 + t) (id : N'.carrier → N'.carrier)) q :=
    (isLocalDiffeomorphAt_of_deriv_pos (contDiff_const.add contDiff_id)
      (hd.deriv.symm ▸ one_pos)).prodMap
        ((Diffeomorph.refl (𝓡 3) N'.carrier ∞).isLocalDiffeomorph q.2)
  refine ⟨hs.comp (g := topPoint g) _ _ (isLocalDiffeomorphAt_topPoint g hm),
    (preservesAt_topPoint g (q := (1 / 2 + q.1, q.2)) hm).comp
      (f := Prod.map (fun t : ℝ => 1 / 2 + t) id) ?_
      ((isLocalDiffeomorphAt_topPoint g hm).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)), height_topPoint g hm⟩
  exact (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd one_pos _).prodMap
    (Manifold.Orientation.preservesAt_id _ q.2) hd.differentiableAt.mdifferentiableAt
    mdifferentiableAt_id

/-- The bottom map is injective near the middle. -/
theorem injOn_lowMap : InjOn (lowMap g) {q | |q.1| < 1 / 4} := fun q hq r hr h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (injOn_level g (lowMap_mem g hq) (lowMap_mem g hr) h)
  exact Prod.ext (by linarith [show q.1 - 1 / 2 = r.1 - 1 / 2 from h₁]) h₂

/-- The top map is injective near the middle. -/
theorem injOn_highMap : InjOn (highMap g) {q | |q.1| < 1 / 4} := fun q hq r hr h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (injOn_topPoint g
    (show (0 : ℝ) < 1 / 2 + q.1 by linarith [(abs_lt.1 (show |q.1| < 1 / 4 from hq)).1])
    (show (0 : ℝ) < 1 / 2 + r.1 by linarith [(abs_lt.1 (show |r.1| < 1 / 4 from hr)).1]) h)
  exact Prod.ext (by linarith [show 1 / 2 + q.1 = 1 / 2 + r.1 from h₁]) h₂

/-- A map with bijective differential after a collar has bijective differential. -/
theorem bijective_differential_of_collar {L : BordismB.ClosedOrientedManifold 3}
    {W : BordismB N N'} {c : EuclideanHalfSpace 1 × L.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c) {f : W.carrier → Carrier g}
    (hf : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ f) {β : ℝ × L.carrier → Carrier g} {y : L.carrier}
    (hβ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ β (0, y)) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε → f (c p) = β (p.1.1 0, p.2)) :
    Bijective (differential (𝓡∂ 4) (𝓡 4) f (c (halfLineMk 0, y))) := by
  set p : EuclideanHalfSpace 1 × L.carrier := (halfLineMk 0, y) with hp
  have hp0 : halfLineCoord p.1 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hevc : ∀ᶠ q in 𝓝 p, q.1.1 0 < ε :=
    (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually
      (eventually_lt_nhds (by rw [Function.comp_apply, hp0]; exact hε))
  have hev : f ∘ c =ᶠ[𝓝 p] β ∘ Prod.map halfLineCoord id := hevc.mono fun q hq => he q hq
  have hq : (halfLineCoord p.1, p.2) = ((0 : ℝ), y) := Prod.ext hp0 rfl
  have hb : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ β (halfLineCoord p.1, p.2) :=
    hq.symm ▸ hβ
  have h₁ := hev.mfderiv_eq (I := (𝓡∂ 1).prod (𝓡 3)) (I' := 𝓡 4)
  rw [mfderiv_comp p (hf.mdifferentiableAt (by simp)) ((hc p).mdifferentiableAt (by simp)),
    mfderiv_comp p (hb.mdifferentiableAt (by simp))
      ((hasMFDerivAt_halfLineCoord p.1).mdifferentiableAt.prodMap mdifferentiableAt_id)] at h₁
  have hcb := ((hc p).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hbb := (hb.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hmap : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Prod.map halfLineCoord (id : L.carrier → L.carrier)) p) := by
    rw [((hasMFDerivAt_halfLineCoord p.1).mdifferentiableAt.hasMFDerivAt.prodMap
      (hasMFDerivAt_id p.2)).mfderiv, (hasMFDerivAt_halfLineCoord p.1).mfderiv,
      mfderiv_id]
    refine ⟨fun a b h => ?_, fun a => ⟨(EuclideanSpace.single 0 a.1, a.2), ?_⟩⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      refine Prod.ext (PiLp.ext fun i => ?_) h₂
      rw [Subsingleton.elim i 0]
      exact h₁
    · refine Prod.ext ?_ rfl
      show (EuclideanSpace.single (0 : Fin 1) a.1 : EuclideanSpace ℝ (Fin 1)) 0 = a.1
      simp
  have hcomp : Bijective ((differential (𝓡∂ 4) (𝓡 4) f (c p)) ∘
      (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c p)) := by
    have := hbb.comp hmap
    have he' : (differential (𝓡∂ 4) (𝓡 4) f (c p)) ∘ (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c p) =
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) β (halfLineCoord p.1, p.2)) ∘
          (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
            (Prod.map halfLineCoord (id : L.carrier → L.carrier)) p) :=
      funext fun v => DFunLike.congr_fun h₁ v
    exact he' ▸ this
  exact (Bijective.of_comp_iff _ hcb).1 hcomp

/-- **The band is a bordism.** -/
theorem exists_isBand : ∃ (V : BordismB N N') (ι : V.carrier → Carrier g) (δ : ℝ),
    IsBand g V ι δ := by
  have : IsManifold (𝓡 4) 1 (Carrier g) := IsManifold.of_le (n := ∞) (by simp)
  let Y := Manifold.OverHalfSpace 4 (Carrier g)
  let Δ : Carrier g ≃ₘ^∞⟮𝓡 4, 𝓡∂ 4⟯ Y := Manifold.OverHalfSpace.diffeomorph 4 (Carrier g) ∞
  have : IsManifold (𝓡∂ 4) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have : T2Space Y := Δ.toHomeomorph.t2Space
  have : IsManifold (𝓡∂ (3 + 1)) ∞ Y := inferInstanceAs (IsManifold (𝓡∂ 4) ∞ Y)
  let oY : Manifold.Orientation (𝓡∂ 4) Y := Manifold.OverHalfSpace.orientation 4 (orientation g)
  let β₁ : ℝ × N.carrier → Y := Δ ∘ lowMap g
  let β₂ : ℝ × N'.carrier → Y := fun q => Δ (highMap g (-q.1, q.2))
  let P : Set Y := (height g ∘ Δ.symm) ⁻¹' Icc (-(1 / 2)) (1 / 2)
  have hheight : ∀ x, height g (Δ.symm (Δ x)) = height g x := fun x =>
    congrArg (height g) (Δ.symm_apply_apply x)
  have hneg : ∀ q : ℝ × N'.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun r : ℝ × N'.carrier => (-r.1, r.2)) q := fun q =>
    ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph q.1).prodMap
      ((Diffeomorph.refl (𝓡 3) N'.carrier ∞).isLocalDiffeomorph q.2)
  have habs : ∀ p : EuclideanHalfSpace 1, p.1 0 < 1 / 4 → |p.1 0| < 1 / 4 := fun p hp =>
    (abs_of_nonneg p.2).trans_lt hp
  have hd₁ : ∀ q : ℝ × N.carrier, |q.1| < 1 / 4 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ β₁ q := fun q hq =>
    (lowMap_spec g hq).1.comp (𝓡∂ 4) Y (Δ.isLocalDiffeomorph _)
  have hd₂ : ∀ q : ℝ × N'.carrier, |q.1| < 1 / 4 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ β₂ q := fun q hq =>
    ((hneg q).comp (g := highMap g) (𝓡 4) (Carrier g)
      (highMap_spec g (q := (-q.1, q.2)) (by rwa [abs_neg])).1).comp (𝓡∂ 4) Y
      (Δ.isLocalDiffeomorph _)
  have hP₁ : ∀ q : ℝ × N.carrier, |q.1| < 1 / 4 → (β₁ q ∈ P ↔ 0 ≤ q.1) := fun q hq => by
    show height g (Δ.symm (Δ (lowMap g q))) ∈ Icc _ _ ↔ _
    rw [hheight, (lowMap_spec g hq).2.2]
    exact ⟨fun h => by linarith [h.1],
      fun h => ⟨by linarith, by linarith [(abs_lt.1 hq).2]⟩⟩
  have hP₂ : ∀ q : ℝ × N'.carrier, |q.1| < 1 / 4 → (β₂ q ∈ P ↔ 0 ≤ q.1) := fun q hq => by
    show height g (Δ.symm (Δ (highMap g (-q.1, q.2)))) ∈ Icc _ _ ↔ _
    rw [hheight, (highMap_spec g (q := (-q.1, q.2)) (by rwa [abs_neg])).2.2]
    exact ⟨fun h => by linarith [h.2],
      fun h => ⟨by linarith [(abs_lt.1 hq).2], by linarith⟩⟩
  have hcont : Continuous (height g ∘ Δ.symm) :=
    (contMDiff_height g).continuous.comp Δ.symm.continuous
  obtain ⟨V, j, hj, hjinj, hjr, hjd, hjint, ε, hε, hin, hout⟩ :=
    BordismB.exists_of_bicollars oY N N' β₁ β₂ P (show (0 : ℝ) < 1 / 4 by norm_num)
      (Δ.toHomeomorph.symm.isCompact_preimage.2 (isCompact_height_Icc g _ _))
      (fun x _ => BoundarylessManifold.isInteriorPoint) hd₁ hd₂
      (fun q hq r hr h => injOn_lowMap g hq hr (Δ.injective h))
      (fun q hq r hr h => by
        have h' := injOn_highMap g (show (-q.1, q.2) ∈ {q : ℝ × N'.carrier | |q.1| < 1 / 4} by
          simpa using hq) (show (-r.1, r.2) ∈ {q : ℝ × N'.carrier | |q.1| < 1 / 4} by
          simpa using hr) (Δ.injective h)
        exact Prod.ext (neg_injective (Prod.ext_iff.1 h').1) (Prod.ext_iff.1 h').2)
      (disjoint_left.2 fun y ⟨q, hq, hqy⟩ ⟨r, hr, hry⟩ => by
        have hr' : |(-r.1, r.2).1| < 1 / 4 := by simpa using hr
        have h := congrArg (fun y => height g (Δ.symm y)) (hqy.trans hry.symm)
        simp only [β₁, β₂, comp_apply, hheight, (lowMap_spec g hq).2.2,
          (highMap_spec g hr').2.2] at h
        linarith [abs_lt.1 (show |q.1| < 1 / 4 from hq), abs_lt.1 (show |r.1| < 1 / 4 from hr)])
      (fun p hp => Manifold.Orientation.PreservesAt.halfCollar
        ((Manifold.ModelChange.preservesAt_equiv_comp_iff _ _
          ((lowMap_spec g (habs p.1 hp)).1.mdifferentiableAt (by simp))).2
            (lowMap_spec g (habs p.1 hp)).2.1)
        ((hd₁ _ (habs p.1 hp)).mdifferentiableAt (by simp)))
      (fun p hp => by
        have hp' : |(-halfLineCoord p.1, p.2).1| < 1 / 4 := by
          show |-(p.1.1 0)| < 1 / 4
          rw [abs_neg]
          exact habs p.1 hp
        exact Manifold.Orientation.PreservesAt.halfCollar_neg
          (β := fun q => Δ (highMap g q))
          ((Manifold.ModelChange.preservesAt_equiv_comp_iff _ _
            ((highMap_spec g hp').1.mdifferentiableAt (by simp))).2 (highMap_spec g hp').2.1)
          (((highMap_spec g hp').1.comp (𝓡∂ 4) Y (Δ.isLocalDiffeomorph _)).mdifferentiableAt
            (by simp)))
      hP₁ hP₂ fun y hy => by
        have hy' : height g (Δ.symm y) ∈ Icc (-(1 / 2)) (1 / 2) :=
          (isClosed_Icc.preimage hcont).frontier_subset hy
        rcases hy'.1.lt_or_eq with h₁ | h₁
        · rcases hy'.2.lt_or_eq with h₂ | h₂
          · exact absurd (interior_maximal (preimage_mono Ioo_subset_Icc_self)
              (isOpen_Ioo.preimage hcont) (show y ∈ _ from ⟨h₁, h₂⟩)) hy.2
          · obtain ⟨z, hz⟩ := exists_topPoint g (x := Δ.symm y) (by rw [h₂]; norm_num)
            refine .inr ⟨(0, z), rfl, ?_⟩
            show Δ (topPoint g (1 / 2 + -0, z)) = y
            rw [neg_zero, add_zero, ← h₂, hz, Δ.apply_symm_apply]
        · obtain ⟨z, hz⟩ := exists_level_of_height_neg g (x := Δ.symm y)
            (by rw [← h₁]; norm_num)
          refine .inl ⟨(0, z), rfl, ?_⟩
          show Δ (level g (0 - 1 / 2, z)) = y
          rw [zero_sub, h₁, hz, Δ.apply_symm_apply]
  let ι : V.carrier → Carrier g := Δ.symm ∘ j
  have hιs : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ ι := Δ.symm.contMDiff.comp hj
  have hιin : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ι (V.inCollar p) = lowMap g (p.1.1 0, p.2) := fun p hp => by
    show Δ.symm (j (V.inCollar p)) = _
    rw [hin p hp]
    exact Δ.symm_apply_apply _
  have hιout : ∀ p : EuclideanHalfSpace 1 × N'.carrier, p.1.1 0 < ε →
      ι (V.outCollar p) = highMap g (-(p.1.1 0), p.2) := fun p hp => by
    show Δ.symm (j (V.outCollar p)) = _
    rw [hout p hp]
    exact Δ.symm_apply_apply _
  have hrange : range ι = height g ⁻¹' Icc (-(1 / 2)) (1 / 2) := by
    rw [range_comp, hjr]
    ext x
    refine ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨Δ x, ?_, Δ.symm_apply_apply x⟩⟩
    show height g (Δ.symm (Δ x)) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
    rw [hheight]
    exact hx
  have hzero : ∀ {L : Type} (p : EuclideanHalfSpace 1 × L), p.1.1 0 = 0 →
      p = (halfLineMk 0, p.2) := fun {L} p hp =>
    Prod.ext ((halfLineMk_coord p.1).symm.trans (congrArg halfLineMk hp)) rfl
  have hint : ∀ w, height g (ι w) ∈ Ioo (-(1 / 2)) (1 / 2) →
      w ∈ (𝓡∂ 4).interior V.carrier := fun w hw => by
    rw [← ModelWithCorners.compl_boundary]
    show w ∉ (𝓡∂ (3 + 1)).boundary V.carrier
    rw [V.boundary_eq]
    rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> have hp' : p.1.1 0 = 0 := hp
    · rw [hιin p (hp'.trans_lt hε), (lowMap_spec g (q := (p.1.1 0, p.2))
        (by norm_num [hp'])).2.2, hp'] at hw
      linarith [hw.1]
    · rw [hιout p (hp'.trans_lt hε), (highMap_spec g (q := (-(p.1.1 0), p.2))
        (by norm_num [hp'])).2.2, hp'] at hw
      linarith [hw.2]
  have hld : ∀ w ∈ (𝓡∂ 4).interior V.carrier, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ ι w :=
    fun w hw => (hjd w hw).1.comp (g := Δ.symm) (𝓡 4) (Carrier g) (Δ.symm.isLocalDiffeomorph _)
  refine ⟨V, ι, min ε (1 / 8), hιs, Δ.symm.injective.comp hjinj, hrange, fun w => ?_,
    fun w hw => hld w (hint w hw), fun w hw => ?_, lt_min hε (by norm_num), min_le_right _ _,
    fun p hp => hιin p (hp.trans_le (min_le_left _ _)),
    fun p hp => (hιout p (hp.trans_le (min_le_left _ _))).trans ?_⟩
  · by_cases hb : w ∈ (𝓡∂ 4).boundary V.carrier
    · change w ∈ (𝓡∂ (3 + 1)).boundary V.carrier at hb
      rw [V.boundary_eq] at hb
      rcases hb with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [hzero p hp]
        exact bijective_differential_of_collar g V.isLocalDiffeomorph_inCollar hιs
          (lowMap_spec g (q := (0, p.2)) (by norm_num)).1 hε hιin
      · rw [hzero p hp]
        exact bijective_differential_of_collar g V.isLocalDiffeomorph_outCollar hιs
          (β := fun q => highMap g (-q.1, q.2)) ((hneg (0, p.2)).comp (g := highMap g) _ _
            (highMap_spec g (q := (-0, p.2)) (by norm_num)).1) hε hιout
    · exact ((hld w (ModelWithCorners.compl_boundary.subset hb)).mfderivToContinuousLinearEquiv
        (by simp)).bijective
  · obtain ⟨hd, ho⟩ := hjd w (hint w hw)
    exact (Manifold.ModelChange.preserves_equiv_symm _ _ (orientation g) (j w)).comp ho
      ((Δ.symm.mdifferentiable (by simp)) _) (hd.mdifferentiableAt (by simp))
  · show topPoint g (1 / 2 + -(p.1.1 0), p.2) = _
    rw [← sub_eq_add_neg]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
