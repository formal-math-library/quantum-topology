/-
Half a turn of the slices of a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EvenPart
import Canon.Lemmas.FurtherProofs.PropertyP.Index.FieldFlow

/-!
# Half turns of the slices

On a closed framed three-manifold `N` with a free action of a Klein four-group let `z` be a symmetry
of the frame which commutes with the group and whose square is the action of an element `a` of the
group, like half a turn of the circle on a product of a circle and a surface.  It acts on the forms
and commutes with the operator on the slices; so does left multiplication of the form part by a
parallel function, such as the normal field of the surface.

## Main definitions

* `FurtherProofs.PropertyP.IsHalfTurn`: half a turn `z`, a parallel function `n` and a function
  `u` which `z` and `n` preserve up to a constant.
* `FurtherProofs.PropertyP.sliceMul`: the part of order zero of the operator on the slices.

## Main results

* `FurtherProofs.PropertyP.even_boundedFlow_part`: the flow on a common eigenspace is even for a
  symmetry whose square is the square of half a turn.
* `FurtherProofs.PropertyP.IsHalfTurn.exists_diracL`: half a turn and left multiplication commute
  with the operator on the slices.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed InstantonFloer.Closed
open SeibergWitten (jetValue)

/-- **Half a turn** `z` of a framed three-manifold: its square is the action of the element `a` of
the group.  Left multiplication of the form part by `n` commutes with the operator on the slices,
and it carries the half turn of `u` to `u` up to a constant imaginary unit `d` on the right. -/
structure IsHalfTurn {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} (e : OrientedFrame o) {G Z : Type*}
    [Group G] [MulAction G N] [Group Z] [MulAction Z N] (a : G) (z : Z) (n u : N → ℍ[ℝ])
    (d : ℍ[ℝ]) : Prop where
  smul_smul (y : N) : z • z • y = a • y
  comm (g : G) (y : N) : g • z • y = z • g • y
  mul_self : d * d = -1
  left_mem : n ∈ InstantonFloer.Closed.gaugeGroup N
  mem : u ∈ InstantonFloer.Closed.gaugeGroup N
  smul (g : G) (y : N) : u (g • y) = u y
  mul_smul (y : N) : n y * u (z • y) = u y * d
  parallel (y : N) (v : FormSpace) :
    ∑ l, sliceSymbol l (formLeft (frameDeriv e.toFun l n y) v) +
      (sliceField e.isFrame y (formLeft (n y) v) - formLeft (n y) (sliceField e.isFrame y v)) = 0

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {n u f f' : N → ℍ[ℝ]} {d : ℍ[ℝ]}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {g a b : G}
  {Z : Type*} [Group Z] [MulAction Z N] {q' : Z → ℍ[ℝ]} {z : Z}
  {L L' : FormSpace →L[ℝ] FormSpace} {p p' : ℍ[ℝ]} {s t r r' c : ℝ}
  (ht : IsTwist e.toFun q) (hz : IsTwist e.toFun q')

/-- The actions of two groups which commute. -/
theorem translateMap_comm_of_smul (hgz : ∀ y : N, g • z • y = z • g • y)
    (hL : ∀ v, L (L' v) = L' (L v)) (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    translateMap ht L g (translateMap hz L' z v) =
      translateMap hz L' z (translateMap ht L g v) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateMap ht (L := L) (g := g) (translateMap hz L' z v),
    (ht.measurePreserving g).quasiMeasurePreserving.ae (coeFn_translateMap hz (L := L') (g := z) v),
    coeFn_translateMap hz (L := L') (g := z) (translateMap ht L g v),
    (hz.measurePreserving z).quasiMeasurePreserving.ae (coeFn_translateMap ht (L := L) (g := g) v)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, hgz, hL]

/-- The square of half a turn. -/
theorem translateMap_half (hza : ∀ y : N, z • z • y = a • y) (hL : ∀ v, L (L v) = c • v)
    (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    translateMap hz L z (translateMap hz L z v) = c • translateMap ht (.id ℝ _) a v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateMap hz (L := L) (g := z) (translateMap hz L z v),
    (hz.measurePreserving z).quasiMeasurePreserving.ae (coeFn_translateMap hz (L := L) (g := z) v),
    Lp.coeFn_smul c (translateMap ht (.id ℝ _) a v),
    coeFn_translateMap ht (L := .id ℝ _) (g := a) v] with x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, h4, hza, hL]
  rfl

/-- Maps which commute with the involutions preserve the common eigenspaces. -/
theorem valuePart_groupPart_map {W : Type*} [FunLike W (Lp FormSpace 2 (frameVolume e.toFun))
      (Lp FormSpace 2 (frameVolume e.toFun))]
    [LinearMapClass W ℝ (Lp FormSpace 2 (frameVolume e.toFun))
      (Lp FormSpace 2 (frameVolume e.toFun))] (w : W)
    (hp : ∀ p v, translateMap ht (turnValues p) 1 (w v) = w (translateMap ht (turnValues p) 1 v))
    (hg : ∀ g v, translateMap ht (.id ℝ _) g (w v) = w (translateMap ht (.id ℝ _) g v))
    (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    (valuePart ht p p' s t ∘L groupPart ht a b r r') (w v) =
      w ((valuePart ht p p' s t ∘L groupPart ht a b r r') v) := by
  simp only [ContinuousLinearMap.comp_apply, valuePart, groupPart, signPart_map w (hp p),
    signPart_map w (hp p'), signPart_map w (hg a), signPart_map w (hg b)]

/-- The common eigenspaces are in those of the group. -/
theorem translateMap_groupPart (hf : IsOddPair a b f f') (hr : r * r = 1)
    (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    translateMap ht (.id ℝ _) a (groupPart ht a b r r' v) = r • groupPart ht a b r r' v := by
  have h1 := isValueInvolution_id.isInvolution ht hf.mul_self_left
  rw [groupPart, ContinuousLinearMap.comp_apply, ← signPart_map (translateMap ht (.id ℝ _) a)
    (translateMap_comm ht rfl hf.comm), h1.apply_signPart hr, map_smul]

variable [T2Space N]

/-- **The flow on a common eigenspace is even** for a symmetry whose square is half a turn. -/
theorem even_boundedFlow_part (hf : IsOddPair a b f f') (hp : p * p = -1) (hp' : p' * p' = -1)
    (hpp' : p' * p = -(p * p')) (hs : s * s = 1) (ht1 : t * t = 1) (hr : r * r = 1)
    (hr' : r' * r' = 1) (hc : c * r = -1)
    {K K' R : Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] Lp FormSpace 2 (frameVolume e.toFun)}
    (hK : K ∈ symmOps _) (hK' : K' ∈ symmOps _)
    (hPK : ∀ v, (valuePart ht p p' s t ∘L groupPart ht a b r r') (K v) =
      K ((valuePart ht p p' s t ∘L groupPart ht a b r r') v))
    (hPK' : ∀ v, (valuePart ht p p' s t ∘L groupPart ht a b r r') (K' v) =
      K' ((valuePart ht p p' s t ∘L groupPart ht a b r r') v))
    (hPR : ∀ v, (valuePart ht p p' s t ∘L groupPart ht a b r r') (R v) =
      R ((valuePart ht p p' s t ∘L groupPart ht a b r r') v))
    (hR : ∀ v, R (R v) = c • translateMap ht (.id ℝ _) a v)
    (hRK : ∀ J, ∃ J', jetValue e.isFrame FormSpace J' = R (jetValue e.isFrame FormSpace J) ∧
      diracL e.isFrame sliceSymbol _ isFrameChange_one J' +
        K (jetValue e.isFrame FormSpace J') =
          R (diracL e.isFrame sliceSymbol _ isFrameChange_one J +
            K (jetValue e.isFrame FormSpace J)))
    (hRK' : ∀ J, ∃ J', jetValue e.isFrame FormSpace J' = R (jetValue e.isFrame FormSpace J) ∧
      diracL e.isFrame sliceSymbol _ isFrameChange_one J' +
        K' (jetValue e.isFrame FormSpace J') =
          R (diracL e.isFrame sliceSymbol _ isFrameChange_one J +
            K' (jetValue e.isFrame FormSpace J))) :
    Even (boundedFlow (jetValue e.isFrame FormSpace)
      (diracL e.isFrame sliceSymbol _ isFrameChange_one)
        ((valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L K)
          ((valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L K')) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) e.isFrame
  have hcc : c * c = 1 := by
    have h1 : c * c * (r * r) = 1 := by
      rw [mul_mul_mul_comm, hc]
      norm_num
    rwa [hr, mul_one] at h1
  refine ((reduces_valuePart ht hp hp' hpp' hs ht1).comp (reduces_groupPart ht hf hr hr')
    (valuePart_groupPart ht)).even_boundedFlow (compactResolvent_diracL isCliffordSystem_sliceSymbol
      e.isFrame isFrameChange_one) hK hK' hPK hPK' R (fun v => ?_) hPR (fun v => ?_) hRK hRK'
  · rw [hR, hR, map_smul, smul_smul, hcc, one_smul]
    exact (isValueInvolution_id.isInvolution ht hf.mul_self_left).apply_apply v
  · rw [hR, ContinuousLinearMap.comp_apply, valuePart_groupPart, translateMap_groupPart ht hf hr,
      smul_smul, hc, neg_one_smul]

section Field

variable (e)

/-- Multiplication by the part of order zero of the operator on the slices. -/
def sliceMul : Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] Lp FormSpace 2 (frameVolume e.toFun) :=
  fieldMulL (frameVolume e.toFun) (sliceField e.isFrame) (memLp_top_sliceField e.isFrame)

omit [T2Space N] in
theorem coeFn_sliceMul (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    sliceMul e v =ᵐ[frameVolume e.toFun] fun x => sliceField e.isFrame x (v x) :=
  coeFn_fieldMulL _ v

theorem sliceMul_mem_symmOps : sliceMul e ∈ symmOps _ := fun v w => by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sliceMul e v, coeFn_sliceMul e w] with x h1 h2
  rw [h1, h2, inner_sliceField]

variable {e}

omit [MeasurableSpace N] [BorelSpace N] in
/-- The part of order zero has real coefficients. -/
theorem sliceField_componentMap (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (y : N) (v : FormSpace) :
    sliceField e.isFrame y (componentMap L v) = componentMap L (sliceField e.isFrame y v) := by
  have h : ∀ w, componentMap L w = mapForm L w := fun w => by ext i : 1; simp
  have h1 := sliceField_mapForm e.isFrame L y v
  have h2 : halfField e.isFrame sliceSymbol y (componentMap L v) =
      componentMap L (halfField e.isFrame sliceSymbol y v) := by
    simp [halfField, sliceSymbol_componentMap]
  rw [_root_.add_apply, _root_.add_apply, ← h, ← h, h2, map_add] at h1
  exact add_left_cancel h1

omit [MeasurableSpace N] [BorelSpace N] in
theorem sliceField_smul (ht : IsTwist e.toFun q) (g : G) (y : N) :
    sliceField e.isFrame (g • y) = sliceField e.isFrame y := by
  have ht1 : IsTwist e.toFun (1 : G → ℍ[ℝ]) :=
    { ht with
      norm_eq_one := fun _ => norm_one
      mul := fun _ _ => Or.inl (one_mul _).symm }
  have h1 : ∀ v, twistForm (1 : G → ℍ[ℝ]) g v = v := fun v => by
    ext i : 1
    simp [twistForm_apply]
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 := (isTwistedField_sliceField ht1 e.isFrame).smul g y v
  rwa [h1, h1] at h2

theorem translateMap_sliceMul
    (h : ∀ y v, L (sliceField e.isFrame y v) = sliceField e.isFrame y (L v))
    (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    translateMap ht L g (sliceMul e v) = sliceMul e (translateMap ht L g v) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateMap ht (L := L) (g := g) (sliceMul e v),
    (ht.measurePreserving g).quasiMeasurePreserving.ae (coeFn_sliceMul e v),
    coeFn_sliceMul e (translateMap ht L g v), coeFn_translateMap ht (L := L) (g := g) v]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, sliceField_smul ht, h]

end Field

omit [T2Space N] in
/-- Constant maps of the values and the group commute with the operator. -/
theorem exists_diracL_translateMap (hL : ∀ k v, sliceSymbol k (L v) = L (sliceSymbol k v))
    {K : Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] Lp FormSpace 2 (frameVolume e.toFun)}
    (hK : ∀ v, K (translateMap hz L z v) = translateMap hz L z (K v))
    (J : ↥(frameSobolevJets FormSpace e.isFrame)) :
    ∃ J', jetValue e.isFrame FormSpace J' = translateMap hz L z (jetValue e.isFrame FormSpace J) ∧
      diracL e.isFrame sliceSymbol _ isFrameChange_one J' + K (jetValue e.isFrame FormSpace J') =
        translateMap hz L z (diracL e.isFrame sliceSymbol _ isFrameChange_one J +
          K (jetValue e.isFrame FormSpace J)) := by
  obtain ⟨J', h1, h2⟩ := exists_diracL_groupMap hz (r := fun _ => L) (he := e.isFrame)
    (σ := sliceSymbol) (fun k _ v => hL k v) z J
  exact ⟨J', h1, by rw [map_add, ← hK, h2, h1]; rfl⟩

omit [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N] in
/-- The term of a left multiplication of the form part at a point. -/
theorem gaugeTermAt_formLeft (hn : n ∈ InstantonFloer.Closed.gaugeGroup N) (x : N)
    (v : FormSpace) :
    formLeft (n x) (gaugeTermAt sliceSymbol e.toFun (fun _ => 1) (fun y => formLeft (n y))
      (fun y => formLeft (star (n y))) x v) =
        ∑ l, sliceSymbol l (formLeft (frameDeriv e.toFun l n x) v) := by
  have h1 : ∀ l, frameDeriv e.toFun l (fun y => formLeft (n y)) x =
      formLeft (frameDeriv e.toFun l n x) := fun l =>
    frameDeriv_clm_apply (W := FormSpace →L[ℝ] FormSpace) e.toFun l
      isBoundedLinearMap_formLeft.toContinuousLinearMap
      (hn.1.mdifferentiableAt (x := x) (by simp))
  rw [gaugeTermAt, ContinuousLinearMap.comp_apply, (isGaugeField_formLeft hn).apply_inv,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single b (fun a _ hab => ?_) fun h =>
    (h (Finset.mem_univ b)).elim, _root_.smul_apply, Matrix.one_apply_eq, one_smul,
    ContinuousLinearMap.comp_apply, h1]
  rw [_root_.smul_apply, Matrix.one_apply_ne hab, zero_smul]

namespace IsHalfTurn

variable (h : IsHalfTurn e a z n u d)
include h

omit [T2Space N] in
/-- Left multiplication by the parallel function commutes with the operator on the slices. -/
theorem gaugeIsometry_gaugeTerm_add (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    gaugeIsometry e.isFrame (isGaugeField_formLeft h.left_mem)
        (gaugeTerm e.isFrame isFrameChange_one (isGaugeField_formLeft h.left_mem) v) +
      sliceMul e (gaugeIsometry e.isFrame (isGaugeField_formLeft h.left_mem) v) =
        gaugeIsometry e.isFrame (isGaugeField_formLeft h.left_mem) (sliceMul e v) := by
  have hn := isGaugeField_formLeft h.left_mem
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (gaugeIsometry e.isFrame hn (gaugeTerm e.isFrame isFrameChange_one hn
      v)) (sliceMul e (gaugeIsometry e.isFrame hn v)),
    coeFn_gaugeIsometry e.isFrame hn (gaugeTerm e.isFrame isFrameChange_one hn v),
    coeFn_gaugeTerm e.isFrame isFrameChange_one hn v,
    coeFn_sliceMul e (gaugeIsometry e.isFrame hn v), coeFn_gaugeIsometry e.isFrame hn v,
    coeFn_gaugeIsometry e.isFrame hn (sliceMul e v), coeFn_sliceMul e v] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, h3, h4, h5, h6, h7, gaugeTermAt_formLeft h.left_mem, ← sub_eq_zero,
    ← h.parallel x]
  exact add_sub_assoc _ _ _

/-- **Half a turn and left multiplication** commute with the operator on the slices. -/
theorem exists_diracL (δ : ℝ) (J : ↥(frameSobolevJets FormSpace e.isFrame)) :
    ∃ J', jetValue e.isFrame FormSpace J' = gaugeIsometry e.isFrame
        (isGaugeField_formLeft h.left_mem) (translateMap hz (.id ℝ _) z
          (jetValue e.isFrame FormSpace J)) ∧
      diracL e.isFrame sliceSymbol _ isFrameChange_one J' +
        (sliceMul e + δ • .id ℝ _) (jetValue e.isFrame FormSpace J') =
          gaugeIsometry e.isFrame (isGaugeField_formLeft h.left_mem) (translateMap hz (.id ℝ _) z
            (diracL e.isFrame sliceSymbol _ isFrameChange_one J +
              (sliceMul e + δ • .id ℝ _) (jetValue e.isFrame FormSpace J))) := by
  obtain ⟨J₁, h1, h2⟩ := exists_diracL_translateMap hz (L := .id ℝ _) (z := z) (fun _ _ => rfl)
    (fun v => (map_add_smul_id (translateMap_sliceMul hz fun _ _ => rfl) δ v).symm) J
  obtain ⟨J₂, h3, h4⟩ := exists_apply_of_intertwines (intertwines_fieldIsometry
    isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one (isGaugeField_formLeft h.left_mem))
      h.gaugeIsometry_gaugeTerm_add δ J₁
  exact ⟨J₂, h3.trans (congrArg _ h1), h4.trans (congrArg _ h2)⟩

omit [T2Space N] in
/-- It is conjugate to half a turn and a constant left multiplication. -/
theorem gaugeIsometry_star (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    gaugeIsometry e.isFrame (isGaugeField_formLeft (star_mem_gaugeGroup h.mem))
      (gaugeIsometry e.isFrame (isGaugeField_formLeft h.left_mem)
        (translateMap hz (.id ℝ _) z v)) =
        translateMap hz (formLeft d) z
          (gaugeIsometry e.isFrame (isGaugeField_formLeft (star_mem_gaugeGroup h.mem)) v) := by
  have hn := isGaugeField_formLeft h.left_mem
  have hu := isGaugeField_formLeft (star_mem_gaugeGroup h.mem)
  refine Lp.ext ?_
  filter_upwards [coeFn_gaugeIsometry e.isFrame hu (gaugeIsometry e.isFrame hn
      (translateMap hz (.id ℝ _) z v)), coeFn_gaugeIsometry e.isFrame hn
      (translateMap hz (.id ℝ _) z v), coeFn_translateMap hz (L := .id ℝ _) (g := z) v,
    coeFn_translateMap hz (L := formLeft d) (g := z) (gaugeIsometry e.isFrame hu v),
    (hz.measurePreserving z).quasiMeasurePreserving.ae (coeFn_gaugeIsometry e.isFrame hu v)]
    with x h1 h2 h3 h4 h5
  have h6 : star (u x) * n x = d * star (u (z • x)) := by
    have h7 := congrArg (fun w => star (u x) * w * star (u (z • x))) (h.mul_smul x)
    simp only [mul_assoc, mul_star_of_mem_gaugeGroup h.mem, mul_one] at h7
    rwa [← mul_assoc (star (u x)) (u x), star_mul_of_mem_gaugeGroup h.mem, one_mul] at h7
  rw [h1, h2, h3, h4, h5, formLeft_formLeft, formLeft_formLeft, h6]
  rfl

omit [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N] in
theorem formLeft_formLeft_self (v : FormSpace) : formLeft d (formLeft d v) = (-1 : ℝ) • v := by
  rw [formLeft_formLeft, h.mul_self, isBoundedLinearMap_formLeft.toIsLinearMap.map_neg,
    _root_.neg_apply, formLeft_one, neg_one_smul]

end IsHalfTurn

end FurtherProofs.PropertyP
