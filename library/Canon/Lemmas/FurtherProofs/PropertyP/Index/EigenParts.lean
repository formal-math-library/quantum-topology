/-
Projections of square integrable forms onto common eigenspaces of involutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.InvolutionFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Index.QuaternionPair
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TwistedFlow

/-!
# Common eigenspaces of the group and of conjugations of the values

On a closed framed three-manifold with an action of a Klein four-group the square integrable forms
are the direct sum of sixteen parts: the common eigenspaces of two generators of the group and of
the conjugations by two anticommuting quaternions.  For a twist with values in the products of the
two quaternions the twisted forms with imaginary values are the sum of three of them.

## Main definitions

* `FurtherProofs.PropertyP.translateMap ht L g`: the action of an element of the group and a
  constant map of the values.
* `FurtherProofs.PropertyP.turnValues p`: the conjugation of the values.
* `FurtherProofs.PropertyP.groupPart`, `FurtherProofs.PropertyP.valuePart`: the projections.

## Main results

* `FurtherProofs.PropertyP.exists_starProjection_eq_sum`: the projection onto twisted forms.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed InstantonFloer.Closed
open SeibergWitten (jetValue)

section Values

variable {L : FormSpace →L[ℝ] FormSpace} {p p' : ℍ[ℝ]}

/-- Involutions of the values which commute with the symbol. -/
structure IsValueInvolution (L : FormSpace →L[ℝ] FormSpace) : Prop where
  comp_self : L ∘L L = .id ℝ _
  norm_map (v : FormSpace) : ‖L v‖ = ‖v‖
  comm (k : Fin 3) (v : FormSpace) : sliceSymbol k (L v) = L (sliceSymbol k v)

theorem isValueInvolution_id : IsValueInvolution (.id ℝ FormSpace) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The conjugation of the values by an imaginary quaternion of norm one. -/
def turnValues (p : ℍ[ℝ]) : FormSpace →L[ℝ] FormSpace :=
  componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] p (-p))

theorem turnValues_apply (p : ℍ[ℝ]) (v : FormSpace) (i : Fin 4) :
    turnValues p v i = -(p * v i * p) := by
  simp [turnValues]

theorem isValueInvolution_turnValues (hp : p * p = -1) : IsValueInvolution (turnValues p) where
  comp_self := by
    ext v i : 2
    simp only [ContinuousLinearMap.comp_apply, turnValues_apply, mul_neg, neg_mul, neg_neg]
    rw [← mul_assoc p, ← mul_assoc p, hp, mul_assoc, hp]
    simp
  norm_map v := by
    have h1 : ‖p‖ = 1 := by
      have h2 : ‖p‖ * ‖p‖ = 1 := by rw [← norm_mul, hp, norm_neg, norm_one]
      nlinarith [norm_nonneg p]
    exact norm_componentMap (fun w => by simp [h1]) v
  comm k v := sliceSymbol_componentMap _ k v

theorem turnValues_comm (hpp' : p' * p = -(p * p')) :
    turnValues p' ∘L turnValues p = turnValues p ∘L turnValues p' := by
  ext v i : 2
  have h1 : p * (p' * v i * p') * p = p * p' * v i * (p' * p) := by simp only [mul_assoc]
  have h2 : p' * (p * v i * p) * p' = p' * p * v i * (p * p') := by simp only [mul_assoc]
  simp only [ContinuousLinearMap.comp_apply, turnValues_apply, mul_neg, neg_mul, neg_neg]
  rw [h1, h2, hpp']
  simp only [mul_neg, neg_mul]

theorem re_turnValues (hp : p * p = -1) (v : FormSpace) (i : Fin 4) :
    (turnValues p v i).re = (v i).re := by
  rw [turnValues_apply, Quaternion.re_neg, re_mul_comm, ← mul_assoc, hp, neg_one_mul,
    Quaternion.re_neg, neg_neg]

/-- The values which the conjugation preserves. -/
theorem commute_of_turnValues {v : FormSpace} (hp : p * p = -1) (h : turnValues p v = v)
    (i : Fin 4) : v i * p = p * v i := by
  have h1 := congrArg (fun v : FormSpace => p * v i) h
  simp only [turnValues_apply, mul_neg, ← mul_assoc, hp, neg_mul, one_mul, neg_neg] at h1
  exact h1

/-- The product of the signs of a twist on the three eigenspaces of imaginary values. -/
theorem sign_mul_sign {G : Type*} {q : G → ℍ[ℝ]} {g : G} (hp : p * p = -1) (hp' : p' * p' = -1)
    (hpp' : p' * p = -(p * p')) (hg : q g ≠ 0) {r : Fin 3 → ℝ}
    (h : ∀ i (v : FormSpace), turnValues p v = (![1, -1, -1] : Fin 3 → ℝ) i • v →
      turnValues p' v = (![-1, 1, -1] : Fin 3 → ℝ) i • v → twistForm q g v = r i • v) :
    r 0 * r 1 = r 2 := by
  have h1 : ∀ z : ℍ[ℝ], ∀ i, -(p * z * p) = (![1, -1, -1] : Fin 3 → ℝ) i • z →
      -(p' * z * p') = (![-1, 1, -1] : Fin 3 → ℝ) i • z → q g * z * (q g)⁻¹ = r i • z :=
    fun z i h1 h2 => by
      have h3 : ∀ {y : ℍ[ℝ]} {c : ℝ}, -(y * z * y) = c • z →
          turnValues y (WithLp.toLp 2 fun _ => z) = c • WithLp.toLp 2 fun _ => z := fun h => by
        ext k : 1
        rw [turnValues_apply]
        exact h
      have h4 := congrArg (fun v : FormSpace => v 0) (h i _ (h3 h1) (h3 h2))
      rwa [twistForm_apply] at h4
  have e0 := h1 p 0 (by simp [hp]) (by simp [mul_assoc, hpp', hp'])
  have e1 := h1 p' 1 (by rw [mul_assoc, hpp', mul_neg, ← mul_assoc, hp]; simp)
    (by simp [hp'])
  have e2 := h1 (p * p') 2 (by simp [hpp', ← mul_assoc p p, hp])
    (by simp [mul_assoc, hpp', hp'])
  have h2 : p * p' ≠ 0 := fun h => by
    have h3 : p * p' * (p * p') = -1 := by
      rw [mul_assoc, ← mul_assoc p', hpp', neg_mul, mul_neg, mul_assoc, hp', ← mul_assoc, hp]
      simp
    simp [h] at h3
  have h3 : q g * (p * p') * (q g)⁻¹ = q g * p * (q g)⁻¹ * (q g * p' * (q g)⁻¹) := by
    simp only [mul_assoc, inv_mul_cancel_left₀ hg]
  rw [e2, e0, e1, smul_mul_smul_comm] at h3
  exact (smul_left_injective ℝ h2 h3).symm

/-- A twist acts on the eigenspaces by signs. -/
theorem exists_sign_twistForm {G : Type*} {q : G → ℍ[ℝ]} {g : G} (hp : p * p = -1)
    (hp' : p' * p' = -1) {c : ℍ[ℝ]} (hc : c ∈ ({1, p, p', p * p'} : Set ℍ[ℝ]))
    (hq : q g = c ∨ q g = -c) {s t : ℝ} (hs : s * s = 1) (ht : t * t = 1) :
    ∃ r : ℝ, r * r = 1 ∧ ∀ v : FormSpace, turnValues p v = s • v → turnValues p' v = t • v →
      twistForm q g v = r • v := by
  have hinv : ∀ {z : ℍ[ℝ]}, z * z = -1 → z⁻¹ = -z := fun {z} hz =>
    inv_eq_of_mul_eq_one_right (by rw [mul_neg, hz, neg_neg])
  have h1 : ∀ v : FormSpace, ∀ i, twistForm q g v i = c * v i * c⁻¹ := fun v i => by
    rw [twistForm_apply]
    rcases hq with h | h <;> simp [h, inv_neg]
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨1, one_mul 1, fun v _ _ => by ext i : 1; simp [h1]⟩
  · refine ⟨s, hs, fun v hv _ => ?_⟩
    rw [← hv]
    ext i : 1
    rw [h1, turnValues_apply, hinv hp, mul_neg]
  · refine ⟨t, ht, fun v _ hv => ?_⟩
    rw [← hv]
    ext i : 1
    rw [h1, turnValues_apply, hinv hp', mul_neg]
  · refine ⟨s * t, by linear_combination t * t * hs + ht, fun v hv hv' => ?_⟩
    rw [mul_comm, mul_smul, ← hv, ← map_smul, ← hv']
    ext i : 1
    rw [h1, turnValues_apply, turnValues_apply, mul_inv_rev, hinv hp, hinv hp']
    simp only [mul_assoc, mul_neg, neg_mul, neg_neg]

end Values

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {g h a b : G}
  {L L' : FormSpace →L[ℝ] FormSpace} {p p' : ℍ[ℝ]} {s t r r' : ℝ}
  (ht : IsTwist e.toFun q)

/-- An element of the group and a constant map of the values act on the square integrable forms. -/
def translateMap (L : FormSpace →L[ℝ] FormSpace) (g : G) :
    Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] Lp FormSpace 2 (frameVolume e.toFun) :=
  groupMap ht (fun _ => L) g

theorem coeFn_translateMap (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    translateMap ht L g v =ᵐ[frameVolume e.toFun] fun x => L (v (g • x)) :=
  coeFn_groupMap ht _ g v

theorem translateMap_translateMap (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    translateMap ht L g (translateMap ht L' h v) = translateMap ht (L ∘L L') (h * g) v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateMap ht (L := L) (g := g) (translateMap ht L' h v),
    (ht.measurePreserving g).quasiMeasurePreserving.ae (coeFn_translateMap ht (L := L') (g := h) v),
    coeFn_translateMap ht (L := L ∘L L') (g := h * g) v] with x h1 h2 h3
  rw [h1, h2, h3, smul_smul]
  rfl

theorem translateMap_comm (h1 : L ∘L L' = L' ∘L L) (h2 : h * g = g * h)
    (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    translateMap ht L g (translateMap ht L' h v) =
      translateMap ht L' h (translateMap ht L g v) := by
  rw [translateMap_translateMap, translateMap_translateMap, h1, h2]

/-- The action of the group commutes with constant maps of the values. -/
theorem translateMap_id_comm (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    translateMap ht (.id ℝ _) g (translateMap ht L 1 v) =
      translateMap ht L 1 (translateMap ht (.id ℝ _) g v) :=
  translateMap_comm ht ((ContinuousLinearMap.id_comp _).trans (ContinuousLinearMap.comp_id _).symm)
    ((one_mul g).trans (mul_one g).symm) v

/-- The involutions commute with the operator of Dirac type. -/
theorem IsValueInvolution.isInvolution (hL : IsValueInvolution L) (hg : g * g = 1) :
    IsInvolution (jetValue e.isFrame FormSpace) (diracL e.isFrame sliceSymbol _ isFrameChange_one)
      (translateMap ht L g) := by
  have h1 : ∀ v, translateMap ht L g (translateMap ht L g v) = v := fun v => by
    rw [translateMap_translateMap, hL.comp_self, hg]
    refine Lp.ext ?_
    filter_upwards [coeFn_translateMap ht (L := .id ℝ _) (g := 1) v] with x h1
    rw [h1, one_smul]
    rfl
  have h2 : ∀ v, ‖translateMap ht L g v‖ = ‖v‖ := fun v => by
    refine Eq.trans ?_ (Lp.norm_compMeasurePreserving v (ht.measurePreserving g))
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
    filter_upwards [coeFn_translateMap ht (L := L) (g := g) v,
      Lp.coeFn_compMeasurePreserving v (ht.measurePreserving g)] with x h2 h3
    rw [h2, h3, hL.norm_map]
    rfl
  refine ⟨h1, fun v w => ?_, exists_diracL_groupMap ht (fun k _ v => hL.comm k v) g⟩
  have h3 := (LinearIsometry.mk (translateMap ht L g).toLinearMap h2).inner_map_map v
    (translateMap ht L g w)
  rw [← h3]
  show _ = ⟪translateMap ht L g v, translateMap ht L g (translateMap ht L g w)⟫
  rw [h1]

/-- The projection onto the forms which `a` and `b` preserve up to the signs `r` and `r'`. -/
def groupPart (a b : G) (r r' : ℝ) :
    Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] Lp FormSpace 2 (frameVolume e.toFun) :=
  signPart r' (translateMap ht (.id ℝ _) b) ∘L signPart r (translateMap ht (.id ℝ _) a)

/-- The projection onto the forms which the conjugations of the values preserve up to the signs `s`
and `t`. -/
def valuePart (p p' : ℍ[ℝ]) (s t : ℝ) :
    Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] Lp FormSpace 2 (frameVolume e.toFun) :=
  signPart t (translateMap ht (turnValues p') 1) ∘L signPart s (translateMap ht (turnValues p) 1)

theorem groupPart_translateMap (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    groupPart ht a b r r' (translateMap ht L 1 v) =
      translateMap ht L 1 (groupPart ht a b r r' v) := by
  rw [groupPart, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    signPart_map (translateMap ht L 1) (translateMap_id_comm ht),
    signPart_map (translateMap ht L 1) (translateMap_id_comm ht)]

theorem valuePart_groupPart (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    valuePart ht p p' s t (groupPart ht a b r r' v) =
      groupPart ht a b r r' (valuePart ht p p' s t v) := by
  rw [valuePart, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    signPart_map (groupPart ht a b r r') fun v => (groupPart_translateMap ht v).symm,
    signPart_map (groupPart ht a b r r') fun v => (groupPart_translateMap ht v).symm]

theorem reduces_groupPart {f f' : N → ℍ[ℝ]} (hf : IsOddPair a b f f') (hr : r * r = 1)
    (hr' : r' * r' = 1) : Reduces (jetValue e.isFrame FormSpace)
      (diracL e.isFrame sliceSymbol _ isFrameChange_one) (groupPart ht a b r r') :=
  ((isValueInvolution_id.isInvolution ht hf.mul_self_right).reduces hr').comp
    ((isValueInvolution_id.isInvolution ht hf.mul_self_left).reduces hr) (signPart_map _
      fun v => (signPart_map _ (translateMap_comm ht rfl hf.comm.symm) v).symm)

variable (hp : p * p = -1) (hp' : p' * p' = -1) (hpp' : p' * p = -(p * p'))
include hp hp' hpp'

theorem reduces_valuePart (hs : s * s = 1) (ht1 : t * t = 1) :
    Reduces (jetValue e.isFrame FormSpace) (diracL e.isFrame sliceSymbol _ isFrameChange_one)
      (valuePart ht p p' s t) :=
  (((isValueInvolution_turnValues hp').isInvolution ht (mul_one 1)).reduces ht1).comp
    (((isValueInvolution_turnValues hp).isInvolution ht (mul_one 1)).reduces hs) (signPart_map _
      fun v => (signPart_map _ (translateMap_comm ht (turnValues_comm hpp').symm rfl) v).symm)

/-- The parts are in the eigenspaces. -/
theorem translateMap_valuePart (hs : s * s = 1) (ht1 : t * t = 1)
    (w : Lp FormSpace 2 (frameVolume e.toFun)) :
    translateMap ht (turnValues p) 1 (valuePart ht p p' s t w) = s • valuePart ht p p' s t w ∧
      translateMap ht (turnValues p') 1 (valuePart ht p p' s t w) =
        t • valuePart ht p p' s t w := by
  have hC := (isValueInvolution_turnValues hp).isInvolution ht (mul_one 1)
  have hD := (isValueInvolution_turnValues hp').isInvolution ht (mul_one 1)
  refine ⟨?_, hD.apply_signPart ht1 _⟩
  rw [valuePart, ContinuousLinearMap.comp_apply, ← signPart_map (translateMap ht (turnValues p) 1)
    (translateMap_comm ht (turnValues_comm hpp') rfl), hC.apply_signPart hs, map_smul]

omit hp hp' hpp' in
/-- Different eigenspaces are orthogonal. -/
theorem valuePart_eq_zero {s' t' : ℝ} {y : Lp FormSpace 2 (frameVolume e.toFun)}
    (hy : translateMap ht (turnValues p) 1 y = s' • y)
    (hy' : translateMap ht (turnValues p') 1 y = t' • y) (h : s * s' = -1 ∨ t * t' = -1) :
    valuePart ht p p' s t y = 0 := by
  have h1 : valuePart ht p p' s t y =
      ((1 / 2 * (1 + s * s')) * (1 / 2 * (1 + t * t'))) • y := by
    simp only [valuePart, ContinuousLinearMap.comp_apply, signPart_apply, map_smul, map_add, hy,
      hy']
    module
  rw [h1]
  rcases h with h | h <;> simp [h]

omit hp hp' hpp' in
/-- The forms with imaginary and with real values. -/
theorem sum_valuePart (w : Lp FormSpace 2 (frameVolume e.toFun)) :
    valuePart ht p p' 1 (-1) w + valuePart ht p p' (-1) 1 w + valuePart ht p p' (-1) (-1) w =
      w - valuePart ht p p' 1 1 w := by
  simp only [valuePart, ContinuousLinearMap.comp_apply, signPart_apply, map_smul, map_add]
  module

/-- The part with the signs `1` and `1` is the real part. -/
theorem coeFn_valuePart_one (w : Lp FormSpace 2 (frameVolume e.toFun)) :
    ∀ᵐ x ∂frameVolume e.toFun, ∀ i, valuePart ht p p' 1 1 w x i = (w x i).re := by
  have h1 : ∀ {z : ℍ[ℝ]}, z * z = -1 → ∀ y : Lp FormSpace 2 (frameVolume e.toFun),
      ∀ᵐ x ∂frameVolume e.toFun, ∀ i,
        (signPart 1 (translateMap ht (turnValues z) 1) y x i).re = (y x i).re := fun {z} hz y => by
    have h : signPart 1 (translateMap ht (turnValues z) 1) y =
        (1 / 2 : ℝ) • (y + translateMap ht (turnValues z) 1 y) := by
      rw [signPart_apply, one_smul]
    rw [h]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (y + translateMap ht (turnValues z) 1 y),
      Lp.coeFn_add y (translateMap ht (turnValues z) 1 y),
      coeFn_translateMap ht (L := turnValues z) (g := 1) y] with x a1 a2 a3 i
    have h2 := re_turnValues hz (y x) i
    rw [a1, Pi.smul_apply, a2, Pi.add_apply, a3, one_smul, PiLp.smul_apply, PiLp.add_apply,
      Quaternion.re_smul, Quaternion.re_add, h2, smul_eq_mul]
    ring
  have h2 : ∀ {z : ℍ[ℝ]} {y : Lp FormSpace 2 (frameVolume e.toFun)},
      translateMap ht (turnValues z) 1 y = (1 : ℝ) • y →
        ∀ᵐ x ∂frameVolume e.toFun, turnValues z (y x) = y x := fun {z y} h => by
    filter_upwards [coeFn_translateMap ht (L := turnValues z) (g := 1) y] with x h1
    rw [h, one_smul, one_smul] at h1
    exact h1.symm
  obtain ⟨h3, h4⟩ := translateMap_valuePart ht hp hp' hpp' (one_mul (1 : ℝ)) (one_mul (1 : ℝ)) w
  filter_upwards [h2 h3, h2 h4, h1 hp w, h1 hp' (signPart 1 (translateMap ht (turnValues p) 1) w)]
    with x a1 a2 a3 a4 i
  have h5 := eq_re_of_commute hp hp' hpp' (commute_of_turnValues hp a1 i)
    (commute_of_turnValues hp' a2 i)
  exact h5.trans (congrArg _ ((a4 i).trans (a3 i)))

omit hp hp' hpp' in
/-- On the eigenspaces of the values the twisted action is the action up to a sign. -/
theorem groupHalf_eq_signPart (hr : ∀ v : FormSpace,
      turnValues p v = s • v → turnValues p' v = t • v → twistForm q g⁻¹ v = r • v)
    {y : Lp FormSpace 2 (frameVolume e.toFun)} (hy : translateMap ht (turnValues p) 1 y = s • y)
    (hy' : translateMap ht (turnValues p') 1 y = t • y) :
    groupHalf ht (twistForm q) g y = signPart r (translateMap ht (.id ℝ _) g) y := by
  have h1 : ∀ {z : ℍ[ℝ]} {s : ℝ}, translateMap ht (turnValues z) 1 y = s • y →
      ∀ᵐ x ∂frameVolume e.toFun, turnValues z (y x) = s • y x := fun {z s} h => by
    filter_upwards [coeFn_translateMap ht (L := turnValues z) (g := 1) y,
      Lp.coeFn_smul s y] with x h1 h2
    rw [h, h2, one_smul] at h1
    exact h1.symm
  have h2 : groupMap ht (twistForm q) g y = r • translateMap ht (.id ℝ _) g y := by
    refine Lp.ext ?_
    have hqm := (ht.measurePreserving g).quasiMeasurePreserving
    filter_upwards [coeFn_groupMap ht (twistForm q) g y, hqm.ae (h1 hy), hqm.ae (h1 hy'),
      Lp.coeFn_smul r (translateMap ht (.id ℝ _) g y),
      coeFn_translateMap ht (L := .id ℝ _) (g := g) y] with x a1 a2 a3 a4 a5
    rw [a1, hr _ a2 a3, a4, Pi.smul_apply, a5]
    rfl
  rw [groupHalf_apply, signPart_apply, h2]

/-- The twisted parts of forms in an eigenspace of the values. -/
theorem groupHalf_valuePart (hs : s * s = 1) (ht1 : t * t = 1)
    (hr : ∀ v : FormSpace, turnValues p v = s • v → turnValues p' v = t • v →
      twistForm q a⁻¹ v = r • v)
    (hr' : ∀ v : FormSpace, turnValues p v = s • v → turnValues p' v = t • v →
      twistForm q b⁻¹ v = r' • v) (w : Lp FormSpace 2 (frameVolume e.toFun)) :
    groupHalf ht (twistForm q) b (groupHalf ht (twistForm q) a (valuePart ht p p' s t w)) =
      groupPart ht a b r r' (valuePart ht p p' s t w) := by
  have h := translateMap_valuePart ht hp hp' hpp' hs ht1
  have h1 : ∀ z, translateMap ht (turnValues z) 1 (signPart r (translateMap ht (.id ℝ _) a)
      (valuePart ht p p' s t w)) = signPart r (translateMap ht (.id ℝ _) a)
        (translateMap ht (turnValues z) 1 (valuePart ht p p' s t w)) := fun z =>
    (signPart_map (translateMap ht (turnValues z) 1) (translateMap_id_comm ht) _).symm
  rw [groupHalf_eq_signPart ht hr (h w).1 (h w).2, groupHalf_eq_signPart ht hr' (y := signPart r
    (translateMap ht (.id ℝ _) a) (valuePart ht p p' s t w)) (by rw [h1, (h w).1, map_smul])
      (by rw [h1, (h w).2, map_smul])]
  rfl

/-- The projection onto the twisted forms with imaginary values. -/
theorem starProjection_twistedLp_eq_groupHalf [Finite G] {f f' : N → ℍ[ℝ]}
    (hf : IsOddPair a b f f') (hr : IsIsometricAction (twistForm q) imaginaryForms)
    (w : Lp FormSpace 2 (frameVolume e.toFun)) :
    (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection w =
      groupHalf ht (twistForm q) b (groupHalf ht (twistForm q) a
        (w - valuePart ht p p' 1 1 w)) := by
  have h1 := coeFn_valuePart_one ht hp hp' hpp' w
  set z := valuePart ht p p' 1 1 w
  have h2 : (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection z =
      0 := by
    refine (Submodule.starProjection_apply_eq_zero_iff _).2
      ((Submodule.mem_orthogonal _ _).2 fun u ⟨u', h2, h3⟩ => ?_)
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [h1, h2] with x h4 h5
    rw [PiLp.inner_apply, h5]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h4, Quaternion.inner_def, Quaternion.star_coe, Quaternion.mul_coe_eq_smul,
      Quaternion.re_smul, h3.mem x i, smul_zero]
  rw [← starProjection_twistedLp_eq ht hr hf.mul_self_left hf.mul_self_right hf.comm hf.eq_or
    (f := w - z), map_sub, h2, sub_zero]
  filter_upwards [h1, Lp.coeFn_sub w z] with x h3 h4
  rw [h4, Pi.sub_apply]
  exact mem_imaginaryForms.2 fun i => by
    rw [PiLp.sub_apply, h3, Quaternion.re_sub, Quaternion.re_coe, sub_self]

include ht in
omit [CompactSpace N] [MeasurableSpace N] [BorelSpace N] hp hp' hpp' in
/-- The quaternions of a twist of a Klein four-group. -/
theorem exists_quaternion_pair_of_isTwist {f f' : N → ℍ[ℝ]} (hf : IsOddPair a b f f') :
    ∃ p p' : ℍ[ℝ], p * p = -1 ∧ p' * p' = -1 ∧ p' * p = -(p * p') ∧
      ∀ g, ∃ c ∈ ({1, p, p', p * p'} : Set ℍ[ℝ]), q g = c ∨ q g = -c := by
  have h1 : ∀ g : G, g * g = 1 := fun g => by
    rcases hf.eq_or g with rfl | rfl | rfl | rfl
    · exact one_mul 1
    · exact hf.mul_self_left
    · exact hf.mul_self_right
    · rw [mul_assoc, ← mul_assoc b, ← hf.comm, mul_assoc, hf.mul_self_right, mul_one,
        hf.mul_self_left]
  have h2 : q 1 = 1 ∨ q 1 = -1 := by
    have h3 := ht.mul 1 1
    have h4 := ht.ne_zero 1
    rw [one_mul] at h3
    rcases h3 with h3 | h3
    · exact .inl (mul_left_cancel₀ h4 (by rw [← h3, mul_one]))
    · exact .inr (mul_left_cancel₀ h4 (by rw [mul_neg_one, eq_neg_iff_add_eq_zero, add_comm,
        ← eq_neg_iff_add_eq_zero, ← h3]))
  refine exists_quaternion_pair (fun g => ?_) fun g h => ?_
  · have h3 := ht.mul g g
    rw [h1] at h3
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rw [h2] at h3
    · exact .inl h3.symm
    · exact .inr (neg_eq_iff_eq_neg.1 h3.symm)
    · exact .inr h3.symm
    · exact .inl (neg_injective h3.symm)
  · have hinv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_left (h1 g)
    have h3 : g * h = h * g := by rw [← hinv (g * h), mul_inv_rev, hinv, hinv]
    have h4 := ht.mul g h
    have h5 := ht.mul h g
    rw [h3] at h4
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rw [h4] at h5
    · exact .inl h5.symm
    · exact .inr (neg_eq_iff_eq_neg.2 h5).symm
    · exact .inr h5.symm
    · exact .inl (neg_injective h5.symm)

omit hp hp' hpp' in
/-- **The twisted forms with imaginary values** are the sum of three common eigenspaces.  The
product of the signs of `a` on them is one. -/
theorem exists_starProjection_eq_sum [Finite G] {f f' : N → ℍ[ℝ]} (hf : IsOddPair a b f f')
    (hr : IsIsometricAction (twistForm q) imaginaryForms) :
    ∃ (p p' : ℍ[ℝ]) (s t r r' : Fin 3 → ℝ), p * p = -1 ∧ p' * p' = -1 ∧ p' * p = -(p * p') ∧
      (∀ i, s i * s i = 1 ∧ t i * t i = 1 ∧ r i * r i = 1 ∧ r' i * r' i = 1) ∧
      (∀ i k, i ≠ k → s i * s k = -1 ∨ t i * t k = -1) ∧ r 0 * r 1 = r 2 ∧
      ∀ w, (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection w =
        ∑ i, groupPart ht a b (r i) (r' i) (valuePart ht p p' (s i) (t i) w) := by
  obtain ⟨p, p', hp, hp', hpp', hq⟩ := exists_quaternion_pair_of_isTwist ht hf
  have hs : ∀ i : Fin 3, (![1, -1, -1] : Fin 3 → ℝ) i * (![1, -1, -1] : Fin 3 → ℝ) i = 1 :=
    fun i => by fin_cases i <;> norm_num
  have ht1 : ∀ i : Fin 3, (![-1, 1, -1] : Fin 3 → ℝ) i * (![-1, 1, -1] : Fin 3 → ℝ) i = 1 :=
    fun i => by fin_cases i <;> norm_num
  have hst : ∀ i k : Fin 3, i ≠ k →
      (![1, -1, -1] : Fin 3 → ℝ) i * (![1, -1, -1] : Fin 3 → ℝ) k = -1 ∨
        (![-1, 1, -1] : Fin 3 → ℝ) i * (![-1, 1, -1] : Fin 3 → ℝ) k = -1 := fun i k hik => by
    fin_cases i <;> fin_cases k <;> simp at hik ⊢
  have hsign : ∀ (i : Fin 3) (g : G), ∃ r : ℝ, r * r = 1 ∧ ∀ v : FormSpace,
      turnValues p v = (![1, -1, -1] : Fin 3 → ℝ) i • v →
        turnValues p' v = (![-1, 1, -1] : Fin 3 → ℝ) i • v → twistForm q g⁻¹ v = r • v :=
    fun i g => by
      obtain ⟨c, hc, hqc⟩ := hq g⁻¹
      exact exists_sign_twistForm hp hp' hc hqc (hs i) (ht1 i)
  choose r hr1 hr2 using hsign
  refine ⟨p, p', _, _, fun i => r i a, fun i => r i b, hp, hp', hpp',
    fun i => ⟨hs i, ht1 i, hr1 i a, hr1 i b⟩, hst,
    sign_mul_sign hp hp' hpp' (ht.ne_zero a⁻¹) fun i => hr2 i a, fun w => ?_⟩
  rw [starProjection_twistedLp_eq_groupHalf ht hp hp' hpp' hf hr, ← sum_valuePart,
    Fin.sum_univ_three, map_add, map_add, map_add, map_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact groupHalf_valuePart ht hp hp' hpp' (hs 0) (ht1 0) (hr2 0 a) (hr2 0 b) _
  · exact groupHalf_valuePart ht hp hp' hpp' (hs 1) (ht1 1) (hr2 1 a) (hr2 1 b) _
  · exact groupHalf_valuePart ht hp hp' hpp' (hs 2) (ht1 2) (hr2 2 a) (hr2 2 b) _

end FurtherProofs.PropertyP
