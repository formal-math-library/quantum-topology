/-
Open cobordisms with two ends are the interiors of bordisms.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Monoidal
import Canon.Bordism.Reverse
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleEnds
import Canon.Lemmas.Links3.Proofs.Bordism.Filling
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.ProdSum

/-!
# Open cobordisms with two ends and bordisms

An end cobordism from `Y` to `Y'` (`BordismPresentation.Signature.EndCobordism`) is an open
4-manifold with an end `ℝ × Y` at `-∞` and an end `ℝ × Y'` at `+∞`.  It is the interior of a bordism
from `Y` to `Y'`, and the whole of each end, its line made the open half line by `exp`, becomes a
collar.

## Main definitions

* `Published3.Links.IsInterior H W e`: the end cobordism `H` is the interior of the bordism `W`.
* `Published3.Links.IsCompletion H W j C C'`: its ends are moreover the open parts of the collars
  `C` and `C'`.

## Main results

* `Published3.Links.exists_bordism`: every end cobordism is the interior of a bordism.
* `Published3.Links.exists_endCobordism`: the interior of every bordism is an end cobordism.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB BordismPresentation.Signature

noncomputable section

namespace Published3.Links

/-- The increasing change `t ↦ c + log (1 + exp t)` of the line to the times after `c`. -/
def lateTime (c t : ℝ) : ℝ := c + Real.log (1 + Real.exp t)

/-- The change of the line to late times is smooth. -/
theorem contDiff_lateTime (c : ℝ) : ContDiff ℝ ∞ (lateTime c) :=
  contDiff_const.add ((contDiff_const.add Real.contDiff_exp).log fun t =>
    (add_pos one_pos (Real.exp_pos t)).ne')

/-- The derivative of the change of the line to late times. -/
theorem deriv_lateTime_pos (c t : ℝ) : 0 < deriv (lateTime c) t := by
  have h : HasDerivAt (lateTime c) (Real.exp t / (1 + Real.exp t)) t :=
    (((Real.hasDerivAt_exp t).const_add 1).log (add_pos one_pos (Real.exp_pos t)).ne').const_add c
  rw [h.deriv]
  positivity

/-- Late times are late. -/
theorem lt_lateTime (c t : ℝ) : c < lateTime c t :=
  lt_add_of_pos_right c (Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos t)))

/-- Every late time is reached. -/
theorem exists_lateTime_eq {c u : ℝ} (h : c < u) : ∃ t, lateTime c t = u := by
  have h1 : 0 < Real.exp (u - c) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (sub_pos.2 h))
  exact ⟨Real.log (Real.exp (u - c) - 1), by
    rw [lateTime, Real.exp_log h1, add_sub_cancel, Real.log_exp, add_sub_cancel]⟩

/-- The change of the line to late times is increasing. -/
theorem strictMono_lateTime (c : ℝ) : StrictMono (lateTime c) :=
  strictMono_of_deriv_pos (deriv_lateTime_pos c)

/-- The late time of a point near the boundary, in the shortened half line. -/
theorem lateTime_neg_log_div {c s : ℝ} (hs : 0 < s) (h : s < Real.exp (-c)) :
    lateTime c (-Real.log (s / (Real.exp (-c) - s))) = -Real.log s := by
  have hε := Real.exp_pos (-c)
  rw [lateTime, Real.exp_neg (Real.log _), Real.exp_log (div_pos hs (sub_pos.2 h)), inv_div,
    ← div_self hs.ne', ← add_div, add_sub_cancel, Real.log_div hε.ne' hs.ne', Real.log_exp]
  ring

variable {Y Y' : ClosedOrientedManifold 3}

/-- The two ends of an end cobordism, from a late time on, as one end. -/
def lateEnd (H : EndCobordism Y Y') (c : ℝ) (p : ℝ × (Y.reverse.sum Y').carrier) : H.carrier :=
  Sum.elim (fun y => H.inMap (-lateTime c p.1, y)) (fun y => H.outMap (lateTime c p.1, y)) p.2

/-- The part of the joint end after some time. -/
theorem image_lateEnd (H : EndCobordism Y Y') (c : ℝ) (S : Set ℝ) :
    lateEnd H c '' {p | p.1 ∈ S} =
      H.inMap '' {p | -p.1 ∈ lateTime c '' S} ∪ H.outMap '' {p | p.1 ∈ lateTime c '' S} := by
  ext x
  constructor
  · rintro ⟨⟨t, y | y⟩, ht, rfl⟩
    · exact .inl ⟨(-lateTime c t, y), ⟨t, ht, (neg_neg _).symm⟩, rfl⟩
    · exact .inr ⟨(lateTime c t, y), ⟨t, ht, rfl⟩, rfl⟩
  · rintro (⟨⟨u, y⟩, ⟨t, ht, e⟩, rfl⟩ | ⟨⟨u, y⟩, ⟨t, ht, e⟩, rfl⟩)
    · exact ⟨(t, Sum.inl y), ht, congrArg (fun s => H.inMap (s, y)) (neg_eq_iff_eq_neg.2 e)⟩
    · exact ⟨(t, Sum.inr y), ht, congrArg (fun s => H.outMap (s, y)) e⟩

/-- The reversed change to late times is a local diffeomorphism of a product with the line. -/
theorem isLocalDiffeomorphAt_neg_lateTime (c : ℝ) (p : ℝ × Y.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (fun t => -lateTime c t) id) p :=
  ((isLocalDiffeomorphAt_of_deriv_pos (contDiff_lateTime c) (deriv_lateTime_pos c p.1)).comp _ _
    ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph _)).prodMap
      ((Diffeomorph.refl (𝓡 3) Y.carrier ∞).isLocalDiffeomorph p.2)

/-- The change to late times is a local diffeomorphism of a product with the line. -/
theorem isLocalDiffeomorphAt_lateTime (c : ℝ) (p : ℝ × Y.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (lateTime c) id) p :=
  (isLocalDiffeomorphAt_of_deriv_pos (contDiff_lateTime c) (deriv_lateTime_pos c p.1)).prodMap
    ((Diffeomorph.refl (𝓡 3) Y.carrier ∞).isLocalDiffeomorph p.2)

/-- The joint end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_lateEnd (H : EndCobordism Y Y') (c : ℝ) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (lateEnd H c) := by
  rintro ⟨t, y | y⟩
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := ((t, y) : ℝ × Y.carrier))
      (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap (isLocalDiffeomorphAt_inl y))
      ((isLocalDiffeomorphAt_neg_lateTime c (t, y)).comp _ _ (H.isLocalDiffeomorph_inMap _))
      (Filter.Eventually.of_forall fun _ => rfl)
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := ((t, y) : ℝ × Y'.carrier))
      (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap (isLocalDiffeomorphAt_inr y))
      ((isLocalDiffeomorphAt_lateTime c (t, y)).comp _ _ (H.isLocalDiffeomorph_outMap _))
      (Filter.Eventually.of_forall fun _ => rfl)

/-- The incoming end, at reversed late times, preserves orientation for the reversed end. -/
theorem preserves_inMap_lateTime (H : EndCobordism Y Y') (c : ℝ) :
    (Manifold.lineOrientation.prod (-Y.orientation)).Preserves H.orientation
      (H.inMap ∘ Prod.map (fun t => -lateTime c t) id) := fun q => by
  have hd := ((contDiff_lateTime c).differentiable (by simp) q.1).hasDerivAt
  have hn : (-Manifold.lineOrientation).PreservesAt Manifold.lineOrientation
      (fun t => -lateTime c t) q.1 := by
    rw [← Manifold.Orientation.preservesAt_neg_neg_iff, Manifold.Orientation.neg_neg]
    exact Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hd.neg
      (neg_lt_zero.2 (deriv_lateTime_pos c q.1)) _
  have h := hn.prodMap (Manifold.Orientation.preservesAt_id Y.orientation q.2)
    hd.neg.differentiableAt.mdifferentiableAt mdifferentiableAt_id
  rw [Manifold.Orientation.neg_prod, ← Manifold.Orientation.prod_neg] at h
  exact (H.preserves_inMap _).comp h ((H.isLocalDiffeomorph_inMap _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_neg_lateTime c q).mdifferentiableAt (by simp))

/-- The outgoing end, at late times, preserves orientation. -/
theorem preserves_outMap_lateTime (H : EndCobordism Y Y') (c : ℝ) :
    (Manifold.lineOrientation.prod Y'.orientation).Preserves H.orientation
      (H.outMap ∘ Prod.map (lateTime c) id) := fun q => by
  have hd := ((contDiff_lateTime c).differentiable (by simp) q.1).hasDerivAt
  exact (H.preserves_outMap _).comp
    ((Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd (deriv_lateTime_pos c q.1) _
      ).prodMap (Manifold.Orientation.preservesAt_id Y'.orientation q.2)
        hd.differentiableAt.mdifferentiableAt mdifferentiableAt_id)
    ((H.isLocalDiffeomorph_outMap _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_lateTime c q).mdifferentiableAt (by simp))

/-- The two ends of an end cobordism, far out, are together the end of a filling. -/
def endFilling (H : EndCobordism Y Y') {c : ℝ}
    (hc : Disjoint (H.inMap '' {p | p.1 < -c}) (H.outMap '' {p | c < p.1})) :
    Filling (Y.reverse.sum Y') where
  carrier := H.carrier
  orientation := H.orientation
  endMap := lateEnd H c
  isLocalDiffeomorph_endMap := isLocalDiffeomorph_lateEnd H c
  injective_endMap := by
    have hne : ∀ t s y z, H.inMap (-lateTime c t, y) ≠ H.outMap (lateTime c s, z) :=
      fun t s y z h => Set.disjoint_left.1 hc
        ⟨_, show -lateTime c t < -c from neg_lt_neg (lt_lateTime c t), rfl⟩
        ⟨_, show c < lateTime c s from lt_lateTime c s, h.symm⟩
    rintro ⟨t, y | y⟩ ⟨s, z | z⟩ h
    · have h := H.injective_inMap h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Prod.ext ((strictMono_lateTime c).injective (neg_inj.1 h₁)) (congrArg Sum.inl h₂)
    · exact absurd h (hne t s y z)
    · exact absurd h.symm (hne s t z y)
    · have h := H.injective_outMap h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Prod.ext ((strictMono_lateTime c).injective h₁) (congrArg Sum.inr h₂)
  preserves_endMap := (Manifold.Orientation.preserves_prod_sum_iff _ _ _ _ _).2
    ⟨preserves_inMap_lateTime H c, preserves_outMap_lateTime H c⟩
  isClosed_image_ge a := by
    have h : lateTime c '' Ici a = Ici (lateTime c a) := by
      ext u
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact (strictMono_lateTime c).monotone ht
      · intro hu
        obtain ⟨t, rfl⟩ := exists_lateTime_eq ((lt_lateTime c a).trans_le hu)
        exact ⟨t, (strictMono_lateTime c).le_iff_le.1 hu, rfl⟩
    have e := image_lateEnd H c (Ici a)
    rw [h] at e
    refine e ▸ IsClosed.union ?_ (H.isClosed_image_ge _)
    simpa only [mem_Ici, le_neg] using H.isClosed_image_le (-lateTime c a)
  isCompact_compl a := by
    have h : lateTime c '' Ioi a = Ioi (lateTime c a) := by
      ext u
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact strictMono_lateTime c ht
      · intro hu
        obtain ⟨t, rfl⟩ := exists_lateTime_eq ((lt_lateTime c a).trans hu)
        exact ⟨t, (strictMono_lateTime c).lt_iff_lt.1 hu, rfl⟩
    have e := image_lateEnd H c (Ioi a)
    rw [h] at e
    refine e ▸ ?_
    simpa only [mem_Ioi, lt_neg] using H.isCompact_compl (-lateTime c a) (lateTime c a)

/-- Near the boundary a shorter collar is a change of the half line. -/
theorem isLocalDiffeomorphAt_shorten {ε : ℝ} (hε : 0 < ε) {q : EuclideanHalfSpace 1 × Y.carrier}
    (hq : Manifold.halfLineCoord q.1 < ε) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) ∞
      (fun q : EuclideanHalfSpace 1 × Y.carrier => (Manifold.halfLineMk
        (Manifold.halfLineCoord q.1 / (ε - Manifold.halfLineCoord q.1)), q.2)) q :=
  Manifold.isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := 𝓡 3) (N := Y.carrier)
    Manifold.isRealCoord_halfLine (U := Iio ε) (V := Ioi (-1)) isOpen_Iio isOpen_Ioi
    (φ := fun s => s / (ε - s)) (ψ := fun v => ε * v / (1 + v))
    (contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun s hs => (sub_pos.2 hs).ne')
    ((contDiffOn_const.mul contDiffOn_id).div (contDiffOn_const.add contDiffOn_id) fun v hv =>
      (neg_lt_iff_pos_add'.1 hv).ne')
    (fun s (hs : s < ε) (h0 : 0 ≤ s) => by
      have h := div_nonneg h0 (sub_pos.2 hs).le
      exact ⟨neg_one_lt_zero.trans_le h, h⟩)
    (fun v _ (h0 : 0 ≤ v) => ⟨by
      show ε * v / (1 + v) < ε
      rw [div_lt_iff₀ (by linarith)]
      linarith, div_nonneg (mul_nonneg hε.le h0) (by linarith)⟩)
    (fun s (hs : s < ε) _ => by
      have h := (sub_pos.2 hs).ne'
      have h' : 1 + s / (ε - s) = ε / (ε - s) := by
        rw [← div_self h, ← add_div, sub_add_cancel]
      rw [h', ← mul_div_assoc, div_div_div_cancel_right₀ h, mul_div_cancel_left₀ _ hε.ne'])
    (fun v _ (h0 : 0 ≤ v) => by
      have h : 1 + v ≠ 0 := by linarith
      field_simp
      ring) (p := q) hq

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Type} [TopologicalSpace K]
  {J : ModelWithCorners ℝ E K} {W : Type} [TopologicalSpace W] [ChartedSpace K W] {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]

/-- A collar whose open part is a late part of an end extends to one whose open part is the whole
end. -/
theorem exists_longCollar {j : X → W} {e : ℝ × Y.carrier → X}
    {k : EuclideanHalfSpace 1 × Y.carrier → W} {c : ℝ}
    (hj : IsLocalDiffeomorph (𝓡 4) J ∞ j) (hji : Injective j)
    (he : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ e) (hei : Injective e)
    (hk : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) J ∞ k) (hki : Injective k)
    (hke : ∀ t y, k (expNeg (t, y)) = j (e (lateTime c t, y)))
    (hk0 : ∀ y x, k (Manifold.halfLineMk 0, y) ≠ j x) :
    ∃ C : EuclideanHalfSpace 1 × Y.carrier → W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) J ∞ C ∧ Injective C ∧
        (∀ y, C (Manifold.halfLineMk 0, y) = k (Manifold.halfLineMk 0, y)) ∧
        ∀ p, C (expNeg p) = j (e p) := by
  let f : EuclideanHalfSpace 1 × Y.carrier → W := fun q =>
    j (e (-Real.log (Manifold.halfLineCoord q.1), q.2))
  let C : EuclideanHalfSpace 1 × Y.carrier → W := fun q =>
    if 0 < Manifold.halfLineCoord q.1 then f q else k q
  have hcont : Continuous fun q : EuclideanHalfSpace 1 × Y.carrier => Manifold.halfLineCoord q.1 :=
    Manifold.continuous_halfLineCoord.comp continuous_fst
  have hpos : ∀ q, 0 < Manifold.halfLineCoord q.1 → C q = f q := fun q hq => if_pos hq
  have hneg : ∀ q, ¬0 < Manifold.halfLineCoord q.1 → C q = k q := fun q hq => if_neg hq
  have hzero : ∀ q : EuclideanHalfSpace 1 × Y.carrier, ¬0 < Manifold.halfLineCoord q.1 →
      Manifold.halfLineCoord q.1 = 0 := fun q hq =>
    le_antisymm (not_lt.1 hq) (Manifold.halfLineCoord_nonneg q.1)
  have hmk : ∀ q : EuclideanHalfSpace 1 × Y.carrier, Manifold.halfLineCoord q.1 = 0 →
      q = (Manifold.halfLineMk 0, q.2) := fun q hq => by
    rw [← hq, Manifold.halfLineMk_coord]
  have hmk0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hε := Real.exp_pos (-c)
  refine ⟨C, fun q => ?_, fun q q' h => ?_, fun y => hneg _ (by simp [hmk0]), fun p => ?_⟩
  · by_cases hq : 0 < Manifold.halfLineCoord q.1
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (((isLocalDiffeomorphAt_neg_log hq).comp _ _ (he _)).comp _ _ (hj _)) ?_
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hq] with q' hq'
      exact (hpos q' hq').symm
    · have h0 := hzero q hq
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((isLocalDiffeomorphAt_shorten hε (by rwa [h0])).comp _ _ (hk _)) ?_
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds
        (show Manifold.halfLineCoord q.1 < Real.exp (-c) by rwa [h0])] with q' hq'
      have hq' : Manifold.halfLineCoord q'.1 < Real.exp (-c) := hq'
      by_cases hs : 0 < Manifold.halfLineCoord q'.1
      · have h1 := hke (-Real.log (Manifold.halfLineCoord q'.1 /
          (Real.exp (-c) - Manifold.halfLineCoord q'.1))) q'.2
        rw [expNeg, neg_neg, Real.exp_log (div_pos hs (sub_pos.2 hq')),
          lateTime_neg_log_div hs hq'] at h1
        exact h1.trans (hpos q' hs).symm
      · have h1 := hzero q' hs
        rw [hneg q' hs]
        refine congrArg k (?_ : (Manifold.halfLineMk (Manifold.halfLineCoord q'.1 /
          (Real.exp (-c) - Manifold.halfLineCoord q'.1)), q'.2) = q')
        rw [h1, zero_div]
        exact (hmk q' h1).symm
  · by_cases hq : 0 < Manifold.halfLineCoord q.1 <;> by_cases hq' : 0 < Manifold.halfLineCoord q'.1
    · rw [hpos q hq, hpos q' hq'] at h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hei (hji h))
      refine Prod.ext ?_ h₂
      rw [← Manifold.halfLineMk_coord q.1, ← Manifold.halfLineMk_coord q'.1,
        Real.log_injOn_pos hq hq' (neg_inj.1 h₁)]
    · rw [hpos q hq, hneg q' hq', hmk q' (hzero q' hq')] at h
      exact absurd h.symm (hk0 _ _)
    · rw [hneg q hq, hpos q' hq', hmk q (hzero q hq)] at h
      exact absurd h (hk0 _ _)
    · rw [hneg q hq, hneg q' hq'] at h
      exact hki h
  · have hc : Manifold.halfLineCoord (expNeg p).1 = Real.exp (-p.1) :=
      Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le
    rw [hpos _ (hc ▸ Real.exp_pos _)]
    show j (e (-Real.log (Manifold.halfLineCoord (expNeg p).1), p.2)) = _
    rw [hc, Real.log_exp, neg_neg]

/-- A bounding manifold of a disjoint union `-Y ⊔ Y'`, charted over the half space, is a bordism
from `Y` to `Y'`. -/
theorem exists_bordism_of_bounding
    (B : Bounding (𝓡 3) (Y.reverse.sum Y').carrier (Y.reverse.sum Y').orientation) :
    ∃ (W : BordismB Y Y') (D : B.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 3), 𝓡∂ 4⟯ W.carrier),
      B.orientation.Preserves W.orientation D ∧
        (∀ q : EuclideanHalfSpace 1 × Y.carrier, W.inCollar q = D (B.collar (q.1, Sum.inl q.2))) ∧
          ∀ q : EuclideanHalfSpace 1 × Y'.carrier,
            W.outCollar q = D (B.collar (q.1, Sum.inr q.2)) := by
  let ψ := (Manifold.halfSpaceProdHomeomorph 3).toOpenPartialHomeomorph
  have h₁ := Manifold.contMDiffOn_halfSpaceProdHomeomorph 3 ∞ ψ.source
  have h₂ := Manifold.contMDiffOn_halfSpaceProdHomeomorph_symm 3 ∞ ψ.target
  have hB : ∀ x : B.carrier, chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3)))
      x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold (𝓡∂ (3 + 1)) ∞ (Manifold.ModelChange ψ B.carrier hB) :=
    Manifold.ModelChange.isManifold ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) h₁ h₂ _ hB
  let D : B.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 3), 𝓡∂ (3 + 1)⟯ Manifold.ModelChange ψ B.carrier hB :=
    Manifold.ModelChange.diffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) h₁ h₂ _ hB
  obtain ⟨oW, hD, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp)
    B.orientation D
  have hr : (halfLine.prod (Y.reverse.sum Y').orientation).Preserves (-oW) (D ∘ B.collar) :=
    fun p => (hD _).neg.comp (B.reverses_collar p) (D.mdifferentiable (by simp) _)
      ((B.isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))
  obtain ⟨hin, hout⟩ := (Manifold.Orientation.preserves_prod_sum_iff _ _ _ _ _).1 hr
  have hdl : ∀ q : EuclideanHalfSpace 1 × Y.carrier, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 3))
      (𝓡∂ (3 + 1)) ∞ (fun q => D (B.collar (q.1, Sum.inl q.2))) q := fun q =>
    ((((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph q.1).prodMap
      (isLocalDiffeomorphAt_inl q.2)).comp _ _ (B.isLocalDiffeomorph_collar _)).comp _ _
        (D.isLocalDiffeomorph _)
  have hdr : ∀ q : EuclideanHalfSpace 1 × Y'.carrier, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 3))
      (𝓡∂ (3 + 1)) ∞ (fun q => D (B.collar (q.1, Sum.inr q.2))) q := fun q =>
    ((((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph q.1).prodMap
      (isLocalDiffeomorphAt_inr q.2)).comp _ _ (B.isLocalDiffeomorph_collar _)).comp _ _
        (D.isLocalDiffeomorph _)
  have : T2Space (Manifold.ModelChange ψ B.carrier hB) := D.symm.toHomeomorph.isEmbedding.t2Space
  have : CompactSpace (Manifold.ModelChange ψ B.carrier hB) := D.toHomeomorph.compactSpace
  exact ⟨{
    carrier := Manifold.ModelChange ψ B.carrier hB
    orientation := oW
    inCollar := fun q => D (B.collar (q.1, Sum.inl q.2))
    outCollar := fun q => D (B.collar (q.1, Sum.inr q.2))
    isLocalDiffeomorph_inCollar := hdl
    injective_inCollar := fun q q' h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (B.injective_collar (D.injective h))
      exact Prod.ext h₁ (Sum.inl_injective h₂)
    preserves_inCollar := fun q => by
      have h : (halfLine.prod (-Y.orientation)).PreservesAt (-oW)
        (fun q : EuclideanHalfSpace 1 × Y.carrier => D (B.collar (q.1, Sum.inl q.2))) q := hin q
      rw [Manifold.Orientation.prod_neg] at h
      exact Manifold.Orientation.preservesAt_neg_neg_iff.1 h
    isLocalDiffeomorph_outCollar := hdr
    injective_outCollar := fun q q' h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (B.injective_collar (D.injective h))
      exact Prod.ext h₁ (Sum.inr_injective h₂)
    reverses_outCollar := hout
    disjoint_range := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨q', h⟩
      obtain ⟨-, h₂⟩ := Prod.mk.inj (B.injective_collar (D.injective h))
      exact Sum.inr_ne_inl h₂
    boundary_eq := by
      rw [← D.image_boundary (by simp), B.boundary_eq]
      ext x
      constructor
      · rintro ⟨_, ⟨⟨s, y | y⟩, hs, rfl⟩, rfl⟩
        exacts [.inl ⟨(s, y), hs, rfl⟩, .inr ⟨(s, y), hs, rfl⟩]
      · rintro (⟨⟨s, y⟩, hs, rfl⟩ | ⟨⟨s, y⟩, hs, rfl⟩)
        exacts [⟨_, ⟨(s, Sum.inl y), hs, rfl⟩, rfl⟩, ⟨_, ⟨(s, Sum.inr y), hs, rfl⟩, rfl⟩] },
    D, hD, fun _ => rfl, fun _ => rfl⟩

/-- The bordism `W` is the end cobordism `H` completed at its two ends: `j` is the inclusion of `H`
as the interior, and the ends, with the points `exp t` and `exp (-t)` of the half line for the point
`t` of the line, are the open parts of collars `C` and `C'` of the boundary. -/
structure IsCompletion (H : EndCobordism Y Y') (W : BordismB Y Y') (j : H.carrier → W.carrier)
    (C : EuclideanHalfSpace 1 × Y.carrier → W.carrier)
    (C' : EuclideanHalfSpace 1 × Y'.carrier → W.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ j
  injective : Injective j
  preserves : H.orientation.Preserves W.orientation j
  range_eq : range j = (𝓡∂ 4).interior W.carrier
  isLocalDiffeomorph_inCollar : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ C
  injective_inCollar : Injective C
  inCollar_zero : ∀ y, C (Manifold.halfLineMk 0, y) = W.inEnd y
  inCollar_exp : ∀ t y, C (Manifold.halfLineMk (Real.exp t), y) = j (H.inMap (t, y))
  isLocalDiffeomorph_outCollar : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ C'
  injective_outCollar : Injective C'
  outCollar_zero : ∀ y, C' (Manifold.halfLineMk 0, y) = W.outEnd y
  outCollar_exp : ∀ t y, C' (Manifold.halfLineMk (Real.exp (-t)), y) = j (H.outMap (t, y))

/-- The map `e` identifies the points of the end cobordism `H` with the interior points of the
bordism `W`, the ends of `H` running to those of `W`. -/
structure IsInterior (H : EndCobordism Y Y') (W : BordismB Y Y') (e : H.carrier → W.carrier) :
    Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ e
  injective : Injective e
  preserves : H.orientation.Preserves W.orientation e
  range_eq : range e = (𝓡∂ 4).interior W.carrier
  tendsto_inMap : ∀ y, Tendsto (fun t => e (H.inMap (t, y))) atBot (𝓝 (W.inEnd y))
  tendsto_outMap : ∀ y, Tendsto (fun t => e (H.outMap (t, y))) atTop (𝓝 (W.outEnd y))

/-- In a completion the ends become those of the bordism. -/
theorem IsCompletion.isInterior {H : EndCobordism Y Y'} {W : BordismB Y Y'}
    {j : H.carrier → W.carrier} {C : EuclideanHalfSpace 1 × Y.carrier → W.carrier}
    {C' : EuclideanHalfSpace 1 × Y'.carrier → W.carrier} (h : IsCompletion H W j C C') :
    IsInterior H W j where
  isLocalDiffeomorph := h.isLocalDiffeomorph
  injective := h.injective
  preserves := h.preserves
  range_eq := h.range_eq
  tendsto_inMap y := by
    simp only [← h.inCollar_exp, ← h.inCollar_zero]
    exact (h.isLocalDiffeomorph_inCollar.contMDiff.continuous.tendsto _).comp
      (((Manifold.continuous_halfLineMk.tendsto 0).comp Real.tendsto_exp_atBot).prodMk_nhds
        tendsto_const_nhds)
  tendsto_outMap y := by
    simp only [← h.outCollar_exp, ← h.outCollar_zero]
    exact (h.isLocalDiffeomorph_outCollar.contMDiff.continuous.tendsto _).comp
      (((Manifold.continuous_halfLineMk.tendsto 0).comp (Real.tendsto_exp_atBot.comp
        tendsto_neg_atTop_atBot)).prodMk_nhds tendsto_const_nhds)

/-- **Every end cobordism is the interior of a bordism**, its ends becoming collars. -/
theorem exists_bordism (H : EndCobordism Y Y') : ∃ (W : BordismB Y Y') (j : H.carrier → W.carrier)
    (C : EuclideanHalfSpace 1 × Y.carrier → W.carrier)
    (C' : EuclideanHalfSpace 1 × Y'.carrier → W.carrier), IsCompletion H W j C C' := by
  obtain ⟨c, hc⟩ := H.exists_disjoint
  obtain ⟨B, i, hi⟩ := exists_bounding (endFilling H hc)
  obtain ⟨W, D, hD, hin, hout⟩ := exists_bordism_of_bounding B
  let j : H.carrier → W.carrier := D ∘ i
  have hj : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ j := fun x =>
    (hi.isLocalDiffeomorph x).comp _ _ (D.isLocalDiffeomorph _)
  have hji : Injective j := D.injective.comp hi.injective
  have hjr : range j = (𝓡∂ 4).interior W.carrier := by
    rw [show range j = D '' range i from range_comp D i, hi.range_eq, ← compl_eq_univ_sdiff,
      image_compl_eq (f := D) D.bijective,
      D.image_boundary (by simp), ModelWithCorners.compl_boundary]
  have hne : ∀ {x : W.carrier}, x ∈ (𝓡∂ 4).boundary W.carrier → ∀ z, x ≠ j z := fun hx z h =>
    ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_right hx
      (hjr ▸ h ▸ mem_range_self z)
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hb := W.boundary_eq
  obtain ⟨C, hC, hCi, hC0, hCe⟩ := exists_longCollar (c := c)
    (e := fun p : ℝ × Y.carrier => H.inMap (-p.1, p.2)) hj hji
    (fun p => (((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph p.1
      ).prodMap ((Diffeomorph.refl (𝓡 3) Y.carrier ∞).isLocalDiffeomorph p.2)).comp _ _
        (H.isLocalDiffeomorph_inMap _))
    (fun p q h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (H.injective_inMap h)
      exact Prod.ext (neg_inj.1 h₁) h₂) W.isLocalDiffeomorph_inCollar W.injective_inCollar
    (fun t y => by
      rw [hin]
      exact congrArg D (hi.apply_endMap t (Sum.inl y)).symm)
    fun y => hne (hb ▸ .inl ⟨_, h0, rfl⟩)
  obtain ⟨C', hC', hC'i, hC'0, hC'e⟩ := exists_longCollar (c := c)
    (e := H.outMap) hj hji
    H.isLocalDiffeomorph_outMap H.injective_outMap W.isLocalDiffeomorph_outCollar
    W.injective_outCollar
    (fun t y => by
      rw [hout]
      exact congrArg D (hi.apply_endMap t (Sum.inr y)).symm)
    fun y => hne (hb ▸ .inr ⟨_, h0, rfl⟩)
  exact ⟨W, j, C, C', hj, hji, fun x => (hD _).comp (hi.preserves x) (D.mdifferentiable (by simp) _)
    ((hi.isLocalDiffeomorph x).mdifferentiableAt (by simp)), hjr, hC, hCi, hC0, fun t y => by
      simpa [expNeg] using hCe (-t, y), hC', hC'i, hC'0, fun t y => hC'e (t, y)⟩

/-- A bordism from `Y` to `Y'`, charted over the product of the half line and `ℝ³`, is a bounding
manifold of the disjoint union `-Y ⊔ Y'`. -/
theorem exists_bounding_of_bordism (W : BordismB Y Y') :
    ∃ (B : Bounding (𝓡 3) (Y.reverse.sum Y').carrier (Y.reverse.sum Y').orientation)
      (D : W.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ B.carrier),
      W.orientation.Preserves B.orientation D ∧
        (∀ s y, B.collar (s, Sum.inl y) = D (W.inCollar (s, y))) ∧
          ∀ s y, B.collar (s, Sum.inr y) = D (W.outCollar (s, y)) := by
  let ψ := (Manifold.halfSpaceProdHomeomorph 3).symm.toOpenPartialHomeomorph
  have h₁ := Manifold.contMDiffOn_halfSpaceProdHomeomorph_symm 3 ∞ ψ.source
  have h₂ := Manifold.contMDiffOn_halfSpaceProdHomeomorph 3 ∞ ψ.target
  have hW : ∀ x : W.carrier, chartAt (EuclideanHalfSpace (3 + 1)) x x ∈ ψ.source :=
    fun _ => mem_univ _
  have : IsManifold ((𝓡∂ 1).prod (𝓡 3)) ∞ (Manifold.ModelChange ψ W.carrier hW) :=
    Manifold.ModelChange.isManifold (𝓡∂ (3 + 1)) ((𝓡∂ 1).prod (𝓡 3)) h₁ h₂ _ hW
  let D : W.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯ Manifold.ModelChange ψ W.carrier hW :=
    Manifold.ModelChange.diffeomorph (𝓡∂ (3 + 1)) ((𝓡∂ 1).prod (𝓡 3)) h₁ h₂ _ hW
  obtain ⟨oB, hD, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp)
    W.orientation D
  have : T2Space (Manifold.ModelChange ψ W.carrier hW) := D.symm.toHomeomorph.isEmbedding.t2Space
  have : CompactSpace (Manifold.ModelChange ψ W.carrier hW) := D.toHomeomorph.compactSpace
  have hdis : ∀ p q, W.inCollar p ≠ W.outCollar q := fun p q h =>
    Set.disjoint_left.1 W.disjoint_range (mem_range_self p) ⟨q, h.symm⟩
  exact ⟨{
    carrier := Manifold.ModelChange ψ W.carrier hW
    orientation := oB
    collar := fun q => D (Sum.elim (fun y => W.inCollar (q.1, y)) (fun y => W.outCollar (q.1, y))
      q.2)
    isLocalDiffeomorph_collar := by
      rintro ⟨s, y | y⟩
      · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
          (w := ((s, y) : EuclideanHalfSpace 1 × Y.carrier))
          (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph s).prodMap
            (isLocalDiffeomorphAt_inl y))
          ((W.isLocalDiffeomorph_inCollar _).comp _ _ (D.isLocalDiffeomorph _))
          (Filter.Eventually.of_forall fun _ => rfl)
      · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
          (w := ((s, y) : EuclideanHalfSpace 1 × Y'.carrier))
          (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph s).prodMap
            (isLocalDiffeomorphAt_inr y))
          ((W.isLocalDiffeomorph_outCollar _).comp _ _ (D.isLocalDiffeomorph _))
          (Filter.Eventually.of_forall fun _ => rfl)
    injective_collar := by
      rintro ⟨s, y | y⟩ ⟨s', y' | y'⟩ h
      · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (W.injective_inCollar (D.injective h))
        exact Prod.ext h₁ (congrArg Sum.inl h₂)
      · exact absurd (D.injective h) (hdis _ _)
      · exact absurd (D.injective h).symm (hdis _ _)
      · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (W.injective_outCollar (D.injective h))
        exact Prod.ext h₁ (congrArg Sum.inr h₂)
    reverses_collar := (Manifold.Orientation.preserves_prod_sum_iff _ _ _ _ _).2
      ⟨fun q => by
        have h := (hD _).comp (W.preserves_inCollar q) (D.mdifferentiable (by simp) _)
          ((W.isLocalDiffeomorph_inCollar q).mdifferentiableAt (by simp))
        have h := h.neg
        rw [← Manifold.Orientation.prod_neg] at h
        exact h,
      fun q => (hD _).neg.comp (W.reverses_outCollar q) (D.mdifferentiable (by simp) _)
        ((W.isLocalDiffeomorph_outCollar q).mdifferentiableAt (by simp))⟩
    boundary_eq := by
      rw [← D.image_boundary (by simp), W.boundary_eq]
      ext x
      constructor
      · rintro ⟨_, ⟨⟨s, y⟩, hs, rfl⟩ | ⟨⟨s, y⟩, hs, rfl⟩, rfl⟩
        exacts [⟨(s, Sum.inl y), hs, rfl⟩, ⟨(s, Sum.inr y), hs, rfl⟩]
      · rintro ⟨⟨s, y | y⟩, hs, rfl⟩
        exacts [⟨_, .inl ⟨(s, y), hs, rfl⟩, rfl⟩, ⟨_, .inr ⟨(s, y), hs, rfl⟩, rfl⟩] },
    D, hD, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A filling of `-Y ⊔ Y'` is an end cobordism from `Y` to `Y'`, the line of the end over `Y` being
turned round. -/
def cobordismOfFilling (A : Filling (Y.reverse.sum Y')) : EndCobordism Y Y' :=
  have hl : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      fun p : ℝ × Y.carrier => A.endMap (p.1, Sum.inl p.2) := fun p =>
    (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorphAt_inl p.2)).comp _ _ (A.isLocalDiffeomorph_endMap _)
  have hneg : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map Neg.neg id : ℝ × Y.carrier → ℝ × Y.carrier) := fun p =>
    ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡 3) Y.carrier ∞).isLocalDiffeomorph p.2)
  have hin : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      fun p : ℝ × Y.carrier => A.endMap (-p.1, Sum.inl p.2) := fun p => (hneg p).comp _ _ (hl _)
  have hout : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      fun p : ℝ × Y'.carrier => A.endMap (p.1, Sum.inr p.2) := fun p =>
    (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorphAt_inr p.2)).comp _ _ (A.isLocalDiffeomorph_endMap _)
  have hne : ∀ {t s y z}, A.endMap (t, Sum.inl y) ≠ A.endMap (s, Sum.inr z) := fun h =>
    Sum.inl_ne_inr (Prod.mk.inj (A.injective_endMap h)).2
  { carrier := A.carrier
    orientation := A.orientation
    inMap := fun p => A.endMap (-p.1, Sum.inl p.2)
    outMap := fun p => A.endMap (p.1, Sum.inr p.2)
    isLocalDiffeomorph_inMap := hin
    isLocalDiffeomorph_outMap := hout
    injective_inMap := fun p q h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (A.injective_endMap h)
      exact Prod.ext (neg_inj.1 h₁) (Sum.inl_injective h₂)
    injective_outMap := fun p q h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (A.injective_endMap h)
      exact Prod.ext h₁ (Sum.inr_injective h₂)
    preserves_inMap := fun p => by
      have hn : Manifold.lineOrientation.PreservesAt (-Manifold.lineOrientation) Neg.neg p.1 :=
        Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg p.1)
          neg_one_lt_zero _
      have h := hn.prodMap (Manifold.Orientation.preservesAt_id Y.orientation p.2)
        (hasDerivAt_neg p.1).differentiableAt.mdifferentiableAt mdifferentiableAt_id
      rw [Manifold.Orientation.neg_prod, ← Manifold.Orientation.prod_neg] at h
      exact (((Manifold.Orientation.preserves_prod_sum_iff _ _ _ _ _).1 A.preserves_endMap).1
        _).comp h ((hl _).mdifferentiableAt (by simp)) ((hneg p).mdifferentiableAt (by simp))
    preserves_outMap := ((Manifold.Orientation.preserves_prod_sum_iff _ _ _ _ _).1
      A.preserves_endMap).2
    isClosed_image_le := fun a => by
      have h : (fun p : ℝ × Y.carrier => A.endMap (-p.1, Sum.inl p.2)) '' {p | p.1 ≤ a} =
          A.endMap '' {p | -a ≤ p.1} \ range fun p : ℝ × Y'.carrier =>
            A.endMap (p.1, Sum.inr p.2) := by
        ext x
        constructor
        · rintro ⟨⟨t, y⟩, ht, rfl⟩
          exact ⟨⟨_, neg_le_neg (show t ≤ a from ht), rfl⟩, fun ⟨_, h⟩ => hne h.symm⟩
        · rintro ⟨⟨⟨t, y | y⟩, ht, rfl⟩, h⟩
          · exact ⟨(-t, y), show -t ≤ a from neg_le.1 ht,
              congrArg (fun s => A.endMap (s, Sum.inl y)) (neg_neg t)⟩
          · exact absurd ⟨(t, y), rfl⟩ h
      exact h ▸ (A.isClosed_image_ge _).sdiff hout.isOpenMap.isOpen_range
    isClosed_image_ge := fun a => by
      have h : (fun p : ℝ × Y'.carrier => A.endMap (p.1, Sum.inr p.2)) '' {p | a ≤ p.1} =
          A.endMap '' {p | a ≤ p.1} \ range fun p : ℝ × Y.carrier =>
            A.endMap (-p.1, Sum.inl p.2) := by
        ext x
        constructor
        · rintro ⟨⟨t, y⟩, ht, rfl⟩
          exact ⟨⟨_, ht, rfl⟩, fun ⟨_, h⟩ => hne h⟩
        · rintro ⟨⟨⟨t, y | y⟩, ht, rfl⟩, h⟩
          · exact absurd ⟨(-t, y), congrArg (fun s => A.endMap (s, Sum.inl y)) (neg_neg t)⟩ h
          · exact ⟨(t, y), ht, rfl⟩
      exact h ▸ (A.isClosed_image_ge _).sdiff hin.isOpenMap.isOpen_range
    exists_disjoint := ⟨0, Set.disjoint_left.2 fun _ ⟨_, _, hp⟩ ⟨_, _, hq⟩ =>
      hne (hp.trans hq.symm)⟩
    isCompact_compl := fun a b => by
      refine (A.isCompact_compl (max (-a) b)).of_isClosed_subset
        ((hin.isOpenMap _ (isOpen_lt continuous_fst continuous_const)).union
          (hout.isOpenMap _ (isOpen_lt continuous_const continuous_fst))).isClosed_compl
        (compl_subset_compl.2 ?_)
      rintro _ ⟨⟨t, y | y⟩, ht, rfl⟩
      · exact .inl ⟨(-t, y), show -t < a from neg_lt.1 ((le_max_left _ _).trans_lt ht),
          congrArg (fun s => A.endMap (s, Sum.inl y)) (neg_neg t)⟩
      · exact .inr ⟨(t, y), show b < t from (le_max_right _ _).trans_lt ht, rfl⟩ }

/-- **Every bordism is the completion of an end cobordism**, the collars of the bordism being the
ends. -/
theorem exists_endCobordism (W : BordismB Y Y') :
    ∃ (H : EndCobordism Y Y') (j : H.carrier → W.carrier),
      IsCompletion H W j W.inCollar W.outCollar := by
  obtain ⟨B, D, hD, hin, hout⟩ := exists_bounding_of_bordism W
  obtain ⟨A, i, hi⟩ := exists_filling B
  refine ⟨cobordismOfFilling A, D.symm ∘ i, fun x => (hi.isLocalDiffeomorph x).comp _ _
    (D.symm.isLocalDiffeomorph _), D.symm.injective.comp hi.injective, fun x =>
      ((Manifold.Orientation.Preserves.diffeomorph_symm hD) _).comp (hi.preserves x)
        (D.symm.mdifferentiable (by simp) _)
        ((hi.isLocalDiffeomorph x).mdifferentiableAt (by simp)), ?_,
    W.isLocalDiffeomorph_inCollar, W.injective_inCollar, fun _ => rfl, fun t y => ?_,
    W.isLocalDiffeomorph_outCollar, W.injective_outCollar, fun _ => rfl, fun t y => ?_⟩
  · refine (range_comp D.symm i).trans ?_
    rw [hi.range_eq, ← compl_eq_univ_sdiff, image_compl_eq (f := D.symm) D.symm.bijective,
      D.symm.image_boundary (by simp), ModelWithCorners.compl_boundary]
  · refine D.injective (((hin _ _).symm.trans ?_).trans (D.apply_symm_apply _).symm)
    exact (congrArg (fun s => B.collar (Manifold.halfLineMk (Real.exp s), Sum.inl y))
      (neg_neg t).symm).trans (hi.apply_endMap (-t) (Sum.inl y)).symm
  · exact D.injective (((hout _ _).symm.trans (hi.apply_endMap t (Sum.inr y)).symm).trans
      (D.apply_symm_apply _).symm)

end Published3.Links
