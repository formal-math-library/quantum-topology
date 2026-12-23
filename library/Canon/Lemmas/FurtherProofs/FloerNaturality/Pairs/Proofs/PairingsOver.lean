/-
Pairings on a surface with one more handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Twist
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodyPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.TorusGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.CirclesPushedOff

/-!
# Pairings over those of a pair

A diagram gets one more handle, by a torus sewn in at a disc. A class of the old surface is one of
the new surface that does not wind along the circles of the torus. So the pairing with the new class
is that with the old one: it does not see what a map does on the torus. For a pair of handlebodies
the new class has the label of the two pairs with one more handle on both sides.

## Main results

* `FurtherProofs.FloerNaturality.IsClassPairing.isPairingOver`: pairings with classes that are
  constant on the torus.
* `FurtherProofs.FloerNaturality.exists_modelClass`: such a class over one of the surface.
* `FurtherProofs.FloerNaturality.exists_isPairingOver`: pairings over those of a pair.
-/

open FurtherProofs.DInvariant
open Set Function Metric Bruschlinsky HeegaardFloer FloerAnalysis FloerAnalysis.Stab Manifold3
open FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement FurtherTheory.FloerNaturality
open FloerTheory.MirrorDegree FloerAnalysis.Isotopy
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2))
include hc

/-- There are dual systems of circles off the disc. -/
theorem exists_isDualPair_notMem (hk : E.k = 1) (m : Fin E.k) : ∃ a b : CircleFamily E,
    IsAttachingFamily a (E.w m) ∧ IsAttachingFamily b (E.w m) ∧ IsDualPair a b ∧
      (∀ i t, a i t ∉ (c.coord 0).source) ∧ ∀ i t, b i t ∉ (c.coord 0).source := by
  have := E.isOfType.compactSpace
  have hS : _root_.Surface.IsOfType E.Surface E.d 0 0 :=
    (by have := E.d_add_one; omega : E.genus = E.d) ▸ E.isOfType
  have ha := isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_lower E) m
  obtain ⟨b, hb, hd⟩ := GradingAgreement.exists_dual_system hS ha
  obtain ⟨Φ, hΦ, hoff⟩ := exists_isotopy_notMem (M := N)
    (N := ⟨c, hc.target, disjoint_source_of_shrunk hc N.disjoint⟩) hc (c := ![E.lower, b])
    (Fin.forall_fin_two.2 ⟨isDiagramFamily_lower E, isDiagramFamily_of_isAttachingFamily hk hb⟩)
  have hw : Φ 1 (E.w m) = E.w m := hΦ.eq_of_notMem 1 _ fun h =>
    disjoint_left.1 N.disjoint h.1 (.inr ⟨m, rfl⟩)
  exact ⟨fun i => Φ 1 ∘ E.lower i, fun i => Φ 1 ∘ b i, hw ▸ isAttachingFamily_moved ha,
    hw ▸ isAttachingFamily_moved hb, hd.diffeomorph_comp (fun i => (ha.1 i).contMDiff)
      (fun i => (hb.1 i).contMDiff) (Φ 1), hoff 0, hoff 1⟩

/-- Dual systems stay dual with the coordinate circles of the torus. -/
theorem _root_.FloerTheory.GradingAgreement.IsDualPair.modelCircles {a b : CircleFamily E}
    (hd : IsDualPair a b) (ha : ∀ i t, a i t ∉ (c.coord 0).source)
    (hb : ∀ i t, b i t ∉ (c.coord 0).source) :
    IsDualPair (modelCircles E c a torusLower) (modelCircles E c b torusUpper) := by
  have ha' := fun i t => mem_oldMap_source (ha i t)
  have hb' := fun i t => mem_oldMap_source (hb i t)
  have hl : ∀ t, torusLower t ∉ (torusCoordinates.coord 0).source :=
    isHandleTriple_twist.notMem 0
  have hu : ∀ t, torusUpper t ∉ (torusCoordinates.coord 0).source :=
    isHandleTriple_twist.notMem 1
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j s t e => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        simpa [Stab.modelCircles] using (disjoint_range_oldMap_newMap hc.target (hb' j) hl).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa [Stab.modelCircles] using disjoint_range_oldMap_newMap hc.target (ha' i) hu
      | cast j =>
        simp only [Stab.modelCircles, Fin.snoc_castSucc]
        refine disjoint_left.2 ?_
        rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
        exact disjoint_left.1 (hd.disjoint i j fun e => hij (congrArg Fin.castSucc e)) ⟨s, rfl⟩
          ⟨t, (oldMap c).injOn (hb' j t) (ha' i s) ht⟩
  · induction i using Fin.lastCases with
    | last =>
      obtain ⟨p, hp⟩ := isHandleTriple_twist.meet_once 0 1 (by decide)
      refine ⟨newMap c p, ?_⟩
      simp only [Stab.modelCircles, Fin.snoc_last, range_comp]
      rw [← (newMap c).injOn.image_inter
        (range_subset_iff.2 fun t => mem_newMap_source hc.target (hl t))
        (range_subset_iff.2 fun t => mem_newMap_source hc.target (hu t))]
      exact (congrArg _ hp).trans image_singleton
    | cast i =>
      obtain ⟨p, hp⟩ := hd.meet_once i
      refine ⟨oldMap c p, ?_⟩
      simp only [Stab.modelCircles, Fin.snoc_castSucc, range_comp]
      rw [← (oldMap c).injOn.image_inter (range_subset_iff.2 (ha' i)) (range_subset_iff.2 (hb' i)),
        hp, image_singleton]
  · exact crossingSign_ne_zero_iff.2 <| crosses_modelCircles hc.target ha hb
      (fun i j s t e => crossingSign_ne_zero_iff.1 (hd.transverse i j s t e)) hl hu
      (isHandleTriple_twist.transverse 0 1 (by decide)) i j s t e

/-- **A pairing over the one of the surface**: the pairing with a class that does not see the
torus. -/
theorem IsClassPairing.isPairingOver (hk : E.k = 1) {u : C(E.Surface, Circle)}
    {u' : C(ModelSurface c, Circle)} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    {χ' : C(ModelSurface c, AddCircle (1 : ℝ)) →+ ℝ} (h : IsClassPairing χ (cls u))
    (h' : IsClassPairing χ' (cls u')) (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1) :
    IsPairingOver c χ χ' where
  apply_realClass := h'.apply_realClass
  apply_eq {v v'} hv := by
    have := E.isOfType.compactSpace
    have hS : _root_.Surface.IsOfType E.Surface E.d 0 0 :=
      (by have := E.d_add_one; omega : E.genus = E.d) ▸ E.isOfType
    have hS' := isOfType_modelSurface c hS
    have := hS'.compactSpace
    have m : Fin E.k := ⟨0, by omega⟩
    obtain ⟨a, b, ha, hb, hd, ha0, hb0⟩ := exists_isDualPair_notMem hc hk m
    have hw : E.w m ∉ (c.coord 0).source := fun h =>
      disjoint_left.1 (disjoint_source_of_shrunk hc N.disjoint) h (.inr ⟨m, rfl⟩)
    have ha' : IsAttachingFamily (modelCircles E c a torusLower) (oldMap c (E.w m)) :=
      isAttachingFamily_modelCircles hc.target ha ha0 hw isHandleTriple_twist 0
    have hb' : IsAttachingFamily (modelCircles E c b torusUpper) (oldMap c (E.w m)) :=
      isAttachingFamily_modelCircles hc.target hb hb0 hw isHandleTriple_twist 1
    rw [h'.apply hS' (hd.modelCircles hc ha0 hb0) ha' hb', h.apply hS hd ha hb, neg_inj,
      Int.cast_inj]
    -- the new circles do not count, the old ones count as before
    have hnew : ∀ γ : C(Circle, ModelSurface c), (∀ t, ∃ y ∉ (torusCoordinates.coord 0).source,
        γ t = newMap c y) → degree γ (cls u') = 0 := fun γ hγ => by
      rw [degree_cls, show u'.comp γ = 1 from ContinuousMap.ext fun t => by
        obtain ⟨y, hy, e⟩ := hγ t
        exact (congrArg u' e).trans (hu' y hy)]
      exact Circle.degree_const 1
    have hold : ∀ {w : C(E.Surface, Circle)} {w' : C(ModelSurface c, Circle)}
        {γ : C(Circle, E.Surface)} {γ' : C(Circle, ModelSurface c)},
        (∀ x ∉ (c.coord 0).source, w' (oldMap c x) = w x) → (∀ t, γ t ∉ (c.coord 0).source) →
        (∀ t, γ' t = oldMap c (γ t)) → degree γ' (cls w') = degree γ (cls w) :=
      fun {w w' γ γ'} hw hγ hγ' => by
      rw [degree_cls, degree_cls]
      exact congrArg _ (ContinuousMap.ext fun t => (congrArg w' (hγ' t)).trans (hw _ (hγ t)))
    have ea : ∀ i t, modelCircles E c a torusLower (Fin.castSucc i) t = oldMap c (a i t) :=
      fun i t => by simp only [modelCircles, Fin.snoc_castSucc, comp_apply]
    have eb : ∀ i t, modelCircles E c b torusUpper (Fin.castSucc i) t = oldMap c (b i t) :=
      fun i t => by simp only [modelCircles, Fin.snoc_castSucc, comp_apply]
    have hl := hnew (circleMap (ha'.1 (Fin.last _))) fun t =>
      ⟨_, isHandleTriple_twist.notMem 0 t, by simp [modelCircles]⟩
    have hr := hnew (circleMap (hb'.1 (Fin.last _))) fun t =>
      ⟨_, isHandleTriple_twist.notMem 1 t, by simp [modelCircles]⟩
    simp only [dualValue, Fin.sum_univ_castSucc]
    rw [hl, hr, mul_zero, mul_zero, sub_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hA : ∀ t, circleMap (ha'.1 (Fin.castSucc i)) t = oldMap c (circleMap (ha.1 i) t) := ea i
    have hB : ∀ t, circleMap (hb'.1 (Fin.castSucc i)) t = oldMap c (circleMap (hb.1 i) t) := eb i
    have hI : algebraicIntersection (circleMap (ha'.1 (Fin.castSucc i)))
        (circleMap (hb'.1 (Fin.castSucc i))) =
        algebraicIntersection (circleMap (ha.1 i)) (circleMap (hb.1 i)) := by
      rw [show ⇑(circleMap (ha'.1 (Fin.castSucc i))) = oldMap c ∘ circleMap (ha.1 i) from funext hA,
        show ⇑(circleMap (hb'.1 (Fin.castSucc i))) = oldMap c ∘ circleMap (hb.1 i) from funext hB]
      exact algebraicIntersection_oldMap (fun t => mem_oldMap_source (ha0 i t))
        fun t => mem_oldMap_source (hb0 i t)
    rw [hI, hold hu (ha0 i) hA, hold hu (hb0 i) hB]
    have key {γ : C(Circle, E.Surface)} {γ' : C(Circle, ModelSurface c)}
        (hγ : ∀ t, γ t ∉ (c.coord 0).source) (hγ' : ∀ t, γ' t = oldMap c (γ t)) :
        degree γ' (angleClass v') = degree γ (angleClass v) :=
      hold (w := (⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ :
        C(AddCircle (1 : ℝ), Circle)).comp v) (w' := (⟨AddCircle.toCircle,
        AddCircle.continuous_toCircle⟩ : C(AddCircle (1 : ℝ), Circle)).comp v')
        (fun x hx => congrArg _ (hv x hx)) hγ hγ'
    rw [key (ha0 i) hA, key (hb0 i) hB]

section Class

open BasedSurface

variable {F F' : BasedSurface} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {K : Cut F'} {β : Diffeo F K.base}

/-- **A class over the one of the surface** that is constant on the torus. -/
theorem exists_modelClass (hK : K.curve.range = d' '' (newMap c '' range torusLower))
    (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x))) (κ : H1 K.base) :
    ∃ (κ' : H1 F') (u : C(E.Surface, Circle)) (u' : C(ModelSurface c, Circle)),
      K.LiftsClass κ κ' ∧ pullback (d.toHomeomorph : C(E.Surface, F)) (β.pullback κ) = cls u ∧
      pullback (d'.toHomeomorph : C(ModelSurface c, F')) κ' = cls u' ∧
      (∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x) ∧
      ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1 := by
  obtain ⟨v₀, rfl⟩ := cls_surjective κ
  -- a map for the class that is one near the disc
  let e : closedBall (0 : ℂ) 2 → K.base := fun z => β (d ((N.coord.coord 0).symm z))
  have hb : closedBall (0 : ℂ) 2 ⊆ (N.coord.coord 0).target :=
    N.target ▸ closedBall_subset_ball (by norm_num)
  have hec : Continuous e := β.toDiffeomorph.continuous.comp <| d.continuous.comp
    (((N.coord.coord 0).continuousOn_symm.mono hb).domRestrict)
  have he : Topology.IsClosedEmbedding e := by
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 2)
    exact hec.isClosedEmbedding fun z w h => Subtype.ext <| (N.coord.coord 0).symm.injOn (hb z.2)
      (hb w.2) (d.injective (β.toDiffeomorph.injective h))
  have := (convex_closedBall (0 : ℂ) 2).contractibleSpace ⟨0, by simp⟩
  obtain ⟨Γ, hΓ⟩ := isNull_of_contractibleSpace (v₀.comp ⟨e, hec⟩)
  obtain ⟨v, hv, hv1⟩ := exists_eventually_eq_one he v₀ (f := Γ) hΓ
  have hdisc : ∀ x ∈ (c.coord 0).source, ∀ᶠ y in 𝓝 (β (d x)), v y = 1 := fun x hx => by
    obtain ⟨h₁, h₂⟩ := (hc.mem_source x).1 hx
    have h := hv1 ⟨N.coord.coord 0 x, mem_closedBall_zero_iff.2 (by linarith)⟩
    rwa [show e _ = β (d x) from congrArg (β <| d ·) ((N.coord.coord 0).left_inv h₁)] at h
  -- it is a map of the surface with the handle
  have hoff : ∀ x ∉ (c.coord 0).source, d' (oldMap c x) ∉ K.curve.range := fun x hx h => by
    obtain ⟨p, hp, h⟩ := hK ▸ h
    exact oldMap_notMem_newMap_image c (mem_oldMap_source hx) (disjoint_right.2
      (forall_mem_range.2 (isHandleTriple_twist.notMem 0))) hc.target (d'.injective h ▸ hp)
  obtain ⟨u, hu1, hu⟩ := K.exists_comp_toFun (u := v) fun z hz => by
    obtain ⟨x, rfl⟩ : ∃ x, β (d x) = z :=
      (β.toDiffeomorph.surjective.comp d.surjective) z
    refine hdisc x (by_contra fun hx => ?_)
    rw [hβ x hx] at hz
    exact K.cap.mapsTo_toFun (hoff x hx) hz
  refine ⟨cls u, v.comp ⟨fun x => β (d x), β.toDiffeomorph.continuous.comp d.continuous⟩,
    u.comp (d'.toHomeomorph : C(ModelSurface c, F')), ⟨v, u, hv, rfl, hu⟩, ?_,
    pullback_cls _ _, fun x hx => ?_, fun y hy => ?_⟩
  · rw [← hv, Diffeo.pullback, pullback_cls, pullback_cls]
    rfl
  · exact (hu _ (hoff x hx)).trans (congrArg v (hβ x hx)).symm
  · by_cases h : d' (newMap c y) ∈ K.curve.range
    · exact hu1 _ h
    refine (hu _ h).trans ?_
    obtain ⟨x, hx⟩ : ∃ x, β (d x) = K.cap.toFun (d' (newMap c y)) :=
      (β.toDiffeomorph.surjective.comp d.surjective) _
    rw [← hx]
    refine (hdisc x (by_contra fun hxs => ?_)).self_of_nhds
    rw [hβ x hxs] at hx
    exact oldMap_notMem_newMap_image c (mem_oldMap_source hxs) (disjoint_singleton_right.2 hy)
      hc.target ⟨y, rfl, (d'.injective (K.cap.leftInvOn.injOn (hoff x hxs) h hx)).symm⟩

/-- **Pairings over those of a pair** of handlebodies, for the two pairs with one more handle on
both sides. -/
theorem exists_isPairingOver (hk : E.k = 1)
    (hK : K.curve.range = d' '' (newMap c '' range torusLower))
    (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x))) {P : BodyPair F}
    {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} (hχ : χ ∈ pairPairings d P) :
    ∃ χ', IsPairingOver c χ χ' ∧
      χ' ∈ pairPairings (E := N.model hc) d' (.sum K (.move β P)) ∧
      ∀ e : K.Dual, χ' ∈ pairPairings (E := N.model hc) d' (.bend K e (.move β P)) := by
  obtain ⟨κ, hκ, h⟩ := hχ
  obtain ⟨κ, rfl⟩ := β.pullback_surjective κ
  obtain ⟨κ', u, u', hκ', e, e', hu, hu'⟩ := exists_modelClass hc hK hβ κ
  have hS : _root_.Surface.IsOfType E.Surface E.d 0 0 :=
    (by have := E.d_add_one; omega : E.genus = E.d) ▸ E.isOfType
  have hS' := isOfType_modelSurface c hS
  have := hS'.compactSpace
  have m : Fin E.k := ⟨0, by omega⟩
  have ha : IsAttachingFamily (modelCircles E c E.lower torusLower) (oldMap c (E.w m)) :=
    isAttachingFamily_of_isDiagramFamily (D := N.model hc) hk (isDiagramFamily_lower _) m
  obtain ⟨χ', h'⟩ := exists_isClassPairing hS' ha
    (pullback (d'.toHomeomorph : C(ModelSurface c, F')) κ')
  have hl : β.label P.label = _ := (congrArg β.label hκ).trans (β.label_chernLabel ..)
  exact ⟨χ', (e ▸ h).isPairingOver hc hk (e' ▸ h') hu hu',
    ⟨κ', (congrArg (K.label _) hl).trans (Cut.label_chernLabel hκ'), h'⟩,
    fun _ => ⟨κ', (congrArg (K.label _) hl).trans (Cut.label_chernLabel_dual hκ'), h'⟩⟩

end Class

end FurtherProofs.FloerNaturality

end
