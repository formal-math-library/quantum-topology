import Canon.Bridge.Proofs.Export.Skein.VerticalLift
import Canon.Export.Skein.VerticalLift
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Regular

/-!
# Regular tangles over a surface and vertical lifts of diagrams

In the proofs a tangle over a surface consists of framed curves, and it is regular when its framing
is vertical and its shadow has finitely many double points, which lie in the interior and are
transversal.  Officially a stated tangle consists of bands, and it is the vertical lift of a diagram
when the bands are vertical and the curves below them have only transversal double points in the
interior.  A stated tangle of the first kind is regular if and only if its framing is vertical and
its bands of some width, at its heights and with its signs, are a vertical lift of its shadow.

## Main results

* `Published2.Links.RegularTangle.isRegular_iff`: regular tangles are the vertical lifts.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Published2.Links.RegularTangle

open Export Canon Canon.Skein
open _root_.Skein.HomotopicMulticurves (MarkedCurve.domain)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

/-- The components of a tangle, the loops before the arcs, with the information which are loops. -/
def isLoop (T : Tangle F) : Fin (T.numLoops + T.numArcs) → Bool :=
  Fin.append (fun _ => true) fun _ => false

/-- The curves on the surface below the components of a tangle. -/
def shadow (T : Tangle F) : Fin (T.numLoops + T.numArcs) → ℝ → F :=
  Fin.append (loopShadow T) (arcShadow T)

/-- The points of the components of a tangle. -/
def point (T : Tangle F) : Fin (T.numLoops + T.numArcs) → ℝ → F × ℝ :=
  Fin.append (fun i t => (T.loop i t).proj) fun j t => (T.arc j t).proj

theorem shadow_castAdd (i : Fin T.numLoops) : shadow T (Fin.castAdd _ i) = loopShadow T i :=
  Fin.append_left ..

theorem shadow_natAdd (j : Fin T.numArcs) : shadow T (Fin.natAdd _ j) = arcShadow T j :=
  Fin.append_right ..

theorem point_castAdd (i : Fin T.numLoops) (t : ℝ) :
    point T (Fin.castAdd _ i) t = (T.loop i t).proj :=
  congrFun (Fin.append_left ..) t

theorem point_natAdd (j : Fin T.numArcs) (t : ℝ) :
    point T (Fin.natAdd _ j) t = (T.arc j t).proj :=
  congrFun (Fin.append_right ..) t

theorem domain_castAdd (i : Fin T.numLoops) :
    MarkedCurve.domain (isLoop T (Fin.castAdd _ i)) = univ := by
  simp [isLoop, MarkedCurve.domain]

theorem domain_natAdd (j : Fin T.numArcs) :
    MarkedCurve.domain (isLoop T (Fin.natAdd _ j)) = Icc 0 1 := by
  simp [isLoop, MarkedCurve.domain]

theorem point_fst (k) (t : ℝ) : (point T k t).1 = shadow T k t := by
  induction k using Fin.addCases <;> simp [point, shadow, loopShadow, arcShadow]

/-- The points of a tangle are those of its components. -/
theorem mem_image_iff {y : F × ℝ} :
    y ∈ T.image ↔ ∃ k, ∃ t ∈ MarkedCurve.domain (isLoop T k), point T k t = y := by
  rw [Tangle.mem_image_iff_componentImage]
  constructor
  · rintro ⟨i | j, h⟩
    · obtain ⟨t, rfl⟩ := h
      exact ⟨Fin.castAdd _ i, t, by simp [domain_castAdd], point_castAdd i t⟩
    · obtain ⟨t, ht, rfl⟩ := h
      exact ⟨Fin.natAdd _ j, t, by rwa [domain_natAdd], point_natAdd j t⟩
  · rintro ⟨k, t, ht, rfl⟩
    induction k using Fin.addCases with
    | left i => exact ⟨.inl i, t, (point_castAdd i t).symm⟩
    | right j => exact ⟨.inr j, t, by rwa [domain_natAdd] at ht, (point_natAdd j t).symm⟩

/-- Two parameters give one point of a tangle if and only if they are the same parameter. -/
theorem point_eq_iff {k l} {s t : ℝ} (hs : s ∈ MarkedCurve.domain (isLoop T k))
    (ht : t ∈ MarkedCurve.domain (isLoop T l)) :
    point T k s = point T l t ↔ IsSameParameter (isLoop T) k s l t := by
  have h := T.isTangleBand
  constructor
  · intro e
    induction k using Fin.addCases with
    | left i =>
      induction l using Fin.addCases with
      | left j =>
        rw [point_castAdd, point_castAdd] at e
        obtain ⟨rfl, z, hz⟩ := h.loops.injective i j s t e
        exact ⟨rfl, .inr ⟨by simp [isLoop], z, hz⟩⟩
      | right j =>
        rw [point_castAdd, point_natAdd] at e
        exact absurd e (h.disjoint i j s t (by rwa [domain_natAdd] at ht))
    | right i =>
      rw [domain_natAdd] at hs
      induction l using Fin.addCases with
      | left j =>
        rw [point_castAdd, point_natAdd] at e
        exact absurd e.symm (h.disjoint j i t s hs)
      | right j =>
        rw [domain_natAdd] at ht
        rw [point_natAdd, point_natAdd] at e
        obtain ⟨rfl, rfl⟩ := h.injective i j s hs t ht e
        exact ⟨rfl, .inl rfl⟩
  · rintro ⟨rfl, rfl | ⟨hl, z, rfl⟩⟩
    · rfl
    · induction k using Fin.addCases with
      | left i =>
        rw [point_castAdd, point_castAdd]
        simpa using congrArg (·.proj) ((h.loops.periodic i).int_mul z s).symm
      | right i => simp [isLoop] at hl

theorem contMDiff_loopShadow (i : Fin T.numLoops) : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (loopShadow T i) :=
  contMDiff_shadow.comp (T.isTangleBand.loops.smooth i)

theorem contMDiffOn_arcShadow (j : Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (arcShadow T j) (Icc 0 1) :=
  contMDiff_shadow.comp_contMDiffOn (T.isTangleBand.smooth j)

section Branch

variable [T2Space F]

/-- A parameter over the interior has a branch through its point, which moves on the surface with
the velocity of the shadow. -/
theorem exists_branch (hT : T.IsVertical) {k} {s : ℝ} (hs : s ∈ MarkedCurve.domain (isLoop T k))
    (hi : (𝓡∂ 2).IsInteriorPoint (shadow T k s)) : ∃ γ, T.IsBranch γ (point T k s) ∧
      Tangle.shadowVelocityZero γ =
        mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (shadow T k) (MarkedCurve.domain (isLoop T k)) s (1 : ℝ) := by
  -- the shadow of a branch is a translate of the shadow of the tangle
  have key (γ : ℝ → F × ℝ) (hd : MarkedCurve.domain (isLoop T k) ∈ 𝓝 s)
      (hk : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ (shadow T k) s) {r : ℝ} (hr : 0 < r)
      (h : ∀ u, |u| ≤ r → (γ u).1 = shadow T k (s + u)) :
      Tangle.shadowVelocityZero γ =
        mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (shadow T k) (MarkedCurve.domain (isLoop T k)) s (1 : ℝ) := by
    have he : (fun u => (γ u).1) =ᶠ[𝓝 0] shadow T k ∘ fun u => s + u := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with u hu
      exact h u (by simpa using (Metric.mem_ball.1 hu).le)
    have hc := curveVelocity_comp (I := 𝓡∂ 2) (γ := shadow T k) (h := fun u => s + u)
      (t := (0 : ℝ)) (by simpa using hk.mdifferentiableAt (by simp)) (by fun_prop)
    have hd1 : deriv (fun u => s + u) (0 : ℝ) = 1 := by simp
    rw [hd1, add_zero, one_smul] at hc
    rw [mfderivWithin_of_mem_nhds hd, Tangle.shadowVelocityZero, curveVelocity, he.mfderiv_eq]
    exact hc
  induction k using Fin.addCases with
  | left i =>
    obtain ⟨γ, hγ, r, hr, h⟩ := Tangle.exists_branch_loop hT i s
    refine ⟨γ, by rwa [point_castAdd], key γ (by simp [domain_castAdd]) ?_ hr fun u hu => ?_⟩
    · rw [shadow, Fin.append_left]
      exact contMDiff_loopShadow i s
    · rw [(h u hu).2, ← point_fst, point_castAdd]
      rfl
  | right j =>
    rw [domain_natAdd] at hs
    have hs' : s ∈ Ioo (0 : ℝ) 1 := by
      refine (Tangle.exists_endTime_eq hs).resolve_right ?_
      rintro ⟨b, rfl⟩
      rw [shadow, Fin.append_right] at hi
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
        (T.isTangleBand.end_boundary j b)
    have hn : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs'.1 hs'.2
    obtain ⟨γ, hγ, r, hr, h⟩ := Tangle.exists_branch_arc hT j hs'
    refine ⟨γ, by rwa [point_natAdd], key γ (by rwa [domain_natAdd]) ?_ hr fun u hu => ?_⟩
    · rw [shadow, Fin.append_right]
      exact (contMDiffOn_arcShadow j).contMDiffAt hn
    · rw [(h u hu).2, ← point_fst, point_natAdd]
      rfl

end Branch

/-- A branch of a tangle is a curve in it. -/
theorem isCurveThrough {γ : ℝ → F × ℝ} {y : F × ℝ} (h : T.IsBranch γ y) : T.IsCurveThrough γ y :=
  ⟨.of_forall fun u => h.smooth u, h.zero, .of_forall h.mem⟩

/-- Points of a tangle over one point of the surface are far apart, compared with the width `ρ`. -/
def HasGap (T : Tangle F) (ρ : ℝ) : Prop :=
  ∀ y ∈ T.image, ∀ z ∈ T.image, y ≠ z → y.1 = z.1 → 2 * ρ < |y.2 - z.2|

/-- The points over the double points of a regular tangle have a gap. -/
theorem exists_hasGap (hT : T.IsRegular) : ∃ ρ > 0, ∀ σ > 0, σ ≤ ρ → HasGap T σ := by
  have hfin : {y ∈ T.image | y.1 ∈ T.shadowCrossings}.Finite := by
    refine (hT.finite.biUnion fun x hx => ?_ : (⋃ x ∈ T.shadowCrossings,
      {y ∈ T.image | y.1 = x}).Finite).subset fun y hy => mem_biUnion hy.2 ⟨hy.1, rfl⟩
    obtain ⟨y, hy, z, hz, hne, hyx, hzx⟩ := id hx
    refine (toFinite {y, z}).subset fun w hw => ?_
    rcases (hT.transverse x hx).noTriple y hy z hz w hw.1 hyx hzx hw.2 with h | h | h
    · exact absurd h hne
    · exact .inl h.symm
    · exact .inr h.symm
  have := hfin.to_subtype
  obtain ⟨ρ, hρ, h⟩ := exists_width
    (fun y : {y ∈ T.image | y.1 ∈ T.shadowCrossings} => (y : F × ℝ).2)
    (fun y z => (y : F × ℝ).1 = (z : F × ℝ).1)
    fun y z hne e e' => hne (Subtype.ext (Prod.ext e e'))
  refine ⟨ρ, hρ, fun σ hσ hle y hy z hz hne e => ?_⟩
  exact h σ hσ hle ⟨y, hy, y, hy, z, hz, hne, rfl, e.symm⟩ ⟨z, hz, y, hy, z, hz, hne, e, rfl⟩
    (fun e' => hne (congrArg Subtype.val e')) e

theorem contDiff_loopHeight (i : Fin T.numLoops) : ContDiff ℝ ∞ fun t => (T.loop i t).height :=
  contMDiff_iff_contDiff.1 (contMDiff_height.comp (T.isTangleBand.loops.smooth i))

theorem contDiffOn_arcHeight (j : Fin T.numArcs) :
    ContDiffOn ℝ ∞ (fun t => (T.arc j t).height) (Icc 0 1) :=
  contMDiffOn_iff_contDiffOn.1 (contMDiff_height.comp_contMDiffOn (T.isTangleBand.smooth j))

/-- The loops of a vertically framed tangle are immersed on the surface. -/
theorem mfderiv_loopShadow_ne_zero (hT : T.IsVertical) (i : Fin T.numLoops) (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡∂ 2) (loopShadow T i) t ≠ 0 := fun he => by
  obtain ⟨c, hc, e⟩ := hT.loop i t
  have h := T.isTangleBand.loops.independent i t
  have hv := curveVelocity_prodMk_fst ((contMDiff_loopShadow i).mdifferentiableAt (x := t)
    (by simp)) ((contDiff_loopHeight i).contMDiff.mdifferentiableAt (x := t) (by simp))
  refine fst_ne_zero_of_linearIndependent hc.ne' (e ▸ h) (hv.trans ?_)
  exact congrArg (fun f => f (1 : ℝ)) he

/-- The arcs of a vertically framed tangle are immersed on the surface. -/
theorem mfderivWithin_arcShadow_ne_zero (hT : T.IsVertical) (j : Fin T.numArcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (arcShadow T j) (Icc 0 1) t ≠ 0 := fun he => by
  obtain ⟨c, hc, e⟩ := hT.arc j t ht
  have hv := arcVelocity_prodMk_fst ht
    ((contMDiffOn_arcShadow j t ht).mdifferentiableWithinAt (by simp))
    ((contDiffOn_arcHeight j).contMDiffOn.mdifferentiableOn (by simp) t ht)
  refine fst_ne_zero_of_linearIndependent hc.ne'
    (e ▸ T.isTangleBand.independent j t ht) (hv.trans ?_)
  exact congrArg (fun f => f (1 : ℝ)) he

/-- The vertical bands of a stated tangle form an official one, when its points over one point of
the surface and its ends over one boundary edge are further apart than the width of the bands. -/
theorem exists_isDiagramLift {α : Canon.Skein.StatedTangle F} (hT : α.toTangle.IsVertical) {ρ : ℝ}
    (hρ : 0 < ρ) (hgap : HasGap α.toTangle ρ)
    (hend : ∀ p q : α.End, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary F) (α.endPoint p).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) (α.endPoint q).proj.1 →
      2 * ρ < |(α.endPoint p).height - (α.endPoint q).height|) :
    ∃ K, IsBandLift α (fun i t => (α.loop i t).height) (fun j t => (α.arc j t).height) ρ K := by
  have h := α.isTangleBand
  have hl (i : Fin α.numLoops) (t : ℝ) : (α.loop i t).proj ∈ α.image :=
    mem_image_iff.2 ⟨_, t, by simp [domain_castAdd], point_castAdd i t⟩
  have ha (j : Fin α.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (α.arc j t).proj ∈ α.image :=
    mem_image_iff.2 ⟨_, t, by rwa [domain_natAdd], point_natAdd j t⟩
  refine ⟨_, _root_.Skein.isTangleParam_verticalArcs (r := fun _ => ρ)
    (_root_.Skein.isBandFamily_verticalBand (r := fun _ => ρ) (fun _ => hρ) contMDiff_loopShadow
      contDiff_loopHeight (fun i t => ?_) (fun i t => ?_) (mfderiv_loopShadow_ne_zero hT)
      (fun i i' t t' e => ?_) h.loop_interior) ?_ contMDiffOn_arcShadow
    (fun j t ht => mfderivWithin_arcShadow_ne_zero hT j ht) contDiffOn_arcHeight (fun _ => hρ)
    (fun j j' t ht t' ht' e => ?_) (fun j t ht => ⟨fun hb => ?_, ?_⟩)
    (fun j => ⟨h.end_boundary j false, h.end_boundary j true⟩) ?_, rfl⟩
  · exact congrArg (fun p : FramedPoint F => p.proj.1) (h.loops.periodic i t)
  · exact congrArg FramedPoint.height (h.loops.periodic i t)
  · by_cases hne : (α.loop i t).proj = (α.loop i' t').proj
    · exact .inl (h.loops.injective i i' t t' hne)
    · exact .inr ((two_mul ρ).symm.trans_lt (hgap _ (hl i t) _ (hl i' t') hne e))
  · refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨i, s, t, ht, rfl⟩ := hp
    obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hp'
    have e₁ := congrArg Prod.fst e
    have hg := hgap _ (ha j hq.1) _ (hl i s) (h.disjoint i j s _ hq.1).symm e₁
    exact absurd (_root_.Skein.abs_sub_le_of_verticalArc_eq hρ.le hρ.le hq.2 (abs_le.1 ht)
      (congrArg Prod.snd e)) (not_le.2 ((two_mul ρ).symm.trans_lt hg))
  · by_cases hne : (α.arc j t).proj = (α.arc j' t').proj
    · exact .inl (h.injective j j' t ht t' ht' hne)
    · exact .inr ((two_mul ρ).symm.trans_lt (hgap _ (ha j ht) _ (ha j' ht') hne e))
  · obtain ⟨b, rfl⟩ := α.mem_endTimes_of_boundary j ht hb
    cases b
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact h.end_boundary j false
    · exact h.end_boundary j true
  · have hb : ∀ t ∈ ({0, 1} : Set ℝ), ∃ b : Bool, endTime b = t := by
      rintro t (rfl | rfl)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    intro j j' t ht t' ht' e
    obtain ⟨b, rfl⟩ := hb t ht
    obtain ⟨b', rfl⟩ := hb t' ht'
    by_cases hne : (j, b) = (j', b')
    · exact .inl ⟨congrArg Prod.fst hne, congrArg endTime (congrArg Prod.snd hne)⟩
    · exact .inr ((two_mul ρ).symm.trans_lt (hend (j, b) (j', b') hne e))

/-- The points of an official stated tangle of vertical bands have a gap. -/
theorem hasGap_of_isBandLift {α : Canon.Skein.StatedTangle F} {ρ : ℝ} (hρ : 0 < ρ)
    {K : _root_.Skein.StatedSurfaceTangle (𝓡∂ 2) F}
    (hK : IsBandLift α (fun i t => (α.loop i t).height) (fun j t => (α.arc j t).height) ρ K) :
    HasGap α.toTangle ρ := by
  obtain ⟨⟨⟨hc, -, -, ha, -, hd⟩, -⟩, -⟩ := hK
  intro y hy z hz hne e
  by_contra! hle
  obtain ⟨r, hr, hz2⟩ : ∃ r, |r| ≤ 1 ∧ y.2 + ρ * r = z.2 + ρ * -r := by
    refine ⟨(z.2 - y.2) / (2 * ρ), ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ρ), abs_sub_comm]
    exact div_le_one_of_le₀ hle (by positivity)
  have hr' : |-r| ≤ 1 := (abs_neg r).trans_le hr
  refine hne ?_
  have hpt : ((y.1, y.2 + ρ * r) : F × ℝ) = (z.1, z.2 + ρ * -r) := Prod.ext e hz2
  obtain ⟨k, s, hs, rfl⟩ := mem_image_iff.1 hy
  obtain ⟨l, t, ht, rfl⟩ := mem_image_iff.1 hz
  induction k using Fin.addCases with
  | left i =>
    induction l using Fin.addCases with
    | left j =>
      rw [point_castAdd, point_castAdd] at hpt
      obtain ⟨rfl, -, k, rfl⟩ := hc.2.2.2.1 i j s r t (-r) hr hr' hpt
      refine (point_eq_iff hs ht).2 ⟨rfl, .inr ⟨by simp [isLoop], k, rfl⟩⟩
    | right j =>
      rw [point_castAdd, point_natAdd] at hpt
      rw [domain_natAdd] at ht
      exact (disjoint_left.1 hd ⟨i, s, r, hr, hpt⟩
        (mem_iUnion.2 ⟨j, (t, -r), ⟨ht, abs_le.1 hr'⟩, rfl⟩)).elim
  | right i =>
    rw [domain_natAdd] at hs
    induction l using Fin.addCases with
    | left j =>
      rw [point_castAdd, point_natAdd] at hpt
      exact (disjoint_left.1 hd ⟨j, t, -r, hr', hpt.symm⟩
        (mem_iUnion.2 ⟨i, (s, r), ⟨hs, abs_le.1 hr⟩, rfl⟩)).elim
    | right j =>
      rw [domain_natAdd] at ht
      rw [point_natAdd, point_natAdd] at hpt
      obtain ⟨rfl, h⟩ := ha i j (s, r) ⟨hs, abs_le.1 hr⟩ (t, -r) ⟨ht, abs_le.1 hr'⟩ hpt
      rw [(Prod.mk.inj h).1]

/-- A tangle whose points over one point of the surface have a gap and lie on transversal branches
has finitely many double points. -/
theorem finite_shadowCrossings [T2Space F] {ρ : ℝ} (hρ : 0 < ρ) (hgap : HasGap T ρ)
    (h : ∀ y ∈ T.image, ∀ z ∈ T.image, y ≠ z → y.1 = z.1 → ∃ γ δ, T.IsBranch γ y ∧ T.IsBranch δ z ∧
      LinearIndependent ℝ ![Tangle.shadowVelocityZero γ, Tangle.shadowVelocityZero δ]) :
    T.shadowCrossings.Finite := by
  let D : Set ((F × ℝ) × F × ℝ) :=
    T.image ×ˢ T.image ∩ {p | p.1.1 = p.2.1 ∧ 2 * ρ ≤ |p.1.2 - p.2.2|}
  have hD : IsCompact D := (Tangle.isCompact_image.prod Tangle.isCompact_image).inter_right
    ((isClosed_eq (f := fun p : (F × ℝ) × F × ℝ => p.1.1) (g := fun p => p.2.1)
      (by fun_prop) (by fun_prop)).inter (isClosed_le (f := fun _ => 2 * ρ)
        (g := fun p : (F × ℝ) × F × ℝ => |p.1.2 - p.2.2|) (by fun_prop) (by fun_prop)))
  obtain ⟨t, -, ht⟩ := hD.elim_nhdsWithin_subcover (fun p => {p}) fun p hp => by
    obtain ⟨y, z⟩ := p
    obtain ⟨⟨hy, hz⟩, e, hle⟩ := hp
    have hne : y ≠ z := by
      rintro rfl
      simp at hle
      linarith
    obtain ⟨γ, δ, hγ, hδ, hli⟩ := h y hy z hz hne e
    obtain ⟨U, hU, V, hV, hUV⟩ := Manifold.exists_nhds_eq_of_transversal (I := 𝓡∂ 2)
      (γ := fun u => (γ u).1) (δ := fun u => (δ u).1) (s₀ := 0) (t₀ := 0)
      ((Tangle.contMDiffAt_fst_comp (hγ.smooth 0)).of_le (by simp))
      ((Tangle.contMDiffAt_fst_comp (hδ.smooth 0)).of_le (by simp))
      (by rw [hγ.zero, hδ.zero, e]) hli
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨ε', hε', hεV⟩ := Metric.mem_nhds_iff.1 hV
    have h₁ : ∀ᶠ p in 𝓝[T.image ×ˢ T.image] (y, z),
        (∃ u, |u| < ε ∧ γ u = p.1) ∧ ∃ v, |v| < ε' ∧ δ v = p.2 := by
      rw [nhdsWithin_prod_eq]
      exact (hγ.covers ε hε).prod_mk (hδ.covers ε' hε')
    filter_upwards [h₁.filter_mono (nhdsWithin_mono _ inter_subset_left), self_mem_nhdsWithin]
      with p ⟨⟨u, hu, eu⟩, v, hv, ev⟩ hp
    obtain ⟨rfl, rfl⟩ := hUV u (hεU (by simpa using hu)) v (hεV (by simpa using hv))
      (by rw [eu, ev]; exact hp.2.1)
    exact Prod.ext (eu.symm.trans hγ.zero) (ev.symm.trans hδ.zero)
  refine (t.finite_toSet.image fun p => p.1.1).subset ?_
  rintro x ⟨y, hy, z, hz, hne, rfl, e⟩
  obtain ⟨p, hp, hyz⟩ := mem_iUnion₂.1
    (ht ⟨⟨hy, hz⟩, e.symm, (hgap y hy z hz hne e.symm).le⟩ : (y, z) ∈ _)
  exact ⟨p, hp, by rw [← eq_of_mem_singleton hyz]⟩

/-- **Regular tangles are the vertical lifts of diagrams.**  A stated tangle is regular if and only
if its framing is vertical and its vertical bands of some width, at its heights and with its signs,
are a vertical lift of the diagram whose curves are its shadow. -/
theorem isRegular_iff [T2Space F] (α : Canon.Skein.StatedTangle F) :
    α.toTangle.IsRegular ↔ α.toTangle.IsVertical ∧
      ∃ K, IsDiagramLift α K ∧ IsVerticalLift K (isLoop α.toTangle) (shadow α.toTangle) := by
  constructor
  · intro hα
    refine ⟨hα.isVertical, ?_⟩
    obtain ⟨ρ₁, hρ₁, hgap⟩ := exists_hasGap hα
    obtain ⟨ρ₂, hρ₂, hend⟩ := exists_width_height α
    obtain ⟨K, hK⟩ := exists_isDiagramLift hα.isVertical (lt_min hρ₁ hρ₂)
      (hgap _ (lt_min hρ₁ hρ₂) (min_le_left _ _)) (hend _ (lt_min hρ₁ hρ₂) (min_le_right _ _))
    refine ⟨K, ⟨_, lt_min hρ₁ hρ₂, hK⟩, fun k => ?_, fun k s hs l t ht e hne => ?_, ?_⟩
    · induction k using Fin.addCases with
      | left i =>
        rw [shadow_castAdd, domain_castAdd]
        exact ⟨(contMDiff_loopShadow i).contMDiffOn, fun t _ => by
          rw [mfderivWithin_univ]
          exact mfderiv_loopShadow_ne_zero hα.isVertical i t, fun _ t =>
            congrArg (fun p : FramedPoint F => p.proj.1) (α.isTangleBand.loops.periodic i t)⟩
      | right j =>
        rw [shadow_natAdd, domain_natAdd]
        exact ⟨contMDiffOn_arcShadow j,
          fun t ht => mfderivWithin_arcShadow_ne_zero hα.isVertical j ht, fun h => by
            simp [isLoop] at h⟩
    · have hne' : point α.toTangle k s ≠ point α.toTangle l t := fun h =>
        hne ((point_eq_iff hs ht).1 h)
      have hk := mem_image_iff.2 ⟨k, s, hs, rfl⟩
      have hl := mem_image_iff.2 ⟨l, t, ht, rfl⟩
      have hx := hα.transverse (shadow α.toTangle k s)
        ⟨_, hk, _, hl, hne', point_fst k s, (point_fst l t).trans e.symm⟩
      have hi := hx.interior
      obtain ⟨γ, hγ, hγ'⟩ := exists_branch hα.isVertical hs hi
      obtain ⟨δ, hδ, hδ'⟩ := exists_branch hα.isVertical ht (e ▸ hi)
      refine ⟨((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi, ?_, fun j u hu e' => ?_⟩
      · rw [← hγ', ← hδ']
        exact hx.linearIndependent hγ hδ hne' (point_fst k s) ((point_fst l t).trans e.symm)
      · rcases hx.noTriple _ hk _ hl _ (mem_image_iff.2 ⟨j, u, hu, rfl⟩) (point_fst k s)
          ((point_fst l t).trans e.symm) ((point_fst j u).trans e') with h | h | h
        · exact absurd h hne'
        · exact .inl ((point_eq_iff hs hu).1 h)
        · exact .inr ((point_eq_iff ht hu).1 h)
    · refine ⟨fun k t => (point α.toTangle k t).2, _, lt_min hρ₁ hρ₂, fun k => ?_, ?_⟩
      · induction k using Fin.addCases with
        | left i =>
          simp only [point_castAdd, domain_castAdd]
          exact ⟨(contDiff_loopHeight i).contDiffOn, fun _ t =>
            congrArg FramedPoint.height (α.isTangleBand.loops.periodic i t)⟩
        | right j =>
          simp only [point_natAdd, domain_natAdd]
          exact ⟨contDiffOn_arcHeight j, fun h => by simp [isLoop] at h⟩
      · obtain ⟨h, rfl⟩ := hK
        ext z
        constructor
        · rintro (⟨i, s, t, ht, rfl⟩ | hz)
          · refine mem_iUnion.2 ⟨Fin.castAdd _ i, (s, t), ⟨?_, abs_le.1 ht⟩, ?_⟩
            · rw [domain_castAdd]
              trivial
            · simp only [_root_.Skein.verticalBand, shadow_castAdd, point_castAdd]
              rfl
          · obtain ⟨j, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := mem_iUnion.1 hz
            refine mem_iUnion.2 ⟨Fin.natAdd _ j, (s, t), ⟨?_, ht⟩, ?_⟩
            · rwa [domain_natAdd]
            · simp only [_root_.Skein.verticalBand, shadow_natAdd, point_natAdd]
              rfl
        · intro hz
          obtain ⟨k, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := mem_iUnion.1 hz
          induction k using Fin.addCases with
          | left i =>
            refine .inl ⟨i, s, t, abs_le.2 ht, ?_⟩
            simp only [_root_.Skein.verticalBand, shadow_castAdd, point_castAdd]
            rfl
          | right j =>
            rw [domain_natAdd] at hs
            refine .inr (mem_iUnion.2 ⟨j, (s, t), ⟨hs, ht⟩, ?_⟩)
            simp only [_root_.Skein.verticalBand, shadow_natAdd, point_natAdd]
            rfl
  · rintro ⟨hv, K, ⟨ρ, hρ, hK⟩, -, hcross, -⟩
    have hgap := hasGap_of_isBandLift hρ hK
    -- the branches through the two points over a double point
    have key (y : F × ℝ) (hy : y ∈ α.image) (z : F × ℝ) (hz : z ∈ α.image) (hne : y ≠ z)
        (e : y.1 = z.1) : (𝓡∂ 2).IsInteriorPoint y.1 ∧ (∀ w ∈ α.image, w.1 = y.1 → w = y ∨ w = z) ∧
        ∃ γ δ, α.IsBranch γ y ∧ α.IsBranch δ z ∧
          LinearIndependent ℝ ![Tangle.shadowVelocityZero γ, Tangle.shadowVelocityZero δ] := by
      obtain ⟨k, s, hs, rfl⟩ := mem_image_iff.1 hy
      obtain ⟨l, t, ht, rfl⟩ := mem_image_iff.1 hz
      rw [point_fst, point_fst] at e
      obtain ⟨hb, hli, h3⟩ := hcross k s hs l t ht e fun h => hne ((point_eq_iff hs ht).2 h)
      have hi := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hb
      obtain ⟨γ, hγ, hγ'⟩ := exists_branch hv hs hi
      obtain ⟨δ, hδ, hδ'⟩ := exists_branch hv ht (e ▸ hi)
      refine ⟨(point_fst k s).symm ▸ hi, fun w hw e' => ?_, γ, δ, hγ, hδ, ?_⟩
      · obtain ⟨j, u, hu, rfl⟩ := mem_image_iff.1 hw
        rw [point_fst, point_fst] at e'
        rcases h3 j u hu e' with h | h
        · exact .inl ((point_eq_iff hs hu).2 h).symm
        · exact .inr ((point_eq_iff ht hu).2 h).symm
      · rw [hγ', hδ']
        exact hli
    refine ⟨hv, ?_, ?_⟩
    · exact finite_shadowCrossings hρ hgap fun y hy z hz hne e => (key y hy z hz hne e).2.2
    · rintro x ⟨y, hy, z, hz, hne, rfl, e⟩
      obtain ⟨hi, h3, -⟩ := key y hy z hz hne e.symm
      refine ⟨hi, fun a ha b hb c hc ea eb ec => ?_, fun a ha b hb hab ea eb => ?_⟩
      · rcases h3 a ha ea with rfl | rfl <;> rcases h3 b hb eb with rfl | rfl <;>
          rcases h3 c hc ec with rfl | rfl <;> simp
      · obtain ⟨-, -, γ, δ, hγ, hδ, h⟩ := key a ha b hb hab (ea.trans eb.symm)
        exact ⟨γ, δ, isCurveThrough hγ, isCurveThrough hδ, h⟩

end Published2.Links.RegularTangle
