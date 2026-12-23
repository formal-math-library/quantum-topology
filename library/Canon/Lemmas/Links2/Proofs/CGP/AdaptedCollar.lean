/-
Ribbon graphs that are vertical near the boundary, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Lemmas.Links2.Proofs.CGP.VerticalCollar
import Canon.Published2.GraphEnds.Vertical

/-!
# Adapted collars

In the proofs a collar of a decorated cobordism is adapted to the ribbon graph when the graph meets
the whole collar in vertical lines over the marked points, framed by the pushed vectors of the
points: minus the tangent vector of a point of either sign, carried along the collar. Officially a graph is vertical near an end of a cobordism when this holds below some height
of the collar, with framings up to positive factors and multiples of the direction of the strand.
For a graph that ends at the marked points the exact relation is: a collar is adapted if and only if
the graph is officially vertical at all heights and the framing vectors are the pushed ones.

## Main results

* `Published2.Links.CGP.isVerticalTo_iff`: a graph that ends at the marked points is officially
  vertical below a height if and only if its strands are vertical there.
* `Published2.Links.CGP.hasAdaptedCollar_iff`, `Published2.Links.CGP.hasAdaptedInCollar_iff`: when
  the two collars of a decorated cobordism are adapted.
* `Published2.Links.CGP.isVerticalNear_of_hasAdaptedCollar`,
  `Published2.Links.CGP.isVerticalNear_of_hasAdaptedInCollar`: then the graph is officially vertical
  near the two ends.
-/

open Set Function CGP Manifold QuantumGroup.UnrolledSl2 Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CGP

/-- A derivative at the left end of the unit interval where the function is least. -/
theorem deriv_nonneg_of_left {h : ℝ → ℝ} {w : ℝ} (hd : HasDerivWithinAt h w (Icc 0 1) 0)
    (h0 : h 0 = 0) (hh : ∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ), 0 ≤ h u) : 0 ≤ w := by
  have hmin : IsLocalMinOn h (Icc 0 1) 0 := hh.mono fun u hu => h0.le.trans hu
  have := hmin.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt (y := 1)
    (mem_posTangentConeAt_of_segment_subset (by simp [segment_eq_Icc]))
  simpa using this

/-- A derivative at the right end of the unit interval where the function is least. -/
theorem deriv_nonpos_of_right {h : ℝ → ℝ} {w : ℝ} (hd : HasDerivWithinAt h w (Icc 0 1) 1)
    (h0 : h 1 = 0) (hh : ∀ᶠ u in 𝓝[Icc 0 1] (1 : ℝ), 0 ≤ h u) : w ≤ 0 := by
  have hmin : IsLocalMinOn h (Icc 0 1) 1 := hh.mono fun u hu => h0.le.trans hu
  have := hmin.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt (y := -1)
    (mem_posTangentConeAt_of_segment_subset (by simp [segment_eq_uIcc]))
  simpa using this

section Ends

variable {Y Z : Canon.ClosedOrientedManifold 2} (B : Canon.Bordism Y Z)

/-- A curve that runs only over finitely many points of the outgoing surface stays over one. -/
theorem eventually_over {γ : ℝ → B.carrier} {I : Set ℝ} {t : ℝ} (hγ : ContinuousWithinAt γ I t)
    {x : Z.carrier} {z : EuclideanHalfSpace 1} (hm : γ t = B.outCollar (x, z)) {F : Set Z.carrier}
    (hF : F.Finite) {ε : ℝ} (hε : halfLineCoord z < ε)
    (h : ∀ u ∈ I, ∀ q : Z.Collar, halfLineCoord q.2 < ε → γ u = B.outCollar q → q.1 ∈ F) :
    ∀ᶠ u in 𝓝[I] t, ∃ z', γ u = B.outCollar (x, z') := by
  have hU : {q : Z.Collar | halfLineCoord q.2 < ε ∧ q.1 ∉ F \ {x}} ∈ 𝓝 (x, z) :=
    ((isOpen_lt (continuous_halfLineCoord.comp continuous_snd) continuous_const).inter
      ((hF.subset sdiff_subset).isClosed.isOpen_compl.preimage continuous_fst)).mem_nhds
        ⟨hε, fun hx => hx.2 rfl⟩
  filter_upwards [hγ.eventually (hm ▸ B.isOpenEmbedding_outCollar.isOpenMap.image_mem_nhds hU),
    self_mem_nhdsWithin] with u ⟨q, ⟨hq, hqF⟩, hu⟩ hI
  obtain rfl : q.1 = x := by_contra fun hx => hqF ⟨h u hI q hq hu.symm, hx⟩
  exact ⟨q.2, hu.symm⟩

/-- A curve in a bordism that runs over one point of the outgoing surface is vertical in the
collar, and its velocity is that of its height. -/
theorem exists_vertical_velocity {γ : ℝ → B.carrier} {I : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) (Canon.collarModel 2) γ I t)
    (hI : UniqueMDiffWithinAt 𝓘(ℝ) I t) (ht : t ∈ I)
    {x : Z.carrier} {z : EuclideanHalfSpace 1} (hm : γ t = B.outCollar (x, z))
    (hx : ∀ᶠ u in 𝓝[I] t, ∃ z', γ u = B.outCollar (x, z')) :
    ∃ w : EuclideanSpace ℝ (Fin 1),
      mfderivWithin 𝓘(ℝ) (Canon.collarModel 2) γ I t (1 : ℝ) = collarVector B.outCollar (x, z) 0 w ∧
      ∃ h : ℝ → ℝ, h t = halfLineCoord z ∧ HasDerivWithinAt h (w 0) I t ∧
        ∀ᶠ u in 𝓝[I] t, 0 ≤ h u ∧ γ u = B.outCollar (x, halfLineMk (h u)) := by
  have : Nonempty Z.carrier := ⟨x⟩
  have hopen := B.isOpenEmbedding_outCollar.isOpen_range
  have hinv : ∀ q, invFun B.outCollar (B.outCollar q) = q :=
    leftInverse_invFun B.isOpenEmbedding_outCollar.injective
  let q : ℝ → Z.Collar := fun u => invFun B.outCollar (γ u)
  have hq : MDifferentiableWithinAt 𝓘(ℝ) (Canon.collarModel 2) q I t :=
    ((B.contMDiffOn_invFun_outCollar.contMDiffAt
      (hopen.mem_nhds ⟨(x, z), hm.symm⟩)).mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt
        t hγ
  have hqt : q t = (x, z) := by rw [show q t = invFun B.outCollar (γ t) from rfl, hm, hinv]
  have hq2 : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) (fun u => (q u).2) I t :=
    mdifferentiableAt_snd.comp_mdifferentiableWithinAt t hq
  have hev : ∀ᶠ u in 𝓝[I] t, γ u = B.outCollar (x, (q u).2) := hx.mono fun u ⟨z', hz'⟩ => by
    rw [show q u = invFun B.outCollar (γ u) from rfl, hz', hinv]
  have h1 : HasMFDerivWithinAt 𝓘(ℝ) (Canon.collarModel 2)
      (fun u => B.outCollar (x, (q u).2)) I t
      ((mfderiv (Canon.collarModel 2) (Canon.collarModel 2) B.outCollar (x, (q t).2)).comp
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod
          (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (fun u => (q u).2) I t))) :=
    (B.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)
      (x, (q t).2)).hasMFDerivAt.comp_hasMFDerivWithinAt t
        ((hasMFDerivWithinAt_const (I := 𝓘(ℝ)) (I' := 𝓡 2) x I t).prodMk
          hq2.hasMFDerivWithinAt)
  have hz : (q t).2 = z := congrArg Prod.snd hqt
  refine ⟨mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (fun u => (q u).2) I t (1 : ℝ), ?_,
    fun u => halfLineCoord (q u).2, congrArg halfLineCoord hz, ?_,
    hev.mono fun u hu => ⟨halfLineCoord_nonneg _, ?_⟩⟩
  · have h2 := (h1.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)).mfderivWithin hI
    rw [h2, hz]
    rfl
  · have hH : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord (q t).2
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
      ((EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp _ (𝓡∂ 1).hasMFDerivAt
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (fun u => (q u).2) I t
    have h3 : HasFDerivWithinAt (fun u => halfLineCoord (q u).2)
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp L) I t := by
      have h4 := HasMFDerivAt.comp_hasMFDerivWithinAt (f := fun u => (q u).2) t hH
        hq2.hasMFDerivWithinAt
      exact h4.hasFDerivWithinAt
    exact h3.hasDerivWithinAt
  · rw [halfLineMk_coord]
    exact hu

end Ends

section Graph

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] (S : DecoratedSurface r)

/-- The marked points of a surface as ends of the arcs of a ribbon graph of the proofs: of an
outgoing surface, or of an incoming one. -/
def markEnds (out : Bool) : Canon.EndPoints (Canon.UnrolledWeightModule r) S.toOther.surface :=
  { S.toOther.endPoints with
    starts := fun i => if out then S.toOther.sign i else !S.toOther.sign i }

omit [NeZero r] in
/-- An arc starts at a marked point when it leads away from the surface in the direction of the
sign of the point. -/
theorem markEnds_starts (out : Bool) (i : Fin (Nat.card S.marks)) :
    (if (markEnds S out).starts i then (1 : ℝ) else -1) =
      (if (S.mark i).positive then 1 else -1) * upRate out := by
  show (if (if out then !(S.mark i).positive else !!(S.mark i).positive) then (1 : ℝ) else -1) = _
  cases out <;> cases (S.mark i).positive <;> simp [upRate]

/-- In the collar `c` the strands over the marked points are framed by the pushed vectors of the
points: as in `CGP.CobordismGraph`, minus the tangent vector of a point of either sign. -/
def IsFramedByMarks {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
    [IsManifold (Canon.collarModel 2) ∞ M] (c : S.surface.carrier × EuclideanHalfSpace 1 → M)
    (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) M) : Prop :=
  ∀ e, ∀ t ∈ G.domain e, ∀ p ∈ S.marks, ∀ z, G.curve e t = c (p.pt, z) →
    strandFraming G e t = collarVector c (p.pt, z) (-p.vec) 0

variable {S} {out : Bool} {Y : Canon.ClosedOrientedManifold 2}
  {B : Canon.Bordism Y S.toOther.surface}
  {G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) B.carrier}

omit [NeZero r] in
/-- A derivative along the outgoing surface is one of the collar. -/
theorem differential_outFace (x : S.toOther.surface.carrier) (v : EuclideanSpace ℝ (Fin 2)) :
    Canon.differential (𝓡 2) (Canon.collarModel 2) B.outFace x v =
      collarVector B.outCollar (x, 0) v 0 := by
  have h : HasMFDerivAt (𝓡 2) (Canon.collarModel 2) B.outFace x
      ((mfderiv (Canon.collarModel 2) (Canon.collarModel 2) B.outCollar (x, 0)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0)) :=
    (B.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _).hasMFDerivAt.comp _
      ((hasMFDerivAt_id _).prodMk (hasMFDerivAt_const (0 : EuclideanHalfSpace 1) _))
  rw [Canon.differential, h.mfderiv]
  rfl

omit [NeZero r] in
/-- A strand that ends at a marked point and runs over it is vertical there. -/
theorem isVerticalAt_of_end (hG : B.HasGraphEnds G (markEnds S out)) {e : G.Strand} {t : ℝ}
    (ht : t ∈ G.domain e) {x : S.surface.carrier} (hm : G.curve e t = B.outCollar (x, 0)) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ u ∈ G.domain e, ∀ q : S.surface.carrier × EuclideanHalfSpace 1,
      0 < halfLineCoord q.2 → halfLineCoord q.2 < ε → G.curve e u = B.outCollar q →
        ∃ p ∈ S.marks, p.pt = q.1) :
    ∃ p ∈ S.marks, p.pt = x ∧ IsVerticalAt S B.outCollar out G e t p (x, 0) := by
  have himg : ∀ {u : ℝ}, u ∈ G.domain e → ∀ {y}, G.curve e u = B.outCollar (y, 0) →
      ∃ i : Fin (Nat.card S.marks), (S.mark i).pt = y := fun {u} hu {y} hy =>
    hG.mem_image y (Or.inl (mem_iUnion.2 ⟨e, u, hu, hy⟩))
  obtain ⟨j, rfl⟩ := himg ht hm
  obtain ⟨i, b, e', -, hcol, hpos, hvel, ⟨a, ha, hfr⟩, hstart⟩ := hG.marked j
  have hb1 : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
  have hpos' : G.curve e t = (G.edge i ((b : ℕ) : ℝ)).proj := hm.trans hpos.symm
  obtain l | k := e
  · exact absurd hpos' (G.loop_ne_edge l i t _ hb1)
  obtain ⟨hki, htb⟩ := Prod.ext_iff.1 (G.injOn_edge (x₁ := (k, t))
    (x₂ := (i, ((b : ℕ) : ℝ))) ht hb1 hpos')
  obtain rfl : k = i := hki
  obtain rfl : t = ((b : ℕ) : ℝ) := htb
  have hsm : ContMDiffWithinAt 𝓘(ℝ) (Canon.collarModel 2) ∞ (G.curve (Sum.inr k)) (Icc 0 1)
      ((b : ℕ) : ℝ) :=
    (Bundle.contMDiff_proj (n := ∞) (IB := Canon.collarModel 2)
      (TangentSpace (Canon.collarModel 2) : B.carrier → Type)).comp_contMDiffOn
        (G.smooth_edge k) _ hb1
  have h00 : halfLineCoord (0 : EuclideanHalfSpace 1) = 0 :=
    Canon.Manifold.halfLineCoord_eq_zero.2 rfl
  obtain ⟨w, hw, g, hg0, hder, hge⟩ := exists_vertical_velocity B
    (hsm.mdifferentiableWithinAt (by simp)) (uniqueDiffOn_Icc zero_lt_one _ hb1).uniqueMDiffWithinAt
    hb1 hm (eventually_over B hsm.continuousWithinAt hm
      (finite_range fun i : Fin (Nat.card S.marks) => (S.mark i).pt) (h00.trans_lt hε)
      fun u hu q hq hqu => by
        by_cases h0 : 0 < halfLineCoord q.2
        · obtain ⟨p, hp, hpq⟩ := h u hu q h0 hq hqu
          obtain ⟨i, rfl⟩ := S.exists_mark_eq hp
          exact ⟨i, hpq⟩
        · exact himg (u := u) hu (hqu.trans (congrArg B.outCollar (Prod.ext rfl
            (Canon.Manifold.halfLineCoord_eq_zero.1
              (le_antisymm (not_lt.1 h0) (halfLineCoord_nonneg _)))))))
  rw [h00] at hg0
  have hw0 : w 0 ≠ 0 := fun h0 => hvel ⟨0, by
    refine (differential_outFace _ _).trans (Eq.trans ?_ hw.symm)
    refine congrArg (collarVector _ _ 0) (PiLp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact h0.symm⟩
  refine ⟨S.mark j, S.mark_mem j, rfl, hcol, ⟨w, hw, ?_⟩, a, ha, 0, ?_⟩
  · rw [← mul_assoc, ← markEnds_starts, ← hstart]
    refine lt_of_le_of_ne ?_ (Ne.symm (mul_ne_zero (by split_ifs <;> norm_num) hw0))
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · have := deriv_nonneg_of_left (by simpa using hder) (by simpa using hg0)
        (by simpa using hge.mono fun u hu => hu.1)
      simpa using this
    · have := deriv_nonpos_of_right (by simpa using hder) (by simpa using hg0)
        (by simpa using hge.mono fun u hu => hu.1)
      simpa using this
  · rw [zero_smul, add_zero]
    exact hfr.trans (congrArg (a • ·) ((differential_outFace _ _).trans
      (congrArg (collarVector _ _ · 0) (S.strandVector_toOther j))))

section Official

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  {J : B.carrier → X} (hJ : MDifferentiable (Canon.collarModel 2) (𝓡∂ (2 + 1)) J)
  (hJi : Injective J) (hJd : ∀ m, Injective (push J m))
include hJ hJi hJd

/-- A ribbon graph that ends at the marked points officially consists of vertical lines below a
height of the collar if and only if its strands are vertical there. -/
theorem isVerticalTo_iff (hG : B.HasGraphEnds G (markEnds S out)) {ε : ℝ} (hε : 0 < ε) :
    IsVerticalTo S (fun q => J (B.outCollar (q.2, q.1))) out (graphFigure J G) ε ↔
      IsVerticalBelow S B.outCollar out G ε := by
  have hc := B.isLocalDiffeomorph_outCollar
  have hz : ∀ z : EuclideanHalfSpace 1, ¬ 0 < halfLineCoord z → z = 0 := fun z h =>
    Canon.Manifold.halfLineCoord_eq_zero.1 (le_antisymm (not_lt.1 h) (halfLineCoord_nonneg z))
  refine ⟨fun h => ?_, fun h => h.isVerticalTo hJ hc hε hJi⟩
  have hint : ∀ {e : G.Strand} {t : ℝ}, t ∈ G.domain e →
      ∀ {q : S.surface.carrier × EuclideanHalfSpace 1}, 0 < halfLineCoord q.2 →
        halfLineCoord q.2 < ε → G.curve e t = B.outCollar q →
          ∃ p ∈ S.marks, p.pt = q.1 ∧ IsVerticalAt S B.outCollar out G e t p q :=
    fun ht _ h0 hq hm =>
      h.exists_isVerticalAt hJ hc hε hJi hJd B.isOpenEmbedding_outCollar.injective ht h0 hq hm
  refine ⟨fun p hp z hzε => ?_, fun k x hx q hq hkq => ?_, fun e t ht q hq hm => ?_⟩
  · by_cases h0 : 0 < halfLineCoord z
    · obtain ⟨s, hs, hsz⟩ := exists_lowHeight_eq hε out ⟨h0, hzε⟩
      obtain rfl : halfLineMk (lowHeight ε out s) = z := by rw [hsz, halfLineMk_coord]
      obtain ⟨⟨e, t, ht, -, a, -, b, -, d, heq⟩, -⟩ := (Set.ext_iff.1 (congrArg Prod.fst h) _).2
        ⟨p, hp, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
      exact Or.inl (mem_iUnion.2 ⟨e, t, ht, (hJi (figurePoint_inj heq).1).symm⟩)
    · obtain rfl := hz z h0
      obtain ⟨j, rfl⟩ := S.exists_mark_eq hp
      obtain ⟨i, b, e', -, -, hpos, -⟩ := hG.marked j
      exact Or.inl (mem_iUnion.2 ⟨Sum.inr i, ((b : ℕ) : ℝ),
        ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩, hpos⟩)
  · obtain ⟨f, s, t, hX, hY, hf⟩ := exists_boxLabel_eq (G.label k)
    exact (Set.ext_iff.1 (congrArg Prod.snd h)
      (J ∘ RibbonGraphB.unitSquare.domRestrict (G.coupon k), f)).1
        ⟨⟨k, rfl, s, t, hX, hY, hf⟩, J (G.coupon k x), ⟨⟨x, ⟨hx.1.1, hx.2.1⟩, hx.1.2, hx.2.2⟩, rfl⟩,
          ⟨(q.2, q.1), hq, congrArg J hkq.symm⟩⟩
  · by_cases h0 : 0 < halfLineCoord q.2
    · exact hint ht h0 hq hm
    obtain ⟨x, z⟩ := q
    obtain rfl : z = 0 := hz z h0
    exact isVerticalAt_of_end hG ht hm hε fun u hu q h0 hq hqu =>
      (hint hu h0 hq hqu).imp fun p hp => ⟨hp.1, hp.2.1⟩

end Official

omit [NeZero r] in
/-- A closed strand does not meet a collar in which all strands run over the marked points. -/
theorem loop_notMem (h : ∀ ε > 0, IsVerticalBelow S B.outCollar out G ε) (l : Fin G.numLoops)
    (t : ℝ) : G.curve (Sum.inl l) t ∉ range B.outCollar := by
  rintro ⟨⟨x, z⟩, hq⟩
  have hsm : ContMDiff 𝓘(ℝ) (Canon.collarModel 2) ∞ (G.curve (Sum.inl l)) :=
    (Bundle.contMDiff_proj (n := ∞) (IB := Canon.collarModel 2)
      (TangentSpace (Canon.collarModel 2) : B.carrier → Type)).comp (G.isFramedLinkBand.smooth l)
  have hper : Periodic (G.curve (Sum.inl l)) 1 := fun t =>
    congrArg Bundle.TotalSpace.proj (G.isFramedLinkBand.periodic l t)
  -- the least height at which the strand meets the line over the point
  let H : Set ℝ := {a | 0 ≤ a ∧ B.outCollar (x, halfLineMk a) ∈ range (G.curve (Sum.inl l))}
  have hH : IsClosed H := isClosed_Ici.inter
    ((hper.compact_of_continuous one_ne_zero hsm.continuous).isClosed.preimage
      (B.isOpenEmbedding_outCollar.continuous.comp (continuous_const.prodMk continuous_halfLineMk)))
  have hb : BddBelow H := ⟨0, fun a ha => ha.1⟩
  obtain ⟨h0, s, hs⟩ := hH.csInf_mem
    ⟨halfLineCoord z, halfLineCoord_nonneg z, t, by rw [halfLineMk_coord]; exact hq.symm⟩ hb
  have hε : 0 < halfLineCoord (halfLineMk (sInf H)) + 1 :=
    add_pos_of_nonneg_of_pos (halfLineCoord_nonneg _) one_pos
  obtain ⟨w, hw, g, hg0, hder, hge⟩ := exists_vertical_velocity B
    (hsm.mdifferentiable (by simp) s).mdifferentiableWithinAt (uniqueMDiffWithinAt_univ _)
    (mem_univ s) hs (eventually_over B hsm.continuous.continuousWithinAt hs
      (finite_range fun i : Fin (Nat.card S.marks) => (S.mark i).pt) (lt_add_one _)
      fun u hu q hq hqu => by
        obtain ⟨p, hp, hpq, -⟩ := (h _ hε).strand (Sum.inl l) u hu q hq hqu
        obtain ⟨i, rfl⟩ := S.exists_mark_eq hp
        exact ⟨i, hpq⟩)
  rw [nhdsWithin_univ] at hge
  have hmin : IsLocalMin g s := hge.mono fun u hu => by
    rw [hg0, halfLineCoord_mk_of_nonneg h0]
    exact csInf_le hb ⟨hu.1, u, hu.2⟩
  have hw0 : w = 0 := PiLp.ext fun i => by
    rw [Subsingleton.elim i 0]
    exact hmin.hasDerivAt_eq_zero (hasDerivWithinAt_univ.1 hder)
  refine (G.isFramedLinkBand.independent l s).ne_zero 0 ?_
  rw [mfderivWithin_univ] at hw
  refine hw.trans ?_
  rw [hw0]
  exact map_zero (Canon.differential (Canon.collarModel 2) (Canon.collarModel 2) B.outCollar _)

omit [NeZero r] in
/-- A collar of the proofs is adapted to a ribbon graph if and only if the graph is vertical at all
heights and framed by the pushed vectors of the marked points. -/
theorem hasAdaptedEnds_iff :
    B.HasAdaptedEnds G (markEnds S out) ↔
      (∀ ε > 0, IsVerticalBelow S B.outCollar out G ε) ∧ IsFramedByMarks S B.outCollar G := by
  have hvec : ∀ i z, collarVector B.outCollar ((S.mark i).pt, z) (S.toOther.strandVector i) 0 =
      collarVector B.outCollar ((S.mark i).pt, z) (-(S.mark i).vec) 0 := fun i z =>
    congrArg (collarVector _ _ · 0) (S.strandVector_toOther i)
  have hpos : ∀ z : EuclideanHalfSpace 1, 0 < halfLineCoord z + 1 := fun z =>
    add_pos_of_nonneg_of_pos (halfLineCoord_nonneg z) one_pos
  refine ⟨fun h => ⟨fun ε _ => ⟨fun p hp z _ => ?_, fun k x hx q _ hq => ?_,
    fun e t ht q _ hq => ?_⟩, fun e t ht p hp z hq => ?_⟩, fun ⟨h, hf⟩ => ?_⟩
  · obtain ⟨i, rfl⟩ := S.exists_mark_eq hp
    exact h.line_mem i z
  · exact h.coupon_notMem k x hx ⟨q, hq.symm⟩
  · obtain ⟨i, z, w, hc, hcol, hv, hw⟩ := h.strand e t ht ⟨q, hq.symm⟩
    obtain rfl : q = ((S.mark i).pt, z) := B.isOpenEmbedding_outCollar.injective (hq.symm.trans hc)
    refine ⟨S.mark i, S.mark_mem i, rfl, hcol, ⟨w, hv, ?_⟩, 1, one_pos, 0, ?_⟩
    · exact hw.trans_eq ((congrArg (· * w 0) (markEnds_starts S out i)).trans (mul_assoc _ _ _))
    · rw [one_smul, zero_smul, add_zero]
      exact (h.framing e t ht i z hc).trans (hvec i z)
  · obtain ⟨i, rfl⟩ := S.exists_mark_eq hp
    exact (h.framing e t ht i z hq).trans (hvec i z)
  · refine ⟨⟨B.isOpenEmbedding_outCollar, B.isLocalDiffeomorph_outCollar,
      B.isOrientationReversing_outCollar, fun _ => rfl, subset_rfl, fun i z => ?_, ?_,
      loop_notMem h, ?_⟩, fun e t ht i z hq => ?_⟩
    · exact (h _ (hpos z)).line_mem _ (S.mark_mem i) z (lt_add_one _)
    · rintro k x hx ⟨q, hq⟩
      exact (h _ (hpos q.2)).coupon_ne k x hx q (lt_add_one _) hq.symm
    · rintro e t ht ⟨⟨x, z⟩, hq⟩
      obtain ⟨p, hp, rfl, hcol, ⟨w, hv, hw⟩, -⟩ :=
        (h _ (hpos z)).strand e t ht (x, z) (lt_add_one _) hq.symm
      obtain ⟨i, rfl⟩ := S.exists_mark_eq hp
      exact ⟨i, z, w, hq.symm, hcol, hv, hw.trans_eq ((mul_assoc _ _ _).symm.trans
        (congrArg (· * w 0) (markEnds_starts S out i).symm))⟩
    · exact (hf e t ht _ (S.mark_mem i) z hq).trans (hvec i z).symm

end Graph

section Cobordism

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' : DecoratedSurface r}

/-- The official figure of a ribbon graph of the proofs in a bordism: the manifold of the bordism
and the official one have the same points. -/
abbrev bordismFigure {Y Z : Canon.ClosedOrientedManifold 2} (B : Canon.Bordism Y Z)
    (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) B.carrier) :
    ManifoldFigure r (Bordism.official B).carrier :=
  graphFigure (Bordism.officialDiffeomorph B) G

/-- The derivative of the map to the official manifold is injective. -/
theorem injective_push_official {Y Z : Canon.ClosedOrientedManifold 2} (B : Canon.Bordism Y Z)
    (m : B.carrier) : Injective (push (Bordism.officialDiffeomorph B) m) :=
  ((Bordism.officialDiffeomorph B).mfderivToContinuousLinearEquiv (by simp) m).injective

variable (W : Canon.DecoratedCobordism S.toOther S'.toOther)

/-- The graph of a decorated cobordism of the proofs is officially vertical near the outgoing
surface if and only if its strands are vertical below some height of the outgoing collar. -/
theorem isVerticalNear_outCollar_iff :
    GraphEnds.IsVerticalNear S' (Bordism.official W.bordism).outCollar true
      (bordismFigure W.bordism W.graph) ↔
        ∃ ε > 0, IsVerticalBelow S' W.bordism.outCollar true W.graph ε :=
  exists_congr fun _ => and_congr_right fun hε =>
    isVerticalTo_iff ((Bordism.officialDiffeomorph W.bordism).mdifferentiable (by simp))
      (Bordism.officialDiffeomorph W.bordism).injective (injective_push_official W.bordism)
      (out := true) W.hasGraphEnds hε

/-- The graph of a decorated cobordism of the proofs is officially vertical near the incoming
surface if and only if its strands are vertical below some height of the incoming collar. -/
theorem isVerticalNear_inCollar_iff :
    GraphEnds.IsVerticalNear S (Bordism.official W.bordism).inCollar false
      (bordismFigure W.bordism W.graph) ↔
        ∃ ε > 0, IsVerticalBelow S W.bordism.inCollar false W.graph ε :=
  exists_congr fun _ => and_congr_right fun hε =>
    isVerticalTo_iff (B := W.bordism.reverse)
      ((Bordism.officialDiffeomorph W.bordism).mdifferentiable (by simp))
      (Bordism.officialDiffeomorph W.bordism).injective (injective_push_official W.bordism)
      (out := false) W.hasGraphEnds_reverse hε

/-- The outgoing collar of a decorated cobordism of the proofs is adapted if and only if the graph
is officially vertical at all its heights and framed by the pushed vectors of the points. -/
theorem hasAdaptedCollar_iff :
    W.HasAdaptedCollar ↔
      (∀ ε > 0, IsVerticalTo S' (Bordism.official W.bordism).outCollar true
        (bordismFigure W.bordism W.graph) ε) ∧
          IsFramedByMarks S' W.bordism.outCollar W.graph :=
  (hasAdaptedEnds_iff (out := true)).trans (and_congr_left' (forall₂_congr fun _ hε =>
    (isVerticalTo_iff ((Bordism.officialDiffeomorph W.bordism).mdifferentiable (by simp))
      (Bordism.officialDiffeomorph W.bordism).injective (injective_push_official W.bordism)
      (out := true) W.hasGraphEnds hε).symm))

/-- The incoming collar of a decorated cobordism of the proofs is adapted if and only if the graph
is officially vertical at all its heights and framed by the pushed vectors of the points. -/
theorem hasAdaptedInCollar_iff :
    W.HasAdaptedInCollar ↔
      (∀ ε > 0, IsVerticalTo S (Bordism.official W.bordism).inCollar false
        (bordismFigure W.bordism W.graph) ε) ∧
          IsFramedByMarks S W.bordism.inCollar W.graph :=
  (hasAdaptedEnds_iff (B := W.bordism.reverse) (out := false)).trans
    (and_congr_left' (forall₂_congr fun _ hε =>
      (isVerticalTo_iff (B := W.bordism.reverse)
        ((Bordism.officialDiffeomorph W.bordism).mdifferentiable (by simp))
        (Bordism.officialDiffeomorph W.bordism).injective (injective_push_official W.bordism)
        (out := false) W.hasGraphEnds_reverse hε).symm))

/-- If the outgoing collar is adapted, the graph is officially vertical near the outgoing
surface. -/
theorem isVerticalNear_of_hasAdaptedCollar (h : W.HasAdaptedCollar) :
    GraphEnds.IsVerticalNear S' (Bordism.official W.bordism).outCollar true
      (bordismFigure W.bordism W.graph) :=
  ⟨1, one_pos, ((hasAdaptedCollar_iff W).1 h).1 1 one_pos⟩

/-- If the incoming collar is adapted, the graph is officially vertical near the incoming
surface. -/
theorem isVerticalNear_of_hasAdaptedInCollar (h : W.HasAdaptedInCollar) :
    GraphEnds.IsVerticalNear S (Bordism.official W.bordism).inCollar false
      (bordismFigure W.bordism W.graph) :=
  ⟨1, one_pos, ((hasAdaptedInCollar_iff W).1 h).1 1 one_pos⟩

end Cobordism

end Published2.Links.CGP

end
