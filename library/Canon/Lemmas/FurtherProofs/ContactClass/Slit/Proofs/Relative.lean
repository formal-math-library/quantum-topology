/-
Heights with one germ along the edge of a side have common bends off the complement of the side.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence
import Canon.Bridge.Proofs.Sutured.Moves.RelativeFlat
import Canon.Bridge.Proofs.Sutured.Moves.RelativeJoined
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Pullback
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.FurtherProofs.ContactClass.Slit.Proofs.Extension
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HandleCalculus.GoodSide.Surgery

/-!
# Common bends on a side

A side of a closed three-manifold is the set where a function with the regular value `0` is
positive.  Two Morse heights on it that agree along the edge with a given height, which increases
there along a field tangent to the edge, have lower sides with common bends: both are bent away from
the complement of the side until flows that fix the complement carry the one to the other.

## Main definitions

* `FurtherProofs.ContactClass.IsEdgePair h X g`: a height with a field along the edge.
* `FurtherProofs.ContactClass.IsSideHeight h g f`: a Morse height with this germ.

## Main results

* `FurtherProofs.ContactClass.IsEdgePair.exists_bends`: the common bends.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

open Canon HandleCalculus Canon.Sutured FarFloer.Sutured.TautFlow Sutured.Moves Sutured.EndFlow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- Along the edge of the side `0 ≤ h` the height `g` increases along the field `X`, which is
tangent to the edge and vanishes there exactly where the height is `1` or `-1`. -/
structure IsEdgePair (h : M → ℝ) (X : M → E3) (g : M → ℝ) : Prop where
  /-- The function of the side is smooth. -/
  contMDiff_side : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  /-- Zero is a regular value. -/
  regular : ∀ x, h x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x)
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)
  /-- The height is smooth. -/
  contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g
  /-- On the side the height is between the ends. -/
  abs_le : ∀ x, 0 ≤ h x → |g x| ≤ 1
  /-- The field is tangent to the edge. -/
  tangent : ∀ x, h x = 0 → rateAlong X h x = 0
  /-- On the edge the field vanishes exactly at the ends. -/
  eq_zero_iff : ∀ x, h x = 0 → (X x = 0 ↔ |g x| = 1)
  /-- On the edge the height increases along the field. -/
  pos_edge : ∀ x, h x = 0 → X x ≠ 0 → 0 < rateAlong X g x
  /-- Near the edge the height increases along the field inside. -/
  eventually_pos : ∀ᶠ x in 𝓝ˢ {x | h x = 0}, 0 < h x → 0 < rateAlong X g x

/-- A smooth function that is `g` near the edge of the side `0 ≤ h` and inside is strictly between
the ends and has only nondegenerate critical points, the low ones exactly those below zero. -/
structure IsSideHeight (h g f : M → ℝ) : Prop where
  /-- The height is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f
  /-- Near the edge it is the given height. -/
  eventuallyEq : f =ᶠ[𝓝ˢ {x | h x = 0}] g
  /-- Inside it is strictly between the ends. -/
  abs_lt : ∀ x, 0 < h x → |f x| < 1
  /-- Inside the critical points are nondegenerate. -/
  nondegenerate : ∀ x, 0 < h x → IsCriticalPoint (𝓡 3) f x → IsNondegenerateCriticalPoint (𝓡 3) f x
  /-- Inside there is no critical point at level zero. -/
  ne_zero : ∀ x, 0 < h x → IsCriticalPoint (𝓡 3) f x → f x ≠ 0
  /-- Inside the low critical points are the ones below zero. -/
  neg_iff : ∀ x, 0 < h x → IsCriticalPoint (𝓡 3) f x → (f x < 0 ↔ IsLowCritical f x)

variable {h g f f' : M → ℝ} {X : M → E3} {S T : Set M} {K : Type} [TopologicalSpace K]
  [ChartedSpace (EuclideanHalfSpace 3) K] [IsManifold (𝓡∂ 3) ∞ K] {e : K → M} {P : Type}
  [TopologicalSpace P] [ChartedSpace E3 P] [IsManifold (𝓡 3) ∞ P] {ι : P → K}

/-- The side `0 ≤ h` as a manifold with boundary. -/
private structure IsSideModel (h : M → ℝ) (e : K → M) : Prop where
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ e
  bijective : ∀ q, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) e q)
  injective : Injective e
  range_eq : range e = {x | 0 ≤ h x}
  boundary_iff : ∀ q, q ∈ (𝓡∂ 3).boundary K ↔ h (e q) = 0

namespace IsSideModel

variable (he : IsSideModel h e)
include he

omit [IsManifold (𝓡∂ 3) ∞ K] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ P] in
private theorem pos (hι : IsInteriorModel (n := 3) ι) (y : P) : 0 < h (e (ι y)) := by
  refine lt_of_le_of_ne (he.range_eq.subset (mem_range_self _)) fun h0 => ?_
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint (ι y)).1 (hι.mem_interior y)
    ((he.boundary_iff _).2 h0.symm)

omit [IsManifold (𝓡∂ 3) ∞ K] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ P] in
private theorem mfderiv_comp_apply (hι : IsInteriorModel (n := 3) ι) (y : P)
    (v : TangentSpace (𝓡 3) y) : mfderiv (𝓡 3) (𝓡 3) (e ∘ ι) y v =
      mfderiv (𝓡∂ 3) (𝓡 3) e (ι y) (mfderiv (𝓡 3) (𝓡∂ 3) ι y v) :=
  _root_.mfderiv_comp_apply y ((he.contMDiff _).mdifferentiableAt (by simp))
    ((hι.contMDiff _).mdifferentiableAt (by simp)) v

omit [IsManifold (𝓡∂ 3) ∞ K] in
private theorem isLocalDiffeomorph (hι : IsInteriorModel (n := 3) ι) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ ι) := fun y => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall (he.contMDiff.comp hι.contMDiff)) ?_
  have h1 := (he.bijective (ι y)).comp (hι.derivEquiv y).bijective
  exact (funext fun v => he.mfderiv_comp_apply hι y v :
    ⇑(mfderiv (𝓡 3) (𝓡 3) (e ∘ ι) y) = _) ▸ h1

omit [IsManifold (𝓡∂ 3) ∞ K] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ P] in
private theorem range_comp (hι : IsInteriorModel (n := 3) ι) : range (e ∘ ι) = {x | 0 < h x} := by
  ext x
  refine ⟨fun ⟨y, hy⟩ => hy ▸ he.pos hι y, fun hx => ?_⟩
  obtain ⟨q, rfl⟩ := he.range_eq.ge (show 0 ≤ h x from le_of_lt hx)
  obtain ⟨y, hy⟩ : q ∈ range ι := by
    rw [hι.range_eq, ← ModelWithCorners.compl_boundary]
    exact fun h0 => (hx : 0 < h (e q)).ne' ((he.boundary_iff _).1 h0)
  exact ⟨y, congrArg e hy⟩

omit [IsManifold (𝓡∂ 3) ∞ K] [IsManifold (𝓡 3) ∞ M] in
private theorem eventually {p : M → Prop} (hp : ∀ᶠ x in 𝓝ˢ {x | h x = 0}, p x) :
    ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary K), p (e q) := by
  obtain ⟨U, hU, h0U, hUp⟩ := mem_nhdsSet_iff_exists.1 hp
  exact mem_nhdsSet_iff_exists.2 ⟨e ⁻¹' U, hU.preimage he.contMDiff.continuous,
    fun q hq => h0U ((he.boundary_iff q).1 hq), fun q hq => hUp hq⟩

omit [IsManifold (𝓡∂ 3) ∞ K] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ P] in
private theorem rate (hι : IsInteriorModel (n := 3) ι) {u : M → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (y : P) :
    differential (𝓡 3) 𝓘(ℝ, ℝ) ((u ∘ e) ∘ ι) y (pullField ι (fun q => (liftField e X q : E3)) y) =
      rateAlong X u (e (ι y)) := by
  refine (_root_.mfderiv_comp_apply y ((hu _).mdifferentiableAt (by simp))
    (((he.contMDiff.comp hι.contMDiff) _).mdifferentiableAt (by simp)) _).trans ?_
  refine congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (e (ι y))) ((he.mfderiv_comp_apply hι y _).trans ?_)
  exact (congrArg (mfderiv (𝓡∂ 3) (𝓡 3) e (ι y)) (hι.mfderiv_pullField _ y)).trans
    (mfderiv_liftField (fun q => (he.bijective q).1) (ι y))

variable [CompactSpace K]

omit [IsManifold (𝓡 3) ∞ P] in
/-- The lifted field and height are a boundary pair. -/
private theorem isBoundaryPair (hι : IsInteriorModel (n := 3) ι) (hE : IsEdgePair h X g) :
    IsBoundaryPair ι (fun q => (liftField e X q : E3)) (g ∘ e) where
  isInteriorModel := hι
  contMDiff_field := contMDiff_liftField (fun q => (he.bijective q).1) he.contMDiff hE.contMDiff_field
  contMDiff_height := hE.contMDiff_height.comp he.contMDiff
  abs_le := fun q => hE.abs_le _ (he.range_eq.subset (mem_range_self q))
  tangent := fun q hq => by
    have h0 : h (e q) = 0 := (he.boundary_iff q).1 hq
    have hm : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (h ∘ e) q :=
      ((hE.contMDiff_side.comp he.contMDiff) q).mdifferentiableAt (by simp)
    obtain ⟨k, hk, -⟩ := exists_mfderiv_eq_mul hq hm
      (.of_forall fun r hr => ((he.boundary_iff r).1 hr).trans h0.symm)
    have h1 := (rate_liftField (fun q => (he.bijective q).1) he.contMDiff hE.contMDiff_side q).trans
      (hE.tangent _ h0)
    refine (mul_eq_zero.1 ((hk _).symm.trans h1)).resolve_left fun hk0 => ?_
    obtain ⟨v, hv⟩ := hE.regular _ h0 (1 : ℝ)
    obtain ⟨u, rfl⟩ := (he.bijective q).2 v
    have h2 := hk u
    rw [hk0, zero_mul, mfderiv_comp q ((hE.contMDiff_side _).mdifferentiableAt (by simp))
      ((he.contMDiff _).mdifferentiableAt (by simp))] at h2
    exact one_ne_zero (α := ℝ) (hv.symm.trans h2)
  eq_zero_iff := fun q hq => (liftField_eq_zero_iff (fun q => (he.bijective q).1) q).trans
    (hE.eq_zero_iff _ ((he.boundary_iff q).1 hq))
  increases_boundary := fun q hq hne =>
    (hE.pos_edge _ ((he.boundary_iff q).1 hq) fun h0 =>
      hne ((liftField_eq_zero_iff (fun q => (he.bijective q).1) q).2 h0)).trans_eq
        (rate_liftField (fun q => (he.bijective q).1) he.contMDiff hE.contMDiff_height q).symm
  eventually_increases :=
    (eventually_cocompact_of_boundary hι (he.eventually hE.eventually_pos)).mono
      fun y hy => (hy (he.pos hι y)).trans_eq (he.rate hι hE.contMDiff_height y).symm

variable [T2Space K] [T2Space P]

omit [CompactSpace K] [T2Space K] [T2Space P] [IsManifold (𝓡∂ 3) ∞ K] in
/-- A height on the side is a Morse function on the model of the interior. -/
private theorem isMorseFunction (hι : IsInteriorModel (n := 3) ι) (hf : IsSideHeight h g f) :
    IsMorseFunction (𝓡 3) ((f ∘ e) ∘ ι) := by
  have hd := he.isLocalDiffeomorph hι
  rw [comp_assoc]
  exact ⟨hf.contMDiff.comp hd.contMDiff, fun y hy =>
    IsNondegenerateCriticalPoint.comp_isLocalDiffeomorphAt (hd y) <|
      hf.nondegenerate _ (he.pos hι y) <| (MorseTransfer.isCriticalPoint_comp_iff (hd y)
        ((hf.contMDiff _).mdifferentiableAt (by simp))).1 hy⟩

/-- A height on the side is a relative height, and its lower side a splitting set. -/
private theorem isRelSplittingSet {v₀ : K → E3} (hB : IsBoundaryPair ι v₀ (g ∘ e))
    (hf : IsSideHeight h g f) : IsRelFunction ι (g ∘ e) (f ∘ e) ∧
      IsRelSplittingSet ι v₀ (g ∘ e) (f ∘ e) {y | f (e (ι y)) < 0} := by
  have hι := hB.isInteriorModel
  have hd := he.isLocalDiffeomorph hι
  have hcrit : ∀ y, IsCriticalPoint (𝓡 3) ((f ∘ e) ∘ ι) y → IsCriticalPoint (𝓡 3) f (e (ι y)) :=
    fun y => (MorseTransfer.isCriticalPoint_comp_iff (hd y)
      ((hf.contMDiff _).mdifferentiableAt (by simp))).1
  have hrel : IsRelFunction ι (g ∘ e) (f ∘ e) :=
    { contMDiff := hf.contMDiff.comp he.contMDiff
      eventuallyEq := he.eventually hf.eventuallyEq
      abs_lt := fun y => hf.abs_lt _ (he.pos hι y)
      isMorse := he.isMorseFunction hι hf }
  obtain ⟨v, hv⟩ := hrel.exists_isRelField hB
  refine ⟨hrel, v, (f ∘ e) ∘ ι, hv, ⟨hv.isPseudoGradient, ⟨hrel.isMorse.1, fun y hy => ?_⟩,
    fun y hy => ?_⟩, ?_, rfl⟩
  · exact hv.isPseudoGradient.pos y fun hc => hf.ne_zero _ (he.pos hι y) (hcrit y hc) hy
  · exact (hf.neg_iff _ (he.pos hι y) (hcrit y hy)).trans
      (isLowCritical_comp_iff' (hd y) hf.contMDiff).symm
  · refine (eventually_cocompact_of_boundary hι (he.eventually hf.eventuallyEq)).mono fun y hy => ?_
    have h1 : ((f ∘ e) ∘ ι) y = (g ∘ e) (ι y) := hy
    rw [h1]
    exact ⟨Iff.rfl, Iff.rfl⟩

end IsSideModel

variable [T2Space M] [CompactSpace M]

/-- **Common bends on a side.** -/
theorem IsEdgePair.exists_bends (hE : IsEdgePair h X g) (hf : IsSideHeight h g f)
    (hf' : IsSideHeight h g f') (hS : ∀ x, 0 < h x → (x ∈ S ↔ f x < 0))
    (hT : ∀ x, 0 < h x → (x ∈ T ↔ f' x < 0)) (hST : ∀ x, h x ≤ 0 → (x ∈ S ↔ x ∈ T)) :
    ∃ V V', Relation.ReflTransGen (IsBendOff {x | h x ≤ 0}) S V ∧
      Relation.ReflTransGen (IsBendOff {x | h x ≤ 0}) T V' ∧
      IsFlowMovableOff 3 {x | h x ≤ 0} V V' := by
  -- the side as a manifold with boundary and the model of its interior
  let K : Set M := {x | 0 ≤ h x}
  obtain ⟨_, _, hval, hvalb, hbdry, -⟩ := Manifold.exists_manifold_superlevel (m := 2) (K := K)
    hE.contMDiff_side (fun _ => Iff.rfl) hE.regular
  have he : IsSideModel h (Subtype.val : K → M) :=
    ⟨hval, hvalb, Subtype.val_injective, Subtype.range_val, fun q => by rw [hbdry]; rfl⟩
  have hKc : IsClosed K := isClosed_le continuous_const hE.contMDiff_side.continuous
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel K
  have hd := he.isLocalDiffeomorph hι
  have hj : Topology.IsOpenEmbedding (Subtype.val ∘ ι) :=
    .of_continuous_injective_isOpenMap hd.contMDiff.continuous
      (Subtype.val_injective.comp hι.isOpenEmbedding.injective) hd.isOpenMap
  -- the common bends there
  have hB := he.isBoundaryPair hι hE
  obtain ⟨h₁, hU⟩ := he.isRelSplittingSet hB hf
  obtain ⟨h₂, hV⟩ := he.isRelSplittingSet hB hf'
  obtain ⟨W, W', hW, hW', hm⟩ := Bridge.Stable.exists_bends_of_eqvGen hU.isLocallyFlat
    (eqvGen_of_isRelSplittingSet hB h₁ h₂ hU hV)
  have hpre : ∀ {S : Set M} {f : M → ℝ}, (∀ x, 0 < h x → (x ∈ S ↔ f x < 0)) →
      {y | f (ι y) < 0} = (Subtype.val ∘ ι) ⁻¹' S :=
    fun hS => Set.ext fun y => (hS _ (he.pos hι y)).symm
  have hcompl : (range (Subtype.val ∘ ι))ᶜ = {x | h x ≤ 0} := by
    rw [he.range_comp hι]
    ext
    simp
  rw [hpre hS] at hW
  rw [hpre hT] at hW'
  rw [← hcompl]
  refine ⟨replaceIn _ S W, replaceIn _ T W', reflTransGen_isBendOff hj hd hW,
    reflTransGen_isBendOff hj hd hW', isFlowMovableOff_replaceIn hj hd (Set.ext fun x => ?_) hm⟩
  exact and_congr_left fun hx => hST x (hcompl.subset hx)

end FurtherProofs.ContactClass

end
