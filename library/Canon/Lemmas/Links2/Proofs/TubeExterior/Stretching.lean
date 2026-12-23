import Canon.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Splice

/-!
# Stretching the exterior of tubes

The proofs remove the cores of disjoint tubes in a bordism and add a torus for each of them, at
distance zero from the core.  Stretching the distances moves the new tori to distance one.  So the
result is the complement of the open unit tubes.

## Main definition

* `Published2.Links.TubeBlowup.stretch`: the map into the bordism.
-/

noncomputable section

open Canon Canon.TubeExterior Filter Function Set Topology
open Canon.Manifold (halfLineCoord halfLineMk stretchedRadius)
open scoped Manifold ContDiff

namespace Published2.Links.TubeBlowup

variable {k : ℕ} {X Y : ClosedOrientedManifold 2} (W : Bordism X Y) {ι : Type*} (e : Fin k ≃ ι)
  {τ : ι → Circle × ℂ → W.carrier} (h : IsFramedLinkTubes W.orientation τ)

/-- A point of a tube moved away from the core; the other points stay. -/
def push (τ : ι → Circle × ℂ → W.carrier) : W.carrier → W.carrier :=
  Function.extend (fun z : ι × (Circle × ℂ) => τ z.1 z.2) (fun z => τ z.1 (stretchPoint z.2)) id

/-- The stretched tube in polar coordinates, for all real heights. -/
def signedCollar (τ : ι → Circle × ℂ → W.carrier) (b : (tori k).carrier × ℝ) : W.carrier :=
  τ (e (toriIndex b.1).1) (tubePolar ((toriIndex b.1).2, halfLineMk (stretchedRadius b.2)))

theorem signedCollar_toriIncl (i : Fin k) (p : FlatTorus.Space 2) (s : ℝ) :
    signedCollar W e τ (toriIncl i p, s) =
      τ (e i) (tubePolar (p, halfLineMk (stretchedRadius s))) := by
  rw [signedCollar, toriIndex_toriIncl]

theorem halfLineCoord_stretched (s : ℝ) :
    halfLineCoord (halfLineMk (stretchedRadius s)) = stretchedRadius s :=
  max_eq_left (Manifold.stretchedRadius_pos s).le

/-- One torus of the signed collar. -/
def tubeCollar (t : Circle × ℂ → W.carrier) (b : FlatTorus.Space 2 × ℝ) : W.carrier :=
  t (tubePolar (b.1, halfLineMk (stretchedRadius b.2)))

theorem isLocalDiffeomorph_stretchedRadius_mk (s : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) ∞ (fun s => halfLineMk (stretchedRadius s)) s :=
  (Manifold.isLocalDiffeomorph_stretchedRadius s).comp _ _
    (Manifold.isLocalDiffeomorphAt_halfLineMk (Manifold.stretchedRadius_pos s))

theorem preservesOrientationAt_stretchedRadius_mk (s : ℝ) :
    PreservesOrientationAt ManifoldOrientation.real (ManifoldOrientation.halfSpace 1)
      (fun s => halfLineMk (stretchedRadius s)) s := by
  refine PreservesOrientationAt.of_comp_left (isOrientationPreserving_halfLineCoord _) ?_
    (Manifold.contMDiff_halfLineCoord.mdifferentiableAt (n := 1) one_ne_zero)
    ((isLocalDiffeomorph_stretchedRadius_mk s).mdifferentiableAt (by simp))
  exact PreservesOrientationAt.congr (Manifold.isOrientationPreserving_stretchedRadius s)
    (.of_forall fun r => max_eq_left (Manifold.stretchedRadius_pos r).le)

section

include h

theorem isLocalDiffeomorph_tubeCollar (i : ι) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ (tubeCollar W (τ i)) := fun b =>
  ((((Diffeomorph.refl (𝓡 2) (FlatTorus.Space 2) ∞).isLocalDiffeomorph b.1).prodMap
    (isLocalDiffeomorph_stretchedRadius_mk b.2)).comp _ _
    (isLocalDiffeomorphAt_tubePolar (by simpa using Manifold.stretchedRadius_pos b.2))).comp _ _
      ((h.tube i).isLocalDiffeomorph _)

theorem isOrientationPreserving_tubeCollar (i : ι) :
    IsOrientationPreserving ((FlatTorus.orientation 2).prod ManifoldOrientation.real) W.orientation
      (tubeCollar W (τ i)) := fun b => by
  have hr : 0 < halfLineCoord (halfLineMk (stretchedRadius b.2)) := by
    simpa using Manifold.stretchedRadius_pos b.2
  have hd := (isLocalDiffeomorph_stretchedRadius_mk b.2).mdifferentiableAt (by simp)
  refine PreservesOrientationAt.comp (f := Prod.map id fun s => halfLineMk (stretchedRadius s))
    ((h.tube i).preservesOrientationAt_tubePolar (q := (b.1, _)) hr)
    (PreservesOrientationAt.prodMap (isOrientationPreserving_id _ _)
      (preservesOrientationAt_stretchedRadius_mk _) mdifferentiableAt_id hd)
    (((isLocalDiffeomorphAt_tubePolar hr).comp _ _
      ((h.tube i).isLocalDiffeomorph _)).mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap hd)

/-- The signed collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_signedCollar :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ (signedCollar W e τ) := by
  rintro ⟨y, s⟩
  obtain ⟨i, p, rfl⟩ := exists_toriIncl_eq y
  refine IsLocalDiffeomorphAt.of_comp_right (f := Prod.map (toriIncl i) id) (x := (p, s))
    ((isLocalDiffeomorph_toriIncl i p).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph s)) ?_
  exact (isLocalDiffeomorph_tubeCollar W h (e i) (p, s)).congr_of_eventuallyEq
    (.of_forall fun b => signedCollar_toriIncl W e i b.1 b.2)

/-- The signed collar preserves the orientation. -/
theorem isOrientationPreserving_signedCollar :
    IsOrientationPreserving ((tori k).orientation.prod ManifoldOrientation.real) W.orientation
      (signedCollar W e τ) := by
  rintro ⟨y, s⟩
  obtain ⟨i, p, rfl⟩ := exists_toriIncl_eq y
  have hd := (isLocalDiffeomorph_toriIncl (k := k) i).mdifferentiable (by simp)
  refine PreservesOrientationAt.of_comp_right (f := Prod.map (toriIncl i) id) (x := (p, s))
    (PreservesOrientationAt.prodMap (isOrientationPreserving_toriIncl i p)
      (isOrientationPreserving_id _ s) (hd p) mdifferentiableAt_id) ?_
    ((isLocalDiffeomorph_signedCollar W e h _).mdifferentiableAt (by simp))
    ((hd p).prodMap mdifferentiableAt_id)
  exact PreservesOrientationAt.congr (isOrientationPreserving_tubeCollar W h (e i) (p, s))
    (.of_forall fun b => signedCollar_toriIncl W e i b.1 b.2)

/-- A point is in one way at most a point of a tube. -/
theorem injective_uncurry : Injective fun z : ι × (Circle × ℂ) => τ z.1 z.2 := by
  rintro ⟨i, p⟩ ⟨j, q⟩ he
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (h.disjoint hij) ⟨p, rfl⟩ ⟨q, (he : τ i p = τ j q).symm⟩
  exact congrArg (Prod.mk i) ((h.tube i).isOpenEmbedding.injective he)

theorem push_tube (i : ι) (p : Circle × ℂ) : push W τ (τ i p) = τ i (stretchPoint p) :=
  (injective_uncurry W h).extend_apply _ _ (i, p)

theorem push_of_notMem {w : W.carrier} (hw : ∀ i, w ∉ τ i '' {p | ‖p.2‖ < 2}) :
    push W τ w = w := by
  by_cases hr : ∃ z : ι × (Circle × ℂ), τ z.1 z.2 = w
  · obtain ⟨⟨i, p⟩, rfl⟩ := hr
    rw [push_tube W h, stretchPoint_of_le (not_lt.1 fun hp => hw i ⟨p, hp, rfl⟩)]
  · exact extend_apply' _ _ _ hr

/-- The signed collar is injective. -/
theorem injective_signedCollar : Injective (signedCollar W e τ) := by
  rintro ⟨y, s⟩ ⟨y', s'⟩ he
  obtain ⟨i, p, rfl⟩ := exists_toriIncl_eq y
  obtain ⟨j, q, rfl⟩ := exists_toriIncl_eq y'
  rw [signedCollar_toriIncl, signedCollar_toriIncl] at he
  have hz := injective_uncurry W h (a₁ := (e i, _)) (a₂ := (e j, _)) he
  obtain rfl : i = j := e.injective (congrArg Prod.fst hz)
  have hp := injOn_tubePolar (x₁ := (p, halfLineMk (stretchedRadius s)))
    (x₂ := (q, halfLineMk (stretchedRadius s')))
    ((Manifold.stretchedRadius_pos s).trans_eq (halfLineCoord_stretched s).symm)
    ((Manifold.stretchedRadius_pos s').trans_eq (halfLineCoord_stretched s').symm)
    (congrArg Prod.snd hz)
  have hs := congrArg (fun b => halfLineCoord b.2) hp
  dsimp only at hs
  rw [halfLineCoord_stretched, halfLineCoord_stretched] at hs
  exact Prod.ext (congrArg (toriIncl i) (congrArg Prod.fst hp))
    (Manifold.strictMono_stretchedRadius.injective hs)

/-- At a nonnegative height the signed collar is outside the open unit tubes. -/
theorem signedCollar_notMem {y : (tori k).carrier} {s : ℝ} (hs : 0 ≤ s) :
    signedCollar W e τ (y, s) ∉ openUnitTubes τ := by
  intro hm
  obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hm
  have hz := congrArg (fun z => ‖z.2.2‖) (injective_uncurry W h (a₁ := (i, p))
    (a₂ := (e (toriIndex y).1, tubePolar ((toriIndex y).2, halfLineMk (stretchedRadius s)))) he)
  dsimp only at hz
  rw [norm_tubePolar_snd, halfLineCoord_stretched] at hz
  exact (Manifold.stretchedRadius_zero.ge.trans
    (Manifold.strictMono_stretchedRadius.monotone hs)).not_gt (lt_of_eq_of_lt hz.symm hp)

end

/-- A point of a tube outside the open unit tube is on the signed collar. -/
theorem exists_signedCollar_eq {i : ι} {p : Circle × ℂ} (hp : 1 ≤ ‖p.2‖) :
    ∃ y, ∃ s ≥ 0, signedCollar W e τ (y, s) = τ i p := by
  obtain ⟨q, hq⟩ := exists_tubePolar_eq (w := p) (norm_ne_zero_iff.1 (by linarith))
  obtain ⟨s, hs0, hs⟩ : ∃ s ≥ 0, stretchedRadius s = ‖p.2‖ := by
    rcases hp.eq_or_lt with hp | hp
    · exact ⟨0, le_rfl, Manifold.stretchedRadius_zero.trans hp⟩
    · exact (Manifold.exists_stretchedRadius_eq hp).imp fun s hs => ⟨hs.1.le, hs.2⟩
  exact ⟨toriIncl (e.symm i) q, s, hs0, by
    rw [signedCollar_toriIncl, e.apply_symm_apply, hs, hq]⟩

variable [Nonempty ι]

/-- The stretching of the space that the proofs get from the exterior of the cores and the tori. -/
def stretch : OpenGluing (gluingMap W e h) → W.carrier :=
  Sum.elim (fun a => push W τ a.1) fun b => signedCollar W e τ (b.1.1, halfLineCoord b.1.2)

theorem stretch_left (a : exterior W h) :
    stretch W e h (OpenGluing.left (gluingMap W e h) a) = push W τ a.1 :=
  rfl

theorem stretch_right (b : (tori k).Collar) :
    stretch W e h (OpenGluing.right (gluingMap W e h) b) =
      signedCollar W e τ (b.1, halfLineCoord b.2) := by
  by_cases hb : b ∈ (gluingMap W e h).source
  · rw [OpenGluing.right_of_mem hb, stretch_left, gluingMap_apply]
    induction b using forall_collar with | h i p t => ?_
    rw [coe_polarMap_toriIncl W e h i p hb, push_tube W h, stretchPoint_tubePolar p hb,
      signedCollar_toriIncl]
  · rw [OpenGluing.right_of_notMem hb]
    rfl

/-- Every point is a point outside the tubes or a point of the collar of the tori. -/
theorem exists_left_or_right (x : OpenGluing (gluingMap W e h)) :
    (∃ a : exterior W h, (∀ i, a.1 ∉ range (τ i)) ∧ OpenGluing.left _ a = x) ∨
      ∃ b, OpenGluing.right _ b = x := by
  obtain ⟨a, rfl⟩ | ⟨b, -, rfl⟩ := OpenGluing.exists_left_or_right x
  · by_cases hr : ∃ i, a.1 ∈ range (τ i)
    · obtain ⟨i, w, hw⟩ := hr
      have hw0 : w.2 ≠ 0 := h.isEmbeddedTubeFamily.mem_coresExterior_iff.1 (hw ▸ a.2)
      obtain ⟨q, hq⟩ := exists_tubePolar_eq hw0
      have hpos : 0 < halfLineCoord (halfLineMk ‖w.2‖) := by simp [hw0]
      refine .inr ⟨(toriIncl (e.symm i) q, halfLineMk ‖w.2‖), ?_⟩
      rw [OpenGluing.right_of_mem hpos]
      refine congrArg _ (Subtype.ext ?_)
      rw [gluingMap_apply, coe_polarMap_toriIncl W e h _ q hpos, e.apply_symm_apply, hq, hw]
    · exact .inl ⟨a, not_exists.1 hr, rfl⟩
  · exact .inr ⟨b, rfl⟩

/-- The points outside the tubes stay. -/
theorem stretch_left_of_notMem {a : exterior W h} (ha : ∀ i, a.1 ∉ range (τ i)) :
    stretch W e h (OpenGluing.left _ a) = a.1 :=
  push_of_notMem W h fun i ⟨p, _, hp⟩ => ha i ⟨p, hp⟩

/-- The stretching is injective. -/
theorem injective_stretch : Injective (stretch W e h) := fun x y he => by
  have hc (b : (tori k).carrier × ℝ) : ∃ i, signedCollar W e τ b ∈ range (τ i) := ⟨_, _, rfl⟩
  obtain ⟨a, ha, rfl⟩ | ⟨b, rfl⟩ := exists_left_or_right W e h x <;>
    obtain ⟨a', ha', rfl⟩ | ⟨b', rfl⟩ := exists_left_or_right W e h y
  · rw [stretch_left_of_notMem W e h ha, stretch_left_of_notMem W e h ha'] at he
    exact congrArg _ (Subtype.ext he)
  · rw [stretch_left_of_notMem W e h ha, stretch_right] at he
    exact absurd (he ▸ hc _) (not_exists.2 ha)
  · rw [stretch_left_of_notMem W e h ha', stretch_right] at he
    exact absurd (he ▸ hc _) (not_exists.2 ha')
  · rw [stretch_right, stretch_right] at he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (injective_signedCollar W e h he)
    exact congrArg _ (Prod.ext h1 (Manifold.halfLineCoord_injective h2))

/-- The stretching reaches what is outside the open unit tubes. -/
theorem range_stretch : range (stretch W e h) = (openUnitTubes τ)ᶜ := by
  refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun w hw => ?_
  · obtain ⟨a, ha, rfl⟩ | ⟨b, rfl⟩ := exists_left_or_right W e h x
    · rw [stretch_left_of_notMem W e h ha]
      exact fun hm => have ⟨i, p, _, hp⟩ := mem_iUnion.1 hm; ha i ⟨p, hp⟩
    · rw [stretch_right]
      exact signedCollar_notMem W e h (Manifold.halfLineCoord_nonneg _)
  · by_cases hr : ∃ i, w ∈ range (τ i)
    · obtain ⟨i, p, rfl⟩ := hr
      obtain ⟨y, s, hs, he⟩ := exists_signedCollar_eq W e (τ := τ) (i := i) (p := p)
        (not_lt.1 fun hp => hw (mem_iUnion.2 ⟨i, p, hp, rfl⟩))
      exact ⟨OpenGluing.right _ (y, halfLineMk s), by
        rw [stretch_right, Canon.Manifold.halfLineCoord_mk, max_eq_left hs, he]⟩
    · have hr := not_exists.1 hr
      exact ⟨OpenGluing.left _ ⟨w, fun hc =>
        have ⟨i, z, hz⟩ := mem_iUnion.1 hc; hr i ⟨(z, 0), hz⟩⟩, stretch_left_of_notMem W e h hr⟩

/-! ### Smoothness -/

/-- Near a point outside the tubes the stretching changes nothing. -/
theorem stretch_comp_left_eventuallyEq {a : exterior W h} (ha : ∀ i, a.1 ∉ range (τ i)) :
    stretch W e h ∘ OpenGluing.left _ =ᶠ[𝓝 a] Subtype.val := by
  have := h.finite
  have hc : IsClosed (⋃ i, τ i '' univ ×ˢ Metric.closedBall (0 : ℂ) 2) :=
    isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (h.tube i).isOpenEmbedding.continuous).isClosed
  filter_upwards [(hc.isOpen_compl.preimage continuous_subtype_val).mem_nhds
    (show a ∈ _ ⁻¹' _ from fun hm => have ⟨i, p, _, hp⟩ := mem_iUnion.1 hm; ha i ⟨p, hp⟩)] with b hb
  exact push_of_notMem W h fun i ⟨p, hp, he⟩ => hb (mem_iUnion.2 ⟨i, p,
    ⟨mem_univ _, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩, he⟩)

theorem isLocalDiffeomorphAt_stretch {a : exterior W h} (ha : ∀ i, a.1 ∉ range (τ i)) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (stretch W e h)
      (OpenGluing.left _ a) :=
  (OpenGluing.isLocalDiffeomorph_left a).of_comp_right
    (((exterior W h).isLocalDiffeomorph_val a).congr_of_eventuallyEq
      (stretch_comp_left_eventuallyEq W e h ha))

theorem contMDiff_stretch : ContMDiff (collarModel 2) (collarModel 2) ∞ (stretch W e h) := by
  intro x
  obtain ⟨a, ha, rfl⟩ | ⟨b, rfl⟩ := exists_left_or_right W e h x
  · exact (isLocalDiffeomorphAt_stretch W e h ha).contMDiffAt
  · refine (OpenGluing.isLocalDiffeomorph_right b).contMDiffAt_comp_iff_o.1 ?_
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (.of_forall (stretch_right W e h))
    exact (isLocalDiffeomorph_signedCollar W e h _).contMDiffAt.comp b
      (contMDiffAt_fst.prodMk (Canon.Manifold.contMDiff_halfLineCoord.contMDiffAt.comp b
        contMDiffAt_snd))

/-- A map is smooth if it is so after the stretching. -/
theorem contMDiffAt_of_stretch_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace H Z] {f : Z → OpenGluing (gluingMap W e h)} {z : Z}
    (hs : ContMDiffAt J (collarModel 2) ∞ (stretch W e h ∘ f) z) :
    ContMDiffAt J (collarModel 2) ∞ f z := by
  have := compactSpace_blowup W e h
  have hf : ContinuousAt f z := ((contMDiff_stretch W e h).continuous.isClosedEmbedding
    (injective_stretch W e h)).isInducing.continuousAt_iff.2 hs.continuousAt
  obtain ⟨a, ha, hx⟩ | ⟨b, hx⟩ := exists_left_or_right W e h (f z)
  · exact (hx ▸ isLocalDiffeomorphAt_stretch W e h ha).contMDiffAt_of_comp_o hf hs
  · have hr := OpenGluing.isLocalDiffeomorph_right (Φ := gluingMap W e h) b
    let g : Z → (tori k).Collar := hr.localInverse ∘ f
    have hg : OpenGluing.right _ ∘ g =ᶠ[𝓝 z] f :=
      (hx ▸ hf.tendsto).eventually hr.localInverse_eventuallyEq_right
    have hgc : ContinuousAt g z := (hx ▸ hr.localInverse_contMDiffAt.continuousAt).comp hf
    have hG : ContMDiffAt J ((𝓡 2).prod 𝓘(ℝ)) ∞ (fun w => ((g w).1, halfLineCoord (g w).2)) z := by
      refine (isLocalDiffeomorph_signedCollar W e h _).contMDiffAt_of_comp_o ?_ ?_
      · exact (continuous_fst.prodMk (Canon.Manifold.continuous_halfLineCoord.comp
          continuous_snd)).continuousAt.comp hgc
      · refine hs.congr_of_eventuallyEq ?_
        filter_upwards [hg] with w hw
        exact (stretch_right W e h (g w)).symm.trans (congrArg (stretch W e h) hw)
    have hg' : ContMDiffAt J (collarModel 2) ∞ g z :=
      hG.fst.prodMk (_root_.Manifold.contMDiffAt_iff_halfLineCoord_comp.2 hG.snd)
    exact ((OpenGluing.isLocalDiffeomorph_right _).contMDiffAt.comp z hg').congr_of_eventuallyEq
      hg.symm

/-- The stretching preserves the orientation. -/
theorem isOrientationPreserving_stretch :
    IsOrientationPreserving (OpenGluing.orientation (preservesOrientationAt_gluingMap W e h))
      W.orientation (stretch W e h) := by
  intro x
  have hd := (contMDiff_stretch W e h).mdifferentiable (by simp)
  obtain ⟨a, ha, rfl⟩ | ⟨b, rfl⟩ := exists_left_or_right W e h x
  · exact PreservesOrientationAt.of_comp_right
      (OpenGluing.isOrientationPreserving_left (preservesOrientationAt_gluingMap W e h) a)
      (PreservesOrientationAt.congr (W.orientation.isOrientationPreserving_restrict _ a)
        (stretch_comp_left_eventuallyEq W e h ha))
      (hd _) ((OpenGluing.isLocalDiffeomorph_left a).mdifferentiableAt (by simp))
  · have hc : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord b.2 :=
      Canon.Manifold.contMDiff_halfLineCoord.mdifferentiableAt (n := 1) one_ne_zero
    refine PreservesOrientationAt.of_comp_right
      (OpenGluing.isOrientationPreserving_right (preservesOrientationAt_gluingMap W e h) b)
      (PreservesOrientationAt.congr (f := signedCollar W e τ ∘ Prod.map id halfLineCoord) ?_
        (.of_forall (stretch_right W e h)))
      (hd _) ((OpenGluing.isLocalDiffeomorph_right b).mdifferentiableAt (by simp))
    exact PreservesOrientationAt.comp (isOrientationPreserving_signedCollar W e h _)
      (PreservesOrientationAt.prodMap (isOrientationPreserving_id _ _)
        (isOrientationPreserving_halfLineCoord _) mdifferentiableAt_id hc)
      ((isLocalDiffeomorph_signedCollar W e h _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap hc)

end Published2.Links.TubeBlowup
