/-
The surface and the subspace that a gluing cobordism determines.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcPairs
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Extended
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.SingularCohomology.Chains

/-!
# The gluing law of the caps

A gluing cobordism presents the target surface as the source without the open caps, each rim
point identified with its mirror image, and a map that closes pairs of caps has about each closed
rim an annulus onto whose two sides the continued caps are glued: the source surface is the
target cut along circles, with the hemispheres glued in.  Restricted to the complement of the
open caps, the subspace pulled back through the cobordism is pulled back by the gluing map.  The
pairs and the gluing map determine the cobordism up to a homeomorphism over its ends.

## Main results

* `FurtherTheory.FRSGluing.glue_eq_iff`: the fibres of the gluing map.
* `FurtherTheory.FRSGluing.isQuotientMap_glue`: the target has the quotient topology.
* `FurtherTheory.FRSGluing.exists_gluing_annulus`: the annuli and the gluing relation on them.
* `FurtherTheory.FRSGluing.exists_restrict_of_mem_pullLagrangian`: pulled back classes.
* `FurtherTheory.FRSGluing.exists_homeomorph_of_isFoldedCobordism`: the cobordism is determined.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set
open DefectTQFT.FRS DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N N' : DecoratedCobordism S T}

/-- The open caps are open. -/
theorem isOpen_openCaps (P : ArcPairs S) : IsOpen P.openCaps := by
  refine isOpen_iff_mem_nhds.2 fun s hs => ?_
  obtain ⟨i, b, p, hp, hp0, rfl⟩ : ∃ i b, ∃ p ∈ hemisphere b, p.2.2 ≠ 0 ∧ P.cap i b p = s := by
    simp only [ArcPairs.openCaps, mem_iUnion, mem_image, mem_ofPred_eq] at hs
    tauto
  obtain ⟨O, hO, hsub, hC⟩ := P.contMDiffOn_cap i b
  have hx : spacePoint (ofSpace p) = p := spacePoint_ofSpace hp.1
  have hd : ∀ᶠ x in 𝓝 (ofSpace p),
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ (P.cap i b ∘ spacePoint) x :=
    (contMDiff_spacePoint.continuous.continuousAt.eventually
      (hO.eventually_mem (by rw [hx]; exact hsub hp))).mono fun x hxO =>
        (hC.contMDiffAt (hO.mem_nhds hxO)).comp x (contMDiff_spacePoint x)
  have hl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (P.cap i b ∘ spacePoint) (ofSpace p) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hd
      (preservesAt_comp_spacePoint
        ((hC.contMDiffAt (hO.mem_nhds (by rw [hx]; exact hsub hp))).mdifferentiableAt (by simp))
        (P.cap_positive i b _ (by rw [hx]; exact hp))).bijective_mfderiv
  have hU : {x | 0 < side b * (spacePoint x).2.2} ∈ 𝓝 (ofSpace p) :=
    (isOpen_lt continuous_const
      (continuous_const.mul contMDiff_spacePoint.continuous.snd.snd)).mem_nhds
        (show 0 < side b * (spacePoint (ofSpace p)).2.2 by
          rw [hx]
          refine lt_of_le_of_ne hp.2 fun h => hp0 ?_
          cases b <;> simpa [side] using h.symm)
  have him := Filter.image_mem_map (m := P.cap i b ∘ spacePoint) hU
  rw [hl.map_nhds_eq', Function.comp_apply, hx] at him
  refine Filter.mem_of_superset him (image_subset_iff.2 fun x hx' => ?_)
  exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨b, spacePoint x,
    ⟨⟨spacePoint_mem_roundSphere x, le_of_lt hx'⟩, fun h => lt_irrefl (0 : ℝ) (by
      have h' : 0 < side b * (spacePoint x).2.2 := hx'
      rw [h, mul_zero] at h'
      exact h')⟩, rfl⟩⟩

/-- Two points off the open caps go to one point exactly when they are equal or identified. -/
theorem glue_eq_iff (h : IsFoldedCobordism P glue N) {s t : S.surface.carrier}
    (hs : s ∉ P.openCaps) (ht : t ∉ P.openCaps) :
    glue s = glue t ↔ s = t ∨ P.Identified s t := by
  obtain ⟨-, q, -, -, hq, -, hout, -⟩ := h
  rw [show glue s = glue t ↔ N.toBordismB.outEnd (glue s) = N.toBordismB.outEnd (glue t) from
    ⟨fun e => congrArg _ e, fun e => congrArg Prod.snd (N.toBordismB.injective_outCollar e)⟩,
    ← hout s hs, ← hout t ht, hq]
  simp [Prod.ext_iff]

/-- Off the open caps the gluing map is continuous, onto, and a quotient map: the target is the
quotient of the complement of the open caps by the identification of mirror points of the rims. -/
theorem isQuotientMap_glue (h : IsFoldedCobordism P glue N) :
    Topology.IsQuotientMap fun s : (P.openCapsᶜ : Set S.surface.carrier) => glue s := by
  obtain ⟨-, q, hq, -, -, -, hout, hsurj, -⟩ := h
  have : CompactSpace (P.openCapsᶜ : Set S.surface.carrier) :=
    isCompact_iff_compactSpace.1 (isOpen_openCaps P).isClosed_compl.isCompact
  have hc : Continuous fun s : (P.openCapsᶜ : Set S.surface.carrier) => glue s := by
    rw [(N.toBordismB.outEnd.continuous.isClosedEmbedding
      fun _ _ e => congrArg Prod.snd
        (N.toBordismB.injective_outCollar e)).isInducing.continuous_iff]
    exact (hq.comp (continuous_const.prodMk continuous_subtype_val)).congr fun s => hout s s.2
  exact hc.isClosedMap.isQuotientMap hc fun t => by
    obtain ⟨s, hs, rfl⟩ := hsurj t
    exact ⟨⟨s, hs⟩, rfl⟩

/-- A class pulled back through the cobordism is, off the open caps, the class pulled back by the
gluing map: on the two ends the classes are restrictions of one class of the cobordism. -/
theorem exists_restrict_of_mem_pullLagrangian (h : IsFoldedCobordism P glue N)
    (L : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    {x : singularCohomologyB ℝ S.surface.carrier ℝ 1}
    (hx : x ∈ N.toBordismB.pullLagrangian L) :
    ∃ (g : C((P.openCapsᶜ : Set S.surface.carrier), T.surface.carrier)), (∀ s, g s = glue s) ∧
      ∃ y ∈ L, singularCohomologyB.map ℝ ℝ 1 g y =
        singularCohomologyB.map ℝ ℝ 1 ⟨Subtype.val, continuous_subtype_val⟩ x := by
  refine ⟨⟨_, (isQuotientMap_glue h).continuous⟩, fun _ => rfl, ?_⟩
  obtain ⟨-, q, hq, -, -, hin, hout, -⟩ := h
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hx
  refine ⟨_, ha, ?_⟩
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp]
  refine LinearMap.congr_fun (singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 ?_) a
  exact ⟨{
    toFun := fun p => q (unitInterval.symm p.1, p.2.1)
    continuous_toFun := hq.comp (by fun_prop)
    map_zero_left := fun s => by
      rw [unitInterval.symm_zero]
      exact hout s s.2
    map_one_left := fun s => by
      rw [unitInterval.symm_one]
      exact hin s }⟩

/-- About the rims there is an injective map of annuli into the target, and the continued caps are
glued onto its two sides: the part of a continued cap beyond the rim lies off the closed caps and
the gluing map carries it to the annulus.  Every point of the target off the circles comes from
exactly one point off the closed caps, so the source is the target cut along the circles with the
hemispheres glued in. -/
theorem exists_gluing_annulus (h : IsFolded P glue) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ f : Fin P.num → ℝ × ℝ × ℝ → T.surface.carrier,
      (∀ i j, ∀ p ∈ equatorialAnnulus ε, ∀ p' ∈ equatorialAnnulus ε,
        f i p = f j p' → i = j ∧ p = p') ∧
      (∀ i b, ∀ p ∈ equatorialAnnulus ε, side b * p.2.2 < 0 →
        P.cap i b p ∉ P.closedCaps ∧ glue (P.cap i b p) = f i p) ∧
      (∀ i b, ∀ p ∈ equator, glue (P.cap i b p) = f i p) ∧
      ∀ t, (∀ i, ∀ p ∈ equator, f i p ≠ t) → ∃! s, s ∉ P.closedCaps ∧ glue s = t := by
  obtain ⟨K⟩ := h.exists_capCharts
  have hsub := equatorialAnnulus_subset_sphereCap K.width
  have hout : ∀ i b, ∀ p ∈ equatorialAnnulus K.width, side b * p.2.2 < 0 →
      P.cap i b p ∉ P.closedCaps := fun i b p hp hneg hin => by
    obtain ⟨j, c, r, hr, e⟩ := P.exists_of_mem_closedCaps hin
    have hr' : r ∈ sphereCap K.width c := ⟨hr.1, by
      linarith [K.width_mem.1, show 0 ≤ side c * r.2.2 from hr.2]⟩
    obtain ⟨hm, hcp⟩ := K.cap_mem i b p (hsub b hp)
    obtain ⟨hm', hcr⟩ := K.cap_mem j c r hr'
    rw [e] at hm' hcr
    obtain ⟨rfl, rfl⟩ := K.disjoint _ _ _ _ _ hm hm'
    rw [hcp] at hcr
    exact not_le.2 hneg (hcr ▸ hr.2)
  have hside : ∀ p : ℝ × ℝ × ℝ, p.2.2 ≠ 0 → ∃ b, side b * p.2.2 < 0 := fun p hp => by
    rcases lt_or_gt_of_ne hp with h' | h'
    · exact ⟨true, by simpa [side] using h'⟩
    · exact ⟨false, by simpa [side] using h'⟩
  refine ⟨K.width, ⟨K.width_mem.1, K.width_mem.2.trans (by norm_num)⟩, K.rim, ?_, ?_, ?_, ?_⟩
  · intro i j p hp p' hp' e
    by_cases hz : p.2.2 = 0
    · by_cases hz' : p'.2.2 = 0
      · exact K.rim_injective i j p ⟨hp.1, hz⟩ p' ⟨hp'.1, hz'⟩ e
      · obtain ⟨b, hb⟩ := hside p' hz'
        exact absurd ((K.glue_cap j b p' hp' hb.le).trans e.symm)
          (K.glue_ne_rim i p ⟨hp.1, hz⟩ _ (hout j b p' hp' hb))
    · obtain ⟨b, hb⟩ := hside p hz
      by_cases hz' : p'.2.2 = 0
      · exact absurd ((K.glue_cap i b p hp hb.le).trans e)
          (K.glue_ne_rim j p' ⟨hp'.1, hz'⟩ _ (hout i b p hp hb))
      · obtain ⟨b', hb'⟩ := hside p' hz'
        have e' := h.injOn (hout i b p hp hb) (hout j b' p' hp' hb')
          ((K.glue_cap i b p hp hb.le).trans (e.trans (K.glue_cap j b' p' hp' hb'.le).symm))
        obtain ⟨hm, hcp⟩ := K.cap_mem i b p (hsub b hp)
        obtain ⟨hm', hcp'⟩ := K.cap_mem j b' p' (hsub b' hp')
        rw [← e'] at hm' hcp'
        obtain ⟨rfl, rfl⟩ := K.disjoint _ _ _ _ _ hm hm'
        exact ⟨rfl, hcp.symm.trans hcp'⟩
  · exact fun i b p hp hb => ⟨hout i b p hp hb, K.glue_cap i b p hp hb.le⟩
  · intro i b p hp
    exact K.glue_cap i b p ⟨hp.1, by simp [hp.2, K.width_mem.1]⟩ (by simp [hp.2])
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := h.surj t
    refine ⟨s, ⟨fun hin => ?_, rfl⟩, fun s' hs' => h.injOn hs'.1 (fun hin => ?_) hs'.2⟩ <;>
    · obtain ⟨i, b, p, hp, rfl⟩ := P.exists_of_mem_closedCaps hin
      by_cases hz : p.2.2 = 0
      · exact ht i p ⟨hp.1, hz⟩ (K.glue_cap i b p ⟨hp.1, by simp [hz, K.width_mem.1]⟩
          (by simp [hz])).symm
      · exact hs (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨b, p, ⟨hp, hz⟩, rfl⟩⟩)

/-- The cores of the ribbons of a gluing cobordism, read in a parametrisation. -/
theorem fst_image_ribbons {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (q : Icc (0 : ℝ) 1 × S.surface.carrier → X) :
    Sigma.fst '' {z ∈ (verticalFigure S fun t x => q (projIcc (0 : ℝ) 1 zero_le_one t, x)).1 |
        ∀ a, z.1 = q a → a ∈ P.ribbonRange} =
      {x | ∃ m ∈ S.marks, ∃ t ∈ Ioo (0 : ℝ) 1, x = q (projIcc (0 : ℝ) 1 zero_le_one t, m.pt) ∧
        ∀ a, x = q a → a ∈ P.ribbonRange} := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨m, hm, t, ht, a, ha, b, hb, c, rfl⟩, hz⟩, rfl⟩
    exact ⟨m, hm, t, ht, rfl, hz⟩
  · rintro ⟨m, hm, t, ht, rfl, hz⟩
    exact ⟨_, ⟨⟨m, hm, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, hz⟩, rfl⟩

/-- Two gluing cobordisms for the same pairs of caps and the same gluing map are homeomorphic by a
map that respects the two ends and carries the cores of the ribbons to the cores of the ribbons. -/
theorem exists_homeomorph_of_isFoldedCobordism (h : IsFoldedCobordism P glue N)
    (h' : IsFoldedCobordism P glue N') :
    ∃ e : N.toBordismB.carrier ≃ₜ N'.toBordismB.carrier,
      (∀ s, e (N.toBordismB.inEnd s) = N'.toBordismB.inEnd s) ∧
      (∀ t, e (N.toBordismB.outEnd t) = N'.toBordismB.outEnd t) ∧
      e '' (Sigma.fst '' N.graph.figure.1) = Sigma.fst '' N'.graph.figure.1 := by
  obtain ⟨-, q, hq, hs, heq, hin, hout, hg, -, hr, -⟩ := h
  obtain ⟨-, q', hq', hs', heq', hin', hout', -, -, hr', -⟩ := h'
  let Q : C(Icc (0 : ℝ) 1 × S.surface.carrier, N.toBordismB.carrier) := ⟨q, hq⟩
  let Q' : C(Icc (0 : ℝ) 1 × S.surface.carrier, N'.toBordismB.carrier) := ⟨q', hq'⟩
  have hQ : Topology.IsQuotientMap Q := .of_surjective_continuous hs hq
  have hQ' : Topology.IsQuotientMap Q' := .of_surjective_continuous hs' hq'
  have hf : Function.FactorsThrough Q' Q := fun a b e => (heq' a b).2 ((heq a b).1 e)
  have hf' : Function.FactorsThrough Q Q' := fun a b e => (heq a b).2 ((heq' a b).1 e)
  have e1 : ∀ a, hQ.lift Q' hf (q a) = q' a := DFunLike.congr_fun (hQ.lift_comp Q' hf)
  have e2 : ∀ a, hQ'.lift Q hf' (q' a) = q a := DFunLike.congr_fun (hQ'.lift_comp Q hf')
  let e : N.toBordismB.carrier ≃ₜ N'.toBordismB.carrier :=
    { toFun := hQ.lift Q' hf
      invFun := hQ'.lift Q hf'
      left_inv := fun x => by obtain ⟨a, rfl⟩ := hs x; rw [e1, e2]
      right_inv := fun x => by obtain ⟨a, rfl⟩ := hs' x; rw [e2, e1]
      continuous_toFun := (hQ.lift Q' hf).continuous
      continuous_invFun := (hQ'.lift Q hf').continuous }
  have he : ∀ a, e (q a) = q' a := e1
  refine ⟨e, fun s => by rw [← hin, ← hin', he], fun t => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := hg t
    rw [← hout s hs, ← hout' s hs, he]
  · rw [hr, hr', fst_image_ribbons, fst_image_ribbons]
    ext x
    constructor
    · rintro ⟨_, ⟨m, hm, t, ht, rfl, hz⟩, rfl⟩
      exact ⟨m, hm, t, ht, he _, fun a ha => hz a (e.injective (ha.trans (he a).symm))⟩
    · rintro ⟨m, hm, t, ht, rfl, hz⟩
      exact ⟨_, ⟨m, hm, t, ht, rfl, fun a ha => hz a (by rw [← he, ha, he])⟩, he _⟩

end FurtherTheory.FRSGluing

end
