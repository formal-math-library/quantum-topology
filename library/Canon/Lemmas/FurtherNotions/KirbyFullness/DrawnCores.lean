/-
The pictures of the cores of a framed link in the front boundary.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Clearing
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Point
import Canon.Lemmas.Skein.LinkingSign.Defs
import Canon.Lemmas.Skein.TwoCores.Generic

/-!
# The drawing of the cores of a framed link

The cores of a framed link in the front boundary are drawn in space as curves which end on the
feet of the 1-handles.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.isCompact_drawn`: the part of the drawing of a compact
  subset of the front boundary which lies outside the open balls of the feet is compact.
* `FurtherNotions.RelativeHandlebody.Region.exists_norm_lt_planar_sub_ne`: the drawing of the cores
  misses a vertical line close to any given one.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A smooth map with bijective differentials on an open set carries it to an open set. -/
theorem isOpen_image_of_bijective_fderiv {f : Space → Space} (hf : ContDiff ℝ ∞ f) {U : Set Space}
    (hU : IsOpen U) (h : ∀ v ∈ U, (fderiv ℝ f v).det ≠ 0) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  have hd : HasStrictFDerivAt f (((fderiv ℝ f v).toContinuousLinearEquivOfDetNeZero (h v hv) :
      Space ≃L[ℝ] Space) : Space →L[ℝ] Space) v := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hf.contDiffAt.hasStrictFDerivAt (by simp)
  rw [← hd.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hU.mem_nhds hv)

namespace Region

variable (R : Region)

/-- The part of the drawing of a subset of the front boundary outside the open balls of radius `2`
in the feet. -/
def drawn (A : Set R.Front) : Set Space :=
  {p | p ∈ R.trace A ∧ ∀ φ ∈ R.feet, ∀ b, p ∉ φ b '' ball 0 2}

variable {R}

/-- The drawing of a compact set, outside the open balls of the feet, is compact. -/
theorem isCompact_drawn {A : Set R.Front} (hA : IsCompact A) : IsCompact (R.drawn A) := by
  have hloc : LocallyCompactSpace R.outside := R.outside.isOpen.locallyCompactSpace
  choose q hq using R.surjective_toFront
  choose N hN hNq using fun x : R.Front => exists_compact_mem_nhds (q x)
  obtain ⟨T, -, hT⟩ := hA.elim_nhds_subcover (fun x => R.toFront '' N x) fun x _ => by
    have h := isOpenQuotientMap_toFront.isOpenMap.image_mem_nhds (hNq x)
    rwa [hq] at h
  have hopen : IsClosed {p : R.outside | ∀ φ ∈ R.feet, ∀ b, (p : Space) ∉ φ b '' ball 0 2} := by
    have h : {p : R.outside | ∀ φ ∈ R.feet, ∀ b, (p : Space) ∉ φ b '' ball 0 2} =
        ⋂ φ ∈ R.feet, ⋂ b, {p : R.outside | (p : Space) ∉ φ b '' ball 0 2} := by
      ext p
      simp
    rw [h]
    refine isClosed_biInter fun φ hφ => isClosed_iInter fun b => isClosed_compl_iff.2 ?_
    exact (isOpen_image_of_bijective_fderiv (R.isFeet.contDiff φ hφ b) isOpen_ball fun v hv =>
      R.det_ne_zero hφ b (ball_subset_closedBall hv)).preimage continuous_subtype_val
  have hK : IsCompact ((⋃ x ∈ T, N x) ∩ (R.toFront ⁻¹' A ∩
      {p : R.outside | ∀ φ ∈ R.feet, ∀ b, (p : Space) ∉ φ b '' ball 0 2})) :=
    (T.isCompact_biUnion fun x _ => hN x).inter_right
      ((hA.isClosed.preimage isOpenQuotientMap_toFront.continuous).inter hopen)
  convert hK.image continuous_subtype_val using 1
  ext p
  constructor
  · rintro ⟨⟨hp, hpA⟩, hpb⟩
    refine ⟨⟨p, hp⟩, ⟨?_, hpA, hpb⟩, rfl⟩
    obtain ⟨x, hx, c, hc, e⟩ := mem_iUnion₂.1 (hT hpA)
    obtain e | ⟨φ, hφ, b, v, hv, -, e⟩ := toFront_eq_toFront_iff.1 e
    · exact mem_biUnion hx ((Subtype.ext e : c = ⟨p, hp⟩) ▸ hc)
    · exact absurd ⟨_, mem_ball_zero_iff.2 (invert_mem_shell hv).2, e.symm⟩ (hpb φ hφ !b)
  · rintro ⟨p, ⟨-, hpA, hpb⟩, rfl⟩
    exact ⟨⟨p.2, hpA⟩, hpb⟩

/-- **General position.**  There are arbitrarily small vectors of the plane such that the cores of a
family of bands are not drawn on the vertical lines which pass the feet at these vectors. -/
theorem exists_norm_lt_planar_sub_ne {n : ℕ} {b : Fin n → ℝ × ℝ → R.Front}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < δ ∧
      ∀ p ∈ R.trace (coreSet b), ∀ j : ℕ, planar p - footPoint j ≠ v := by
  have hl : ∀ q : R.outside, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ R.toFront q := fun q =>
    isLocalDiffeomorph_toFront q
  obtain ⟨S, hS, hSu⟩ := TopologicalSpace.countable_cover_nhds (f := fun q : R.outside =>
    {p | R.toFront p ∈ (hl q).localInverse.source ∧ (hl q).localInverse (R.toFront p) = p})
    fun q => (isOpenQuotientMap_toFront.continuous.continuousAt.eventually
      ((hl q).localInverse_open_source.mem_nhds (hl q).localInverse_mem_source)).and
        (hl q).localInverse_eventuallyEq_left
  have : Countable S := hS
  have hs0 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) :=
    contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)
  have hcore : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => b i (s, 0) := fun i => (hb i).comp hs0
  have hdense := dense_compl_iUnion_image_of_contDiffOn
    (f := fun (i : Fin n × ℕ × S) s =>
      planar ((hl i.2.2).localInverse (b i.1 (s, 0)) : R.outside) - footPoint i.2.1)
    (D := fun i => (fun s => b i.1 (s, 0)) ⁻¹' (hl i.2.2).localInverse.source)
    (fun i => (hl i.2.2).localInverse_open_source.preimage (hcore i.1).continuous)
    (fun i => by
      have h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (planar ∘ Subtype.val ∘
          (hl i.2.2).localInverse ∘ fun s => b i.1 (s, 0))
          ((fun s => b i.1 (s, 0)) ⁻¹' (hl i.2.2).localInverse.source) :=
        (contDiff_planar.contMDiff.comp contMDiff_subtype_val).comp_contMDiffOn
          ((hl i.2.2).localInverse_contMDiffOn.comp (hcore i.1).contMDiffOn fun _ hs => hs)
      exact ((contMDiffOn_iff_contDiffOn.1 h).sub contDiffOn_const).of_le (by simp)) (by simp)
  obtain ⟨v, hv, hvδ⟩ := hdense.exists_mem_open isOpen_ball
    (nonempty_ball (x := (0 : EuclideanSpace ℝ (Fin 2))).2 hδ)
  refine ⟨v, mem_ball_zero_iff.1 hvδ, ?_⟩
  rintro p ⟨hp, i, s, hs⟩ j rfl
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hSu.ge (mem_univ (⟨p, hp⟩ : R.outside)))
  refine hv (mem_iUnion.2 ⟨(i, j, ⟨q, hq⟩), s, ?_, ?_⟩)
  · show b i (s, 0) ∈ (hl q).localInverse.source
    rw [hs]
    exact hpq.1
  · show planar ((hl q).localInverse (b i (s, 0)) : R.outside) - _ = _
    rw [hs, hpq.2]

end Region

end FurtherNotions.RelativeHandlebody

end
