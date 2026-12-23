/-
Complete hyperbolic 3-manifolds of finite volume, as manifolds with charts.
-/
import Canon.Hyperbolic.GeometricNearness
import Canon.Lemmas.Hyperbolic.CompleteQuotientStructure
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.HausdorffVolume
import Canon.Lemmas.Hyperbolic.PathDistanceTopology
import Canon.Lemmas.Hyperbolic.PicardVolume
import Canon.Lemmas.MeasureTheory.DisjointTranslates
import Canon.Lemmas.Topology.ProperlyDiscontinuous

/-!
# Complete hyperbolic 3-manifolds of finite volume

A group of isometries of hyperbolic 3-space that acts freely and properly discontinuously, with a
set of finite volume that meets every orbit, has as orbit space a connected hyperbolic manifold
that is complete for the distance given by the lengths of its paths and has finite volume; the
distance is a metric for the topology of the manifold, and the group has a measurable fundamental
domain of finite volume. The congruence subgroup of level `2 + i` of the Picard group is such a
group.

## Main results

* `Hyperbolic.ManifoldStructure.hasFiniteVolume_ofCovering`: the base of an isometric covering
  has finite volume when a set of finite volume covers it.
* `Hyperbolic.ManifoldStructure.exists_metricSpace`: the distance of a connected hyperbolic
  manifold is a metric for its topology.
* `Hyperbolic.CompleteStructure.exists_fundamentalDomain`: a measurable fundamental domain of at
  most the volume of a given set that meets every orbit.
* `Hyperbolic.exists_completeStructure_of_picard`: the congruence subgroup of level `2 + i` of
  the Picard group, with a set of finite volume that meets every orbit.
* `Hyperbolic.exists_isCompleteOfFiniteVolume`: a connected, complete hyperbolic 3-manifold of
  finite volume.
* `Hyperbolic.exists_completeQuotient`: such a manifold as the orbit space of hyperbolic space by
  a group of isometries with a fundamental domain of finite volume.
-/

open Set Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Hyperbolic

namespace ManifoldStructure

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  {q : Space (n + 1) → M}

/-- The base of an isometric covering has finite volume when a set of hyperbolic space with a
measurable set of coordinates of finite hyperbolic volume covers it. -/
theorem hasFiniteVolume_ofCovering (hp : IsIsometricCovering q) {D : Set (Space (n + 1))}
    (hD : q '' D = univ) (hDm : MeasurableSet (Space.coord '' D))
    (hfin : (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
      ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' D) < ⊤) :
    (ofCovering hp).HasFiniteVolume := by
  set ν := volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
    ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹ with hν
  have hcoord : IsOpenEmbedding (Space.coord (n := n)) := HalfSpaceModel.isOpenEmbedding_val
  choose φ hφ hs hev using fun a => exists_chart_ofCovering hp a
  choose V hVsub hVo hVa using fun a => mem_nhds_iff.1 <| Filter.inter_mem
    ((hp.isCoveringMap.continuous.continuousAt (x := a)).preimage_mem_nhds
      ((φ a).open_source.mem_nhds (hs a))) (hev a)
  obtain ⟨s, hsc, hsU⟩ :=
    TopologicalSpace.countable_cover_nhds fun a => (hVo a).mem_nhds (hVa a)
  have hsne : s.Nonempty := by
    have h : Space.coord (n := n) = Subtype.val := rfl
    have hne : Nonempty (Space (n + 1)) :=
      ⟨⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩⟩
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp at hsU; exact absurd hsU empty_ne_univ
    · exact h
  obtain ⟨a, rfl⟩ := hsc.exists_eq_range hsne
  simp only [biUnion_range] at hsU
  -- the piece of `D` in the `k`th chart
  set P : ℕ → Set (Space (n + 1)) := fun k => D ∩ disjointed (fun j => V (a j)) k with hP
  have hPU : ∀ k, P k ⊆ V (a k) := fun k => inter_subset_right.trans (disjointed_subset _ k)
  have hPD : ⋃ k, P k = D := by
    rw [← inter_iUnion, iUnion_disjointed, hsU, inter_univ]
  have himg : ∀ k, φ (a k) '' (q '' P k) = P k := fun k => by
    rw [image_image]
    exact (image_congr fun b hb => (hVsub _ (hPU k hb)).2).trans (image_id' _)
  refine ⟨range fun k => (φ (a k), q '' P k), countable_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨hφ _, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact (hVsub _ (hPU k hb)).1
  · rw [biUnion_range, ← image_iUnion, hPD, hD]
  · set f : ℕ → OpenPartialHomeomorph M (Space (n + 1)) × Set M :=
      fun k => (φ (a k), q '' P k) with hf
    refine lt_of_le_of_lt ?_ hfin
    choose k hk using fun p : range f => p.2
    calc ∑' p : range f, ν (Space.coord '' (p.1.1 '' p.1.2))
        = ∑' p : range f, ν (Space.coord '' ((f (k p)).1 '' (f (k p)).2)) := by simp only [hk]
      _ ≤ ∑' j, ν (Space.coord '' ((f j).1 '' (f j).2)) :=
          ENNReal.tsum_comp_le_tsum_of_injective (fun p p' h => Subtype.ext
            ((hk p).symm.trans ((congrArg f h).trans (hk p')))) _
      _ = ∑' k, ν (Space.coord '' P k) := by simp only [hf, himg]
      _ = ν (⋃ k, Space.coord '' P k) := by
          refine (measure_iUnion ?_ fun k => ?_).symm
          · intro i j hij
            exact (disjoint_image_iff hcoord.injective).2
              ((disjoint_disjointed (fun j => V (a j)) hij).mono inter_subset_right
                inter_subset_right)
          · rw [image_inter hcoord.injective]
            refine hDm.inter ?_
            refine disjointedRec (p := fun t => MeasurableSet (Space.coord '' t))
              (fun {t i} ht => ?_) (hcoord.isOpenMap _ (hVo _)).measurableSet
            rw [image_sdiff hcoord.injective]
            exact ht.diff (hcoord.isOpenMap _ (hVo _)).measurableSet
      _ = ν (Space.coord '' D) := by rw [← image_iUnion, hPD]

omit [T2Space M] [SecondCountableTopology M] in
/-- The distance of a connected hyperbolic manifold is a metric, and its topology is the topology
of the manifold. -/
theorem exists_metricSpace {d : ℕ} [ConnectedSpace M] (S : ManifoldStructure d M) :
    ∃ m : MetricSpace M, (∀ x y, ENNReal.ofReal (m.dist x y) = S.pathEDist x y) ∧
      m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› := by
  have htop : (‹TopologicalSpace M› : TopologicalSpace M) =
      (S.instPseudoMetricSpace).toUniformSpace.toTopologicalSpace :=
    TopologicalSpace.ext_nhds fun x => (S.nhds_metrized_eq x).symm
  let m : PseudoMetricSpace M := S.instPseudoMetricSpace
  let m' : PseudoMetricSpace M := m.replaceTopology htop
  have : T2Space M := S.t2Space
  refine ⟨@MetricSpace.ofT0PseudoMetricSpace M m' inferInstance, fun x y => ?_, rfl⟩
  exact ENNReal.ofReal_toReal (S.pathEDist_ne_top x y)

end ManifoldStructure

/-- The hyperbolic volume of the coordinates in `ℝ³` of the image in the upper half-space `U³` of
a set of hyperbolic 3-space is the volume of the set. -/
theorem UpperHalfSpace.withDensity_coord_image (D : Set UpperHalfSpace) :
    (volume.withDensity fun z : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal ((z (Fin.last 2)) ^ 3)⁻¹)
        (Space.coord (n := 2) '' (upperHalfSpaceIsometryEquiv '' D)) = volume D := by
  let ψ : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℂ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).trans
        (MeasurableEquiv.prodComm.trans
          (Complex.measurableEquivPi.symm.prodCongr (MeasurableEquiv.refl ℝ))))
  have hψ : MeasurePreserving ψ volume volume := by
    refine (PiLp.volume_preserving_ofLp (Fin 3)).trans ?_
    refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).trans ?_
    refine MeasurePreserving.trans (μb := volume) ?_ ?_
    · exact Measure.measurePreserving_swap
    · exact (Complex.volume_preserving_equiv_pi.symm _).prod (MeasurePreserving.id _)
  have hψv : ∀ v, ψ v = ((⟨v 0, v 1⟩ : ℂ), v 2) := fun v => by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
      simp [ψ, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm, MeasurableEquiv.prodCongr,
        Fin.removeNth]
    rfl
  have himg : Space.coord (n := 2) '' (upperHalfSpaceIsometryEquiv '' D) = ψ ⁻¹' (coords '' D) := by
    rw [← MeasurableEquiv.image_symm]
    refine (image_image _ _ _).trans ?_
    rw [image_image]
    refine image_congr fun p _ => (MeasurableEquiv.eq_symm_apply _).2 ?_
    exact (hψv _).trans rfl
  rw [himg, withDensity_apply', UpperHalfSpace.volume_eq_withDensity, withDensity_apply',
    ← hψ.setLIntegral_comp_preimage_emb ψ.measurableEmbedding
      (fun q : ℂ × ℝ => ENNReal.ofReal (1 / q.2 ^ 3))]
  refine lintegral_congr fun v => ?_
  rw [hψv, one_div]
  rfl

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The projection of a complete hyperbolic structure, read on the upper half-space `U³`, is an
isometric covering. -/
theorem isIsometricCovering_proj :
    IsIsometricCovering (d := 3) (S.proj ∘ upperHalfSpaceIsometryEquiv.symm.toHomeomorph) where
  isCoveringMap := S.proj_isQuotientCoveringMap.isCoveringMap.comp_homeomorph _
  surjective := S.proj_isQuotientCoveringMap.surjective.comp (Homeomorph.surjective _)
  exists_deck a b h := by
    obtain ⟨g, hg⟩ := (S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit).1 h.symm
    refine ⟨conjUpperHalfSpace g.1, ?_, fun c => ?_⟩
    · change upperHalfSpaceIsometryEquiv (g.1 (upperHalfSpaceIsometryEquiv.symm a)) = b
      exact (congrArg upperHalfSpaceIsometryEquiv hg).trans
        (upperHalfSpaceIsometryEquiv.apply_symm_apply b)
    · refine S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨g, ?_⟩
      exact (upperHalfSpaceIsometryEquiv.symm_apply_apply _).symm

/-- If a measurable set `D` meets every orbit of the group of a complete hyperbolic structure,
then a measurable set of at most the volume of `D` has exactly one point in every orbit. -/
theorem exists_fundamentalDomain {D : Set UpperHalfSpace} (hD : MeasurableSet D)
    (hcov : ∀ p, ∃ g ∈ S.Γ, g p ∈ D) :
    ∃ F : Set UpperHalfSpace, MeasurableSet F ∧ (∀ p, ∃! g : S.Γ, g • p ∈ F) ∧
      IsFundamentalDomain S.Γ F ∧ MeasureTheory.volume F ≤ MeasureTheory.volume D := by
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  obtain ⟨F, hFm, hF⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    (G := S.Γ) (E := UpperHalfSpace) S.proj_isQuotientCoveringMap.disjoint
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  have : Countable S.Γ := countable_of_finite_closedBall (G := S.Γ) fun c r =>
    ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
      fun g hg => ⟨g.2, hg⟩
  have : MeasurableConstSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.continuous.measurable⟩
  have : SMulInvariantMeasure S.Γ UpperHalfSpace (MeasureTheory.volume) := ⟨fun g s _ => by
    have h : (g • ·) ⁻¹' s = g.1.symm '' s := (g.1.toEquiv.image_symm_eq_preimage s).symm
    rw [h]
    exact UpperHalfSpace.volume_image_of_dist_eq fun x _ y _ => g.1.symm.dist_eq x y⟩
  refine ⟨F, hFm, hF, IsFundamentalDomain.mk' hFm.nullMeasurableSet hF,
    measure_le_of_forall_disjoint_of_covers (G := S.Γ) hFm (fun g hg => ?_) hD fun p => ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨y, hy, rfl⟩ hx
    exact hg ((hF y).unique hx (by rwa [one_smul]))
  · obtain ⟨g, hg, h⟩ := hcov p
    exact ⟨⟨g, hg⟩, h⟩

/-- A point has a neighbourhood on which a chart of the manifold of a complete hyperbolic
structure undoes the projection: the projection is a local isometry. -/
theorem exists_chart_proj [T2Space X] [SecondCountableTopology X] (a : Space 3) :
    ∃ φ ∈ (ManifoldStructure.ofCovering S.isIsometricCovering_proj).atlas,
      (S.proj ∘ upperHalfSpaceIsometryEquiv.symm.toHomeomorph) a ∈ φ.source ∧
        ∀ᶠ b in 𝓝 a, φ ((S.proj ∘ upperHalfSpaceIsometryEquiv.symm.toHomeomorph) b) = b :=
  ManifoldStructure.exists_chart_ofCovering S.isIsometricCovering_proj a

include S in
/-- A space with a complete hyperbolic structure is path connected. -/
theorem pathConnectedSpace_carrier : PathConnectedSpace X :=
  have : PathConnectedSpace UpperHalfSpace :=
    upperHalfSpaceIsometryEquiv.symm.toHomeomorph.surjective.pathConnectedSpace
      upperHalfSpaceIsometryEquiv.symm.continuous
  Function.Surjective.pathConnectedSpace S.proj_isQuotientCoveringMap.surjective
    S.proj_isQuotientCoveringMap.continuous

/-- If a set of finite volume meets every orbit, the hyperbolic manifold of a complete hyperbolic
structure is complete of finite volume. -/
theorem isCompleteOfFiniteVolume_ofCovering [T2Space X] [SecondCountableTopology X]
    {D : Set UpperHalfSpace} (hD : MeasurableSet D) (hfin : MeasureTheory.volume D < ⊤)
    (hcov : ∀ p, ∃ g ∈ S.Γ, g p ∈ D) :
    (ManifoldStructure.ofCovering S.isIsometricCovering_proj).IsCompleteOfFiniteVolume := by
  refine ⟨ManifoldStructure.completeSpace_ofCovering _,
    ManifoldStructure.hasFiniteVolume_ofCovering _
      (D := upperHalfSpaceIsometryEquiv '' D) ?_ ?_ ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨p, rfl⟩ := S.proj_isQuotientCoveringMap.surjective x
    obtain ⟨g, hg, hgp⟩ := hcov p
    refine ⟨upperHalfSpaceIsometryEquiv (g p), mem_image_of_mem _ hgp, ?_⟩
    exact (congrArg S.proj (upperHalfSpaceIsometryEquiv.symm_apply_apply _)).trans
      (S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨⟨g, hg⟩, rfl⟩)
  · have he : IsOpenEmbedding (fun p => Space.coord (n := 2) (upperHalfSpaceIsometryEquiv p)) :=
      (HalfSpaceModel.isOpenEmbedding_val (n := 2)).comp
        upperHalfSpaceIsometryEquiv.toHomeomorph.isOpenEmbedding
    exact (image_image _ _ _).symm ▸ he.measurableEmbedding.measurableSet_image.2 hD
  · exact (UpperHalfSpace.withDensity_coord_image D).trans_lt hfin

end CompleteStructure

/-- The congruence subgroup of level `2 + i` of the Picard group gives a complete hyperbolic
structure on its orbit space, and a set of finite volume meets each of its orbits. -/
theorem exists_completeStructure_of_picard :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : CompleteStructure X) (D : Set UpperHalfSpace),
      MeasurableSet D ∧ MeasureTheory.volume D < ⊤ ∧ ∀ p, ∃ g ∈ S.Γ, g p ∈ D :=
  ⟨_, inferInstance, ⟨Picard.isomGamma, Picard.eq_one_of_mem_isomGamma_of_fixed,
    Picard.finite_closedBall_inter, Homeomorph.refl _⟩, Picard.coverSet,
    Picard.measurableSet_coverSet, Picard.volume_coverSet_lt_top,
    Picard.exists_mem_isomGamma_mem_coverSet⟩

/-- There is a path-connected hyperbolic 3-manifold that is complete and of finite volume, and
whose distance is a metric that gives its topology. -/
theorem exists_isCompleteOfFiniteVolume :
    ∃ (M : Type) (t : TopologicalSpace M) (S : ManifoldStructure 3 M),
      PathConnectedSpace M ∧ S.IsCompleteOfFiniteVolume ∧
        ∃ m : MetricSpace M, (∀ x y, ENNReal.ofReal (m.dist x y) = S.pathEDist x y) ∧
          m.toUniformSpace.toTopologicalSpace = t := by
  obtain ⟨X, t, S, D, hD, hfin, hcov⟩ := exists_completeStructure_of_picard
  have := S.manifoldStructure.t2Space
  have := S.manifoldStructure.secondCountableTopology
  have := S.pathConnectedSpace_carrier
  exact ⟨X, t, _, this, S.isCompleteOfFiniteVolume_ofCovering hD hfin hcov,
    ManifoldStructure.exists_metricSpace _⟩

/-- There is a complete hyperbolic 3-manifold, with the quotient map from hyperbolic space by a
group of isometries, which is a local isometry, and with a measurable set of finite volume that
has exactly one point in every orbit. -/
theorem exists_completeQuotient :
    ∃ (M : Type) (t : TopologicalSpace M) (S : ManifoldStructure 3 M)
      (Γ : Subgroup (Space 3 ≃ᵢ Space 3)) (p : Space 3 → M) (F : Set (Space 3)),
      PathConnectedSpace M ∧ S.IsCompleteOfFiniteVolume ∧ Continuous p ∧ Function.Surjective p ∧
      (∀ x y, p x = p y ↔ ∃ γ ∈ Γ, γ x = y) ∧
      (∀ a, ∃ φ ∈ S.atlas, p a ∈ φ.source ∧ ∀ᶠ b in 𝓝 a, φ (p b) = b) ∧
      MeasurableSet (Space.coord '' F) ∧
      (∀ x, ∃! γ : Γ, (γ : Space 3 ≃ᵢ Space 3) x ∈ F) ∧
      (volume.withDensity fun z : EuclideanSpace ℝ (Fin 3) =>
        ENNReal.ofReal ((z (Fin.last 2)) ^ 3)⁻¹) (Space.coord '' F) < ⊤ := by
  obtain ⟨X, t, S, D, hD, hfin, hcov⟩ := exists_completeStructure_of_picard
  have := S.manifoldStructure.t2Space
  have := S.manifoldStructure.secondCountableTopology
  have := S.pathConnectedSpace_carrier
  obtain ⟨F, hFm, hF, -, hFv⟩ := S.exists_fundamentalDomain hD hcov
  set e := upperHalfSpaceIsometryEquiv with he
  refine ⟨X, t, _, S.Γ.map conjUpperHalfSpace, S.proj ∘ e.symm.toHomeomorph, e '' F, this,
    S.isCompleteOfFiniteVolume_ofCovering hD hfin hcov,
    S.isIsometricCovering_proj.isCoveringMap.continuous, S.isIsometricCovering_proj.surjective,
    fun x y => ⟨fun h => ?_, ?_⟩, fun a => S.exists_chart_proj a, ?_, fun x => ?_,
    (UpperHalfSpace.withDensity_coord_image F).trans_lt (hFv.trans_lt hfin)⟩
  · obtain ⟨g, hg⟩ := S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 h.symm
    refine ⟨_, Subgroup.mem_map_of_mem conjUpperHalfSpace g.2, ?_⟩
    exact (congrArg e hg).trans (e.apply_symm_apply y)
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    refine (S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨⟨g, hg⟩, ?_⟩).symm
    exact (e.symm_apply_apply _).symm
  · exact (image_image _ _ _).symm ▸ ((HalfSpaceModel.isOpenEmbedding_val (n := 2)).comp
      e.toHomeomorph.isOpenEmbedding).measurableEmbedding.measurableSet_image.2 hFm
  · obtain ⟨g, hg, huniq⟩ := hF (e.symm x)
    refine ⟨⟨_, Subgroup.mem_map_of_mem conjUpperHalfSpace g.2⟩, mem_image_of_mem e hg, ?_⟩
    rintro ⟨_, h, hh, rfl⟩ ⟨z, hz, hzx⟩
    have h1 : (⟨h, hh⟩ : S.Γ) • e.symm x ∈ F := by
      change h (e.symm x) ∈ F
      rw [← show z = h (e.symm x) from e.injective hzx]
      exact hz
    exact Subtype.ext (congrArg (fun k : S.Γ => conjUpperHalfSpace k.1) (huniq _ h1))

end Hyperbolic

end
