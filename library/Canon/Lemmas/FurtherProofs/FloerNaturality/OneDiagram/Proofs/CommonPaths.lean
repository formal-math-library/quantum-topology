/-
Paths of almost complex structures for several data at once, over marked surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.NearbyGeneric
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.LowPaths

/-!
# Common paths

Finitely many data of a diagram, with different marked points, open sets and area forms, have in
common some paths that are regular in index at most one, over every marked surface and continuously
along every smooth curve of marked surfaces: paths near the complex structure are tamed by all the
area forms at once.

## Main results

* `FurtherProofs.FloerNaturality.exists_isPath_forall`: common paths over a marked surface.
* `FurtherProofs.FloerNaturality.exists_isPath_forall_curve`: common paths along a curve.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram}

/-- **Taming is open in the path**: near a path of the data the paths of data with a larger open set
are paths of the data. -/
theorem eventually_isPath_of_subset {A B : NearlySymmetricData D}
    (h : A.nearDiagonal ⊆ B.nearDiagonal)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) : ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)) in 𝓝 J₀, B.IsPath J → A.IsPath J := by
  obtain ⟨C, hC, hev⟩ :=
    exists_eventually_path_sum_sq_le A.isOpen_nearDiagonal A.diagonal_subset hJ₀
  filter_upwards [eventually_nhdsWithin_iff.1 hev] with J hJ hJB
  refine ⟨hJB.1, fun s hs x hx => hJB.2.1 s hs x (h hx), fun s hs p hp v w hv hw => ?_⟩
  refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ (hJ hJB.1 s hs p hp v w hw)) hC.le
  rw [Finset.sum_add_distrib]
  exact add_pos_of_pos_of_nonneg (sum_inner_self_pos _ p hv)
    (Finset.sum_nonneg fun k _ => inner_surface_self_nonneg _ _ _)

section Curve

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [Nonempty T] {d : ℕ}
  {V : Set (SymmetricProductSpace T d)}

/-- Continuity along a curve of marked surfaces, for a smaller open set. -/
theorem IsContinuousCurve.mono {V' : Set (SymmetricProductSpace T d)} {c : ℝ → MarkedSurface T}
    {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (c t).Carrier d)}
    (h : IsContinuousCurve V' c J) (hV : V ⊆ V') : IsContinuousCurve V c J where
  isSurfaceFamily := h.isSurfaceFamily
  tendsto τ W Φ g g' hτ hτid hW := h.tendsto τ W Φ g g' hτ hτid (hW.trans (image_mono hV))

/-- A path continued to its own surface is unchanged. -/
theorem continuedPath_self {X : MarkedSurface T}
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → X.Carrier | ¬ Injective p} ⊆
      symmetricHomeomorph X.map '' V)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : X.Carrier => TangentSpace 𝓘(ℝ, ℂ) x}
    (hg : IsInvariantI g)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X.Carrier d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (symmetricHomeomorph X.map '' V) g J)
    (hJV : ∀ s, ∀ x ∈ symmetricHomeomorph X.map '' V, J s x = complexStructurePath _ s x) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : continuedPath V X J X s = J s := by
  have H : IsInducedOff (X.map.symm.trans X.map) (Diffeomorph.refl _ _ _)
      (symmetricHomeomorph X.map '' V) := by
    refine ⟨∅, isClosed_empty, empty_subset _, fun x _ => ?_⟩
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ((symmetricMap_mk _ p).trans (congrArg SymmetricProductSpace.mk
      (funext fun k => X.map.apply_symm_apply (p k)))).symm
  have h := continuedPath_eq hJV H
  rw [transport_refl, transport_refl] at h
  exact (congrFun h s).trans (funext fun x => deformStructure_self
    (ContinuousLinearMap.ext (hJ.1.1 s hs x))
    (ContinuousLinearMap.ext (ComplexStructurePath.isAlmostComplexPath_smul_I.1 s hs x))
    (isUnit_add_complexStructure hdiag hg hJ hs x))

end Curve

section Family

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator} (hp : 2 < p) (hp' : p ≠ ⊤) {ι : Type*}
  [Finite ι] (A : ι → AnalyticData D)

/-- Some data have an open set that contains those of finitely many given data. -/
theorem exists_forall_nearDiagonal_subset :
    ∃ B : AnalyticData D, ∀ i, (A i).nearDiagonal ⊆ B.nearDiagonal := by
  classical
  suffices h : ∀ s : Set ι, s.Finite →
      ∃ B : AnalyticData D, ∀ i ∈ s, (A i).nearDiagonal ⊆ B.nearDiagonal from
    (h univ finite_univ).imp fun B hB i => hB i (mem_univ i)
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨M, V, g, hM, hmeet, hV, hJ⟩ := Diag.exists_analyticData
      (Diag.isCurveFamily_of_isSmoothEmbedding D.lower_isSmoothEmbedding D.lower_disjoint)
      (Diag.isCurveFamily_of_isSmoothEmbedding D.upper_isSmoothEmbedding D.upper_disjoint)
      D.transverse (finite_range D.w) (disjoint_left.2 (by
        rintro _ ⟨m, rfl⟩ h
        exact D.w_notMem m (by rwa [← iUnion_union_distrib])))
    exact ⟨⟨⟨M, V, g, hJ.elim fun _ h => h.1, hmeet⟩, hV, fun m => hM (mem_range_self m)⟩,
      fun i hi => absurd hi (notMem_empty i)⟩
  | insert _ _ ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨B', -, hV, -⟩ := B.exists_refinement_union _ (A _).disjoint_closure
    refine ⟨B', ?_⟩
    rintro i (rfl | hi)
    · exact hV ▸ subset_union_right
    · exact hV ▸ (hB i hi).trans subset_union_left

include hp hp'

/-- **Common paths**: over every marked surface finitely many data have a path in common that is
regular in low index. -/
theorem exists_isPath_forall (X : MarkedSurface D.Surface) :
    ∃ J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d),
      (∀ i, (markedData X (A i)).IsPath J) ∧
        IsLowRegular (D := markedDiagram D X) p (markedGenerator D X '' S) J := by
  obtain ⟨B, hB⟩ := exists_forall_nearDiagonal_subset A
  have hsub : ∀ i, (markedData X (A i)).nearDiagonal ⊆ (markedData X B).nearDiagonal := fun i => by
    rw [nearDiagonal_markedData, nearDiagonal_markedData]
    exact image_mono (hB i)
  obtain ⟨J, hJ, hJB, -, hlow⟩ := (markedData X B).exists_generic_near_complexStructure
    (holdsForGenericPath_isLowRegular (markedData X B) hp hp' _) (eventually_all.2 fun i =>
      eventually_isPath_of_subset (hsub i) (markedData X (A i)).isPath_complexStructurePath)
  exact ⟨J, fun i => hJ i hJB, hlow⟩

/-- **Common paths along curves**: over a smooth curve of marked surfaces the common paths can be
chosen continuous at the time zero. -/
theorem exists_isPath_forall_curve (hk : D.k = 1)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Degeneration.Cls D.lower D.upper x y) → y ∈ S)
    (hord : HasDomainOrder D S) {c : ℝ → MarkedSurface D.Surface}
    (hc : IsSurfaceFamily univ fun t => (c t).map) :
    ∃ J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c t).Carrier D.d),
      (∀ i t, (markedData (c t) (A i)).IsPath (J t)) ∧
        (∀ t, IsLowRegular (D := markedDiagram D (c t)) p (markedGenerator D (c t) '' S) (J t)) ∧
          ∀ i, IsContinuousCurve (A i).nearDiagonal c J := by
  classical
  obtain ⟨B, hB⟩ := exists_forall_nearDiagonal_subset A
  choose J₀ hJ₀ hlow₀ using fun t =>
    exists_isPath_forall (S := S) hp hp' (fun o : Option ι => o.elim B A) (c t)
  set J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c 0).Carrier D.d) :=
    fun s => J₀ 0 (projIcc 0 1 zero_le_one s) with hJ₁def
  have hJ₁₀ : ∀ s ∈ Icc (0 : ℝ) 1, J₁ s = J₀ 0 s := fun s hs => by
    simp only [hJ₁def, projIcc_of_mem zero_le_one hs]
  have hJV : ∀ s, ∀ x ∈ symmetricHomeomorph (c 0).map '' B.nearDiagonal,
      J₁ s x = complexStructurePath _ s x := fun s x hx => ContinuousLinearMap.ext
    ((hJ₀ 0 none).2.1 _ (projIcc 0 1 zero_le_one s).2 x (nearDiagonal_markedData (c 0) B ▸ hx))
  have hsub : ∀ (o : Option ι) t, (markedData (c t) (o.elim B A)).nearDiagonal ⊆
      symmetricHomeomorph (c t).map '' B.nearDiagonal := fun o t => by
    rw [nearDiagonal_markedData]
    exact image_mono (o.casesOn subset_rfl hB)
  have hJ₁ : ∀ o : Option ι, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (symmetricHomeomorph (c 0).map '' B.nearDiagonal) (markedData (c 0) (o.elim B A)).metric
        J₁ := fun o => by
    have h := (hJ₀ 0 o).congr hJ₁₀
    exact ⟨h.1, fun s _ x hx => ContinuousLinearMap.ext_iff.1 (hJV s x hx),
      fun s hs q hq => h.2.2 s hs q fun hV => hq (hsub o 0 hV)⟩
  set C := fun t => continuedPath B.nearDiagonal (c 0) J₁ (c t)
  have key := fun o : Option ι => eventually_isNearlySymmetricPathFor_continuedPath hc
    (g := fun t => (markedData (c t) (o.elim B A)).metric)
    (fun t => (markedData (c t) (o.elim B A)).toNearlySymmetricData.metric_mul_I)
    (fun t => metric_markedData (c t) (o.elim B A)) B.toNearlySymmetricData.isOpen_nearDiagonal
    B.toNearlySymmetricData.diagonal_subset (hJ₁ o) hJV
  have hC' : ∀ᶠ t in 𝓝 0, ∀ o : Option ι, (markedData (c t) (o.elim B A)).IsPath (C t) :=
    eventually_all.2 fun o => (key o).mono fun t ht =>
      (markedData (c t) (o.elim B A)).isPath_of_subset (hsub o t) ht.2
  obtain ⟨⟨Ψ, H, hunit⟩, -⟩ := (key none).self_of_nhds
  set K := fun t => if ∀ o : Option ι, (markedData (c t) (o.elim B A)).IsPath (C t) then C t
    else J₀ t with hK
  have hKpath : ∀ t (o : Option ι), (markedData (c t) (o.elim B A)).IsPath (K t) := fun t => by
    by_cases h : ∀ o : Option ι, (markedData (c t) (o.elim B A)).IsPath (C t)
    · simpa only [hK, if_pos h] using h
    · simpa only [hK, if_neg h] using hJ₀ t
  have hKC : ∀ᶠ t in 𝓝 0, K t = C t := hC'.mono fun t ht => if_pos ht
  have hcont : IsContinuousCurve B.nearDiagonal c K := (isContinuousCurve_of_isContinuousPath hc
    (isContinuousPath_continuedPath hJV (hJ₁ none).1 H hunit)).congr hKC
  have hlow := hcont.eventually (A := B) (fun t => hKpath t none) hk hp hp' hS hord
    (isLowRegular_congr_path (D := markedDiagram D (c 0)) (fun s hs => by
      rw [hKC.self_of_nhds]
      exact (hJ₁₀ s hs).symm.trans (continuedPath_self
        (image_mk_subset_image_marking _ B.toNearlySymmetricData.diagonal_subset)
        (markedData (c 0) B).toNearlySymmetricData.metric_mul_I (hJ₁ none) hJV hs).symm) (hlow₀ 0))
  have hcont' := hcont.congr (J' := fun t => if IsLowRegular (D := markedDiagram D (c t)) p
    (markedGenerator D (c t) '' S) (K t) then K t else J₀ t) (hlow.mono fun t ht => if_pos ht.1)
  refine ⟨_, fun i t => ?_, fun t => ?_, fun i => hcont'.mono (hB i)⟩
  · split_ifs
    exacts [hKpath t (some i), hJ₀ t (some i)]
  · split_ifs with h
    exacts [h, hlow₀ t]

end Family

end FurtherProofs.FloerNaturality
