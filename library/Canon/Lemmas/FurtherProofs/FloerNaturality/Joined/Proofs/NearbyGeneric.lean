/-
Generic paths over nearby complex structures of a smooth family.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.ContinuedPaths
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbySpheres.UniformNeighbourhood
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Transversality
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.RecordFamily
import Canon.Lemmas.Sutured.PathClamp

/-!
# Generic paths over nearby complex structures

In a smooth family of complex structures without spheres through generators the symmetric products
at times near zero are identified with that at the time zero.  Near the complex structure there is
one open set of paths, read at the time zero, whose members are generic at all nearby times once
their moduli spaces are cut out transversally.  Such paths exist near every path of the data.

## Main definitions

* `FurtherProofs.FloerNaturality.NearbyProducts`: the identifications.

## Main results

* `FurtherProofs.FloerNaturality.NearbyProducts.exists_isOpen_mem_genericPaths`: the open set.
* `FurtherProofs.FloerNaturality.NearbyProducts.eventually_exists_isTransverse`: the paths.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport HeegaardFloer.NearlySymmetricContractible
  HeegaardFloer.NearlySymmetricTransport FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

section Generic

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Whether a path is generic depends on its structures at the times of the unit interval. -/
theorem mem_genericPaths_congr {E : AnalyticDiagram o} {J J' : E.StructurePath}
    (hJ : J ∈ GenericPaths E) (h : EqOn J J' (Icc 0 1)) : J' ∈ GenericPaths E := by
  obtain ⟨h1, ⟨U, hU, hJU⟩, h2⟩ := hJ
  exact ⟨IsNearlySymmetricPathFor.congr h1 h.symm, ⟨U, hU, fun r hr => h hr ▸ hJU r hr⟩,
    GenericPaths.IsTransverse.congr_path h h2⟩

/-- The neighbourhoods of the complex structure consist of nearly symmetric structures. -/
theorem isNeighbourhoodFor_of_structures {E : AnalyticDiagram o}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) E.SymProduct)}
    (hU : GenericPaths.IsNeighbourhood SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper)
      E.basepoint (structures E.nearDiagonal E.metric) U) :
    GenericPaths.IsNeighbourhoodFor E U := by
  obtain ⟨F₀, hF₀, -⟩ := E.exists_isNearlySymmetric
  have h : structures E.nearDiagonal E.metric = {F | IsNearlySymmetric (range ∘ E.lower)
      (range ∘ E.upper) E.marked E.nearDiagonal E.metric F} :=
    Set.ext fun F => ⟨fun h => ⟨hF₀, h⟩, fun h => h.2⟩
  show GenericPaths.IsNeighbourhood _ _ _ _ _ U
  exact h ▸ hU

end Generic

/-- For a generic path all moduli spaces are cut out transversally, and the discs of low index are
regular. -/
theorem holdsForGenericPath_isLowRegular {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (S : Set D.Generator) :
    A.HoldsForGenericPath fun J => GenericPaths.IsTransverse SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) J ∧ IsLowRegular p S J :=
  TR.holdsForGenericPath_regularDiscs A hp hp'
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)) fun J hreg =>
      ⟨FloerTheory.GenusOneExample.isTransverse_of_smoothDiscs (TR.hasSmoothDiscs A) hp hp' J hreg,
        fun x _ y _ _ _ _ _ u hu hne => hreg x y u ⟨hu.2.1, hu.2.2.2⟩ hne⟩

/-- A property of generic paths holds arbitrarily near every path of the data. -/
theorem exists_mem_of_holdsForGenericPath {D : PointedDiagram} (A : NearlySymmetricData D)
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (hO : O ∈ 𝓝 J₀) : ∃ J ∈ O, A.IsPath J ∧ P J := by
  obtain ⟨G, -, hG, hGP⟩ := hP
  obtain ⟨J, hJO, hJG⟩ := mem_closure_iff_nhds.1 (hG ⟨J₀, A.nearlySymmetricPaths_eq.ge hJ₀⟩)
    (Subtype.val ⁻¹' O) (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
  exact ⟨J.1, hJO, J.2.1, hGP J hJG⟩

section Nearby

variable {N : BasedThreeManifold} (D : AnalyticDiagram N.orientation) (hd : 0 < D.genus + 1 - 1)
  (Z : ℝ → MarkedSurface D.Surface)

/-- Identifications of the symmetric products of a smooth family of marked surfaces with that of the
surface at the time zero, for all times near it. -/
structure NearbyProducts where
  /-- The times, cut off far from zero. -/
  time : ℝ → ℝ
  /-- The identifications are those of the surfaces off this set. -/
  support : Set (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))
  /-- The identifications. -/
  map : ∀ a, SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1) ≃ₘ^∞⟮
    𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ), 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)⟯
      SymmetricProductSpace (Z (time a)).Carrier (D.genus + 1 - 1)
  contDiff_time : ContDiff ℝ ∞ time
  time_eq : ∀ᶠ a in 𝓝 0, time a = a
  support_subset : support ⊆ (recordData D hd (Z 0)).nearDiagonal
  isTrivialisedFamily : IsTrivialisedFamily (T := fun a => (Z (time a)).Carrier)
    (fun a => (Z 0).map.symm.trans (Z (time a)).map) map (recordData D hd (Z 0)).metric
    (fun a => (recordData D hd (Z (time a))).metric) univ 0 support

/-- A smooth family has such identifications. -/
theorem nonempty_nearbyProducts (hZ : IsSurfaceFamily univ fun t => (Z t).map) :
    Nonempty (NearbyProducts D hd Z) := by
  have : CompactSpace D.Surface := (AnalyticBridge.pointed D hd).isOfType.compactSpace
  obtain ⟨ε, τ, W, Φ, hε, hτ, hτid, -, hWV, hF⟩ :=
    hZ.exists_isTrivialisedFamily isOpen_univ (mem_univ (0 : ℝ))
      (g := fun t => (recordData D hd (Z t)).metric)
      (area := fun x v w => (AnalyticBridge.data D hd).metric.inner x (Complex.I * v) w)
      (fun t _ => (recordData D hd (Z t)).toNearlySymmetricData.metric_mul_I)
      (fun t _ => metric_markedData (D := AnalyticBridge.pointed D hd) (Z t)
        (AnalyticBridge.data D hd))
      (recordData D hd (Z 0)).toNearlySymmetricData.isOpen_nearDiagonal
      (recordData D hd (Z 0)).toNearlySymmetricData.diagonal_subset
  exact ⟨⟨τ, W, Φ, hτ, eventually_of_mem (ball_mem_nhds 0 hε) hτid, hWV, hF⟩⟩

variable {D hd Z}

namespace NearbyProducts

variable (T : NearbyProducts D hd Z)

theorem time_zero : T.time 0 = 0 :=
  T.time_eq.self_of_nhds

theorem tendsto_time : Tendsto T.time (𝓝 0) (𝓝 0) :=
  T.contDiff_time.continuous.tendsto' 0 0 T.time_zero

/-- The open sets of the data correspond. -/
theorem image_nearDiagonal (a : ℝ) : T.map a '' (recordData D hd (Z 0)).nearDiagonal =
    (recordData D hd (Z (T.time a))).nearDiagonal := by
  have h0 := nearDiagonal_markedData (Z 0) (AnalyticBridge.data D hd)
  have h1 := nearDiagonal_markedData (Z (T.time a)) (AnalyticBridge.data D hd)
  refine Eq.trans ?_ h1.symm
  rw [← image_image_marking (AnalyticBridge.data D hd).nearDiagonal (Z 0) (Z (T.time a))]
  refine Eq.trans (T.isTrivialisedFamily.isInducedOff T.support_subset (mem_univ a)).image_eq ?_
  exact congrArg _ h0

/-- At the time zero the complex structure is that of the base. -/
theorem referencePath_zero : referencePath T.map 0 =
    complexStructurePath (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1)) :=
  pullbackPath_complexStructurePath T.time_zero _ T.isTrivialisedFamily.apply_base

/-- **Generic paths near the complex structure.**  A neighbourhood of the complex structure at the
time zero contains, read at nearby times, only paths that are generic when their moduli spaces are
cut out transversally. -/
theorem exists_isOpen_mem_genericPaths (hs : ∀ t, (Z t).IsSphereFree (crossingTuples D)) :
    ∃ O : Set (EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
        (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))),
      IsOpen O ∧ complexStructurePath _ ∈ O ∧ ∀ᶠ a in 𝓝 0,
        ∀ J, (recordData D hd (Z (T.time a))).IsPath J → pullbackPath (T.map a) J ∈ O →
          GenericPaths.IsTransverse SymmetricProductSpace.mk
            (range ∘ (recordDiagram D hd (Z (T.time a))).lower)
            (range ∘ (recordDiagram D hd (Z (T.time a))).upper) J →
          J ∈ GenericPaths (record D hd (Z (T.time a)) (hs _)) := by
  have : CompactSpace (Z 0).Carrier := (recordDiagram D hd (Z 0)).isOfType.compactSpace
  have : ConnectedSpace (Z 0).Carrier := (recordDiagram D hd (Z 0)).isOfType.connectedSpace
  obtain ⟨F₀, hdata, -⟩ := (record D hd (Z 0) (hs 0)).exists_isNearlySymmetric
  have hfin : (torus (range ∘ (record D hd (Z 0) (hs 0)).lower) ∩
      torus (range ∘ (record D hd (Z 0) (hs 0)).upper)).Finite :=
    AnalyticBridge.finite_generator (record D hd (Z 0) (hs 0))
  obtain ⟨O, hO, hev⟩ := exists_nhds_forall_isNeighbourhood T.isTrivialisedFamily T.support_subset
    (recordData D hd (Z 0)).toNearlySymmetricData.isOpen_nearDiagonal
    (recordData D hd (Z 0)).toNearlySymmetricData.diagonal_subset
    (recordData D hd (Z 0)).toNearlySymmetricData.metric_mul_I T.referencePath_zero hfin
    (hdata.2.2.2.2.2.1.symm.mono_left fun _ h => Or.inl h.1)
    (fun x₀ hx₀ u v hu hv huv h0 z => ((record D hd (Z 0) (hs 0)).sphere_eq_const u v hu hv huv
      (h0 ▸ hx₀) z).trans h0) (record D hd (Z 0) (hs 0)).basepoint
  obtain ⟨O', hO'O, hO', hmem⟩ := mem_nhds_iff.1 hO
  refine ⟨O', hO', hmem, ?_⟩
  filter_upwards [hev] with a ha J hJ hJO hJT
  rw [T.image_nearDiagonal] at ha
  obtain ⟨U, hU, hJU⟩ := ha J hJ (hO'O hJO)
  refine ⟨hJ, ⟨U, isNeighbourhoodFor_of_structures ?_, hJU⟩, hJT⟩
  have hc : ∀ c : Fin (D.genus + 1 - 1) → Circle → D.Surface,
      (fun i => (Z 0).map.symm.trans (Z (T.time a)).map '' range ((Z 0).map ∘ c i)) =
        range ∘ fun i => (Z (T.time a)).map ∘ c i := fun c => funext fun i => by
    rw [← range_comp]
    exact congrArg range (funext fun s => congrArg (Z (T.time a)).map
      ((Z 0).map.symm_apply_apply (c i s)))
  have hw : (Z 0).map.symm.trans (Z (T.time a)).map ((Z 0).map D.basepoint) =
      (Z (T.time a)).map D.basepoint :=
    congrArg (Z (T.time a)).map ((Z 0).map.symm_apply_apply D.basepoint)
  have h := hU
  simp only [comp_apply] at h
  rw [hc D.lower, hc D.upper, hw] at h
  exact h

/-- **Paths over nearby surfaces.**  Near a path of the data there are, at all nearby times, paths
whose moduli spaces are cut out transversally. -/
theorem eventually_exists_isTransverse (hZ : IsSurfaceFamily univ fun t => (Z t).map)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))}
    (hJ₀ : (recordData D hd (Z 0)).IsPath J₀)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1)))} (hO : O ∈ 𝓝 J₀) :
    ∀ᶠ a in 𝓝 0, ∃ J, (recordData D hd (Z (T.time a))).IsPath J ∧ pullbackPath (T.map a) J ∈ O ∧
      GenericPaths.IsTransverse SymmetricProductSpace.mk
        (range ∘ (recordDiagram D hd (Z (T.time a))).lower)
        (range ∘ (recordDiagram D hd (Z (T.time a))).upper) J := by
  have : CompactSpace D.Surface := (AnalyticBridge.pointed D hd).isOfType.compactSpace
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hV := fun t => nearDiagonal_markedData (Z t) (AnalyticBridge.data D hd)
  obtain ⟨O', hO'O, hO', hmem⟩ := mem_nhds_iff.1 hO
  obtain ⟨J, hJ0, hev⟩ := exists_continuedPath hZ
    (g := fun b => (recordData D hd (Z b)).metric)
    (fun b => (recordData D hd (Z b)).toNearlySymmetricData.metric_mul_I)
    (area := fun x v w => (AnalyticBridge.data D hd).metric.inner x (Complex.I * v) w)
    (fun t => metric_markedData (D := AnalyticBridge.pointed D hd) (Z t)
      (AnalyticBridge.data D hd))
    (AnalyticBridge.data D hd).toNearlySymmetricData.isOpen_nearDiagonal
    (AnalyticBridge.data D hd).toNearlySymmetricData.diagonal_subset (b₀ := 0) (J₀ := J₀)
    (hV 0 ▸ hJ₀)
  have hlim : Tendsto (fun a => pullbackPath (T.map a) (J (T.time a))) (𝓝 0) (𝓝 (J 0)) :=
    hev.self_of_nhds.2 id contDiff_id rfl T.time T.support T.map _ _ T.time_zero
      (hV 0 ▸ T.support_subset) T.isTrivialisedFamily
  rw [nhds_eq_of_eqOn_Icc hJ0] at hlim
  filter_upwards [hlim (hO'.mem_nhds hmem), T.tendsto_time.eventually hev] with a ha hJa
  have hpath : (recordData D hd (Z (T.time a))).IsPath (J (T.time a)) := by
    have := hJa.1
    rwa [← hV (T.time a)] at this
  have hpre := (tendsto_pullbackPath (T.map a) hpath.1) (hO'.mem_nhds ha)
  obtain ⟨O₁, hO₁, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpre
  obtain ⟨K, hKO, hK, hKT⟩ := exists_mem_of_holdsForGenericPath _ (holdsForGenericPath_isLowRegular
    (recordData D hd (Z (T.time a))) (p := 4) (by norm_num) (by norm_num) univ) hpath hO₁
  exact ⟨K, hK, hO'O (hsub ⟨hKO, hK.1⟩), hKT.1⟩

end NearbyProducts

end Nearby

end FurtherProofs.FloerNaturality
