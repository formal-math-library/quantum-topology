/-
Regular choices join the records of one diagram with nearby complex structures.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Regular
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Pushed
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.TransitionPath
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.NearbyGeneric
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.SmoothPaths
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# Nearby complex structures are joined by regular choices

In a smooth family of complex structures without spheres through generators take a generic path at
the time zero, near the complex structure.  A generic path at a nearby time that is close to it is
joined to it by a way of paths of the data.  The discs of index at most one stay regular on the way,
so regular choices join its ends.

## Main definitions

* `FurtherProofs.FloerNaturality.NearbyProducts.way`: the way.
* `FurtherProofs.FloerNaturality.ArePerturbations s E E'`: regular choices join generic paths.

## Main results

* `FurtherProofs.FloerNaturality.eventually_arePerturbations`: nearby times.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport HeegaardFloer.NearlySymmetricTransport FloerAnalysis
  FloerAnalysis.SymFamily FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The pullback of a path at a time depends on the path at this time. -/
theorem pullbackPath_congr {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)} {r : ℝ}
    (h : ∀ x, J r x = J' r x) : pullbackPath Φ J r = pullbackPath Φ J' r :=
  funext fun x => by
    simp only [pullbackPath, transport, h]
    rfl

/-- The almost complex paths near a given one have countable bases of neighbourhoods. -/
theorem isCountablyGenerated_nhdsWithin {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [CompactSpace S] {d : ℕ}
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) :
    (𝓝[{K | IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K}] J₀).IsCountablyGenerated := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hP : {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
      IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K} = PathSpace.smoothPaths (Fin d → ℂ)
        (structureValues (∅ : Set (SymmetricProductSpace S d))) := by
    ext K
    simp [mem_smoothPaths_iff]
    rfl
  have := PathSpace.firstCountableTopology_smoothPaths (E := Fin d → ℂ)
    (X := SymmetricProductSpace S d) (A := structureValues (∅ : Set (SymmetricProductSpace S d)))
  have hJ : J₀ ∈ PathSpace.smoothPaths (Fin d → ℂ)
    (structureValues (∅ : Set (SymmetricProductSpace S d))) := hP ▸ hJ₀
  rw [hP, nhdsWithin_eq_map_subtype_coe hJ]
  infer_instance

variable {N : BasedThreeManifold} {D : AnalyticDiagram N.orientation}
  {hd : 0 < D.genus + 1 - 1} {Z : ℝ → MarkedSurface D.Surface} (T : NearbyProducts D hd Z)
  {s : Manifold.VectorFieldClass (𝓡 3) N.carrier} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
    (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))}

namespace NearbyProducts

/-- The path at the time `t` on the way from `J₀` to the path `B` at the time `a`, both read at the
time zero, carried to its surface. -/
def way (J₀ : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))) (a : ℝ)
    (B : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))) (t : ℝ) :
    EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z (T.time (transitionPoint 0 a t))).Carrier (D.genus + 1 - 1)) :=
  pullbackPath (T.map (transitionPoint 0 a t)).symm (transitionPath T.map 0 J₀ a B t)

/-- Regularity in low index is carried to nearby surfaces. -/
theorem isLowRegular_carried (b : ℝ) {S : Set (AnalyticBridge.pointed D hd).Generator}
    (h : IsLowRegular (D := recordDiagram D hd (Z 0)) p
      (markedGenerator (AnalyticBridge.pointed D hd) (Z 0) '' S) J₀) :
    IsLowRegular (D := recordDiagram D hd (Z (T.time b))) p
      (markedGenerator (AnalyticBridge.pointed D hd) (Z (T.time b)) '' S)
      (pullbackPath (T.map b).symm J₀) := by
  have hh : IsOrientationPreservingOn ((Z 0).map.symm.trans (Z (T.time b)).map) univ :=
    T.isTrivialisedFamily.isOrientationPreservingOn (mem_univ b)
      (recordData D hd (Z 0)).toNearlySymmetricData.metric_mul_I
  have hball : b ∈ ball (0 : ℝ) (|b| + 1) := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact lt_add_one _
  have h1 := h.carried T.isTrivialisedFamily T.support_subset (subset_univ _) hball hh
  exact (isLowRegular_pushforward_iff (D := AnalyticBridge.pointed D hd) (Z 0) (Z (T.time b))
    hh).1 h1

/-- A path of the data plus the complex structure is invertible. -/
theorem isUnit_add_referencePath (hJ₀ : (recordData D hd (Z 0)).IsPath J₀) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (x : SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1)) :
    IsUnit (endAt J₀ r x + endAt (referencePath T.map 0) r x) := by
  rw [T.referencePath_zero]
  exact isUnit_add_complexStructure (recordData D hd (Z 0)).toNearlySymmetricData.diagonal_subset
    (recordData D hd (Z 0)).toNearlySymmetricData.metric_mul_I hJ₀ hr x

/-- **The way is one of paths of the data**, and discs of low index stay regular on it. -/
theorem exists_nhds_way (hadm : D.IsAdmissibleFor Flavour.minus s) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ₀ : (recordData D hd (Z 0)).IsPath J₀)
    (hreg : IsLowRegular (D := recordDiagram D hd (Z 0)) p
      (markedGenerator (AnalyticBridge.pointed D hd) (Z 0) '' D.spinGenerators s) J₀) :
    ∃ O ∈ 𝓝 J₀, ∀ᶠ a in 𝓝 0, ∀ B ∈ O, IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) B →
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ (recordData D hd (Z 0)).nearDiagonal,
        B r x = referencePath T.map a r x) →
      (∀ t, (recordData D hd (Z (T.time (transitionPoint 0 a t)))).IsPath (T.way J₀ a B t) ∧
        IsLowRegular (D := recordDiagram D hd (Z (T.time (transitionPoint 0 a t)))) p
          (markedGenerator (AnalyticBridge.pointed D hd) _ '' D.spinGenerators s)
          (T.way J₀ a B t)) ∧
      (∀ x₀ : SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1),
        ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × (Fin (D.genus + 1 - 1) → ℂ)) =>
          coefficients (transitionPath T.map 0 J₀ a B b.1) x₀ b.2)
          (univ ×ˢ PathSpace.chartDomain (Fin (D.genus + 1 - 1) → ℂ) x₀)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, transitionPath T.map 0 J₀ a B 1 r x = B r x := by
  have : CompactSpace (Z 0).Carrier := (recordDiagram D hd (Z 0)).isOfType.compactSpace
  let ι := {q : ℝ × EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1)) //
    IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) q.2 ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ (recordData D hd (Z 0)).nearDiagonal,
        q.2 r x = referencePath T.map q.1 r x}
  have hcount := isCountablyGenerated_nhdsWithin hJ₀.1
  set l : Filter ι := comap Subtype.val
    (𝓝 0 ×ˢ 𝓝[{K | IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K}] J₀) with hl
  have hτ : Tendsto (fun i : ι => i.1.1) l (𝓝 0) := tendsto_fst.comp tendsto_comap
  have hB : Tendsto (fun i : ι => i.1.2) l (𝓝 J₀) :=
    (tendsto_snd.comp tendsto_comap).mono_right nhdsWithin_le_nhds
  have H := IsNearbyPaths.transition T.isTrivialisedFamily T.support_subset T.referencePath_zero
    hJ₀ hτ (fun i => i.2.1) (fun i => i.2.2) hB
  have hS := isClassClosed_marked (D := AnalyticBridge.pointed D hd) (Z 0)
    fun x hx y h => (isClassClosed_spinGenerators' hd s x y h).1 hx
  have hord := hasDomainOrder_marked (D := AnalyticBridge.pointed D hd) (Z 0)
    (hasDomainOrder_of_isStronglyAdmissible D hd (hadm.1 (show (-1 : ℤ) < 0 by norm_num)))
  have hall : ∀ {P : ι × ℝ → Prop}, (∀ᶠ q in l ×ˢ ⊤, P q) → ∀ᶠ i in l, ∀ t, P (i, t) := fun h =>
    (eventually_comap.1 (prod_top ▸ h)).mono fun i hi t => hi (i, t) rfl
  have h1 := hall (H.eventually_isLowRegular T.isTrivialisedFamily
    T.support_subset hJ₀ rfl hp hp' hS hreg hord)
  have h2 := hall (eventually_isNearlySymmetricPathFor_carried
    T.isTrivialisedFamily T.support_subset
    (recordData D hd (Z 0)).toNearlySymmetricData.isOpen_nearDiagonal
    (recordData D hd (Z 0)).toNearlySymmetricData.diagonal_subset hJ₀ H.tendsto_param
    H.tendsto_path H.isAlmostComplexPath H.eq_pullback)
  have hN := fun r hr x => T.isUnit_add_referencePath hJ₀ (r := r) hr x
  have h3 := eventually_contDiffOn_transitionPath T.isTrivialisedFamily hJ₀.1 hN hτ
    (fun i => i.2.1) hB
  have h4 := eventually_transitionPath_one T.isTrivialisedFamily hJ₀.1 hN hτ (fun i => i.2.1) hB
  obtain ⟨u, hu, hsub⟩ := mem_comap.1 (h1.and (h2.and (h3.and h4)))
  obtain ⟨U, hU, Q, hQ, hUQ⟩ := mem_prod_iff.1 hu
  obtain ⟨O, hO, hOQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hQ
  refine ⟨O, hO, ?_⟩
  filter_upwards [hU] with a ha B hBO hBac hBV
  obtain ⟨k1, k2, k3, k4⟩ := @hsub ⟨(a, B), hBac, hBV⟩ (hUQ ⟨ha, hOQ ⟨hBO, hBac⟩⟩)
  refine ⟨fun t => ⟨?_, ?_⟩, k3, k4⟩
  · have h := k2 t (recordData D hd (Z (T.time (transitionPoint 0 a t)))).metric
      (T.isTrivialisedFamily.area_eq _ (mem_univ _))
    rwa [T.image_nearDiagonal] at h
  · exact T.isLowRegular_carried _ (k1 t)

/-- Off the support the identifications are those of the surfaces. -/
theorem map_map_of_notMem (b : ℝ) {z : SymmetricProductSpace D.Surface (D.genus + 1 - 1)}
    (hz : SymmetricProductSpace.map (Z 0).map z ∉ T.support) :
    SymmetricProductSpace.map (Z (T.time b)).map z =
      T.map b (SymmetricProductSpace.map (Z 0).map z) := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective z
  rw [SymmetricProductSpace.map_mk] at hz
  rw [SymmetricProductSpace.map_mk, SymmetricProductSpace.map_mk,
    T.isTrivialisedFamily.apply_of_notMem b (mem_univ b) _ hz]
  exact congrArg _ (funext fun k => congrArg (Z (T.time b)).map
    ((Z 0).map.symm_apply_apply (p k)).symm)

/-- The open sets of the data correspond under the identity of the surface. -/
theorem map_mem_nearDiagonal {t : ℝ} {z : SymmetricProductSpace D.Surface (D.genus + 1 - 1)}
    (hz : SymmetricProductSpace.map (Z 0).map z ∈ (recordData D hd (Z 0)).nearDiagonal) :
    SymmetricProductSpace.map (Z t).map z ∈ (recordData D hd (Z t)).nearDiagonal := by
  have h0 := nearDiagonal_markedData (Z 0) (AnalyticBridge.data D hd)
  have h1 := nearDiagonal_markedData (Z t) (AnalyticBridge.data D hd)
  obtain ⟨w, hw, hwz⟩ := h0.le hz
  obtain rfl := (symmetricHomeomorph (Z 0).map).injective hwz
  exact h1.ge (mem_image_of_mem _ hw)

/-- **The way depends smoothly on the time**, off the tuples with a repeated point. -/
theorem dependsSmoothly_way (hZ : IsSurfaceFamily univ fun t => (Z t).map) {a : ℝ}
    {B : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))}
    (hpath : ∀ t, (recordData D hd (Z (T.time (transitionPoint 0 a t)))).IsPath (T.way J₀ a B t))
    (hsm : ∀ x₀ : SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1),
      ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × (Fin (D.genus + 1 - 1) → ℂ)) =>
        coefficients (transitionPath T.map 0 J₀ a B b.1) x₀ b.2)
        (univ ×ˢ PathSpace.chartDomain (Fin (D.genus + 1 - 1) → ℂ) x₀)) :
    DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
      (E' := fun _ : ℝ × ℝ => Fin (D.genus + 1 - 1) → ℂ)
      (Y := fun q => SymmetricProductSpace (Z (T.time (transitionPoint 0 a q.1))).Carrier
        (D.genus + 1 - 1))
      (fun q => SymmetricProductSpace.map (Z (T.time (transitionPoint 0 a q.1))).map)
      (fun q => T.way J₀ a B q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ := by
  refine .of_forall (fun q _ z hz => ((isLocalDiffeomorphAt_map _ hz).mfderivToContinuousLinearEquiv
    (by simp)).injective) fun z₀ hz₀ => ?_
  have hcont : Continuous (SymmetricProductSpace.map (Z 0).map :
    SymmetricProductSpace D.Surface (D.genus + 1 - 1) → _) := (symmetricMap (Z 0).map).continuous
  by_cases hV : SymmetricProductSpace.map (Z 0).map z₀ ∈ (recordData D hd (Z 0)).nearDiagonal
  · refine ⟨SymmetricProductSpace.map (Z 0).map ⁻¹' (recordData D hd (Z 0)).nearDiagonal, ?_, ?_⟩
    · exact ((recordData D hd (Z 0)).toNearlySymmetricData.isOpen_nearDiagonal.preimage
        hcont).mem_nhds hV
    · have hc : IsSurfaceFamily univ fun t => (Z (T.time (transitionPoint 0 a t))).map :=
        hZ.comp (T.contDiff_time.comp (contDiff_transitionPoint 0 a)).contDiffOn (mapsTo_univ _ _)
      refine (((hc.dependsSmoothly_map (D.genus + 1 - 1)).mono (subset_univ (Icc (0 : ℝ) 1))
        inter_subset_left).comp_param (φ := Prod.fst) (T' := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
          contDiff_fst fun q hq => hq.1).congr (fun _ _ _ _ => .rfl) ?_
      intro q hq z hz v
      exact (hpath q.1).2.1 q.2 hq.2 _ (map_mem_nearDiagonal hz.2) v
  · refine ⟨SymmetricProductSpace.map (Z 0).map ⁻¹' T.supportᶜ, ?_, ?_⟩
    · exact (T.isTrivialisedFamily.isClosed_support.isOpen_compl.preimage hcont).mem_nhds
        fun h => hV (T.support_subset h)
    · have h1 := dependsSmoothly_of_coefficients (I := fun t => transitionPath T.map 0 J₀ a B t)
        (T := Icc (0 : ℝ) 1) fun x₀ => (hsm x₀).mono (prod_mono (subset_univ _) subset_rfl)
      have h2 := dependsSmoothly_of_carried (F := fun q : ℝ × ℝ => T.map (transitionPoint 0 a q.1))
        (N := fun q => T.way J₀ a B q.1 q.2) h1 fun q _ x _ v => intertwines_transport
          (T.map (transitionPoint 0 a q.1)) (transitionPath T.map 0 J₀ a B q.1) q.2 x v
      refine (h2.comp (m := SymmetricProductSpace.map (Z 0).map)
        (A₁ := (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ ∩
          SymmetricProductSpace.map (Z 0).map ⁻¹' T.supportᶜ) (mapsTo_univ _ _)
        (fun z hz => isLocalDiffeomorphAt_map (Z 0).map hz.1)
        fun q _ z _ => (T.map _).mdifferentiable (by simp) z).congr (fun q _ z hz => ?_) ?_
      · filter_upwards [(T.isTrivialisedFamily.isClosed_support.isOpen_compl.preimage
          hcont).mem_nhds hz.2] with z' hz'
        exact T.map_map_of_notMem _ hz'
      · exact fun _ _ _ _ _ => rfl

/-- Near the diagonal a path of the data at a nearby time is read as the complex structure. -/
theorem pullbackPath_of_mem {a : ℝ} {J : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z (T.time a)).Carrier (D.genus + 1 - 1))}
    (hJ : (recordData D hd (Z (T.time a))).IsPath J) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {x : SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1)}
    (hx : x ∈ (recordData D hd (Z 0)).nearDiagonal) :
    pullbackPath (T.map a) J r x = referencePath T.map a r x :=
  ContinuousLinearMap.ext fun v => mfderiv_injective (T.map a) x <|
    (intertwines_pullbackPath (T.map a) J r x v).trans
      ((hJ.2.1 r hr _ (T.image_nearDiagonal a ▸ mem_image_of_mem _ hx) _).trans
        (intertwines_pullbackPath (T.map a) (complexStructurePath _) r x v).symm)

/-- At the time zero a path is carried to itself. -/
theorem isTransverse_carried_zero (hJ₀ : (recordData D hd (Z 0)).IsPath J₀)
    (h : GenericPaths.IsTransverse SymmetricProductSpace.mk
      (range ∘ (recordDiagram D hd (Z 0)).lower) (range ∘ (recordDiagram D hd (Z 0)).upper) J₀) :
    (recordData D hd (Z (T.time 0))).IsPath (pullbackPath (T.map 0).symm J₀) ∧
      GenericPaths.IsTransverse SymmetricProductSpace.mk
        (range ∘ (recordDiagram D hd (Z (T.time 0))).lower)
        (range ∘ (recordDiagram D hd (Z (T.time 0))).upper) (pullbackPath (T.map 0).symm J₀) := by
  have key : ∀ (X : MarkedSurface D.Surface) (_ : X = Z 0)
      (Φ : SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1) ≃ₘ^∞⟮
        𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ), 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)⟯
          SymmetricProductSpace X.Carrier (D.genus + 1 - 1)),
      (∀ p, Φ (SymmetricProductSpace.mk p) =
        SymmetricProductSpace.mk fun k => (Z 0).map.symm.trans X.map (p k)) →
      (recordData D hd X).IsPath (pullbackPath Φ.symm J₀) ∧
        GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ (recordDiagram D hd X).lower)
          (range ∘ (recordDiagram D hd X).upper) (pullbackPath Φ.symm J₀) := by
    rintro X rfl Φ hΦ
    obtain rfl : Φ = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun x => by
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      exact (hΦ p).trans (congrArg SymmetricProductSpace.mk
        (funext fun k => (Z 0).map.apply_symm_apply (p k)))
    rw [show pullbackPath (Diffeomorph.refl _ _ _).symm J₀ = J₀ from transport_refl J₀]
    exact ⟨hJ₀, h⟩
  exact key _ (congrArg Z T.time_zero) _ T.isTrivialisedFamily.apply_base

end NearbyProducts

/-- Regular choices join the diagrams with some generic paths, in both directions. -/
def ArePerturbations (s : Manifold.VectorFieldClass (𝓡 3) N.carrier)
    (E E' : AnalyticDiagram N.orientation) : Prop :=
  ∃ J ∈ GenericPaths E, ∃ J' ∈ GenericPaths E',
    AreJoinedByRegularChoices s E J E' J' ∧ AreJoinedByRegularChoices s E' J' E J

/-- **Nearby complex structures are joined by regular choices.**  In a smooth family of complex
structures without spheres through generators those near the time zero are joined to the one there,
with some generic paths. -/
theorem eventually_arePerturbations (hd : 0 < D.genus + 1 - 1)
    (hadm : D.IsAdmissibleFor Flavour.minus s) (hZ : IsSurfaceFamily univ fun t => (Z t).map)
    (hs : ∀ t, (Z t).IsSphereFree (crossingTuples D)) :
    ∀ᶠ t in 𝓝 0, ArePerturbations s (record D hd (Z 0) (hs 0)) (record D hd (Z t) (hs t)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨T⟩ := nonempty_nearbyProducts D hd Z hZ
  obtain ⟨O, hO, hO0, hgen⟩ := T.exists_isOpen_mem_genericPaths hs
  obtain ⟨J₀, hJ₀O, hJ₀, hJ₀T, hreg⟩ :=
    (recordData D hd (Z 0)).toNearlySymmetricData.exists_generic_near_complexStructure
      (holdsForGenericPath_isLowRegular (recordData D hd (Z 0)) hp hp'
        (markedGenerator (AnalyticBridge.pointed D hd) (Z 0) '' D.spinGenerators s))
      (hO.mem_nhds hO0)
  obtain ⟨O₁, hO₁, hway⟩ := T.exists_nhds_way hadm hp hp' hJ₀ hreg
  have hgen0 := hgen.self_of_nhds
  set R : ℝ → AnalyticDiagram N.orientation := fun t => record D hd (Z t) (hs t) with hR
  show ∀ᶠ t in 𝓝 0, ArePerturbations s (R 0) (R t)
  filter_upwards [hgen, hway, T.time_eq,
    T.eventually_exists_isTransverse hZ hJ₀ (inter_mem hO₁ (hO.mem_nhds hJ₀O))]
    with a ha1 ha2 hta ⟨J, hJ, hJO, hJT⟩
  obtain ⟨k1, k2, k3⟩ := ha2 _ hJO.1
    ((isAlmostComplexPath_iff (intertwines_pullbackPath (T.map a) _)).1 hJ.1)
    fun r hr x hx => T.pullbackPath_of_mem hJ hr hx
  obtain ⟨m1, m2⟩ := areJoinedByRegularChoices_record D hd hadm hp hp'
    (c := fun t => Z (T.time (transitionPoint 0 a t)))
    (hZ.comp (T.contDiff_time.comp (contDiff_transitionPoint 0 a)).contDiffOn (mapsTo_univ _ _))
    (fun t => hs _) (K := T.way J₀ a (pullbackPath (T.map a) J)) (fun t _ => k1 t)
    (T.dependsSmoothly_way hZ (fun t => (k1 t).1) k2)
  have key : ArePerturbations s (R (T.time (transitionPoint 0 a 0)))
      (R (T.time (transitionPoint 0 a 1))) := by
    refine ⟨_, ?_, _, ?_, m1, m2⟩
    · obtain ⟨h1, h2⟩ := T.isTransverse_carried_zero hJ₀ hJ₀T
      have h3 := hgen0 _ h1 (mem_of_eq_of_mem
        (transport_pullbackPath (Φ := (T.map 0).symm) J₀) hJ₀O) h2
      have h4 : ∀ b, b = 0 → pullbackPath (T.map b).symm
          (transitionPath T.map 0 J₀ a (pullbackPath (T.map a) J) 0) ∈
            GenericPaths (R (T.time b)) := by
        rintro b rfl
        exact mem_genericPaths_congr h3 fun r hr => pullbackPath_congr _ fun x =>
          (transitionPath_zero hJ₀.1 hr (T.isUnit_add_referencePath hJ₀ hr x)).symm
      exact h4 _ (transitionPoint_zero 0 a)
    · have h4 : ∀ b, b = a → pullbackPath (T.map b).symm
          (transitionPath T.map 0 J₀ a (pullbackPath (T.map a) J) 1) ∈
            GenericPaths (R (T.time b)) := by
        rintro b rfl
        refine mem_genericPaths_congr (ha1 J hJ hJO.2 hJT) fun r hr => ?_
        exact (congrFun (transport_pullbackPath (Φ := T.map b) J) r).symm.trans
          (pullbackPath_congr (T.map b).symm fun x => (k3 r hr x).symm)
      exact h4 _ (transitionPoint_one 0 a)
  rwa [transitionPoint_zero, transitionPoint_one, T.time_zero, hta] at key

end FurtherProofs.FloerNaturality
