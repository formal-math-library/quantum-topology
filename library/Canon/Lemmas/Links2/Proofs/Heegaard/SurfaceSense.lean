/-
The sense of a Heegaard surface is its orientation in local homology.
-/
import Canon.Lemmas.FiniteTypeFoundations.LocalDegree.Carries
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.LocalSignHomology
import Canon.Lemmas.Links2.Proofs.Manifold.LocalDegreeOne
import Canon.Lemmas.Topology.OrientationPreserving
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.Sense
import Mathlib.Analysis.Complex.Isometry

/-!
# Homeomorphisms of a Heegaard surface which preserve its orientation

The proofs read a self-map of a Heegaard surface in the charts which positive charts of the manifold
cut out of the surface, and ask for local degree one there. The official notion asks that the map
carries an orientation of the surface in local homology to itself.

## Main results

* `Published2.Links.Heegaard.preservesSense_iff`: for homeomorphisms the two agree.
* `Published2.Links.Heegaard.nonempty_orientation`: the surface has an orientation.
-/

noncomputable section

open AlgebraicTopology Set Filter Topology TopManifold Canon Canon.CassonHeegaard
open FiniteTypeFoundations.LocalDegree
open scoped Manifold ContDiff

universe u

namespace Published2.Links.Heegaard

/-- The coordinate plane as the complex plane. -/
private def toComplex : EuclideanPlane ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- The complex plane in the universe `u` as the coordinate plane. -/
private def fromPlane : ULift.{u} ℂ ≃ₜ EuclideanPlane :=
  Homeomorph.ulift.trans toComplex.symm.toHomeomorph

/-- The family `ν` of classes of local homology of the plane is kept by injective continuous maps
where they have local degree one, and turned into its negative elsewhere. -/
private def IsSigned (ν : ClassFamily 2 (ULift.{u} ℂ)) : Prop :=
  ∀ ⦃k : EuclideanPlane → EuclideanPlane⦄ ⦃B : Set EuclideanPlane⦄ ⦃z : ULift.{u} ℂ⦄, IsOpen B →
    ContinuousOn k B → InjOn k B → fromPlane z ∈ B →
    (_root_.IsOrientationPreservingAt k (fromPlane z) →
      Carries ν ν (fromPlane.symm ∘ k ∘ fromPlane) z) ∧
    (¬ _root_.IsOrientationPreservingAt k (fromPlane z) →
      Carries ν (-ν) (fromPlane.symm ∘ k ∘ fromPlane) z)

/-- The plane has such a family of generators. -/
private theorem exists_planeClass :
    ∃ ν : ClassFamily 2 (ULift.{u} ℂ), IsFamilyOn ν univ ∧ IsSigned ν := by
  obtain ⟨ν, hν, hgen, hsign⟩ := GarsideBaxter.DonaldsonThomas.exists_planeFamily.{u}
  have hi : IsOpenEmbedding (Subtype.val : ↥(univ : Set (ULift.{u} ℂ)) → ULift.{u} ℂ) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨η, hη⟩ := homologyAlong.exists_map_eq (R := ℤ) _ hi ν
  refine ⟨ν, ⟨isOpen_univ, fun x _ =>
      ⟨(fromPlane.trans Homeomorph.ulift.symm).toOpenPartialHomeomorph, by simp⟩, η,
      hν.of_map_eq _ hi hη, fun p => ?_, hη⟩, ?_⟩
  · refine (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ _ hi p 2) _).1 ?_
    rw [hη]
    exact hgen p
  intro k B z hB hc hk hz
  set U : Set (ULift.{u} ℂ) := fromPlane ⁻¹' B
  have hU : IsOpen U := hB.preimage fromPlane.continuous
  set G : U → ULift.{u} ℂ := fun v => fromPlane.symm (k (fromPlane v))
  have hGc : Continuous G := fromPlane.symm.continuous.comp
    (hc.comp_continuous (fromPlane.continuous.comp continuous_subtype_val) fun v => v.2)
  have hGi : Function.Injective G := fun v w h => Subtype.ext (fromPlane.injective
    (hk v.2 w.2 (fromPlane.symm.injective h)))
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ (Subtype.val : U → ULift.{u} ℂ)
    hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ 2).2 (ν z)
  have hop : _root_.IsOrientationPreservingAt (toComplex ∘ k ∘ toComplex.symm) z.down ↔
      _root_.IsOrientationPreservingAt k (fromPlane z) := by
    rw [← isOrientationPreservingAt_conj_iff toComplex (g := k),
      show toComplex (fromPlane z) = z.down from toComplex.apply_symm_apply _]
  have h := hsign (toComplex ∘ k ∘ toComplex.symm) hU G hGc hGi (fun v => rfl) ⟨z, hz⟩ α hα
  rw [hop] at h
  exact ⟨fun hp => Carries.intro hU.isOpenEmbedding_subtypeVal (⟨z, hz⟩ : U) hGc hGi α hα (h.1 hp),
    fun hp => Carries.intro hU.isOpenEmbedding_subtypeVal (⟨z, hz⟩ : U) hGc hGi α hα (h.2 hp)⟩

section Surface

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {U V : Set M}
  {φ φ' : EuclideanSpace ℝ (Fin 3) → M} {ν : ClassFamily 2 (ULift.{u} ℂ)}
  {κ : ClassFamily 2 ↥(U ∩ V)} {f : ↥(U ∩ V) → ↥(U ∩ V)}

/-- A map of the surface, read in two side charts: its local degree says whether it carries the
classes of the plane, seen in the first chart, to those seen in the second, or to their
negatives. -/
private theorem carries_reading (hν : IsSigned ν) (hf : Continuous f) (hi : Function.Injective f)
    (c : IsSideChart o U V φ) (c' : IsSideChart o U V φ') {z : ULift.{u} ℂ} {v' : EuclideanPlane}
    (e : f (c.planeChart (fromPlane z)) = c'.planeChart v')
    (h : Carries ν κ (c'.planeChart ∘ fromPlane) (fromPlane.symm v')) :
    (Canon.IsOrientationPreservingAt (fun w => c'.surfaceChart.symm (f (c.planeChart w)))
        (fromPlane z) → Carries ν κ (f ∘ c.planeChart ∘ fromPlane) z) ∧
      (¬ Canon.IsOrientationPreservingAt (fun w => c'.surfaceChart.symm (f (c.planeChart w)))
        (fromPlane z) → Carries ν (-κ) (f ∘ c.planeChart ∘ fromPlane) z) := by
  set k : EuclideanPlane → EuclideanPlane := fun w => c'.surfaceChart.symm (f (c.planeChart w))
  set B : Set EuclideanPlane := {w | f (c.planeChart w) ∈ c'.surfaceChart.target}
  have hfc : Continuous fun w => f (c.planeChart w) :=
    hf.comp c.isOpenEmbedding_planeChart.continuous
  have hB : IsOpen B := c'.surfaceChart.open_target.preimage hfc
  have hkc : ContinuousOn k B := c'.surfaceChart.symm.continuousOn.comp hfc.continuousOn
    fun w hw => hw
  have hki : InjOn k B := fun w hw w' hw' h => c.isOpenEmbedding_planeChart.injective
    (hi (c'.surfaceChart.symm.injOn hw hw' h))
  have hz : fromPlane z ∈ B := by
    show f (c.planeChart (fromPlane z)) ∈ c'.surfaceChart.target
    rw [e]
    exact c'.mem_target_surfaceChart v'
  have hkz : (fromPlane.symm ∘ k ∘ fromPlane) z = fromPlane.symm v' := by
    show fromPlane.symm (c'.surfaceChart.symm (f (c.planeChart (fromPlane z)))) = _
    rw [e, c'.symm_planeChart]
  have near : (c'.planeChart ∘ fromPlane) ∘ (fromPlane.symm ∘ k ∘ fromPlane) =ᶠ[𝓝 z]
      f ∘ c.planeChart ∘ fromPlane := by
    filter_upwards [fromPlane.continuous.continuousAt.preimage_mem_nhds (hB.mem_nhds hz)] with w hw
    show c'.planeChart (fromPlane.{u} (fromPlane.symm (k (fromPlane w)))) = _
    rw [fromPlane.apply_symm_apply]
    exact c'.surfaceChart.right_inv hw
  have hroot := LocalDegree.isOrientationPreservingAt_iff_of_continuousAt (g := k)
    (p := fromPlane z) (by
      filter_upwards [hB.mem_nhds hz] with w hw using hkc.continuousAt (hB.mem_nhds hw))
  rw [hroot]
  exact ⟨fun hp => ((((hν hB hkc hki hz).1 hp).comp (hkz.symm ▸ h))).congr near,
    fun hp => ((((hν hB hkc hki hz).2 hp).comp (hkz.symm ▸ h.neg))).congr near⟩

/-- Two side charts with a common point carry the classes of the plane to the same classes. -/
private theorem carries_planeChart (hν : IsSigned ν) (c : IsSideChart o U V φ)
    (c' : IsSideChart o U V φ') {z z' : ULift.{u} ℂ}
    (e : c.planeChart (fromPlane z) = c'.planeChart (fromPlane z'))
    (h : Carries ν κ (c'.planeChart ∘ fromPlane) z') :
    Carries ν κ (c.planeChart ∘ fromPlane) z :=
  (carries_reading hν continuous_id Function.injective_id c c' e
    (by rwa [fromPlane.symm_apply_apply])).1 (c.isOrientationPreservingAt_change c' e)

variable [T2Space M] [ConnectedSpace M] {g : ℕ}

/-- The surface is a topological manifold without boundary. -/
private theorem isTopologicalManifold_inter (o : ManifoldOrientation (𝓡 3) M)
    (hs : Canon.IsHeegaardSplitting g U V) :
    TopManifold.IsTopologicalManifold 2 ↥(U ∩ V) ∧
      TopManifold.manifoldInterior 2 ↥(U ∩ V) = univ := by
  have hS := isClosedTopologicalManifold_inter o hs
  have chart : ∀ x : ↥(U ∩ V), ∃ Φ : OpenPartialHomeomorph ↥(U ∩ V) (EuclideanSpace ℝ (Fin 2)),
      x ∈ Φ.source := fun x => by
    obtain ⟨φ, c, rfl⟩ := exists_planeChart o hs x
    exact ⟨c.surfaceChart.symm, c.mem_target_surfaceChart 0⟩
  refine ⟨⟨hS.secondCountable, hS.t2Space, fun x => .inl (chart x)⟩, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨φ, c, rfl⟩ := exists_planeChart o hs x
  intro _ hx
  have h0 := (mem_boundary_iff_of_isOpenEmbedding c.isOpenEmbedding_planeChart 0).1 hx
  rw [boundary_euclideanSpace] at h0
  exact h0

/-- All side charts carry the classes of the plane to one family of generators of the local homology
of the surface. -/
private theorem exists_carries_planeChart (hs : Canon.IsHeegaardSplitting g U V)
    (hν : IsFamilyOn ν univ) (hsign : IsSigned ν) (hκ : IsFamilyOn κ univ) :
    (∀ ⦃φ⦄ (c : IsSideChart o U V φ) z, Carries ν κ (c.planeChart ∘ fromPlane) z) ∨
      ∀ ⦃φ⦄ (c : IsSideChart o U V φ) z, Carries ν (-κ) (c.planeChart ∘ fromPlane) z := by
  have hM := (isTopologicalManifold_inter o hs).1
  have := hM.2.1
  have := regularSpace_of_manifold hM
  have : PreconnectedSpace ↥(U ∩ V) :=
    Subtype.preconnectedSpace hs.isConnected_inter.isPreconnected
  have hemb : ∀ ⦃φ⦄ (c : IsSideChart o U V φ),
      IsOpenEmbedding ((univ : Set (ULift.{u} ℂ)).domRestrict (c.planeChart ∘ fromPlane)) :=
    fun φ c => (c.isOpenEmbedding_planeChart.comp fromPlane.isOpenEmbedding).comp
      isOpen_univ.isOpenEmbedding_subtypeVal
  have hall : ∀ ⦃φ⦄ (c : IsSideChart o U V φ) {z z' : ULift.{u} ℂ},
      Carries ν κ (c.planeChart ∘ fromPlane) z → Carries ν κ (c.planeChart ∘ fromPlane) z' :=
    fun φ c z z' h => carries_of_carries hν hκ isPreconnected_univ (hemb c) (mapsTo_univ _ _)
      (mem_univ z) h (mem_univ z')
  -- at a point all charts agree, and what they say is locally constant
  let P : ↥(U ∩ V) → Prop := fun x => ∀ ⦃φ⦄ (c : IsSideChart o U V φ) (z : ULift.{u} ℂ),
    c.planeChart (fromPlane z) = x → Carries ν κ (c.planeChart ∘ fromPlane) z
  have hP : ∀ ⦃φ⦄ (c : IsSideChart o U V φ) (z : ULift.{u} ℂ),
      P (c.planeChart (fromPlane z)) ↔ Carries ν κ (c.planeChart ∘ fromPlane) z := fun φ c z =>
    ⟨fun h => h c z rfl, fun h φ' c' z' e => carries_planeChart hsign c' c e h⟩
  have hloc : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    obtain ⟨φ, c, rfl⟩ := exists_planeChart o hs x
    filter_upwards [c.isOpenEmbedding_planeChart.isOpen_range.mem_nhds (mem_range_self 0)]
      with _ ⟨v, hv⟩
    obtain ⟨z, rfl⟩ := fromPlane.{u}.surjective v
    obtain ⟨z₀, hz₀⟩ := fromPlane.{u}.surjective 0
    rw [← hv, ← hz₀]
    exact propext ((hP c z).trans (Iff.trans ⟨hall c, hall c⟩ (hP c z₀).symm))
  by_cases h : ∃ x, P x
  · obtain ⟨x, hx⟩ := h
    exact .inl fun φ c z => (hP c z).1 ((hloc.apply_eq_of_preconnectedSpace x _).mp hx)
  · refine .inr fun φ c z => ?_
    rcases carries_or_carries_neg hν hκ isPreconnected_univ (hemb c) (mapsTo_univ _ _) with hc | hc
    · exact absurd ⟨_, (hP c z).2 (hc z (mem_univ z))⟩ h
    · exact hc z (mem_univ z)

/-- For classes of the surface which the side charts carry from the plane, a homeomorphism of the
surface preserves its sense if and only if it preserves the classes. -/
private theorem preservesSense_iff_carries (hs : Canon.IsHeegaardSplitting g U V)
    (hsign : IsSigned ν) (hκ : IsFamilyOn κ univ)
    (h : ∀ ⦃φ⦄ (c : IsSideChart o U V φ) z, Carries ν κ (c.planeChart ∘ fromPlane) z)
    (hf : Continuous f) (hi : Function.Injective f) :
    PreservesSense o U V f ↔ ∀ x, Carries κ κ f x := by
  constructor
  · intro hsense x
    obtain ⟨φ, c, rfl⟩ := exists_planeChart o hs x
    obtain ⟨φ', c', hc'⟩ := exists_planeChart o hs (f (c.planeChart 0))
    obtain ⟨z, hz⟩ := fromPlane.{u}.surjective 0
    rw [← hz] at hc' ⊢
    have := (carries_reading hsign hf hi c c' (v' := fromPlane z) (κ := κ) hc'.symm (h c' _)).1
      (hsense c c' hc'.symm)
    exact Carries.of_comp isOpen_univ (mem_univ z)
      ((c.isOpenEmbedding_planeChart.comp fromPlane.isOpenEmbedding).comp
        isOpen_univ.isOpenEmbedding_subtypeVal) (h c z) this
  · intro hx φ φ' c c' v v' e
    obtain ⟨z, rfl⟩ := fromPlane.{u}.surjective v
    by_contra hop
    have h1 := (carries_reading hsign hf hi c c' e (h c' _)).2 hop
    have h2 := (h c z).comp (hx _)
    exact hκ.ne_neg (mem_univ _) (h2.unique h1)

/-- The surface of a Heegaard splitting of an oriented manifold has an orientation. -/
theorem nonempty_orientation (o : ManifoldOrientation (𝓡 3) M)
    (hs : Canon.IsHeegaardSplitting g U V) : Nonempty (TopManifold.Orientation 2 ↥(U ∩ V)) := by
  obtain ⟨hM, hint⟩ := isTopologicalManifold_inter o hs
  obtain ⟨ν, hν, hsign⟩ := exists_planeClass.{u}
  have hemb : ∀ ⦃φ⦄ (c : IsSideChart o U V φ),
      IsOpenEmbedding ((univ : Set (ULift.{u} ℂ)).domRestrict (c.planeChart ∘ fromPlane)) :=
    fun φ c => (c.isOpenEmbedding_planeChart.comp fromPlane.isOpenEmbedding).comp
      isOpen_univ.isOpenEmbedding_subtypeVal
  choose φ c hc using exists_planeChart o hs
  choose κ hκ using fun x => exists_carries isOpen_univ (hemb (c x)) ν
  have h : ∀ ⦃φ'⦄ (c' : IsSideChart o U V φ') z,
      Carries ν (fun x => κ x x) (c'.planeChart ∘ fromPlane) z := fun φ' c' z => by
    have e : c'.planeChart (fromPlane z) = (c (c'.planeChart (fromPlane z))).planeChart
        (fromPlane (fromPlane.{u}.symm 0)) := by rw [fromPlane.apply_symm_apply, hc]
    exact (carries_planeChart hsign c' _ e (hκ _ _ (mem_univ _))).congr_target rfl
  have := hM.2.1
  have hfam : IsFamilyOn (fun x => κ x x) univ := IsFamilyOn.of_local fun x _ =>
    ⟨(c x).planeChart ∘ fromPlane '' univ, ⟨fromPlane.symm 0, mem_univ _, by
      rw [Function.comp_apply, fromPlane.apply_symm_apply, hc]⟩, subset_univ _,
      hν.image (hemb (c x)) fun z _ => h (c x) z⟩
  exact ⟨(exists_orientation hM (hint ▸ hfam)).choose⟩

/-- **The sense of a Heegaard surface is its orientation.** Let `U` and `V` be the sides of a
Heegaard splitting of an oriented three-manifold. A homeomorphism of the surface `U ∩ V` preserves
the sense which the surface has from the manifold and the two sides if and only if it preserves an
orientation of the surface in local homology; which of the two orientations is taken does not
matter. -/
theorem preservesSense_iff (o : ManifoldOrientation (𝓡 3) M) (hs : Canon.IsHeegaardSplitting g U V)
    (μ : TopManifold.Orientation 2 ↥(U ∩ V)) (f : ↥(U ∩ V) ≃ₜ ↥(U ∩ V)) :
    PreservesSense o U V f ↔ μ.PreservesOn μ f univ := by
  obtain ⟨hM, hint⟩ := isTopologicalManifold_inter o hs
  obtain ⟨ν, hν, hsign⟩ := exists_planeClass.{u}
  have hμ : IsFamilyOn (localClass μ) univ := hint ▸ isFamilyOn_localClass μ hM
  rw [preservesOn_iff hM hM isOpen_univ
    (f.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal), hint]
  simp only [mem_univ, true_imp_iff]
  rcases exists_carries_planeChart (o := o) hs hν hsign hμ with h | h
  · exact preservesSense_iff_carries hs hsign hμ h f.continuous f.injective
  · rw [preservesSense_iff_carries hs hsign hμ.neg h f.continuous f.injective]
    exact ⟨fun h x => neg_neg (localClass μ) ▸ (h x).neg, fun h x => (h x).neg⟩

end Surface

end Published2.Links.Heegaard
