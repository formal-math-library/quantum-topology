/-
H-triangulations of a knot that is isotopic to its mirror image.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Signs
import Canon.Lemmas.Knot.FigureEightMirror
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.SpineCalculus.IsotopyOrientation
import Canon.Manifold.Orientation.Sphere

/-!
# H-triangulations and orientation

Homeomorphisms of oriented 3-manifolds that multiply all local signs by one factor carry
triangulations to triangulations or to their reverses.  An isotopy of links of the 3-sphere extends
to a homeomorphism that keeps all signs, and a reflection changes them all.  So a knot of the
3-sphere that is isotopic to its mirror image, such as the figure-eight knot, has the
H-triangulations of both orientations.

## Main definitions

* `FurtherTheory.TriangulationSigns.MultipliesSigns`: the effect of a homeomorphism on signs.

## Main results

* `FurtherTheory.TriangulationSigns.exists_multipliesSigns_of_isotopic`: isotopies keep signs.
* `FurtherTheory.TriangulationSigns.isOneVertexHTriangulation_or_reverse`: a glued pair is an
  H-triangulation for one of the two orientations.
* `FurtherTheory.TriangulationSigns.isOneVertexHTriangulation_figureEight`: for the figure-eight
  knot it is one for both.
-/

noncomputable section

open Set Filter Topology Metric QuantumTeichmuller unitInterval
open scoped Manifold

namespace FurtherTheory.TriangulationSigns

open TuraevViro (GluedTetrahedra)

section General

variable {M M' M'' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) 1 M'] [TopologicalSpace M''] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'']
  [IsManifold (𝓡 3) 1 M'']

/-- The homeomorphism `h` multiplies by `c` the local sign of every map that is continuous and
injective near the point. -/
def MultipliesSigns (c : ℤ) (o : Manifold.Orientation (𝓡 3) M)
    (o' : Manifold.Orientation (𝓡 3) M') (h : M ≃ₜ M') : Prop :=
  ∀ ⦃U : Set (EuclideanSpace ℝ (Fin 3))⦄ ⦃f : EuclideanSpace ℝ (Fin 3) → M⦄
    ⦃y : EuclideanSpace ℝ (Fin 3)⦄ ⦃s : ℤ⦄, IsOpen U → y ∈ U → ContinuousOn f U → InjOn f U →
      o.HasLocalSign f y s → o'.HasLocalSign (h ∘ f) y (c * s)

variable {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
  {o'' : Manifold.Orientation (𝓡 3) M''} {c c' : ℤ}

/-- The factors multiply along composites. -/
theorem MultipliesSigns.trans {h : M ≃ₜ M'} {h' : M' ≃ₜ M''} (hh : MultipliesSigns c o o' h)
    (hh' : MultipliesSigns c' o' o'' h') : MultipliesSigns (c' * c) o o'' (h.trans h') := by
  intro U f y s hU hy hf hi hs
  rw [mul_assoc]
  exact hh' hU hy (h.continuous.comp_continuousOn hf) (h.injective.comp_injOn hi)
    (hh hU hy hf hi hs)

/-- A homeomorphism that multiplies signs by `1` carries triangulations of the manifold to
triangulations. -/
theorem isTriangulationOf_map {X : OrderedTriangulation} {T : GluedTetrahedra ↥(univ : Set M)}
    {φ : X.Tet ≃ T.Tet} (hT : X.IsTriangulationOf o T φ) {h : M ≃ₜ M'}
    (hh : MultipliesSigns 1 o o' h) :
    X.IsTriangulationOf o' (mapGlued T ((Homeomorph.Set.univ M).trans
      (h.trans (Homeomorph.Set.univ M').symm))) φ := by
  refine ⟨hT.1, fun t => ?_⟩
  obtain ⟨g, hg, hs⟩ := hT.2 t
  have hs' : o.HasLocalSign (pieceMap T (φ t)) centre (X.sign t) := by
    refine hs.congr ?_
    filter_upwards [isOpen_coreNhd.mem_nhds centre_mem] with y hy
    rw [pieceMap_of_mem T (coreNhd_subset T _ hy)]
    exact hg y _ fun i => by simp [Ptolemy.simplexPoint]
  have := hh isOpen_coreNhd centre_mem ((continuousOn_pieceMap T (φ t)).mono (coreNhd_subset T _))
    (injOn_pieceMap T _) hs'
  rw [one_mul] at this
  refine exists_hasLocalSign_of_pieceMap (T := mapGlued T _) (this.congr ?_)
  filter_upwards [isOpen_coreNhd.mem_nhds centre_mem] with y hy
  rw [Function.comp_apply, pieceMap_of_mem T (coreNhd_subset T _ hy),
    pieceMap_of_mem (mapGlued T _) (coreNhd_subset (mapGlued T _) _ hy)]
  rfl

/-- Reversing the orientation of the manifold changes the local signs. -/
theorem hasLocalSign_neg {f : EuclideanSpace ℝ (Fin 3) → M} {y : EuclideanSpace ℝ (Fin 3)} {s : ℤ}
    (h : o.HasLocalSign f y s) : (-o).HasLocalSign f y (-s) := by
  obtain ⟨A, hA, hop⟩ := h
  refine ⟨A, ?_, hop⟩
  rcases hA with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · refine Or.inr ⟨rfl, e.trans ?_⟩
    exact (_root_.neg_neg (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) from o.toFun (f y))).symm
  · exact Or.inl ⟨by norm_num, e⟩

/-- The reverse of `X` triangulates the manifold when `X` triangulates it with the opposite
orientation. -/
theorem isTriangulationOf_neg {X : OrderedTriangulation} {S : Set M} {T : GluedTetrahedra ↥S}
    {φ : X.Tet ≃ T.Tet} (hT : X.reverse.IsTriangulationOf o T φ) :
    X.IsTriangulationOf (-o) T φ := by
  refine ⟨hT.1, fun t => ?_⟩
  obtain ⟨g, hg, hs⟩ := hT.2 t
  refine ⟨g, hg, ?_⟩
  have h := hasLocalSign_neg hs
  rwa [show -((X.reverse.sign t : ℤˣ) : ℤ) = (X.sign t : ℤ) by
    show -((-X.sign t : ℤˣ) : ℤ) = _
    push_cast
    ring] at h

/-- A homeomorphism that multiplies signs by `1` carries H-triangulations to H-triangulations. -/
theorem isOneVertexHTriangulation_map {X : OrderedTriangulation} {e : X.Edge}
    {K : Knot.Link (𝓡 3) M 1} {K' : Knot.Link (𝓡 3) M' 1}
    (hX : X.IsOneVertexHTriangulation o K e) {h : M ≃ₜ M'} (hh : MultipliesSigns 1 o o' h)
    (hK : h '' K.carrier = K'.carrier) : X.IsOneVertexHTriangulation o' K' e := by
  obtain ⟨T, φ, hT, hi, hv, he⟩ := hX
  refine ⟨mapGlued T ((Homeomorph.Set.univ M).trans (h.trans (Homeomorph.Set.univ M').symm)), φ,
    isTriangulationOf_map hT hh, hi, hv, ?_⟩
  rw [← hK, ← he]
  ext p
  constructor
  · rintro ⟨t, s, x, h1, h2, rfl⟩
    exact ⟨_, ⟨t, s, x, h1, h2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, s, x, h1, h2, rfl⟩, rfl⟩
    exact ⟨t, s, x, h1, h2, rfl⟩

/-- **A glued pair is an H-triangulation for one of the two orientations.** -/
theorem isOneVertexHTriangulation_or_reverse {X : OrderedTriangulation} (hX : IsLinked X)
    {e : X.Edge} {K : Knot.Link (𝓡 3) M 1} (h : IsGluedPair X K.carrier e)
    (o : Manifold.Orientation (𝓡 3) M) :
    X.IsOneVertexHTriangulation o K e ∨ X.reverse.IsOneVertexHTriangulation o K e := by
  obtain ⟨T, φ, hg, hi, hv, he⟩ := h
  let T' := mapGlued T (Homeomorph.Set.univ M).symm
  exact (isTriangulationOf_or_reverse (T := T') (φ := φ) hX hg o).imp
    (fun h => ⟨T', φ, h, hi, hv, he⟩) fun h => ⟨T', φ, h, hi, hv, he⟩

end General

section Sphere

variable {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **An isotopy of knots of the 3-sphere** extends to a homeomorphism that keeps all signs, as
does its inverse. -/
theorem exists_multipliesSigns_of_isotopic
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h : K.IsotopicB K') :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      MultipliesSigns 1 o o φ ∧ φ '' K.carrier = K'.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ, -, hφ0, hφ1⟩ := h.exists_homeomorph_family_sphere
  refine ⟨φ 1, fun U f y s hU hy hf hi hs => ?_, Knot.Link.image_carrier_eq_of_forall hφ1⟩
  rw [one_mul]
  refine SpineCalculus.hasLocalSign_of_family (by norm_num) hU
    (g := fun u : I => φ u ∘ f) ?_ (fun u => (φ u).injective.comp_injOn hi) hy (s₀ := 0) ?_ 1
  · exact hφ.comp_continuousOn ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
      (hf.comp continuousOn_snd fun q hq => hq.2))
  · refine hs.congr (Eventually.of_forall fun z => ?_)
    exact (hφ0 (f z)).symm

/-- The reflection of the 3-sphere changes all signs. -/
theorem multipliesSigns_reflect :
    MultipliesSigns (-1) (Manifold.sphereOrientation 3) (Manifold.sphereOrientation 3)
      Braid.reflectDiffeomorph.toHomeomorph := by
  intro U f y s hU hy hf hi hs
  have h := hs.comp_preservesAt (o' := -Manifold.sphereOrientation 3) hU hf hi hy
    (Braid.reflectDiffeomorph.isLocalDiffeomorph (f y)) (Braid.reflectDiffeomorph_reverses (f y))
  have h' := hasLocalSign_neg h
  rw [Manifold.Orientation.neg_neg] at h'
  rw [neg_one_mul]
  exact h'

/-- A knot of the 3-sphere isotopic to the figure-eight knot is carried to itself by a
homeomorphism that changes all signs. -/
theorem exists_multipliesSigns_neg_one (h : K.IsotopicB Knot.figureEight.toSphere) :
    ∃ r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      MultipliesSigns (-1) (Manifold.sphereOrientation 3) (Manifold.sphereOrientation 3) r ∧
        r '' K.carrier = K.carrier := by
  obtain ⟨φ, hφ, hφK⟩ := exists_multipliesSigns_of_isotopic (Manifold.sphereOrientation 3) h
  obtain ⟨ψ, hψ, hψK⟩ := exists_multipliesSigns_of_isotopic (Manifold.sphereOrientation 3)
    (h.trans Knot.figureEight_isotopic_mirror.toSphere).symm
  refine ⟨(φ.trans Braid.reflectDiffeomorph.toHomeomorph).trans ψ,
    by simpa using (hφ.trans multipliesSigns_reflect).trans hψ, ?_⟩
  rw [Braid.mirror_toSphere_eq_mapDiffeo, Knot.Link.carrier_mapDiffeo, ← hφK, image_image,
    image_image] at hψK
  exact hψK

/-- **The figure-eight knot has the H-triangulations of both orientations.**  If `X` is glued to
the 3-sphere with an edge for the figure-eight knot, it is an H-triangulation of every knot isotopic
to that knot, whatever its signs. -/
theorem isOneVertexHTriangulation_figureEight {X : OrderedTriangulation} (hX : IsLinked X)
    {e : X.Edge} (h : IsGluedPair X Knot.figureEight.toSphere.carrier e)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    X.IsOneVertexHTriangulation (Manifold.sphereOrientation 3) K e := by
  obtain ⟨φ, -, hφK⟩ := exists_multipliesSigns_of_isotopic (Manifold.sphereOrientation 3) hK.symm
  refine (isOneVertexHTriangulation_or_reverse hX (h.map φ hφK)
    (Manifold.sphereOrientation 3)).elim id fun h' => ?_
  obtain ⟨r, hr, hrK⟩ := exists_multipliesSigns_neg_one hK
  obtain ⟨T, ψ, hT, hi, hv, he⟩ := h'
  refine isOneVertexHTriangulation_map (o := -Manifold.sphereOrientation 3) (K := K)
    ⟨T, ψ, isTriangulationOf_neg hT, hi, hv, he⟩ (h := r) (fun U f y s hU hy hf hi hs => ?_) hrK
  have h1 := hasLocalSign_neg hs
  rw [Manifold.Orientation.neg_neg] at h1
  simpa using hr hU hy hf hi h1

end Sphere

end FurtherTheory.TriangulationSigns

end
