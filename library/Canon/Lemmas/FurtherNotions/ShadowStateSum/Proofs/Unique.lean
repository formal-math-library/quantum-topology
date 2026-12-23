/-
The state sum of a shadow depends on no choice.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Descent
import Canon.Bridge.Proofs.ShadowStateSum.Value.Refinement
import Canon.Lemmas.FurtherTheory.ShadowStateSum.Choices
import Canon.Lemmas.HandleCalculus.LineField.Proofs.Existence
import Canon.Lemmas.HandleCalculus.LineField.Proofs.GleamIndependence
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.SMatrixSymmetry
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.StateSum
import Canon.Topology.PiecewiseLinear.Shadow.StateSum.Proofs.RegionEuler

/-!
# The state sum of a shadow depends on no choice

The state sum of a simple polyhedron that lies flatly in an oriented 4-manifold is computed from a
triangulation, orientations of the regions, a frame, line fields normal to the regions and objects
that represent the colours.  All of them give the same scalar.

## Main results

* `Geometry.SimplicialComplex.IsShadowStateSum.unique`: independence of the choices.
* `Geometry.SimplicialComplex.existsUnique_isShadowStateSum`
-/

noncomputable section

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat Set Canon.GluingSpines Canon.ShadowRow FurtherTheory

universe w v u

namespace Geometry.SimplicialComplex

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {ι ι' : Type*}
  {V : ι → C} {V' : ι' → C} {r : ι → k} {r' : ι' → k}

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- A family of representatives of the simple objects is numbered by their classes. -/
theorem IsColourFamily.exists_equiv (hV : IsColourFamily V) :
    ∃ e : SimpleClass C ≃ ι, ∀ a, Nonempty (a.out ≅ V (e a)) := by
  choose e he hu using fun a : SimpleClass C => hV.2.2 a.out inferInstance
  refine ⟨Equiv.ofBijective e ⟨fun a b hab => SimpleClass.eq_of_nonempty_out_iso
    ⟨(he a).some ≪≫ eqToIso (congrArg V hab) ≪≫ (he b).some.symm⟩, fun i => ?_⟩, he⟩
  have := hV.2.1 i
  exact ⟨SimpleClass.mk (V i), (hu _ i (SimpleClass.nonempty_out_mk_iso (V i))).symm⟩

variable [IsFusion k C]

/-- Two families of representatives are matched with each other, a colour with an isomorphic one or
with a dual one. -/
theorem IsColourFamily.exists_equiv_legObj (hV : IsColourFamily V) (hV' : IsColourFamily V')
    (hθ : IsRibbon θ) (hr : ∀ i j, Nonempty (V j ≅ ((V i)ᘁ : C)) → r j = r i)
    (hrr : ∀ i j, Nonempty (V i ≅ V' j) → r i = r' j) (b : Bool) :
    ∃ f : ι ≃ ι', ∀ i, (r' (f i) = r i ∧ Nonempty (legObj V (i, b) ≅ V' (f i))) ∧
      ribbonScalarDim k θ (V' (f i)) = ribbonScalarDim k θ (V i) := by
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨e, he⟩ := hV.exists_equiv
  obtain ⟨e', he'⟩ := hV'.exists_equiv
  have hi : ∀ i, Nonempty ((e.symm i).out ≅ V i) := fun i => by
    simpa using he (e.symm i)
  cases b
  · refine ⟨e.symm.trans ((SimpleClass.dual_involutive k).toPerm.trans e'), fun i => ?_⟩
    obtain ⟨x⟩ := hi i
    obtain ⟨y⟩ := he' (SimpleClass.dual k (e.symm i))
    obtain ⟨y'⟩ := he (SimpleClass.dual k (e.symm i))
    obtain ⟨z⟩ : Nonempty ((SimpleClass.dual k (e.symm i)).out ≅ ((V i)ᘁ : C)) :=
      have := exactPairingCongrLeft (Y := ((V i)ᘁ : C)) x
      SimpleClass.nonempty_dual_out_iso k (e.symm i) ((V i)ᘁ : C)
    refine ⟨⟨(hrr _ _ ⟨y'.symm ≪≫ y⟩).symm.trans (hr _ _ ⟨y'.symm ≪≫ z⟩), ⟨z.symm ≪≫ y⟩⟩, ?_⟩
    exact (ribbonScalarDim_eq_of_iso k θ y.symm).trans
      ((hθ.ribbonScalarDim_dual_out k _).trans (ribbonScalarDim_eq_of_iso k θ x))
  · refine ⟨e.symm.trans e', fun i => ?_⟩
    obtain ⟨x⟩ := hi i
    obtain ⟨y⟩ := he' (e.symm i)
    exact ⟨⟨(hrr _ _ ⟨x.symm ≪≫ y⟩).symm, ⟨x.symm ≪≫ y⟩⟩,
      ribbonScalarDim_eq_of_iso k θ (y.symm ≪≫ x)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {z z' : k}

omit [DecidableEq E] in
/-- A colouring of the regions colours the triangles. -/
theorem colours_comp {T : SimplicialComplex ℝ E} {region : Finset E → Regions T.space}
    (hreg : ∀ t ∈ T.faces, t.card = 3 →
      (region t).1 = regionAt T.space ((3 : ℝ)⁻¹ • ∑ y ∈ t, y)) (φ : Regions T.space → ι) :
    SimpleComplex.Colours φ (φ ∘ region) := fun t ht h3 Y hY => by
  refine congrArg φ (Subtype.ext ((hreg t ht h3).trans (Eq.trans ?_ hY.symm)))
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (t.sum_centroidWeights_eq_one_of_nonempty ℝ (T.nonempty_of_mem_faces ht))]
  simp [Finset.smul_sum, h3]

/-- The state sum depends on no choice, in a space of finite dimension. -/
theorem IsShadowStateSum.unique_of_finiteDimensional [FiniteDimensional ℝ E]
    (hS : ∀ S : C, Simple S → IsSimpleObject k S) (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hrr : ∀ i j, Nonempty (V i ≅ V' j) → r i = r' j) (h : IsShadowStateSum k θ V r ω X z)
    (h' : IsShadowStateSum k θ V' r' ω X z') : z = z' := by
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  obtain ⟨hV, hθ, hr, hrd, hX, T, ε, F, L, g, region, hT, hTX, hreg, hg, rfl⟩ := h
  obtain ⟨hV', -, hr', -, -, T', ε', F', L', g', region', hT', hTX', hreg', hg', rfl⟩ := h'
  have h2 : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i) := fun i => by
    have := hV.2.1 i
    rw [hr, twistScalar_smul_id k θ (hS _ this)]
  have h2' : ∀ i, θ.hom.app (V' i) = r' i ^ 2 • 𝟙 (V' i) := fun i => by
    have := hV'.2.1 i
    rw [hr', twistScalar_smul_id k θ (hS _ this)]
  have h0 : ∀ i, r i ≠ 0 := fun i h => by
    have := hV.2.1 i
    exact twistScalar_ne_zero k θ (hS _ this) (by rw [← hr, h, zero_pow two_ne_zero])
  have h0' : ∀ i, r' i ≠ 0 := fun i h => by
    have := hV'.2.1 i
    exact twistScalar_ne_zero k θ (hS _ this) (by rw [← hr', h, zero_pow two_ne_zero])
  -- a common refinement
  obtain ⟨S, S', hSf, -, hST, hST', himg, -⟩ := exists_common_subdivisions hT hT'
    (φ := id) (by
      rw [hTX, hTX']
      exact ⟨Canon.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) X,
        bijOn_id X⟩)
  obtain rfl : S' = S := SimplicialComplex.ext (by simpa using himg)
  obtain rfl : S'.space = X := hST.space_eq.trans hTX
  have hc : ∀ {T : SimplicialComplex ℝ E}, T.faces.Finite → T.space = S'.space →
      ∀ t ∈ T.faces, t.card ≤ 3 := fun hT h =>
    (isSpineComplex_of_isClosedPLSimplePolyhedron hT (h ▸ hX.1)).card_le
  have hR : IsSurfaceRefinement S' T := ⟨hST, hT, hSf, hc hT hTX⟩
  have hR' : IsSurfaceRefinement S' T' := ⟨hST', hT', hSf, hc hT' hTX'⟩
  obtain ⟨δ, hδ⟩ := hR.exists_isInducedOrientation ε
  obtain ⟨δ', hδ'⟩ := hR'.exists_isInducedOrientation ε'
  obtain ⟨G⟩ := nonempty_germFrame hSf hX.1
  obtain ⟨R, hRr⟩ := exists_regionMap hSf hX.1
  rw [← shadowStateSum_refinement hθ h2 h0 hR hδ hTX hX.1 hreg hRr F G,
    ← shadowStateSum_refinement hθ h2' h0' hR' hδ' hTX' hX.1 hreg' hRr F' G]
  have hgg : g' = g := funext fun Y => by
    obtain ⟨_, x, hx, rfl⟩ := Y
    have := (hg' ⟨_, x, hx, rfl⟩).trans ((congrArg (2 * ·) (HandleCalculus.LineField.gleam_eq hW hX
      (L' ⟨_, x, hx, rfl⟩) (L ⟨_, x, hx, rfl⟩))).trans (hg ⟨_, x, hx, rfl⟩).symm)
    exact_mod_cast this
  have hχ : ∀ (M : ∀ Y : Regions S'.space, RegionLineField ω S'.space Y.1),
      (fun Y => (M Y).surface.eulerChar) = fun Y => regionEuler S' Y.1 := fun M => funext fun Y =>
    eulerChar_surface_eq_regionEuler W ω hW hSf hX Y (M Y)
  rw [hgg, hχ L, hχ L']
  choose f hf using IsColourFamily.exists_equiv_legObj hV hV' hθ hrd hrr
  exact SimpleComplex.finsum_vertexEdgeFactor_eq (V' := V') (r' := r') (ε := δ) (ε' := δ') hSf hX.1
    hθ h2 h0 G G (colours_comp hRr) (colours_comp hRr)
    (fun Y => f (SimpleComplex.regionAgree δ δ' Y)) (fun Y i => (hf _ i).1) (fun Y i => (hf _ i).2)
    _ g

/-- **The state sum depends on no choice.**  All triangulations of the polyhedron, orientations of
its regions, frames, line fields and objects that represent the colours give one scalar, for the
same square roots of the twists. -/
theorem IsShadowStateSum.unique (hS : ∀ S : C, Simple S → IsSimpleObject k S)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hrr : ∀ i j, Nonempty (V i ≅ V' j) → r i = r' j)
    (h : IsShadowStateSum k θ V r ω X z) (h' : IsShadowStateSum k θ V' r' ω X z') : z = z' := by
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  obtain ⟨F, _, _, π, W₀, ω₀, hfaces, hJ, hπ, hW₀, hω⟩ :=
    HandleCalculus.exists_finiteDimensional_model W ω hW
  obtain ⟨hfin, hback, -⟩ := HandleCalculus.transport_symm hW.1 hfaces hJ
  have hω' : ∀ u, W₀.IsOrderedFace u → ω.toFun (F.subtypeL ∘ u) = ω₀.toFun u := fun u hu =>
    HandleCalculus.toFun_image_symm hW.1 hfaces hJ hω hu
  exact unique_of_finiteDimensional hS hW₀ hrr (isShadowStateSum_pullback hπ hback hfin hω' h)
    (isShadowStateSum_pullback hπ hback hfin hω' h')

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [IsFusion k C] in
/-- Each region has a line field. -/
theorem nonempty_regionLineField (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) {x : E} (hx : x ∈ discPoints X) :
    Nonempty (RegionLineField ω X (regionAt X x)) := by
  obtain ⟨F, _, _, π, W₀, ω₀, hfaces, hJ, -, hW₀, hω⟩ :=
    HandleCalculus.exists_finiteDimensional_model W ω hW
  obtain ⟨hfin, hback, hJ'⟩ := HandleCalculus.transport_symm hW.1 hfaces hJ
  obtain ⟨hXc, hXW⟩ := HandleCalculus.isCompact_and_subset hX
  have hreg : regionAt X x ⊆ X := (connectedComponentIn_subset _ _).trans fun y hy => hy.1
  obtain ⟨L₀⟩ := HandleCalculus.LineField.nonempty_regionLineField ω₀ hW₀
    (HandleCalculus.isFlatSimpleSubpolyhedron_image hW.1 hfaces hJ hX)
    ((HandleCalculus.discPoints_image hW.1 hfaces hJ hXc hXW).symm ▸ mem_image_of_mem π hx)
  obtain ⟨L, -⟩ := HandleCalculus.exists_lineField_image hfin hback hJ'
    (fun u hu => HandleCalculus.toFun_image_symm hW.1 hfaces hJ hω hu) (hXc.image π.continuous)
    (HandleCalculus.space_image hfaces ▸ image_mono hXW)
    ((connectedComponentIn_subset _ _).trans fun y hy => hy.1)
    (HandleCalculus.image_image_inverse hJ hXW)
    (show F.subtypeL '' regionAt (π '' X) (π x) = regionAt X x by
      rw [HandleCalculus.regionAt_image hW.1 hfaces hJ hXc hXW hx.1]
      exact HandleCalculus.image_image_inverse hJ (hreg.trans hXW)) L₀
  exact ⟨L⟩

/-- **The state sum of a shadow** with orientable regions is exactly one scalar. -/
theorem existsUnique_isShadowStateSum (hS : ∀ S : C, Simple S → IsSimpleObject k S)
    (hV : IsColourFamily V) (hθ : IsRibbon θ) (hr : ∀ i, r i ^ 2 = twistScalar k θ (V i))
    (hr' : ∀ i j, Nonempty (V j ≅ ((V i)ᘁ : C)) → r j = r i)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {T : SimplicialComplex ℝ E}
    (hT : T.faces.Finite) (hX : IsFlatSimpleSubpolyhedron T.space W.space)
    (ε : T.RegionOrientation) : ∃! z, IsShadowStateSum k θ V r ω T.space z := by
  obtain ⟨z, hz⟩ := exists_isShadowStateSum k hV hθ hr hr' hX hT rfl ε (ω := ω) (by
    rintro ⟨_, x, hx, rfl⟩
    exact nonempty_regionLineField hW hX hx)
  refine ⟨z, hz, fun z' hz' => hz'.unique hS hW (fun i j e => ?_) hz⟩
  rw [(hV.2.2 (V i) (hV.2.1 i)).unique ⟨Iso.refl _⟩ e]

end Geometry.SimplicialComplex

end
