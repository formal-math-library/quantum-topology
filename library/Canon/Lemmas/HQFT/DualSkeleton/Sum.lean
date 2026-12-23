/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.DualSkeleton.Existence
import Canon.Lemmas.HQFT.StateSum.Closed.Sum

/-!
# The state sum on a dual skeleton

On a closed oriented complex the graphs round the vertices of the dual skeleton, contracted along
the rims, give the simplicial invariant of Barrett and Westbury.  So the state sum on the skeleton
is the state sum with holonomies, whatever the orientations of the regions.

## Main results

* `HQFT.DualSkeleton.simplicialInvariant_eq_finsum`: the simplicial invariant in dual families of
  morphisms.
* `HQFT.DualSkeleton.ColouredRegions.ContractionVectors.finsum_linkGraphValue`: the contraction of
  the graphs.
* `HQFT.DualSkeleton.gradedStateSum_eq_skeletonSum`: the state sums of one triangulation.
-/

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB StringDiagram TensorNetwork
open PreAbstractSimplicialComplex

universe w w' v u

noncomputable section

namespace HQFT.DualSkeleton

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {G : Type w'} [Group G] {γ : Grading G C} {V : Type*} [LinearOrder V]
  {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}

open Classical in
/-- The simplicial invariant of a closed oriented complex in dual families of morphisms at the
triangles. -/
theorem simplicialInvariant_eq_finsum (hγ : γ.IsGFusion k) (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (Z : K.OrdEdge → {Y : C // IsSimpleObject k Y}) {N : ℕ}
    (s : ∀ t : K.OrdTriangle, Fin N → ((Z t.edge1 : C) ⟶ (Z t.edge0 : C) ⊗ (Z t.edge2 : C)))
    (m : ∀ t : K.OrdTriangle, Fin N → ((Z t.edge0 : C) ⊗ (Z t.edge2 : C) ⟶ (Z t.edge1 : C)))
    (h : ∀ t, IsDualPair (_root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k)
      (Z t.edge1 : C) ((Z t.edge0 : C) ⊗ (Z t.edge2 : C))) (s t) (m t)) :
    _root_.StateSum.simplicialInvariant (_root_.StateSum.categoryModel k C) K P Z =
      ∑ᶠ μ : K.OrdTriangle → Fin N, ∏ᶠ σ : K.OrdTetrahedron,
        if σ.toFun ∈ P then
          _root_.StateSum.posWeight (_root_.StateSum.sphericalTrace k) (Z σ.face3.edge2 : C)
            (Z σ.face3.edge1 : C) (Z σ.face3.edge0 : C) (Z σ.face0.edge0 : C)
            (Z σ.face0.edge1 : C) (Z σ.face1.edge1 : C) (s σ.face1 (μ σ.face1))
            (s σ.face3 (μ σ.face3)) (m σ.face0 (μ σ.face0)) (m σ.face2 (μ σ.face2))
        else
          _root_.StateSum.negWeight (_root_.StateSum.sphericalTrace k) (Z σ.face3.edge2 : C)
            (Z σ.face3.edge1 : C) (Z σ.face3.edge0 : C) (Z σ.face0.edge0 : C)
            (Z σ.face0.edge1 : C) (Z σ.face1.edge1 : C) (s σ.face0 (μ σ.face0))
            (s σ.face2 (μ σ.face2)) (m σ.face1 (μ σ.face1)) (m σ.face3 (μ σ.face3)) := by
  have := fun Y Y' : C => IsAdditiveSpherical.finite_hom (k := k) Y Y'
  have := finite_ordEdge hK.1
  let := Fintype.ofFinite K.OrdEdge
  choose b b' hb hz hz' using fun x y w : K.OrdEdge =>
    HQFT.StateSum.exists_isDualPair_nat hγ (Z y : C) ((Z x : C) ⊗ (Z w : C))
  let n (x y w : K.OrdEdge) : ℕ := Module.finrank k ((Z y : C) ⟶ (Z x : C) ⊗ (Z w : C))
  have hB := fun x y w => isDualPair_fin_of_le
    (Finset.le_sup (f := fun p : K.OrdEdge × K.OrdEdge × K.OrdEdge => n p.1 p.2.1 p.2.2)
      (Finset.mem_univ (x, y, w))) (hb x y w) (hz x y w) (hz' x y w)
  have hc : _root_.StateSum.simplicialInvariant (_root_.StateSum.categoryModel k C) K P Z =
      _root_.StateSum.simplicialInvariant (_root_.StateSum.familyModel
        (_root_.StateSum.sphericalTrace k) fun e => (Z e : C)) K P id := by
    rw [_root_.StateSum.simplicialInvariant_eq_ite, _root_.StateSum.simplicialInvariant_eq_ite]
    rfl
  let M := _root_.StateSum.categoryLabelModel (_root_.StateSum.sphericalTrace k)
    (fun e => (Z e : C)) _ _ hB
  rw [hc, _root_.StateSum.simplicialInvariant_familyModel _ _ _ _ hB hK hP id]
  refine (M.finsum_finprod_tetWeight_eq hK hP id s m h).symm.trans
    (finsum_congr fun μ => finprod_congr fun σ => ?_)
  by_cases hσ : σ.toFun ∈ P
  · exact (M.tetWeight_of_mem id hσ _ _).trans (if_pos hσ).symm
  · exact (M.tetWeight_of_not_mem id hσ _ _).trans (if_neg hσ).symm

/-- **The contraction of the graphs round the vertices** of a dual skeleton is the simplicial
invariant of the complex. -/
theorem ColouredRegions.ContractionVectors.finsum_linkGraphValue (hγ : γ.IsGFusion k)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) {X : ColouredRegions V C}
    (B : X.ContractionVectors K k) {π : K.OrdTetrahedron → Equiv.Perm (Fin 4)}
    (hπ : ∀ σ : K.OrdTetrahedron, σ.toFun ∘ π σ ∉ P)
    (hX : ∀ e : K.OrdEdge, IsSimpleObject k (edgeObj X e)) :
    ∑ᶠ m : K.OrdTriangle → Fin B.card, ∏ᶠ σ, B.linkGraphValue m σ (π σ) =
      _root_.StateSum.simplicialInvariant (_root_.StateSum.categoryModel k C) K P
        fun e => ⟨edgeObj X e, hX e⟩ := by
  rw [simplicialInvariant_eq_finsum hγ hK hP _ (fun t i => B.split i t) (fun t i => B.merge i t)
    fun t => B.isDualPair t.ne ((show t.verts = {t.1.2.2, t.1.2.1, t.1.1} by
      ext; simp only [OrdTriangle.verts, Finset.mem_insert, Finset.mem_singleton]; tauto) ▸
        t.verts_mem)]
  refine finsum_congr fun m => finprod_congr fun σ => ?_
  have h := hP.2.1 σ.toFun σ.toFun_injective (by simpa using σ.image_toFun_comp_mem 1) (π σ)
  by_cases hσ : σ.toFun ∈ P
  · rw [if_pos hσ]
    refine B.linkGraphValue_eq_posWeight m σ ((Int.units_eq_one_or _).resolve_left fun h1 => ?_)
    exact hπ σ (h.2 (iff_of_true hσ h1))
  · rw [if_neg hσ]
    refine B.linkGraphValue_eq_negWeight m σ (by_contra fun h1 => ?_)
    exact hπ σ (h.2 (iff_of_false hσ h1))

/-- The representatives of a degree as objects, in either direction, correspond to the
representatives of the degree of the object. -/
theorem exists_equiv_signedEnd (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) (a : G) (b : Bool) :
    ∃ f : Fin (n (if b then a else a⁻¹)) ≃ Fin (n a⁻¹), ∀ i,
      Nonempty (signedEnd id (S _ i, !b) ≅ S a⁻¹ (f i)) := by
  cases b
  · exact ⟨Equiv.refl _, fun i => ⟨Iso.refl _⟩⟩
  · choose B B' hB hz hz' using fun a b c : Σ g, Fin (n g) =>
      HQFT.StateSum.exists_isDualPair_nat hγ (S b.1 b.2) (S a.1 a.2 ⊗ S c.1 c.2)
    let R : HQFT.StateSum.Reps k γ := ⟨n, S, hS, B, B', hB, hz, hz'⟩
    let e : {j : R.Label // j.1 = a} ≃ {j : R.Label // j.1 = a⁻¹} :=
      R.star.subtypeEquiv fun j => by simp
    let f : Fin (n a) ≃ Fin (n a⁻¹) :=
      (Equiv.sigmaSubtype a).symm.trans (e.trans (Equiv.sigmaSubtype a⁻¹))
    have hf : ∀ i, R.star ⟨a, i⟩ = ⟨a⁻¹, f i⟩ := fun i => (congrArg Subtype.val
      ((Equiv.sigmaSubtype a⁻¹).symm_apply_apply (e ((Equiv.sigmaSubtype a).symm i)))).symm
    exact ⟨f, fun i => ⟨(R.starIso ⟨a, i⟩).symm ≪≫ eqToIso (congrArg R.obj (hf i))⟩⟩

omit [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] in
/-- The region of an edge, met on the way from the larger vertex to the smaller one. -/
theorem cross_colouredRegions (c : K.OrdEdge → C) (ε : K.OrdEdge → Bool) (e : K.OrdEdge) :
    (colouredRegions c ε).cross e.1.2 e.1.1 = (c e, !ε e) := by
  simp only [colouredRegions, e.2.1.not_gt, e.2.1, e.2.2, and_self, false_and, dite_true,
    dite_false]
  rfl

open Classical ColouredRegions.ContractionVectors in
/-- **The state sum with holonomies is the state sum on the dual skeleton**, for any orientation `ε`
of the regions. -/
theorem gradedStateSum_eq_skeletonSum (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) {M : Type*} [TopologicalSpace M]
    (T : TriangulationB M) (oT : T.Orientation 3)
    (hK : T.complex.IsSingularManifold) (α : T.complex.OrdEdge → G) (ε : T.complex.OrdEdge → Bool)
    {π : T.complex.OrdTetrahedron → Equiv.Perm (Fin 4)}
    (hπ : ∀ σ, σ.toFun ∘ π σ ∉ oT.negSigns.positiveOrderings)
    (B : ∀ c : ∀ r, Fin (n (if ε r then α r else (α r)⁻¹)),
      (colouredRegions (fun r => S _ (c r)) ε).ContractionVectors T.complex.1 k) :
    gradedStateSum k n S (fun a i => (hS a).end_scalar i) T oT α =
      (categoryDim k (S 1))⁻¹ ^ T.numVertices *
        ∑ᶠ c, (∏ᶠ r, scalarDim k (S _ (c r))) * ∑ᶠ m, ∏ᶠ σ, (B c).linkGraphValue m σ (π σ) := by
  have hP := oT.negSigns.isOrientation_positiveOrderings hK
  choose f hf using fun r => exists_equiv_signedEnd hγ hS (α r) (ε r)
  obtain ⟨R⟩ := HQFT.StateSum.nonempty_reps hγ
  refine congrArg _ (finsum_eq_of_bijective (fun c r => f r (c r))
    (Equiv.piCongrRight f).bijective fun c => ?_).symm
  have hZ : ∀ e, Nonempty (edgeObj (colouredRegions (fun r => S _ (c r)) ε) e ≅ S _ (f e (c e))) :=
    fun e => by
      rw [edgeObj, ColouredRegions.obj, cross_colouredRegions]
      exact hf e (c e)
  have hX := fun e => bijective_algebraMap_end_of_iso ((hS _).end_scalar _) (hZ e).some.symm
  rw [(B c).finsum_linkGraphValue hγ hK hP hπ hX, mul_comm]
  choose g hg using fun a => R.exists_equiv a (hS a)
  refine congrArg₂ _ (Eq.trans (HQFT.StateSum.simplicialInvariant_categoryModel_eq R hK hP
    (fun e => ⟨(α e)⁻¹, g _ (f e (c e))⟩) _ fun e => ⟨(hZ e).some ≪≫ (hg _ _).some⟩)
      (HQFT.StateSum.simplicialInvariant_categoryModel_eq R hK hP _ _ fun e => hg _ _).symm)
    (finprod_congr fun e => ?_)
  have hdim : ∀ (Y : C) (b : Bool), scalarDim k Y = scalarDim k (signedEnd id (Y, b)) := by
    rintro Y (_ | _)
    · exact (scalarDim_rightDual_of_isSpherical k IsAdditiveSpherical.algebraMap_bijective Y).symm
    · rfl
  rw [_root_.StateSum.sphericalTrace_id, ← scalarDim_eq_of_iso k (hZ e).some, edgeObj,
    ColouredRegions.obj, cross_colouredRegions, ← hdim]

end HQFT.DualSkeleton

end
