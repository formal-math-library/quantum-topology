import Canon.InfinityCat.TStructure
import Canon.Lemmas.Algebra.Homology.DerivedCategory.ConeBounds
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.DerivedCategory.HomotopyCategory
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Stable.CornerUnique
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# The t-structure of the derived infinity-category from its cofibre squares

Suppose every chain map is the upper edge of a pushout square with zero lower left corner whose
last corner has the homology of the mapping cone.  Then suspensions shift homology by one and the
truncation of a complex gives a coexact triangle, so the objects without homology in negative and
those without homology in positive degrees form a t-structure.

## Main results

* `InfinityCat.DerivedHo.exactAt_of_isZeroVertex`
* `InfinityCat.DerivedHo.isGE_complexOf_iff_of_isSuspension`,
  `InfinityCat.DerivedHo.isLE_complexOf_iff_of_isSuspension`
* `InfinityCat.isTStructure_derived`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  EnrichedDGCategory

noncomputable section

namespace InfinityCat

namespace DerivedHo

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The complex of a zero object is acyclic. -/
theorem exactAt_of_isZeroVertex {z : (derivedInfinityCategory A) _⦋0⦌}
    (hz : IsZeroVertex (derivedInfinityCategory A) z) (i : ℤ) : (complexOf z).ExactAt i := by
  obtain ⟨e, he⟩ := exists_edge (0 : complexOf z ⟶ complexOf z)
  obtain ⟨σ, h₀, hσ⟩ := exists_boundary_two e (Edge.id z) (Edge.id z)
  obtain ⟨c⟩ := hσ.1 (isStronglyInitial_of_isHomInitial hz.1 1 σ h₀)
  have hc := Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated
  rw [Edge.toTruncated_id] at hc
  erw [Truncated.HomotopyCategory.homMk_id, Category.comp_id] at hc
  have h := congrArg (toHomotopy A).map hc
  rw [toHomotopy_map e he] at h
  erw [CategoryTheory.Functor.map_id] at h
  let H := HomotopyCategory.homotopyOfEq (0 : complexOf z ⟶ complexOf z) (𝟙 _)
    (h.trans ((HomotopyCategory.quotient _ _).map_id _).symm)
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← HomologicalComplex.homologyMap_id, ← H.homologyMap_eq i, HomologicalComplex.homologyMap_zero]

variable (A) in
/-- Every chain map is the upper edge of a pushout square with zero lower left corner whose last
corner has the homology of the mapping cone. -/
def HasConeCofibres : Prop :=
  ∀ ⦃x y : (derivedInfinityCategory A) _⦋0⦌⦄ (g : Edge x y) (φ : complexOf x ⟶ complexOf y),
    g.edge.1 = DGNerve.chainEdge φ →
      ∃ z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ derivedInfinityCategory A,
        z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex (derivedInfinityCategory A) (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
        ∀ i, Nonempty ((complexOf (z.app _ (unitSquareVertex 1 1))).homology i ≅
          (CochainComplex.mappingCone φ).homology i)

/-- Complexes with isomorphic cohomology have the same upper bounds. -/
theorem isLE_iff_of_homology_iso {K L : CochainComplex A ℤ}
    (h : ∀ i, Nonempty (K.homology i ≅ L.homology i)) (n : ℤ) : K.IsLE n ↔ L.IsLE n := by
  simp only [CochainComplex.isLE_iff, HomologicalComplex.exactAt_iff_isZero_homology,
    fun i => (h i).some.isZero_iff]

/-- Complexes with isomorphic cohomology have the same lower bounds. -/
theorem isGE_iff_of_homology_iso {K L : CochainComplex A ℤ}
    (h : ∀ i, Nonempty (K.homology i ≅ L.homology i)) (n : ℤ) : K.IsGE n ↔ L.IsGE n := by
  simp only [CochainComplex.isGE_iff, HomologicalComplex.exactAt_iff_isZero_homology,
    fun i => (h i).some.isZero_iff]

/-- A suspension has the cohomology of the cone of a map into an acyclic complex. -/
theorem exists_homology_iso_of_isSuspension (hA : HasConeCofibres A)
    {x y : (derivedInfinityCategory A) _⦋0⦌} (h : IsSuspension (derivedInfinityCategory A) x y) :
    ∃ (L : CochainComplex A ℤ) (φ : complexOf x ⟶ L), (∀ i, L.ExactAt i) ∧
      ∀ i, Nonempty ((complexOf y).homology i ≅ (CochainComplex.mappingCone φ).homology i) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨⟨hz, hpo⟩, htr⟩ := (vertex_mem_fullSubcomplex_iff_pred _ F).1 hF
  let g := (unitSquareEdge 0 0 1 0).map (homOfVertex F)
  obtain ⟨φ, hφ⟩ := exists_eq_chainEdge g
  obtain ⟨z, htop, hz', hpo', hiso⟩ := hA g φ hφ
  obtain ⟨e⟩ := nonempty_iso_corner_of_isPushoutSquare hz hz' htop hpo hpo'
  refine ⟨_, φ, exactAt_of_isZeroVertex htr, fun i => ⟨?_ ≪≫ (hiso i).some⟩⟩
  exact homologyReindexIso _ i (-i) rfl ≪≫ (nonempty_homology_iso ⟨e⟩ (-i)).some ≪≫
    (homologyReindexIso _ i (-i) rfl).symm

/-- Suspension lowers upper cohomological bounds by one. -/
theorem isLE_complexOf_iff_of_isSuspension (hA : HasConeCofibres A)
    {x y : (derivedInfinityCategory A) _⦋0⦌} (h : IsSuspension (derivedInfinityCategory A) x y)
    {m n : ℤ} (hmn : m + 1 = n) : (complexOf y).IsLE m ↔ (complexOf x).IsLE n := by
  obtain ⟨L, φ, hL, hi⟩ := exists_homology_iso_of_isSuspension hA h
  rw [isLE_iff_of_homology_iso hi, CochainComplex.isLE_mappingCone_iff_of_acyclic φ hL hmn]

/-- Suspension lowers lower cohomological bounds by one. -/
theorem isGE_complexOf_iff_of_isSuspension (hA : HasConeCofibres A)
    {x y : (derivedInfinityCategory A) _⦋0⦌} (h : IsSuspension (derivedInfinityCategory A) x y)
    {m n : ℤ} (hmn : m + 1 = n) : (complexOf y).IsGE m ↔ (complexOf x).IsGE n := by
  obtain ⟨L, φ, hL, hi⟩ := exists_homology_iso_of_isSuspension hA h
  rw [isGE_iff_of_homology_iso hi, CochainComplex.isGE_mappingCone_iff_of_acyclic φ hL hmn]

/-- A coexact triangle with prescribed upper edge. -/
theorem exists_isCoexactTriangle (hA : HasConeCofibres A)
    {x y : (derivedInfinityCategory A) _⦋0⦌} (g : Edge x y) (φ : complexOf x ⟶ complexOf y)
    (hφ : g.edge.1 = DGNerve.chainEdge φ) :
    ∃ F, IsCoexactTriangle (derivedInfinityCategory A) F ∧
      squareCorner (derivedInfinityCategory A) F 0 0 = x ∧
      squareCorner (derivedInfinityCategory A) F 1 0 = y ∧
      ∀ i, Nonempty ((complexOf (squareCorner (derivedInfinityCategory A) F 1 1)).homology i ≅
        (CochainComplex.mappingCone φ).homology i) := by
  obtain ⟨z, htop, hz, hpo, hi⟩ := hA g φ hφ
  let e := (unitSquareEdge 0 0 1 0).map z
  have he : e.edge = g.edge := htop
  refine ⟨diagramVertex z, ?_⟩
  simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
  exact ⟨⟨hz, hpo⟩, e.src_eq.symm.trans ((congrArg _ he).trans g.src_eq),
    e.tgt_eq.symm.trans ((congrArg _ he).trans g.tgt_eq), hi⟩

end DerivedHo

open DerivedHo

/-- The objects without homology in negative degrees and those without homology in positive
degrees form a t-structure, when stability holds and cofibres are mapping cones. -/
theorem isTStructure_derived (A : Type u) [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] (hC : IsStableCategory (derivedInfinityCategory A))
    (hA : HasConeCofibres A) :
    IsTStructure (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) where
  isStableCategory := hC
  connective_of_iso h hx := mem_derivedGE_of_iso h hx
  coconnective_of_iso h hx := mem_derivedLE_of_iso h hx
  connective_suspension {x y} h hx := by
    have := (isLE_complexOf_iff_of_isSuspension hA h (m := -1) (n := 0) (by omega)).2
      ((mem_derivedGE_iff x 0 0 neg_zero).1 hx)
    refine (mem_derivedGE_iff y 0 0 neg_zero).2 ((CochainComplex.isLE_iff _ _).2 fun i hi => ?_)
    exact (CochainComplex.isLE_iff _ (-1)).1 this i (by omega)
  coconnective_loop {x y} h hy := by
    have := (isGE_complexOf_iff_of_isSuspension hA h (m := 0) (n := 1) (by omega)).1
      ((mem_derivedLE_iff y 0 0 neg_zero).1 hy)
    refine (mem_derivedLE_iff x 0 0 neg_zero).2 ((CochainComplex.isGE_iff _ _).2 fun i hi => ?_)
    exact (CochainComplex.isGE_iff _ 1).1 this i (by omega)
  hom_subsingleton {x y y'} hx hy h := by
    refine subsingleton_hom_of_mem (n := 0) (m := -1) (by omega) hx ?_
    exact (mem_derivedLE_iff y' (-1) 1 rfl).2
      ((isGE_complexOf_iff_of_isSuspension hA h (m := 0) (n := 1) (by omega)).1
        ((mem_derivedLE_iff y 0 0 neg_zero).1 hy))
  exists_triangle x := by
    have := isKInjective_derivedUnderlying x
    obtain ⟨K, ψ, hK, hK', hKLE, hcone⟩ :=
      CochainComplex.exists_truncation_mappingCone.{w} (complexOf x) 0 1 (zero_add 1)
    let E := ChainComplex.cochainComplexEquivalence A
    have hfib : IsFibrantComplex A (E.inverse.obj K) :=
      (isFibrantComplex_iff_rlp _).2 ((MorphismProperty.arrow_mk_iso_iff _
        (Arrow.isoMk (E.counitIso.app K) (Iso.refl _) ((isZero_zero _).eq_of_tgt _ _))).2
        ((CochainComplex.rlp_zero_iff_isKInjective _).2 ⟨hK, hK'⟩))
    let x' : (derivedInfinityCategory A) _⦋0⦌ :=
      ⟨(nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (ZeroCycles.mk (E.inverse.obj K))), fun _ => hfib⟩
    let i : complexOf x' ≅ K := E.counitIso.app K
    have hx' : x' ∈ derivedGE A 0 := (mem_derivedGE_iff x' 0 0 neg_zero).2
      ((CochainComplex.isLE_iff _ _).2 fun j hj => ((CochainComplex.isLE_iff _ _).1 hKLE j hj).of_iso i.symm)
    obtain ⟨g, hg⟩ := DerivedHo.exists_edge (x := x') (y := x) (i.hom ≫ ψ)
    obtain ⟨F, hF, h₀₀, h₁₀, hi⟩ := exists_isCoexactTriangle hA g _ hg
    refine ⟨F, hF, h₁₀, h₀₀.symm ▸ hx', ?_⟩
    have hw := (isGE_iff_of_homology_iso hi 1).2 (CochainComplex.isGE_mappingCone_iso_comp ψ i 1)
    obtain ⟨z, hz⟩ := hC.exists_zero
    obtain ⟨g₀, hg₀⟩ := DerivedHo.exists_edge
      (x := squareCorner (derivedInfinityCategory A) F 1 1) (y := z) 0
    obtain ⟨G, hG, k₀₀, k₁₀, -⟩ := exists_isCoexactTriangle hA g₀ _ hg₀
    have hs : IsSuspension (derivedInfinityCategory A)
        (squareCorner (derivedInfinityCategory A) F 1 1)
        (squareCorner (derivedInfinityCategory A) G 1 1) :=
      ⟨G, (vertex_mem_fullSubcomplex_iff_pred _ G).2 ⟨hG, k₁₀.symm ▸ hz⟩, k₀₀, rfl⟩
    exact ⟨_, (mem_derivedLE_iff _ 0 0 neg_zero).2
      ((isGE_complexOf_iff_of_isSuspension hA hs (zero_add 1)).2 hw), hs⟩

end InfinityCat

end
