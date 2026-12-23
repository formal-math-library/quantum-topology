import Canon.Lemmas.InfinityCat.ColimitTransformation
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.Representability.SquareExtension
import Canon.Lemmas.InfinityCat.RightFibrationSpheres

/-!
# Maps out of colimits of joined diagrams

A cocone induces a map out of a colimit of its diagram.  If two cocones with one vertex are joined
by a homotopy that is invertible on the diagrams, the maps that they induce differ by an equivalence
of the colimits.  Such homotopies join the lifts of one cocone along a right fibration.

* `InfinityCat.exists_compStruct_of_isInvertibleTransformation`: uniqueness of the induced map.
* `InfinityCat.IsRightFibration.exists_homotopy_lifts`: two lifts with one vertex are joined.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite CartesianMonoidalCategory

namespace InfinityCat

/-- Two edges to one vertex from strongly initial vertices have images that differ by an
equivalence of their sources. -/
theorem exists_compStruct_of_stronglyInitial_sources {X C : SSet.{u}} (φ : X ⟶ C) {x y z : X _⦋0⦌}
    (hx : IsStronglyInitial x) (hy : IsStronglyInitial y) (e : Edge x z) (e' : Edge y z)
    {a a' b : C _⦋0⦌} {g : Edge a b} {g' : Edge a' b} (he : φ.app _ e.edge = g.edge)
    (he' : φ.app _ e'.edge = g'.edge) :
    ∃ d : Edge a a', IsInvertibleEdge d ∧ Nonempty (Edge.CompStruct d g' g) := by
  obtain ⟨σ, σ₀, σ₁⟩ := exists_boundary_one x y
  obtain ⟨d⟩ := (boundary_one_extension_iff σ).1 (hx 0 σ σ₀)
  rw [σ₀, σ₁] at d
  obtain ⟨τ, τ₀, hτ⟩ := exists_boundary_two d e' e
  obtain ⟨T⟩ := hτ.1 (hx 1 τ τ₀)
  obtain rfl : φ.app _ x = a := by
    rw [← g.src_eq, ← he, ← δ_naturality_apply, e.src_eq]
  obtain rfl : φ.app _ y = a' := by
    rw [← g'.src_eq, ← he', ← δ_naturality_apply, e'.src_eq]
  obtain rfl : φ.app _ z = b := by
    rw [← g.tgt_eq, ← he, ← δ_naturality_apply, e.tgt_eq]
  obtain rfl : e.map φ = g := Edge.ext he
  obtain rfl : e'.map φ = g' := Edge.ext he'
  exact ⟨d.map φ, (hx.isInvertibleEdge hy d).map φ, ⟨T.map φ⟩⟩

/-- Two lifts of a homotopy along a right fibration with the same end `1` are joined by a homotopy
that is stationary there and an invertible transformation at the end `0`. -/
theorem IsRightFibration.exists_homotopy_lifts {X T K : SSet.{u}} [Quasicategory X] {q : X ⟶ T}
    (hq : IsRightFibration q) {L L' : K ⊗ Δ[1] ⟶ X} (h : L ≫ q = L' ≫ q)
    (h₁ : ι₁ ≫ L = ι₁ ≫ L') :
    ∃ W : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ X, ι₀ ▷ Δ[1] ≫ W = L ∧ ι₁ ▷ Δ[1] ≫ W = L' ∧
      ι₁ ≫ W = fst _ _ ≫ ι₁ ≫ L ∧ IsInvertibleTransformation (ι₀ ≫ W) := by
  let S : K.Subcomplex := ⊥
  have hS : IsEmpty ((S : SSet.{u}) _⦋0⦌) := ⟨fun x => x.2.elim⟩
  have hS' : IsEmpty (((S : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋0⦌) := ⟨fun x => x.1.2.elim⟩
  have hS'' : IsEmpty ((((S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :=
    ⟨fun x => x.1.1.2.elim⟩
  obtain ⟨o⟩ := nonempty_hom_of_isEmpty (X := ((S : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) X
  obtain ⟨G, -, G₀, G₁⟩ := exists_sideAndEnds_cylinder o L L' (hom_ext_of_isEmpty_vertex _ _)
    (hom_ext_of_isEmpty_vertex _ _)
  obtain ⟨W, hWq, hWG, hW₁⟩ := exists_homotopy_lift hq (sideAndEnds S).ι
    (fst K Δ[1] ▷ Δ[1] ≫ L ≫ q) G (fst _ _ ≫ ι₁ ≫ L)
    (sideAndEnds_cylinder_ext (hom_ext_of_isEmpty_vertex _ _)
      (by rw [reassoc_of% G₀, ← comp_whiskerRight_assoc, toEnd_zero_ι, ← comp_whiskerRight_assoc,
        ι₀_fst, MonoidalCategory.id_whiskerRight, Category.id_comp])
      (by rw [reassoc_of% G₁, ← comp_whiskerRight_assoc, toEnd_one_ι, ← comp_whiskerRight_assoc,
        ι₁_fst, MonoidalCategory.id_whiskerRight, Category.id_comp, h]))
    (by rw [ι₁_comp_assoc, Category.assoc, Category.assoc])
    (sideAndEnds_hom_ext (hom_ext_of_isEmpty_vertex _ _)
      (by rw [toEnd_zero_ι_assoc, ← Category.assoc ι₀, ι₀_fst, Category.id_comp, ← G₀,
        ι₁_comp_assoc])
      (by rw [toEnd_one_ι_assoc, ← Category.assoc ι₁, ι₁_fst, Category.id_comp, h₁, ← G₁,
        ι₁_comp_assoc]))
  refine ⟨W, by rw [← toEnd_zero_ι S, comp_whiskerRight_assoc, hWG, G₀],
    by rw [← toEnd_one_ι S, comp_whiskerRight_assoc, hWG, G₁], hW₁, fun k => ?_⟩
  rw [isInvertibleEdge_iff_edge]
  obtain ⟨I⟩ := hq.invStruct_of_degenerate
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ι₀ ≫ W)))
    (t := (ι₀ ≫ L ≫ q).app _ k) (by
      change q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ι₀ ≫ W)) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hWq, ι₀_comp_assoc,
        lift_fst_assoc, const_comp, ← SSet.yonedaEquiv.apply_symm_apply (T.σ 0 _),
        ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const])
  exact ⟨I⟩

/-- An edge lifts along a trivial fibration to an edge with given target. -/
theorem exists_edge_of_trivialFibrations {X Y : SSet.{u}} {ρ : X ⟶ Y}
    (hρ : SSet.trivialFibrations ρ) {y : Y _⦋0⦌} {m : X _⦋0⦌} (e : Edge y (ρ.app _ m)) :
    ∃ (x : X _⦋0⦌) (e' : Edge x m), ρ.app _ x = y ∧ ρ.app _ e'.edge = e.edge := by
  have := hρ (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (SSet.yonedaEquiv.symm m) (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ρ
      (SSet.yonedaEquiv.symm e.edge) := ⟨SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact e.tgt_eq.symm)⟩
  let s := SSet.yonedaEquiv sq.lift
  have hs : ρ.app _ s = e.edge := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  refine ⟨X.δ 1 s, Edge.mk s rfl ?_, ?_, hs⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, sq.fac_left, Equiv.apply_symm_apply]
  · rw [SSet.δ_naturality_apply, hs, e.src_eq]

variable {K C : SSet.{u}} [Quasicategory C]

/-- Let `W` be a homotopy of cocones with one vertex `b` on diagrams that it joins by an invertible
transformation. The maps that its two ends induce out of colimit cocones on their diagrams differ by
an equivalence of their sources. -/
theorem exists_compStruct_of_isInvertibleTransformation {W : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hW : IsInvertibleTransformation (ι₀ ≫ W)) {a a' b : C _⦋0⦌} (hb : ι₁ ≫ W = SSet.const b)
    {h h' c c' : K ⊗ Δ[1] ⟶ C} (hcol : IsColimitCocone h a) (hcol' : IsColimitCocone h' a')
    (ha : ι₁ ≫ h = SSet.const a) (ha' : ι₁ ≫ h' = SSet.const a') (hc : ι₀ ≫ c = ι₀ ≫ h)
    (hc' : ι₀ ≫ c' = ι₀ ≫ h') (hcb : ι₁ ≫ c = SSet.const b) (hcb' : ι₁ ≫ c' = SSet.const b)
    (hWc : ι₀ ▷ Δ[1] ≫ W = c) (hWc' : ι₁ ▷ Δ[1] ≫ W = c') {g : Edge a b} {g' : Edge a' b}
    (e : Edge (altSlice.coconeVertex h a ha) (altSlice.coconeVertexOf c b hc hcb))
    (e' : Edge (altSlice.coconeVertex h' a' ha') (altSlice.coconeVertexOf c' b hc' hcb'))
    (he : (altSlice.forget (ι₀ ≫ h)).app _ e.edge = g.edge)
    (he' : (altSlice.forget (ι₀ ≫ h')).app _ e'.edge = g'.edge) :
    ∃ d : Edge a a', IsInvertibleEdge d ∧ Nonempty (Edge.CompStruct d g' g) := by
  have p₀ : ι₀ ≫ ι₀ ≫ W = ι₀ ≫ h := by rw [← hc, ← hWc, ι₀_comp_assoc]
  have p₁ : ι₁ ≫ ι₀ ≫ W = ι₀ ≫ h' := by rw [← hc', ← hWc', ι₀_comp_assoc]
  have R₀ : SSet.trivialFibrations (altSlice.precompOf (ι₀ : K ⟶ K ⊗ Δ[1]) p₀) := by
    generalize ι₀ ≫ h = p at p₀
    subst p₀
    exact altSlice.trivialFibrations_precompOf_zero _ hW
  have R₁ : SSet.trivialFibrations (altSlice.precompOf (ι₁ : K ⟶ K ⊗ Δ[1]) p₁) := by
    generalize ι₀ ≫ h' = p at p₁
    subst p₁
    exact altSlice.trivialFibrations_precompOf_one _
  let m : (altSlice (ι₀ ≫ W)) _⦋0⦌ := altSlice.coconeVertexOf W b rfl hb
  have m₀ : (altSlice.precompOf ι₀ p₀).app _ m = altSlice.coconeVertexOf c b hc hcb := by
    refine altSlice.obj_ext ?_ rfl
    change ((ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[0]) ▷ Δ[1] ≫ fst (K ⊗ Δ[1]) Δ[0] ▷ Δ[1] ≫ W =
      fst K Δ[0] ▷ Δ[1] ≫ c
    rw [← comp_whiskerRight_assoc, whiskerRight_fst, comp_whiskerRight_assoc, hWc]
  have m₁ : (altSlice.precompOf ι₁ p₁).app _ m = altSlice.coconeVertexOf c' b hc' hcb' := by
    refine altSlice.obj_ext ?_ rfl
    change ((ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Δ[0]) ▷ Δ[1] ≫ fst (K ⊗ Δ[1]) Δ[0] ▷ Δ[1] ≫ W =
      fst K Δ[0] ▷ Δ[1] ≫ c'
    rw [← comp_whiskerRight_assoc, whiskerRight_fst, comp_whiskerRight_assoc, hWc']
  obtain ⟨k, ε, hk, hε⟩ := exists_edge_of_trivialFibrations R₁ (e'.ofEq rfl m₁.symm)
  have hs : IsStronglyInitial (altSlice.coconeVertex h a ha) :=
    (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h a rfl ha).1 hcol
  have hs' : IsStronglyInitial (altSlice.coconeVertex h' a' ha') :=
    (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h' a' rfl ha').1 hcol'
  have hk₀ : IsStronglyInitial ((altSlice.precompOf ι₀ p₀).app _ k) :=
    (isStronglyInitial_app_iff_of_trivialFibration R₀ _).2
      ((isStronglyInitial_app_iff_of_trivialFibration R₁ _).1 (hk ▸ hs'))
  refine exists_compStruct_of_stronglyInitial_sources (altSlice.forget (ι₀ ≫ h)) hs hk₀ e
    ((ε.map (altSlice.precompOf ι₀ p₀)).ofEq rfl m₀) he ?_
  exact (congrArg ((altSlice.forget (ι₀ ≫ h')).app _) hε).trans he'

end InfinityCat
