import Canon.Lemmas.FurtherNotions.ModuleDiagrams.Presented

/-!
# Limits of module categories over diagrams with an initial vertex

A family of modules over a diagram with an initial vertex is determined by its module there.  So
the limit over one point is the infinity-category of modules over the algebra of the point, in any
presentation by a semifree dg algebra.

## Main results

* `FurtherNotions.exists_isEquivalence_sectionsEval`
* `FurtherNotions.exists_isEquivalence_diagramModules`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry

namespace FurtherNotions

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Sections over an index with an initial vertex** are the modules there. -/
theorem exists_isEquivalence_sectionsEval {L : SSet.{u + 1}} (w : L ⟶ DGAlgebra k) {x : L _⦋0⦌}
    (hx : IsStronglyInitial x) :
    ∃ e : (underlying (coCartesianSectionsProj (moduleFamilyProj k) (w ▷ NFin.{u + 1})) :
        SSet.{u + 1}) ⟶ underlying (modProj (w.app _ x)),
      IsEquivalence e ∧
        e ≫ (underlying (modProj (w.app _ x))).ι ≫ (Mod (w.app _ x)).ι =
          (underlying (coCartesianSectionsProj (moduleFamilyProj k) (w ▷ NFin.{u + 1}))).ι ≫
            coCartesianSectionsEval (moduleFamilyProj k) (w ▷ NFin.{u + 1}) x := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  have hg : lift (SSet.const x) (𝟙 NFin.{u + 1}) ≫ w ▷ NFin.{u + 1} =
      lift (SSet.const (w.app _ x)) (𝟙 _) := by
    rw [lift_whiskerRight, SSet.const_comp]
  obtain ⟨e, he₁, he₂, he⟩ := hq.exists_evaluation_trivialFibration_of_isStronglyInitial hx
    (hg ▸ Prestack.isPullback_mod (w.app _ x))
  have hle : underlying (coCartesianSectionsProj (moduleFamilyProj k) (w ▷ NFin.{u + 1})) =
      (underlying (modProj (w.app _ x))).preimage e := by
    rw [coCartesianSectionsProj, ← he₁]
    rfl
  have hf := rlp_fibreComp he (modProj (w.app _ x)) (NFin.pt 1)
  have : IsIso (Subcomplex.homOfLE hle.le) := ⟨Subcomplex.homOfLE hle.ge, rfl, rfl⟩
  have hf' : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Subcomplex.homOfLE hle.le ≫
      (underlying (modProj (w.app _ x))).fromPreimage e) :=
    MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) hf
  have : Quasicategory (underlying (modProj (w.app _ x)) : SSet.{u + 1}) := by
    have := MorphismProperty.of_isPullback (P := innerFibrations)
      (Prestack.isPullback_mod (w.app _ x)) hq.1.mem
    have : InnerFibration (modProj (w.app _ x)) := ⟨this⟩
    exact quasicategory_fibre (modProj (w.app _ x)) _
  have := quasicategory_of_trivialFibrations hf'
  refine ⟨_, isEquivalence_of_trivialFibration _ fun n =>
    hf' _ (MorphismProperty.monomorphisms.infer_property _), ?_⟩
  rw [Category.assoc, Subcomplex.fromPreimage_ι_assoc, he₂]
  rfl

/-- An invertible edge is a vertex of the invertible arrows with its ends. -/
theorem exists_invertibleArrow {P : SSet.{u}} [Quasicategory P] {x y : P _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge e) :
    ∃ c : (invertibleArrows P : SSet.{u}) _⦋0⦌,
      (invertibleArrows.ev P 0).app _ c = x ∧ (invertibleArrows.ev P 1).app _ c = y := by
  have hH : IsInvertibleTransformation (snd (Δ[0] : SSet.{u}) Δ[1] ≫
      SSet.yonedaEquiv.symm e.edge) := fun t => isInvertibleEdge_of_edge_eq (f := e) (by
    simp only [Edge.mk'_edge, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]) he
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have h₀ := invertibleArrows.ofCylinder_ev_zero _ hH
  have h₁ := invertibleArrows.ofCylinder_ev_one _ hH
  rw [ι₀_snd_yonedaEquiv_symm, e.src_eq] at h₀
  rw [ι₁_snd_yonedaEquiv_symm, e.tgt_eq] at h₁
  exact ⟨(invertibleArrows.ofCylinder _ hH).app _ o,
    (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ P => φ.app (op ⦋0⦌) o) h₀).trans (const_app_zero x o),
    (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ P => φ.app (op ⦋0⦌) o) h₁).trans (const_app_zero y o)⟩

variable (Y : Prestack k) {K : SSet.{u + 1}} (a : K ⟶ Y.points)

omit [Algebra ℚ k] in
/-- A point with a dg algebra that is equivalent to the image of a vertex presents the vertex. -/
theorem exists_presentedVertex [Quasicategory Y.points] (κ : K _⦋0⦌)
    (w : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : Edge (a.app _ κ) w.1.1)
    (he : IsInvertibleEdge e) :
    ∃ x, (presentedSimplex Y a).app (op ⦋0⦌) x = κ ∧
      (Prestack.diagramPointsMap Y (equivalentPoints.map a)).app (op ⦋0⦌) x = w := by
  obtain ⟨c, h₀, h₁⟩ := exists_invertibleArrow e he
  exact ⟨⟨(⟨(κ, c), h₀.symm⟩, w.1.2), (congrArg (Y.proj.app _) h₁).trans w.2⟩, rfl,
    Subtype.ext (Prod.ext h₁ rfl)⟩

/-- **The limit over a diagram with an initial vertex** is the infinity-category of modules over any
dg algebra that presents the point there. -/
theorem exists_isEquivalence_diagramModules {κ : K _⦋0⦌} (hκ : IsStronglyInitial κ)
    {x : (diagramPoints (equivalentPoints.map a ≫ Y.proj) : SSet.{u + 1}) _⦋0⦌}
    (hx : (presentedSimplex Y a).app (op ⦋0⦌) x = κ) :
    ∃ e : Prestack.diagramModules Y a ⟶
        underlying (modProj ((diagramPoints.algebra (equivalentPoints.map a ≫ Y.proj)).app _ x)),
      IsEquivalence e ∧ e ≫ (underlying (modProj _)).ι ≫ (DerivedGeometry.Mod _).ι =
        (underlying (diagramModulesProj (equivalentPoints.map a ≫ Y.proj))).ι ≫
          coCartesianSectionsEval (moduleFamilyProj k) _ x :=
  exists_isEquivalence_sectionsEval _
    ((isStronglyInitial_app_iff_of_trivialFibration (trivialFibrations_presentedSimplex Y a) x).1
      (hx.symm ▸ hκ))

end FurtherNotions
