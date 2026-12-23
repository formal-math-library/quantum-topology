import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.InfinityCat.ContractibleSpaces
import Canon.Lemmas.InfinityCat.PointedSquareLift
import Canon.Lemmas.InfinityCat.SpacesStrictPullback
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.CofreeCochains

/-!
# A loop square and a suspension square with a nonzero value

The path fibration over the space `K(ℤ/2, 1)` gives, in pointed spaces, a loop square whose first
corner has two components, so is not zero. Read backwards it is a suspension square of the
opposite infinity-category whose last corner is not zero: the suspension of an object need not
vanish, as it does in the nerve of a category.

## Main results

* `FoundationalLemmas.SuspensionSquare.exists_mem_loopDiagrams_not_isZeroVertex`.
* `FoundationalLemmas.SuspensionSquare.exists_mem_suspensionDiagrams_not_isZeroVertex`.
-/

universe w


open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open SSet.cofreeCochains (allDegrees addCocycle nextStage)
open SSet.modelCategoryQuillen

noncomputable section

namespace FoundationalLemmas.SuspensionSquare

/-- The group with two elements. -/
abbrev Two : Type w := ULift.{w} (Fin 2)

/-- All cochains with values in the group with two elements, as a Kan complex. -/
def paths : InfinityCat.Kan.{w} := ⟨allDegrees Two.{w}, SSet.cofreeCochains.kanComplex⟩

/-- The cocycles of degree `n`, times all cochains: a space `K(ℤ/2, n)`. -/
def cocycles (n : ℕ) : InfinityCat.Kan.{w} :=
  ⟨cocycleSpace Two.{w} n ⊗ allDegrees Two.{w},
    have := cocycleSpace.kanComplex Two.{w} n
    have := SSet.cofreeCochains.kanComplex (A := Two.{w}) (deg := (Prod.fst : ℕ × ℕ → ℕ))
    HigherCat.kanComplex_tensor (cocycleSpace Two.{w} n) (allDegrees Two.{w})⟩

/-- The space of all cochains is terminal. -/
theorem isHomTerminal_paths :
    IsHomTerminal infinityCategoryOfSpaces.{w} (CoherentNerve.vertexOf paths) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  refine (isStronglyFinal_iff_isHomTerminal _).1 (isStronglyFinal_of_contractible ?_)
  obtain ⟨H, h₀, h₁⟩ := SSet.cofreeCochains.exists_homotopy_toUnit (A := Two.{w})
    (deg := (Prod.fst : ℕ × ℕ → ℕ))
  exact ⟨SSet.cofreeCochains.lift fun _ => 0,
    ⟨{ h := H
       h₀ := h₀
       h₁ := h₁
       rel := by ext n ⟨⟨y, hy⟩, t⟩; exact hy.elim }⟩,
    ⟨SSet.RelativeMorphism.Homotopy.ofEq (congrArg SSet.RelativeMorphism.botEquiv.symm
      (toUnit_unique _ _))⟩⟩

/-- The edge of spaces of a map of Kan complexes. -/
def mapEdge {K L : InfinityCat.Kan.{w}} (f : K ⟶ L) :
    Edge (X := kanComplexNerve.{w}) (CoherentNerve.vertexOf K) (CoherentNerve.vertexOf L) :=
  ((nerve.edgeMk f).map (CoherentNerve.ofNerve InfinityCat.Kan.{w})).ofEq
    (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl)

/-- The cocycles of degree zero have a point. -/
theorem exists_pointed :
    ∃ x : (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) _⦋0⦌,
      (pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _ x =
        CoherentNerve.vertexOf (cocycles.{w} 0) := by
  let g : kanComplexNerve.point.{w}.obj ⟨⟨0⟩⟩ ⟶ cocycles.{w} 0 := ObjectProperty.homMk
    (CartesianMonoidalCategory.lift (cocycleSpace.lift 0 coboundary_zero)
      (SSet.cofreeCochains.lift fun _ => 0))
  let e := (mapEdge g).ofEq (y₀ := kanComplexNerve.point.{w}) (SpacesPoint.vertex_ext _ _ rfl) rfl
  exact ⟨⟨diagramVertex (yonedaEquiv.symm e.edge),
    (InfinityCat.mem_pointedObjectCategory_iff _).2 ((congrArg (IsHomTerminal _)
      ((congrArg (fun φ : Δ[1] ⟶ infinityCategoryOfSpaces.{w} ↦
        φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) (homOfVertex_diagramVertex_eq _)).trans
          ((SSet.yonedaEquiv_symm_app_vertex_zero _).trans e.src_eq))).mpr isHomTerminal_pt)⟩,
    (evalAt_app_diagramVertex _ _).trans
      ((SSet.yonedaEquiv_symm_app_vertex_one _).trans e.tgt_eq)⟩

/-- The cocycles of degree zero, two points up to homotopy, are not equivalent to the point. -/
theorem isEmpty_iso_point :
    IsEmpty (hoObj (CoherentNerve.vertexOf (cocycles.{w} 0)) ≅
      hoObj kanComplexNerve.point.{w}) := by
  refine ⟨fun j => ?_⟩
  have : Quasicategory kanComplexNerve.{w} := SSet.quasicategory_infinityCategoryOfSpaces
  let K : InfinityCat.Kan.{w} := DerivedGeometry.discreteKanComplex.obj Two.{w}
  let i : K ⟶ cocycles.{w} 0 := ObjectProperty.homMk (CartesianMonoidalCategory.lift
    (cocycleSpace.ofConst Two.{w}) (SSet.cofreeCochains.lift fun _ => 0))
  let r : cocycles.{w} 0 ⟶ K := ObjectProperty.homMk (fst _ _ ≫ cocycleSpace.toConst Two.{w})
  have hir : i ≫ r = 𝟙 K := ObjectProperty.hom_ext _ ((lift_fst_assoc _ _ _).trans
    (cocycleSpace.zeroIso Two.{w}).inv_hom_id)
  have hv : CoherentNerve.vertexOf K = SpacesPoint.twoPoints.{w} := SpacesPoint.vertex_ext _ _ rfl
  let I := (mapEdge i).ofEq hv rfl
  let R := (mapEdge r).ofEq rfl hv
  have hc : Truncated.HomotopyCategory.homMk I.toTruncated ≫
      Truncated.HomotopyCategory.homMk R.toTruncated = 𝟙 _ := by
    obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff i r (𝟙 K)).2 hir
    rw [nerve.edgeMk_id] at c
    refine (Truncated.HomotopyCategory.homMk_comp_homMk
      (((c.map (CoherentNerve.ofNerve InfinityCat.Kan.{w})).ofEq (f₀₁ := I) (f₁₂ := R)
        (f₀₂ := Edge.id _) rfl rfl ?_).toTruncated)).trans
        (Truncated.HomotopyCategory.homMk_id _)
    exact (congrArg Edge.edge (Edge.map_id _ _)).trans
      (congrArg (kanComplexNerve.{w}.σ 0) (SpacesPoint.vertex_ext _ _ rfl))
  obtain ⟨e₀, e₁, hne⟩ := SpacesPoint.exists_edges_ne.{w}
  refine hne.false (Classical.choice ((TwoCells.nonempty_compStruct_iff e₀ (Edge.id _) e₁).2 ?_))
  let p₀ := Truncated.HomotopyCategory.homMk e₀.toTruncated ≫
    Truncated.HomotopyCategory.homMk I.toTruncated
  let p₁ := Truncated.HomotopyCategory.homMk e₁.toTruncated ≫
    Truncated.HomotopyCategory.homMk I.toTruncated
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (E := kanComplexNerve.{w}) (p₀ ≫ j.hom)
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := kanComplexNerve.{w}) (p₁ ≫ j.hom)
  obtain ⟨τ⟩ := ((isStronglyFinal_iff_isHomTerminal _).2
    (isHomTerminal_pt : IsHomTerminal kanComplexNerve.{w} _)).nonempty_compStruct a (Edge.id _) b
  have h := (TwoCells.nonempty_compStruct_iff a (Edge.id _) b).1 ⟨τ⟩
  rw [Edge.toTruncated_id] at h
  replace h := (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm).trans h)
  have hp : p₀ = p₁ := (cancel_mono j.hom).1 (ha.symm.trans (h.trans hb))
  have h' := congrArg (· ≫ Truncated.HomotopyCategory.homMk R.toTruncated) hp
  simp only [p₀, p₁, Category.assoc, hc, Category.comp_id] at h'
  rw [Edge.toTruncated_id]
  exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
    ((Category.comp_id _).trans h')

/-- **Pointed spaces have a loop square whose first corner is not zero.** -/
theorem exists_mem_loopDiagrams_not_isZeroVertex :
    ∃ (C : SSet.{w + 1}) (_ : C.Quasicategory) (s : (Δ[1] : SSet.{w + 1}) ⊗ Δ[1] ⟶ C),
      diagramVertex s ∈ (loopDiagrams C).obj (op ⦋0⦌) ∧
        ¬ IsZeroVertex C (s.app _ (unitSquareVertex 0 0)) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) :=
    fullSubcomplex_isQuasicategory _
  let p : paths ⟶ cocycles 1 := ObjectProperty.homMk (nextStage Two.{w} 0)
  have : HomotopicalAlgebra.Fibration p.hom := SSet.cofreeCochains.fibration_nextStage
  obtain ⟨t, ht, h₀₀, h₁₀, h₀₁, -⟩ := exists_isPullbackSquare_spaces p p
    (X := cocycles 0) (ObjectProperty.homMk (addCocycle Two.{w} 0))
    (ObjectProperty.homMk (snd _ _)) SSet.cofreeCochains.isPullback_nextStage
  obtain ⟨x, hx⟩ := exists_pointed.{w}
  obtain ⟨s, hs, hz₁₀, hz₀₁, hsx, -⟩ := exists_pointedSquare_of_isPullbackSquare t ht
    (h₁₀.symm ▸ isHomTerminal_paths) (h₀₁.symm ▸ isHomTerminal_paths) x (hx.trans h₀₀.symm)
  refine ⟨_, inferInstance, s, (mem_loopDiagrams_iff _).2 ?_, fun hzero => ?_⟩
  · rw [homOfVertex_diagramVertex_eq]
    exact ⟨⟨hz₀₁, hs⟩, hz₁₀⟩
  rw [hsx] at hzero
  have hz := isZeroVertex_constPointedObject
    (isHomTerminal_pt : IsHomTerminal infinityCategoryOfSpaces.{w} _)
  have hpt : (pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _
      (constPointedObject (isHomTerminal_pt : IsHomTerminal infinityCategoryOfSpaces.{w} _)) =
        kanComplexNerve.point.{w} := by
    change (evalAt infinityCategoryOfSpaces.{w} (stdSimplex.obj₀Equiv.symm 1)).app _
      (diagramVertex (SSet.const kanComplexNerve.point.{w} : Δ[1] ⟶ infinityCategoryOfSpaces)) = _
    rw [evalAt_app_diagramVertex, SSet.const_app_vertex]
  exact isEmpty_iso_point.{w}.false (eqToIso (congrArg hoObj hx.symm) ≪≫
    (hoFunctor.map (pointedObjectCategory.forget _)).toFunctor.mapIso
      ((InfinityCat.isZero_hoObj hzero).iso (InfinityCat.isZero_hoObj hz)) ≪≫
    eqToIso (congrArg hoObj hpt))

/-- **In the opposite of pointed spaces a suspension square has a last corner that is not zero.** -/
theorem exists_mem_suspensionDiagrams_not_isZeroVertex :
    ∃ (C : SSet.{w + 1}) (_ : C.Quasicategory) (s : (Δ[1] : SSet.{w + 1}) ⊗ Δ[1] ⟶ C),
      diagramVertex s ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ∧
        ¬ IsZeroVertex C (s.app _ (unitSquareVertex 1 1)) := by
  obtain ⟨C, _, s, hs, hzero⟩ := exists_mem_loopDiagrams_not_isZeroVertex.{w}
  refine ⟨C.op, SSet.JoyalHorn.quasicategory_op, opSquare s,
    (mem_suspensionDiagrams_opSquare_iff s).2 hs, fun h => hzero ?_⟩
  rw [opSquare_app_vertex] at h
  exact (isZeroVertex_op_iff _).1 h

end FoundationalLemmas.SuspensionSquare
