import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.InfinityFoundations.Spectra
import Canon.Lemmas.InfinityCat.ConstantInitialColimit
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.TerminalSquare
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.SpacesNerve.KanPart

/-!
# The zero spectrum

The diagram on the staircase that is constant at the point is a zero object of spectra, its
image under `Ω^∞` is the point, and the constant functor at it is right exact.  Every value of
`Ω^∞` is a pointed space.

## Main results

* `InfinityFoundations.exists_isZeroVertex_spectra`: spectra have a zero object over the point.
* `InfinityFoundations.nonempty_edge_point_omegaInfinity`: values of `Ω^∞` have base points.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

namespace InfinityFoundations

/-- Spectra form a quasicategory. -/
theorem quasicategory_spectra : Quasicategory spectra.{w} := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) :=
    fullSubcomplex_isQuasicategory _
  exact fullSubcomplex_isQuasicategory _

/-- A diagram on the staircase constant at a zero object is a spectrum object. -/
theorem const_mem_spectrumObjects {C : SSet.{u}} [Quasicategory C] {z : C _⦋0⦌}
    (hz : IsZeroVertex C z) :
    diagramVertex (SSet.const z : (staircase.{u} : SSet.{u}) ⟶ C) ∈
      (spectra.objects C).obj (op ⦋0⦌) := by
  intro v n
  obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
  rw [op_id, Functor.map_id_apply, pre_app_diagramVertex, SSet.comp_const]
  intro w
  obtain rfl : w = 𝟙 _ := Subsingleton.elim _ _
  rw [op_id, Functor.map_id_apply]
  have hv : ∀ v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌,
      IsZeroVertex C ((SSet.const z : Δ[1] ⊗ Δ[1] ⟶ C).app _ v) := fun v ↦ by
    rw [SSet.const_app_vertex]
    exact hz
  simp only [IsExactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
  exact ⟨⟨hv _, InfinityCat.isPullbackSquare_map_of_isHomTerminal _ fun i j ↦ (hv _).2⟩, hv _⟩

/-- Spectra have a zero object, and its image under `Ω^∞` is the point. -/
theorem exists_isZeroVertex_spectra :
    ∃ E : spectra.{w} _⦋0⦌, IsZeroVertex spectra.{w} E ∧
      omegaInfinity.app _ E = (kanComplexNerve.point.{w} : infinityCategoryOfSpaces.{w} _⦋0⦌) := by
  have ht : IsHomTerminal infinityCategoryOfSpaces.{w} kanComplexNerve.point.{w} := isHomTerminal_pt
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) :=
    fullSubcomplex_isQuasicategory _
  let z := InfinityCat.constPointedObject ht
  have hz := InfinityCat.isZeroVertex_constPointedObject ht
  refine ⟨⟨_, const_mem_spectrumObjects hz⟩, ?_, ?_⟩
  · refine (SSet.isFullInclusion_infinityCat_fullSubcomplex _).isZeroVertex_of_app ?_
    refine InfinityCat.isZeroVertex_of_evalAt fun k ↦ ?_
    change IsZeroVertex _ ((evalAt _ k).app _ (diagramVertex (SSet.const z)))
    rw [evalAt_app_diagramVertex, SSet.const_app_vertex]
    exact hz
  · refine (congrArg ((pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _)
      ((evalAt_app_diagramVertex (SSet.const z) (staircaseVertex.{w + 1} 0)).trans
        (SSet.const_app_vertex z _))).trans ?_
    exact (evalAt_app_diagramVertex
      (SSet.const kanComplexNerve.point.{w} : Δ[1] ⟶ infinityCategoryOfSpaces.{w})
      (SSet.stdSimplex.obj₀Equiv.symm 1)).trans (SSet.const_app_vertex _ _)

/-- The value of `Ω^∞` at a spectrum receives an edge from the point. -/
theorem nonempty_edge_point_omegaInfinity (E : spectra.{w} _⦋0⦌) :
    Nonempty (Edge (kanComplexNerve.point.{w} : infinityCategoryOfSpaces.{w} _⦋0⦌)
      (omegaInfinity.app _ E)) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory kanComplexNerve.{w} := SSet.kanComplexNerve_isQuasicategory
  let F := (spectrumObjectsOmegaInfinity _).app (op ⦋0⦌) E
  obtain ⟨e⟩ := ((InfinityCat.isStronglyFinal_iff_isHomTerminal _).2
    (InfinityCat.isHomTerminal_evalAt_zero F)).nonempty_edge
      (kanComplexNerve.point.{w} : infinityCategoryOfSpaces.{w} _⦋0⦌)
  let i : Edge (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{w + 1}) _⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (SSet.stdSimplex.objEquiv.symm (𝟙 _))
      (SSet.stdSimplex.ext _ _ fun l ↦ by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l ↦ by fin_cases l; rfl)
  let a := (i.map (homOfVertex F.1)).ofEq (evalAt_app_eq_homOfVertex_app F.1 _).symm
    (evalAt_app_eq_homOfVertex_app F.1 _).symm
  exact ⟨(InfinityCat.TwoCells.exists_homMk_eq (SSet.Truncated.HomotopyCategory.homMk e.toTruncated ≫
    SSet.Truncated.HomotopyCategory.homMk a.toTruncated)).choose⟩

end InfinityFoundations

namespace SSet

/-- The constant map at an initial object is right exact. -/
theorem isRightExact_const_of_isHomInitial {X Y : SSet.{u}} [Quasicategory Y] {z : Y _⦋0⦌}
    (hz : IsHomInitial Y z) : IsRightExact (SSet.const z : X ⟶ Y) := fun _ _ p c _ =>
  ⟨(coconeSpaceMap (SSet.const z : X ⟶ Y) p).app _ c, coconeApex_coconeSpaceMap _ _ _,
    coconeLegs_coconeSpaceMap _ _ _,
    InfinityCat.isColimitCocone_of_eq_const_isHomInitial hz (comp_const _ _) _
      ((coconeApex_coconeSpaceMap _ _ _).trans (SSet.const_app_vertex _ _))⟩

end SSet
