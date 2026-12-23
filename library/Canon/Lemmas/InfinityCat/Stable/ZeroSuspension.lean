import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.Stable.ConeConverse
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.InitialValuedFunctors
import Canon.Lemmas.InfinityCat.InitialOverEdge

/-!
# Suspensions of zero objects

The span of zero objects underlying a suspension square of a zero object is initial among spans,
so that square is equivalent to a constant one.

## Main results

* `InfinityCat.subsingleton_hom_of_isHomInitial`: initial objects stay initial in the homotopy
  category.
* `InfinityCat.isZeroVertex_of_isSuspension`: a suspension of a zero object is a zero object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- There is at most one morphism of the homotopy category out of an initial object. -/
theorem subsingleton_hom_of_isHomInitial {x : C _⦋0⦌} (hx : IsHomInitial C x) (y : C _⦋0⦌) :
    Subsingleton (hoObj x ⟶ hoObj y) := by
  refine ⟨fun f g => ?_⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
  obtain ⟨σ, h₀, hσ⟩ := exists_boundary_two e (Edge.id y) e'
  obtain ⟨c⟩ := hσ.1 (isStronglyInitial_of_isHomInitial hx 1 σ h₀)
  have hc := Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated
  rw [Edge.toTruncated_id] at hc
  erw [Truncated.HomotopyCategory.homMk_id, Category.comp_id] at hc
  exact hc

/-- Two maps with initial values are joined by an invertible edge. -/
theorem exists_invertible_of_initial_values {K : SSet.{u}} (a b : K ⟶ C)
    (ha : ∀ k, IsHomInitial C (a.app _ k)) (hb : ∀ k, IsHomInitial C (b.app _ k)) :
    ∃ e : Edge (homVertexEquiv K C a) (homVertexEquiv K C b),
      ((ihom K).obj C).IsInvertibleEdge e.edge := by
  let S : K.Subcomplex := ⊥
  have hT : IsTerminal ((ihom (S : SSet.{u})).obj C) :=
    isTerminalIhomOfIsInitial SSet.Subcomplex.isInitialBot C
  have hext (c : K ⟶ C) (hc : ∀ k, IsHomInitial C (c.app _ k)) :=
    isInitialExtension_of_isStronglyInitial (S := S) (z := c)
      fun m k _ => isStronglyInitial_of_isHomInitial (hc _)
  have heq : ((MonoidalClosed.pre S.ι).app C).app _ (homVertexEquiv K C a) =
      ((MonoidalClosed.pre S.ι).app C).app _ (homVertexEquiv K C b) :=
    SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)
  obtain ⟨e, -, he⟩ := IsInitialOver.exists_invertible_lift (hext a ha) (hext b hb)
    ((Edge.id _).ofEq rfl heq)
    (({ inv := Edge.id _
        homInvId := Edge.CompStruct.idComp _
        invHomId := Edge.CompStruct.idComp _ } : (Edge.id _).InvStruct).ofEq rfl)
  exact ⟨e, he⟩

/-- A suspension of a zero object is a zero object. -/
theorem isZeroVertex_of_isSuspension {x y : C _⦋0⦌} (hx : IsZeroVertex C x)
    (h : IsSuspension C x y) : IsZeroVertex C y := by
  obtain ⟨F, hF, h₀₀, rfl⟩ := h
  obtain ⟨⟨hz₀₁, hpo⟩, hz₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ F).1 hF
  let z := homOfVertex F
  have hspan : ∀ k, IsHomInitial C ((squareSpan.ι ≫ z).app _ k) := by
    rintro ⟨⟨s, t⟩, hk⟩
    obtain ⟨a, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective s
    obtain ⟨b, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
    fin_cases a <;> fin_cases b
    · exact (h₀₀ ▸ hx).1
    · exact hz₀₁.1
    · exact hz₁₀.1
    · exact hk.elim (fun h => absurd (h 0) (by decide)) fun h => absurd (h 0) (by decide)
  have hc : ∀ k, IsHomInitial C ((SSet.const x : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C).app _ k) :=
    fun k => by rw [SSet.const_app_vertex]; exact hx.1
  have hpo' : IsInitialExtension squareSpan.ι (SSet.const x : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :=
    isInitialExtension_of_isStronglyInitial fun m k _ => isStronglyInitial_of_isHomInitial (hc _)
  obtain ⟨b, hb⟩ := exists_invertible_of_initial_values (squareSpan.ι ≫ z)
    (squareSpan.ι ≫ SSet.const x) hspan fun k => hc ((squareSpan.ι).app _ k)
  obtain ⟨I⟩ := hb
  obtain ⟨E, -, hE⟩ := IsInitialOver.exists_invertible_lift
    (isInitialExtension_squareSpan_of_isPushoutSquare z hpo) hpo'
    (b.ofEq (pre_app_homVertexEquiv _ _).symm (pre_app_homVertexEquiv _ _).symm) (I.ofEq rfl)
  obtain ⟨J⟩ := hE
  let ev := SSet.evalAt C (unitSquareVertex.{u} 1 1)
  let E' : Edge (z.app _ (unitSquareVertex 1 1)) x := (E.map ev).ofEq
    (evalAt_app_diagramVertex z _)
    ((evalAt_app_diagramVertex (SSet.const x) _).trans (SSet.const_app_vertex _ _))
  have : IsIso (Truncated.HomotopyCategory.homMk E'.toTruncated) :=
    isIso_homMk_of_invStruct ((J.map ev).ofEq rfl)
  exact isZeroVertex_of_iso (@asIso _ _ _ _ _ this).symm hx

end InfinityCat

end
