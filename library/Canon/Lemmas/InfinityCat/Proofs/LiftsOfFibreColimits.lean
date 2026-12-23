import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.ElementsSymmetry
import Canon.Lemmas.InfinityCat.KanExtension.Decompose
import Canon.Lemmas.InfinityCat.Proofs.ColimitFibreTransport
import Canon.Lemmas.InfinityCat.Proofs.LiftsOfColimits
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# CoCartesian arrows out of colimits in fibres

Let `r : X ⟶ S` be an inner fibration over a quasicategory, and let the diagrams of a shape in its
fibres have colimit cones over `r`.  If coCartesian arrows over `a` start at the values of a diagram
in a fibre, then one starts at the vertex of each of its colimit cocones in the fibre: this holds at
the apex of a colimit cone over `r`, and the vertices of two colimit cocones are equivalent.

## Main results

* `InfinityCat.exists_isCoCartesianEdge_of_isInvertibleEdge`
* `InfinityCat.IsColimitCocone.exists_isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory
open InfinityCat.NerveCone

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}} {r : X ⟶ S} [InnerFibration r] [Quasicategory S] {a : S _⦋1⦌}

/-- **CoCartesian arrows start at equivalent objects** of a fibre together. -/
theorem exists_isCoCartesianEdge_of_isInvertibleEdge
    {x y : (fibre r (S.δ 1 a) : SSet.{u}) _⦋0⦌} (e : Edge x y) (he : IsInvertibleEdge e)
    (hy : ∃ f : X _⦋1⦌, X.δ 1 f = y.1 ∧ r.app _ f = a ∧ IsCoCartesianEdge r f) :
    ∃ f : X _⦋1⦌, X.δ 1 f = x.1 ∧ r.app _ f = a ∧ IsCoCartesianEdge r f := by
  obtain ⟨f, hf₁, hfa, hf⟩ := hy
  have hr : InnerFibration r := inferInstance
  obtain ⟨I⟩ := he.nonempty_invStruct
  let ε := e.map (fibre r (S.δ 1 a)).ι
  have hε : IsCoCartesianEdge r ε.edge := isCoCartesianEdge_of_isInvertibleEdge hr ε
    ⟨(I.map (fibre r (S.δ 1 a)).ι).ofEq rfl⟩
  obtain ⟨σ, h₂, h₀, hσ⟩ := exists_two_simplex_of_innerFibration hr ε.edge f
    (ε.tgt_eq.trans hf₁.symm) (S.σ 0 a)
    ((δ_comp_σ_of_gt'_apply (S := S) (i := 2) (j := 0) (by decide) a).trans
      ((congrArg (fun φ : (fibre r (S.δ 1 a) : SSet.{u}) ⟶ S ↦ φ.app _ e.edge)
        (fibre_ι_comp r (S.δ 1 a))).trans (const_app_one _ _)).symm)
    ((δ_comp_σ_self_apply (S := S) 0 a).trans hfa.symm)
  refine ⟨X.δ 1 σ, ?_, ?_, IsCoCartesianEdge.long_of_triangle hr σ (h₂ ▸ hε) (h₀ ▸ hf)⟩
  · exact (δ_comp_δ_self_apply (i := 1) σ).trans ((congrArg (X.δ 1) h₂).trans ε.src_eq)
  · exact (δ_naturality_apply r 1 σ).trans ((congrArg (S.δ 1) hσ).trans
      (δ_comp_σ_succ_apply (S := S) 0 a))

variable {K : Type u} [Category.{0} K]

/-- **CoCartesian arrows start at colimits in a fibre** if they start at the values of the diagram,
and diagrams in the fibres have colimit cones over the base. -/
theorem IsColimitCocone.exists_isCoCartesianEdge
    (hcol : ∀ (s : S _⦋0⦌) (E : nerve K ⟶ (fibre r s : SSet.{u})),
      ∃ F : nerve (Join K (Fin 1)) ⟶ (fibre r s : SSet.{u}),
        nerveMap (Join.inclLeft K (Fin 1)) ≫ F = E ∧ IsColimitOver r (F ≫ (fibre r s).ι))
    {c : nerve K ⊗ Δ[1] ⟶ (fibre r (S.δ 1 a) : SSet.{u})}
    {y : (fibre r (S.δ 1 a) : SSet.{u}) _⦋0⦌} (hc : IsColimitCocone c y)
    (hlift : ∀ k : (nerve K) _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = ((ι₀ ≫ c).app _ k).1 ∧
      r.app _ e = a ∧ IsCoCartesianEdge r e) :
    ∃ e : X _⦋1⦌, X.δ 1 e = y.1 ∧ r.app _ e = a ∧ IsCoCartesianEdge r e := by
  obtain ⟨F, hF, hFc⟩ := hcol _ (ι₀ ≫ c)
  have hF' := (isColimitOver_of_comp_ι hFc terminalIsTerminal
    (terminal.from _)).isColimitCocone_cylinder ⟨c, y, hF.symm, hc⟩
  obtain ⟨e, he⟩ := hc.exists_isInvertibleEdge hF' (hF.symm.trans
    ((congrArg (· ≫ F) ι₀_cylinder).symm.trans (Category.assoc _ _ _)))
  refine exists_isCoCartesianEdge_of_isInvertibleEdge e he
    (hFc.exists_isCoCartesianEdge (a := a) ?_ (fun k ↦ ?_) fun E hE ↦ ?_)
  · rw [Category.assoc, fibre_ι_comp]
    rfl
  · obtain ⟨f, hf, h⟩ := hlift k
    exact ⟨f, hf.trans (congrArg (fun φ : nerve K ⟶ (fibre r (S.δ 1 a) : SSet.{u}) ↦
      (φ.app _ k).1) hF).symm, h⟩
  · obtain ⟨F', hF', hF'c⟩ := hcol _ (Subcomplex.lift E (range_le_fibre r _ E hE))
    refine ⟨F' ≫ (fibre r _).ι, ?_, ?_, hF'c⟩
    · rw [← Category.assoc, hF', Subcomplex.lift_ι]
    · rw [Category.assoc, fibre_ι_comp]
      rfl

end InfinityCat
