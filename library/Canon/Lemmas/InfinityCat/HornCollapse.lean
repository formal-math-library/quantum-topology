import Canon.InfinityCat.LocallyCoCartesianEdge

/-!
# A horn over the interval

The horn `Λ[2, 0]` collapses to the interval by sending its last two vertices to the end.  Its
first edge is the only edge over the interval itself with that start, up to the second one, and
is not locally coCartesian: there is no filler between them.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- The collapse of the horn onto the interval. -/
def hornCollapse : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  (SSet.horn 2 0).ι ≫ SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2))

/-- The interval as the first edge of the horn. -/
def hornFirstEdge : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u}) :=
  SSet.yonedaEquiv.symm (hornInitialEdge 0)

/-- Every edge is locally coCartesian for the identity. -/
theorem isLocallyCoCartesianEdge_id {S : SSet.{u}} (e : S _⦋1⦌) :
    IsLocallyCoCartesianEdge (𝟙 S) e := by
  let f := SSet.yonedaEquiv.symm ((𝟙 S : S ⟶ S).app _ e)
  intro n σ₀ τ h _
  refine ⟨τ ≫ pullback.lift f (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm), pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, ← reassoc_of% h]
    exact congrArg (σ₀ ≫ ·) (pullback.condition.symm.trans (Category.comp_id _))
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.comp_id, h]
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id]

/-- The first edge of the horn is not locally coCartesian for the collapse. -/
theorem not_isLocallyCoCartesianEdge_hornCollapse :
    ¬ IsLocallyCoCartesianEdge hornCollapse.{u}
      (hornFirstEdge.app _ (SSet.yonedaEquiv (𝟙 _))) := by
  intro h
  have hf : hornFirstEdge.app _ (SSet.yonedaEquiv (𝟙 _)) = hornInitialEdge.{u} 0 := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    exact Equiv.apply_symm_apply _ _
  rw [hf] at h
  have hone : SSet.yonedaEquiv.symm (hornCollapse.app _ (hornInitialEdge 0)) =
      𝟙 (Δ[1] : SSet.{u}) := by
    rw [Equiv.symm_apply_eq]
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    fin_cases i <;> rfl
  let s : (Λ[2, 0] : SSet.{u}) ⟶
      pullback hornCollapse (SSet.yonedaEquiv.symm (hornCollapse.app _ (hornInitialEdge 0))) :=
    pullback.lift (𝟙 _) hornCollapse (by rw [hone, Category.id_comp, Category.comp_id])
  obtain ⟨σ, h₁, -⟩ := h 0 s (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
    (pullback.lift_snd _ _ _) (by
      apply SSet.yonedaEquiv.symm.injective
      rw [edgeOverImage, Equiv.symm_apply_apply]
      refine pullback.hom_ext ?_ ?_
      · refine (congrArg (· ≫ _) (SSet.yonedaEquiv_symm_comp _ s).symm).trans ?_
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
        exact (Category.comp_id _).trans (pullback.lift_fst _ _ _).symm
      · refine (congrArg (· ≫ _) (SSet.yonedaEquiv_symm_comp _ s).symm).trans ?_
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
        exact (SSet.yonedaEquiv_symm_comp _ _).trans (hone.trans (pullback.lift_snd _ _ _).symm))
  have hι : (SSet.horn 2 0).ι ≫ σ ≫ pullback.fst _ _ ≫ (SSet.horn 2 0).ι =
      (SSet.horn 2 0).ι := by
    rw [reassoc_of% h₁, pullback.lift_fst_assoc, Category.id_comp]
  let T := SSet.yonedaEquiv (σ ≫ pullback.fst _ _)
  have hv : ∀ i : Fin 3, (SSet.stdSimplex.const 2 i (op ⦋0⦌)) ∈ (SSet.horn 2 0).obj _ := by
    intro i
    rw [SSet.mem_horn_iff]
    intro h
    have h' := Set.eq_univ_iff_forall.1 h
    have this : ∀ j : Fin 3, j = 0 ∨ j = i := fun j => by
      rcases h' j with ⟨x, hx⟩ | h
      · exact Or.inr hx.symm
      · exact Or.inl h
    clear h h'
    revert i
    decide
  have hT : ∀ i : Fin 3, T.1 i = i := fun i => by
    let g := σ ≫ pullback.fst _ _ ≫ (SSet.horn 2 0).ι
    have e₁ : g.app (op ⦋0⦌) (SSet.stdSimplex.const 2 i (op ⦋0⦌)) =
        SSet.stdSimplex.const 2 i (op ⦋0⦌) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) ⟨_, hv i⟩
    have e₂ := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
    exact congrArg (fun z : (Δ[2] : SSet.{u}) _⦋0⦌ => z 0) (e₂.symm.trans e₁)
  have hmem := T.2
  rw [SSet.mem_horn_iff] at hmem
  exact hmem (Set.eq_univ_iff_forall.2 fun i => Or.inl ⟨i, hT i⟩)

end InfinityCat

end
