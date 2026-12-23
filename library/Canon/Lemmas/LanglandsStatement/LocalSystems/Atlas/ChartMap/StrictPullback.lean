import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeLift
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Compatible pairs of points in pullbacks of Kan fibrations

For a map of cospans of Kan complexes by weak equivalences whose first legs are fibrations, a
compatible pair of vertices of the target is joined by compatible edges to the image of one of the
source, and compatible pairs of the source whose images are joined by compatible edges are so
themselves.  Along a fibration a composite edge of the base lifts when the two sides do.

## Main results

* `SSet.exists_compatible_preimage`
* `SSet.exists_compatible_edges_of_image`
* `SSet.exists_edge_over_compStruct`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace SSet

variable {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- A compatible pair of simplices is one of the pullback. -/
theorem exists_simplex_pullback {n : ℕ} {x : X _⦋n⦌} {y : Y _⦋n⦌}
    (h : f.app _ x = g.app _ y) :
    ∃ w : (pullback f g) _⦋n⦌, (pullback.fst f g).app _ w = x ∧ (pullback.snd f g).app _ w = y := by
  have sq : yonedaEquiv.symm x ≫ f = yonedaEquiv.symm y ≫ g :=
    yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h])
  refine ⟨yonedaEquiv (pullback.lift _ _ sq), ?_, ?_⟩
  · rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- The components of a simplex of a pullback are compatible. -/
theorem pullback_condition_apply {n : ℕ} (w : (pullback f g) _⦋n⦌) :
    f.app _ ((pullback.fst f g).app _ w) = g.app _ ((pullback.snd f g).app _ w) :=
  congrArg (fun m : pullback f g ⟶ Z => m.app _ w) pullback.condition

/-- Simplices of a pullback are determined by their components. -/
theorem pullback_simplex_ext {n : ℕ} {w w' : (pullback f g) _⦋n⦌}
    (h₁ : (pullback.fst f g).app _ w = (pullback.fst f g).app _ w')
    (h₂ : (pullback.snd f g).app _ w = (pullback.snd f g).app _ w') : w = w' := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;> apply yonedaEquiv.injective
  · rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₁]
  · rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₂]

section Invariance

variable {X' Y' Z' : SSet.{u}} [KanComplex X] [KanComplex Y] [KanComplex Z]
  [KanComplex X'] [KanComplex Y'] [KanComplex Z'] {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
  [Fibration f] [Fibration f'] {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'}

omit [KanComplex X] [KanComplex Z] in
/-- A pullback of a fibration of Kan complexes is a Kan complex. -/
theorem kanComplex_pullback : KanComplex (pullback f g) :=
  have : Fibration (pullback.snd f g) :=
    HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback f g)
  CobordismProgram.kanComplex_of_fibration (pullback.snd f g)

/-- **A compatible pair is joined to the image of one.** -/
theorem exists_compatible_preimage (hα : HigherCat.IsWeakEquivalence α)
    (hβ : HigherCat.IsWeakEquivalence β) (hγ : HigherCat.IsWeakEquivalence γ)
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') {a' : X' _⦋0⦌} {b' : Y' _⦋0⦌}
    (h : f'.app _ a' = g'.app _ b') :
    ∃ (a : X _⦋0⦌) (b : Y _⦋0⦌) (ea : Edge (α.app _ a) a') (eb : Edge (β.app _ b) b'),
      f.app _ a = g.app _ b ∧ f'.app _ ea.edge = g'.app _ eb.edge := by
  have := kanComplex_pullback (f := f') (g := g')
  obtain ⟨w', hw₁, hw₂⟩ := exists_simplex_pullback h
  obtain ⟨c, hc⟩ := (Export.isWeakEquivalence_pullback_map hα hβ hγ hf hg).bijective_mapπ₀.2
    (π₀.mk w')
  obtain ⟨w, rfl⟩ := π₀.mk_surjective c
  rw [mapπ₀_mk] at hc
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ hc
  have e₁ : (pullback.fst f' g').app _ ((pullback.map f g f' g' α β γ hf hg).app _ w) =
      α.app _ ((pullback.fst f g).app _ w) :=
    congrArg (fun m : pullback f g ⟶ X' => m.app _ w) (pullback.lift_fst _ _ _)
  have e₂ : (pullback.snd f' g').app _ ((pullback.map f g f' g' α β γ hf hg).app _ w) =
      β.app _ ((pullback.snd f g).app _ w) :=
    congrArg (fun m : pullback f g ⟶ Y' => m.app _ w) (pullback.lift_snd _ _ _)
  exact ⟨_, _, (e.map (pullback.fst f' g')).ofEq e₁ hw₁, (e.map (pullback.snd f' g')).ofEq e₂ hw₂,
    pullback_condition_apply w, pullback_condition_apply e.edge⟩

/-- **Compatible pairs joined in the image are joined.** -/
theorem exists_compatible_edges_of_image (hα : HigherCat.IsWeakEquivalence α)
    (hβ : HigherCat.IsWeakEquivalence β) (hγ : HigherCat.IsWeakEquivalence γ)
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') {a c : X _⦋0⦌} {b d : Y _⦋0⦌}
    (hab : f.app _ a = g.app _ b) (hcd : f.app _ c = g.app _ d)
    {a' : X' _⦋0⦌} {b' : Y' _⦋0⦌} (ea : Edge (α.app _ a) a') (eb : Edge (β.app _ b) b')
    (h : f'.app _ ea.edge = g'.app _ eb.edge)
    (ec : Edge (α.app _ c) a') (ed : Edge (β.app _ d) b')
    (h' : f'.app _ ec.edge = g'.app _ ed.edge) :
    ∃ (e₁ : Edge a c) (e₂ : Edge b d), f.app _ e₁.edge = g.app _ e₂.edge := by
  have := kanComplex_pullback (f := f) (g := g)
  obtain ⟨w, hw₁, hw₂⟩ := exists_simplex_pullback hab
  obtain ⟨v, hv₁, hv₂⟩ := exists_simplex_pullback hcd
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_simplex_pullback h
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_simplex_pullback h'
  let ω := pullback.map f g f' g' α β γ hf hg
  have hω : ∀ z : (pullback f g) _⦋0⦌, (pullback.fst f' g').app _ (ω.app _ z) =
        α.app _ ((pullback.fst f g).app _ z) ∧
      (pullback.snd f' g').app _ (ω.app _ z) = β.app _ ((pullback.snd f g).app _ z) := fun z =>
    ⟨congrArg (fun m : pullback f g ⟶ X' => m.app _ z) (pullback.lift_fst _ _ _),
      congrArg (fun m : pullback f g ⟶ Y' => m.app _ z) (pullback.lift_snd _ _ _)⟩
  have hsrc : ω.app _ w = (pullback f' g').δ 1 σ :=
    pullback_simplex_ext
      (by rw [(hω w).1, δ_naturality_apply, hσ₁, ea.src_eq, hw₁])
      (by rw [(hω w).2, δ_naturality_apply, hσ₂, eb.src_eq, hw₂])
  have hsrc' : ω.app _ v = (pullback f' g').δ 1 τ :=
    pullback_simplex_ext
      (by rw [(hω v).1, δ_naturality_apply, hτ₁, ec.src_eq, hv₁])
      (by rw [(hω v).2, δ_naturality_apply, hτ₂, ed.src_eq, hv₂])
  have htgt : (pullback f' g').δ 0 σ = (pullback f' g').δ 0 τ :=
    pullback_simplex_ext
      (by rw [δ_naturality_apply, δ_naturality_apply, hσ₁, hτ₁, ea.tgt_eq, ec.tgt_eq])
      (by rw [δ_naturality_apply, δ_naturality_apply, hσ₂, hτ₂, eb.tgt_eq, ed.tgt_eq])
  have hπ : π₀.mk (ω.app _ w) = π₀.mk (ω.app _ v) :=
    (π₀.sound (Edge.mk σ hsrc.symm rfl)).trans (π₀.sound (Edge.mk τ hsrc'.symm htgt.symm)).symm
  rw [← mapπ₀_mk, ← mapπ₀_mk] at hπ
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _
    ((Export.isWeakEquivalence_pullback_map hα hβ hγ hf hg).bijective_mapπ₀.1 hπ)
  exact ⟨(e.map (pullback.fst f g)).ofEq hw₁ hv₁, (e.map (pullback.snd f g)).ofEq hw₂ hv₂,
    pullback_condition_apply e.edge⟩

end Invariance

/-- **A composite of the images of two edges lifts to an edge.** -/
theorem exists_edge_over_compStruct (p : X ⟶ Z) [Fibration p] {x₀ x₁ x₂ : X _⦋0⦌}
    (e₁ : Edge x₀ x₁) (e₂ : Edge x₁ x₂) {h : Edge (p.app _ x₀) (p.app _ x₂)}
    (σ : Edge.CompStruct (e₁.map p) (e₂.map p) h) :
    ∃ e : Edge x₀ x₂, p.app _ e.edge = h.edge := by
  obtain ⟨φ, hφ, hφp⟩ := SSet.horn.IsCompatible.exists_lift (n := 1) (i := (1 : Fin 3))
    (f := fun j _ => yonedaEquiv.symm (![e₂.edge, e₂.edge, e₁.edge] j))
    (fun j k hj hk hjk => by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk
      exact congrArg yonedaEquiv.symm (e₂.src_eq.trans e₁.tgt_eq.symm))
    p (yonedaEquiv.symm σ.simplex) fun j hj => by
      rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm]
      refine congrArg yonedaEquiv.symm ?_
      fin_cases j
      · exact σ.d₀.symm
      · exact absurd rfl hj
      · exact σ.d₂.symm
  have hσ : ∀ j, j ≠ 1 → X.δ j (yonedaEquiv φ) = ![e₂.edge, e₂.edge, e₁.edge] j := fun j hj => by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hφ j hj, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (X.δ 1 (yonedaEquiv φ)) ?_ ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := 1) (j := 1) le_rfl _).symm.trans
      ((congrArg (X.δ 1) (hσ 2 (by decide))).trans e₁.src_eq)
  · exact (δ_comp_δ_apply (i := 0) (j := 0) le_rfl _).trans
      ((congrArg (X.δ 0) (hσ 0 (by decide))).trans e₂.tgt_eq)
  · refine (δ_naturality_apply p 1 (yonedaEquiv φ)).trans ((congrArg (Z.δ 1) ?_).trans σ.d₁)
    exact (yonedaEquiv_comp _ _).symm.trans
      ((congrArg yonedaEquiv hφp).trans (Equiv.apply_symm_apply _ _))

/-- An edge lifts along a fibration from its start. -/
theorem exists_edge_over (p : X ⟶ Z) [Fibration p] (x : X _⦋0⦌) {z : Z _⦋0⦌}
    (h : Edge (p.app _ x) z) :
    ∃ (x' : X _⦋0⦌) (e : Edge x x'), p.app _ x' = z ∧ p.app _ e.edge = h.edge := by
  obtain ⟨a, ha, hp⟩ := FusionFieldTheory.exists_edge_lift p h.edge x h.src_eq.symm
  exact ⟨_, Edge.mk a ha rfl,
    (δ_naturality_apply p 0 a).trans ((congrArg (Z.δ 0) hp).trans h.tgt_eq), hp⟩

end SSet

end
