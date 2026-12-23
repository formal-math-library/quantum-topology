import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DiscreteMapping
import Canon.Published3.SegalSpace.Core

/-!
# Chains of edges and arrows with an inverse on each side

The proofs on complete Segal spaces describe the invertible arrows by chains of two triangles that
share the arrow and have identities as their long edges.  Officially
(`Published3.SegalSpace.inverseData`) an arrow with inverses is a tetrahedron, whose first and last
triangle form such a chain.  In a Segal space with Kan fibrations as restriction maps the chain
determines the tetrahedron up to a contractible choice.

## Main definition

* `Published3.Links.InverseData.toChains`: the chain of an arrow with inverses.

## Main results

* `Published3.Links.InverseData.rlp_toChains`: a trivial fibration for fibrant Segal spaces.
* `Published3.Links.InverseData.toInverseData_comp_toChains`: the identities of objects.
* `Published3.Links.InverseData.isWeakEquivalence_toInverseData_iff`: completeness.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra Canon Canon.SimplicialSpace
open SSet.modelCategoryQuillen

universe u

noncomputable section

namespace Published3.Links.InverseData

open SegalSpace

variable (X : SimplicialSpace.{u})

/-- The edge of a tetrahedron between two vertices. -/
abbrev edge (i j : Fin 4) (h : i ≤ j) : X _⦋3⦌ ⟶ X _⦋1⦌ :=
  X.map (SimplexCategory.mkOfLe i j h).op

/-- In an arrow with inverses, the edge between the first and the third vertex is an identity. -/
theorem ι_edge₀₂ : (inverseData X).ι ≫ edge X 0 2 (by decide) =
    ((inverseData X).ι ≫ edge X 1 2 (by decide) ≫ X.face₁ 0) ≫ X.deg₀ :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun H => H.2.1

/-- In an arrow with inverses, the edge between the second and the last vertex is an identity. -/
theorem ι_edge₁₃ : (inverseData X).ι ≫ edge X 1 3 (by decide) =
    ((inverseData X).ι ≫ edge X 1 2 (by decide) ≫ X.face₁ 1) ≫ X.deg₀ :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun H => H.2.2

/-- The edges of the first and of the last triangle of a tetrahedron. -/
theorem face₃_face₂ : X.face₃ 3 ≫ X.face₂ 1 = edge X 0 2 (by decide) ∧
    X.face₃ 0 ≫ X.face₂ 1 = edge X 1 3 (by decide) ∧
    X.face₃ 3 ≫ X.face₂ 0 = edge X 1 2 (by decide) ∧
    X.face₃ 0 ≫ X.face₂ 2 = edge X 1 2 (by decide) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine (X.map_comp _ _).symm.trans (congrArg (fun f => X.map (Quiver.Hom.op f)) ?_)
    ext i
    fin_cases i <;> rfl

/-- The first and the last triangle of an arrow with inverses form a chain. -/
def toChains : (inverseData X : SSet.{u}) ⟶ X.invertibleChains :=
  pullback.lift
    (pullback.lift ((inverseData X).ι ≫ X.face₃ 3)
      ((inverseData X).ι ≫ edge X 1 2 (by decide) ≫ X.face₁ 0)
      (by rw [Category.assoc, (face₃_face₂ X).1, ι_edge₀₂]))
    (pullback.lift ((inverseData X).ι ≫ X.face₃ 0)
      ((inverseData X).ι ≫ edge X 1 2 (by decide) ≫ X.face₁ 1)
      (by rw [Category.assoc, (face₃_face₂ X).2.1, ι_edge₁₃]))
    (by
      rw [retractionInverse, retractionEdge, pullback.lift_fst_assoc, pullback.lift_fst_assoc,
        Category.assoc, Category.assoc, (face₃_face₂ X).2.2.1, (face₃_face₂ X).2.2.2])

/-- The edge that the two triangles of the chain share is the arrow. -/
theorem toChains_comp_retractionInverse :
    toChains X ≫ pullback.fst _ _ ≫ X.retractionInverse =
      (inverseData X).ι ≫ edge X 1 2 (by decide) := by
  rw [toChains, pullback.lift_fst_assoc, retractionInverse, pullback.lift_fst_assoc, Category.assoc,
    (face₃_face₂ X).2.2.1]

/-- **The degenerate chain of an object** is that of its identity with itself as inverses. -/
theorem toInverseData_comp_toChains :
    toInverseData X ≫ toChains X = X.toInvertibleChains := by
  have hι : toInverseData X ≫ (inverseData X).ι =
      X.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op := rfl
  have key : ∀ {a : SimplexCategory} (f g : a ⟶ ⦋0⦌), X.map f.op = X.map g.op := fun f g =>
    congrArg (fun t => X.map (Quiver.Hom.op t)) (Subsingleton.elim f g)
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_) <;>
    simp only [toChains, toInvertibleChains, toRetractions, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, reassoc_of% hι]
  · exact (X.map_comp _ _).symm.trans ((key _ _).trans (X.map_comp _ _))
  · exact (congrArg (_ ≫ ·) (X.map_comp _ _).symm).trans ((X.map_comp _ _).symm.trans
      ((key _ (𝟙 ⦋0⦌)).trans (X.map_id _)))
  · exact (X.map_comp _ _).symm.trans ((key _ _).trans (X.map_comp _ _))
  · exact (congrArg (_ ≫ ·) (X.map_comp _ _).symm).trans ((X.map_comp _ _).symm.trans
      ((key _ (𝟙 ⦋0⦌)).trans (X.map_id _)))

variable {X}

/-- The first and the last triangle of a tetrahedron of a fibrant Segal space determine it up to a
contractible choice. -/
theorem rlp_triangles (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.lift (X.face₃ 3) (X.face₃ 0)
      ((face₃_face₂ X).2.2.1.trans (face₃_face₂ X).2.2.2.symm)) := by
  have hfib := hF.fibration_pairMap (X := X) (u := SimplexCategory.δ (3 : Fin 4))
    (v := SimplexCategory.δ (0 : Fin 4)) (a := SimplexCategory.δ (0 : Fin 3))
    (b := SimplexCategory.δ (2 : Fin 3))
    (SimplexCategory.δ_comp_δ (i := (0 : Fin 3)) (j := 2) (by decide)) (by decide)
  have hlast : X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2)).op = X.face₂ 0 ≫ X.face₁ 0 :=
    (congrArg (fun f => X.map (Quiver.Hom.op f)) (by ext i; fin_cases i; rfl)).trans
      (X.map_comp _ _)
  have hfirst : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = X.face₁ 1 :=
    congrArg (fun f => X.map (Quiver.Hom.op f)) (by ext i; fin_cases i; rfl)
  -- the two triangles project onto the spine by a trivial fibration
  let ρ : pullback (X.face₂ 0) (X.face₂ 2) ⟶
      pullback (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2)).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ X.face₂ 0) (by
      rw [hlast, hfirst, pullback.condition_assoc, Category.assoc, δ_two_δ_zero])
  have hρ : (MorphismProperty.monomorphisms SSet.{u}).rlp ρ := by
    intro A B i hi
    refine ⟨fun {s t} w => ?_⟩
    have w₁ := w.w =≫ pullback.fst _ _
    have w₂ := w.w =≫ pullback.snd _ _
    simp only [ρ, Category.assoc, pullback.lift_fst, pullback.lift_snd] at w₁ w₂
    have e : (t ≫ pullback.fst _ _ ≫ X.face₂ 0) ≫ X.face₁ 0 =
        (t ≫ pullback.snd _ _) ≫ X.face₁ 1 := by
      rw [Category.assoc, Category.assoc, Category.assoc]
      exact (congrArg (fun f => t ≫ pullback.fst _ _ ≫ f) hlast.symm).trans
        ((t ≫= pullback.condition).trans (congrArg (fun f => t ≫ pullback.snd _ _ ≫ f) hfirst))
    obtain ⟨y, hy, hy₂, hy₀⟩ := exists_lift_pullback (hF.isStrictSegal hX).triangle hi
      (u := s ≫ pullback.snd _ _) (a := t ≫ pullback.fst _ _ ≫ X.face₂ 0)
      (b := t ≫ pullback.snd _ _) e
      (by rw [Category.assoc, ← pullback.condition, reassoc_of% w₁]) (by rw [Category.assoc, w₂])
    exact CommSq.HasLift.mk' ⟨pullback.lift (t ≫ pullback.fst _ _) y
      (by rw [Category.assoc, hy₂]), pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, w₁])
        (by rw [Category.assoc, pullback.lift_snd, hy]), pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst])
        (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hy₀])⟩
  let τ := pullback.lift (X.face₃ 3) (X.face₃ 0)
    ((face₃_face₂ X).2.2.1.trans (face₃_face₂ X).2.2.2.symm)
  have hτ : τ ≫ ρ = spineMap X 2 1 := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)))
      exact congrArg (fun f => X.map (Quiver.Hom.op f)) (by ext i; fin_cases i <;> rfl)
    · refine (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)))
      exact (X.map_comp _ _).symm.trans
        (congrArg (fun f => X.map (Quiver.Hom.op f)) (by ext i; fin_cases i <;> rfl))
  have hw : Canon.IsWeakEquivalence τ :=
    (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_rlp hρ)).1
      (hτ ▸ IsWeakEquivalence.of_rlp ((hF.isHomotopyPullback_iff hX.isKan 2 1).1 (hX.segal 2 1)))
  have : Fibration τ := hfib
  have : SSet.KanComplex (pullback (X.face₂ 0) (X.face₂ 2)) := by
    have : Fibration (X.face₂ 0) := hF.fibration_map (SimplexCategory.δ 0)
    have := hX.isKan (op ⦋2⦌)
    have := fibration_pullback_snd (X.face₂ 0) (X.face₂ 2)
    exact isFibrant_of_fibration (pullback.snd (X.face₂ 0) (X.face₂ 2))
  exact hw.rlp_of_fibration

/-- **Chains of edges are arrows with an inverse on each side**: for a fibrant Segal space the map
that takes the chain of an arrow with inverses is a trivial fibration. -/
theorem rlp_toChains (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toChains X) := by
  intro A B i hi
  refine ⟨fun {s t} w => ?_⟩
  have w₁ := (w.w =≫ pullback.fst _ _) =≫ pullback.fst _ _
  have w₂ := (w.w =≫ pullback.snd _ _) =≫ pullback.fst _ _
  simp only [toChains, Category.assoc, pullback.lift_fst, pullback.lift_snd] at w₁ w₂
  obtain ⟨l, hl, hl₃, hl₀⟩ := exists_lift_pullback (rlp_triangles hF hX) hi
    (u := s ≫ (inverseData X).ι) (a := t ≫ pullback.fst _ _ ≫ pullback.fst _ _)
    (b := t ≫ pullback.snd _ _ ≫ pullback.fst _ _)
    (by
      have h := t ≫= (pullback.condition (f := X.retractionInverse) (g := X.retractionEdge))
      simpa only [Category.assoc] using h)
    (by rw [Category.assoc, w₁]) (by rw [Category.assoc, w₂])
  -- the vertices at which the edges are identities
  have h₂ : edge X 0 2 (by decide) ≫ X.face₁ 0 = edge X 1 2 (by decide) ≫ X.face₁ 0 :=
    (X.map_comp _ _).symm.trans ((congrArg (fun f => X.map (Quiver.Hom.op f))
      (by ext i; fin_cases i; rfl)).trans (X.map_comp _ _))
  have h₁ : edge X 1 3 (by decide) ≫ X.face₁ 1 = edge X 1 2 (by decide) ≫ X.face₁ 1 :=
    (X.map_comp _ _).symm.trans ((congrArg (fun f => X.map (Quiver.Hom.op f))
      (by ext i; fin_cases i; rfl)).trans (X.map_comp _ _))
  have e₂ : l ≫ edge X 0 2 (by decide) = (t ≫ pullback.fst _ _ ≫ pullback.snd _ _) ≫ X.deg₀ := by
    rw [← (face₃_face₂ X).1, reassoc_of% hl₃, pullback.condition]
    simp only [Category.assoc]
  have e₁ : l ≫ edge X 1 3 (by decide) = (t ≫ pullback.snd _ _ ≫ pullback.snd _ _) ≫ X.deg₀ := by
    rw [← (face₃_face₂ X).2.1, reassoc_of% hl₀, pullback.condition]
    simp only [Category.assoc]
  have v₂ : l ≫ edge X 1 2 (by decide) ≫ X.face₁ 0 = t ≫ pullback.fst _ _ ≫ pullback.snd _ _ := by
    rw [← h₂, reassoc_of% e₂, σ_δ_zero, Category.comp_id]
  have v₁ : l ≫ edge X 1 2 (by decide) ≫ X.face₁ 1 = t ≫ pullback.snd _ _ ≫ pullback.snd _ _ := by
    rw [← h₁, reassoc_of% e₁, σ_δ_one, Category.comp_id]
  let l' : B ⟶ (inverseData X : SSet.{u}) := SSet.Subcomplex.lift l (by
    rintro m _ ⟨x, rfl⟩
    exact ⟨congrArg (fun α => α.app m x) (e₂.trans (v₂ =≫ X.deg₀).symm),
      congrArg (fun α => α.app m x) (e₁.trans (v₁ =≫ X.deg₀).symm)⟩)
  have hl' : l' ≫ (inverseData X).ι = l := rfl
  refine CommSq.HasLift.mk' ⟨l', ?_, ?_⟩
  · rw [← cancel_mono (inverseData X).ι, Category.assoc, hl', hl]
  · refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_) <;>
      simp only [toChains, Category.assoc, pullback.lift_fst, pullback.lift_snd, reassoc_of% hl',
        hl₃, hl₀, v₁, v₂]

/-- **Completeness.** A fibrant Segal space is complete exactly when the map from its objects to the
arrows with an inverse on each side is a weak equivalence. -/
theorem isWeakEquivalence_toInverseData_iff (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace) :
    Canon.IsWeakEquivalence (toInverseData X) ↔ Canon.IsWeakEquivalence X.toInvertibleEdges := by
  rw [(hF.isStrictSegal hX).isWeakEquivalence_toInvertibleEdges_iff, ← toInverseData_comp_toChains,
    IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_rlp (rlp_toChains hF hX))]

end Published3.Links.InverseData
