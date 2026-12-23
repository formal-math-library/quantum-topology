/-
The entry of a stage as a sum over junctions of local models.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.LocalModel
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageEntry
import Canon.Lemmas.LatticeConjectures.CraneYetter.SymbolTrace
import Canon.Lemmas.LatticeConjectures.Modular.RingKill

/-!
# A stage as a sum over junctions

At a vertex `v` each edge carries a loop and each triangle a junction of the loops of its two
edges at `v` with its label at the top into its label at the bottom. A tetrahedron at `v` has the
quantum trace of the local model of the place of `v`, with its coupon at the top inside, closed by
the reversed coupon at the bottom; the conjugate at a negative tetrahedron. For the two middle
places the model carries the inverse spin of the middle strand. The entries of the stage and those
of the plaquettes of the edges at `v` are both this sum, up to their scales.

## Main definitions

* `LatticeConjectures.splitIndex`: the indices of a split coupon.
* `LatticeConjectures.StageJunctions`: the junctions over the triangles at a vertex.
* `LatticeConjectures.modelTrace₀`, `modelTrace₁`, `modelTrace₂`, `modelTrace₃`: the traces of
  the local models on labels.
* `LatticeConjectures.stageModel`: the sum over loops and junctions of their products.
-/

open CategoryTheory MonoidalCategory FusionTheory PreAbstractSimplicialComplex TriangulationB
  CraneYetter

universe u w

namespace LatticeConjectures

open Modular LocalModel Skein.Splittings

noncomputable section

attribute [local instance] labelPairing labelPairingReverse

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

section Labels

variable (x y z : M) {a₃ a₁ a₂ a₀ c₃ c₁ c₂ c₀ : M}
  (u : simpleObj T a₃ ⊗ simpleObj T a₁ ⟶ simpleObj T a₂ ⊗ simpleObj T a₀)

/-- The lift of the first vertex of a tetrahedron; `x`, `y`, `z` are the loops of the edges to
the second, third and fourth. -/
def modelTrace₀
    (f₃ : simpleObj T c₃ ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₃)
    (f₁ : simpleObj T c₁ ⟶ (simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₁)
    (g₂ : (simpleObj T (T.dual x) ⊗ simpleObj T z) ⊗ simpleObj T a₂ ⟶ simpleObj T c₂)
    (h : simpleObj T c₂ ⊗ simpleObj T a₀ ⟶ simpleObj T c₃ ⊗ simpleObj T c₁) : ℂ :=
  letI := B.braidedCategory
  qtrace ((f₃ ⊗ₘ f₁) ≫ fuseThreeArc _ _ _ _ ≫
    (simpleObj T (T.dual x) ⊗ simpleObj T z) ◁ u ≫ keepLeft _ _ _ ≫
      (g₂ ⊗ₘ (λ_ (simpleObj T a₀)).hom) ≫ h)

/-- The lift of the second vertex; `x`, `y`, `z` are the loops of the edges to the first, third
and fourth. -/
def modelTrace₁
    (f₃ : simpleObj T c₃ ⟶ (simpleObj T x ⊗ simpleObj T (T.dual y)) ⊗ simpleObj T a₃)
    (g₂ : (simpleObj T x ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₂ ⟶ simpleObj T c₂)
    (g₀ : (simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₀ ⟶ simpleObj T c₀)
    (h : simpleObj T c₂ ⊗ simpleObj T c₀ ⟶ simpleObj T c₃ ⊗ simpleObj T a₁) : ℂ :=
  letI := B.braidedCategory
  (T.topologicalSpin B y)⁻¹ * qtrace ((f₃ ⊗ₘ (λ_ (simpleObj T a₁)).inv) ≫
    fuseCornerOne _ _ _ _ ≫ (simpleObj T x ⊗ simpleObj T (T.dual y)) ◁ u ≫ cornerPair _ _ _ _ ≫
      (g₂ ⊗ₘ g₀) ≫ h)

/-- The lift of the third vertex; `x`, `y`, `z` are the loops of the edges to the first, second
and fourth. -/
def modelTrace₂
    (f₃ : simpleObj T c₃ ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₃)
    (f₁ : simpleObj T c₁ ⟶ (simpleObj T x ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₁)
    (g₀ : (simpleObj T y ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₀ ⟶ simpleObj T c₀)
    (h : simpleObj T a₂ ⊗ simpleObj T c₀ ⟶ simpleObj T c₃ ⊗ simpleObj T c₁) : ℂ :=
  letI := B.braidedCategory
  (T.topologicalSpin B y)⁻¹ * qtrace ((f₃ ⊗ₘ f₁) ≫ fuseCornerCross _ _ _ _ ≫
    (simpleObj T (T.dual z) ⊗ simpleObj T y) ◁ u ≫ cornerTwo _ _ _ _ ≫
      ((λ_ (simpleObj T a₂)).hom ⊗ₘ g₀) ≫ h)

/-- The lift of the last vertex; `x`, `y`, `z` are the loops of the edges to the first, second
and third. -/
def modelTrace₃
    (f₁ : simpleObj T c₁ ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T z) ⊗ simpleObj T a₁)
    (g₂ : (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₂ ⟶ simpleObj T c₂)
    (g₀ : (simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₀ ⟶ simpleObj T c₀)
    (h : simpleObj T c₂ ⊗ simpleObj T c₀ ⟶ simpleObj T a₃ ⊗ simpleObj T c₁) : ℂ :=
  letI := B.braidedCategory
  qtrace (((λ_ (simpleObj T a₃)).inv ⊗ₘ f₁) ≫ fuseRight _ _ _ ≫
    (simpleObj T (T.dual x) ⊗ simpleObj T z) ◁ u ≫ threeArc _ _ _ _ ≫ (g₂ ⊗ₘ g₀) ≫ h)

end Labels

/-- The indices of a coupon split by an inner edge. -/
abbrev splitIndex (T : FusionTheory M) (a b c d : M) : Type u := Σ m : M, T.V a b m × T.V c d m

variable {X : Type w} [TopologicalSpace X] {τ : TriangulationB X} (v : Fin τ.numVertices)

/-- The junctions over the triangles at `v`, by the place of `v` in the triangle: the strands of
the two edges at `v` beside the label at the top, into the label at the bottom. -/
abbrev StageJunctions (γ β : CraneYetter.State τ (splitIndex T))
    (j : EdgeAt v → M) : Type _ :=
  (∀ t : {t : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.1 = v},
      ((simpleObj T (T.dual (j ⟨t.1.edge2, Or.inl t.2⟩)) ⊗
        simpleObj T (j ⟨t.1.edge1, Or.inl t.2⟩)) ⊗ simpleObj T (γ.1 t.1)).carrier (β.1 t.1)) ×
    (∀ t : {t : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.2.1 = v},
      ((simpleObj T (j ⟨t.1.edge2, Or.inr t.2⟩) ⊗
        simpleObj T (T.dual (j ⟨t.1.edge0, Or.inl t.2⟩))) ⊗
          simpleObj T (γ.1 t.1)).carrier (β.1 t.1)) ×
    (∀ t : {t : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.2.2 = v},
      ((simpleObj T (T.dual (j ⟨t.1.edge1, Or.inr t.2⟩)) ⊗
        simpleObj T (j ⟨t.1.edge0, Or.inr t.2⟩)) ⊗ simpleObj T (γ.1 t.1)).carrier (β.1 t.1))

variable (o : τ.Orientation 3) {v}
  {γ β : CraneYetter.State τ (splitIndex T)} {j : EdgeAt v → M}

open Classical in
/-- A number at a positive tetrahedron, its conjugate at a negative one, over the dimension of the
middle label at the bottom. -/
def orientedValue (β : CraneYetter.State τ (splitIndex T))
    (σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (z : ℂ) : ℂ :=
  (T.qdim (β.2 σ).1 : ℂ)⁻¹ * if o.sign (τ.ordTetrahedronEquiv σ) = 1 then z else star z

/-- The model over a tetrahedron whose lowest vertex is `v`. -/
def firstStageModel (h : AgreeOff v γ β) (J : StageJunctions v γ β j)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.1 = v}) : ℂ :=
  orientedValue o β σ.1 <| modelTrace₀ B (j ⟨σ.1.face3.edge2, Or.inl σ.2⟩)
    (j ⟨σ.1.face3.edge1, Or.inl σ.2⟩) (j ⟨σ.1.face1.edge1, Or.inl σ.2⟩) (theoryCoupon (γ.2 σ.1))
    (component (J.1 ⟨σ.1.face3, σ.2⟩)) (component (J.1 ⟨σ.1.face1, σ.2⟩))
    (coordinate (J.1 ⟨σ.1.face2, σ.2⟩))
    (theoryCouponDual (castIndex (ι := splitIndex T) rfl rfl rfl
      (h.label σ.1.face0 (σ.2.symm.trans_lt σ.1.2.1).ne'
        (σ.2.symm.trans_lt (σ.1.2.1.trans σ.1.2.2.1)).ne'
        (σ.2.symm.trans_lt (σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1))).ne').symm (β.2 σ.1)))

/-- The model over a tetrahedron whose second vertex is `v`. -/
def secondStageModel (h : AgreeOff v γ β) (J : StageJunctions v γ β j)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.1 = v}) : ℂ :=
  orientedValue o β σ.1 <| modelTrace₁ B (j ⟨σ.1.face3.edge2, Or.inr σ.2⟩)
    (j ⟨σ.1.face3.edge0, Or.inl σ.2⟩) (j ⟨σ.1.face2.edge0, Or.inl σ.2⟩) (theoryCoupon (γ.2 σ.1))
    (component (J.2.1 ⟨σ.1.face3, σ.2⟩)) (coordinate (J.2.1 ⟨σ.1.face2, σ.2⟩))
    (coordinate (J.1 ⟨σ.1.face0, σ.2⟩))
    (theoryCouponDual (castIndex (ι := splitIndex T) rfl
      (h.label σ.1.face1 (σ.1.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.1).ne'
        (σ.2.symm.trans_lt (σ.1.2.2.1.trans σ.1.2.2.2.1)).ne').symm rfl rfl (β.2 σ.1)))

/-- The model over a tetrahedron whose third vertex is `v`. -/
def thirdStageModel (h : AgreeOff v γ β) (J : StageJunctions v γ β j)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.1 = v}) : ℂ :=
  orientedValue o β σ.1 <| modelTrace₂ B (j ⟨σ.1.face3.edge1, Or.inr σ.2⟩)
    (j ⟨σ.1.face3.edge0, Or.inr σ.2⟩) (j ⟨σ.1.face0.edge0, Or.inl σ.2⟩) (theoryCoupon (γ.2 σ.1))
    (component (J.2.2 ⟨σ.1.face3, σ.2⟩)) (component (J.2.1 ⟨σ.1.face1, σ.2⟩))
    (coordinate (J.2.1 ⟨σ.1.face0, σ.2⟩))
    (theoryCouponDual (castIndex (ι := splitIndex T) rfl rfl
      (h.label σ.1.face2 ((σ.1.2.1.trans σ.1.2.2.1).trans_eq σ.2).ne
        (σ.1.2.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.2.1).ne').symm rfl (β.2 σ.1)))

/-- The model over a tetrahedron whose highest vertex is `v`. -/
def fourthStageModel (h : AgreeOff v γ β) (J : StageJunctions v γ β j)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.2 = v}) : ℂ :=
  orientedValue o β σ.1 <| modelTrace₃ B (j ⟨σ.1.face2.edge1, Or.inr σ.2⟩)
    (j ⟨σ.1.face2.edge0, Or.inr σ.2⟩) (j ⟨σ.1.face0.edge0, Or.inr σ.2⟩) (theoryCoupon (γ.2 σ.1))
    (component (J.2.2 ⟨σ.1.face1, σ.2⟩)) (coordinate (J.2.2 ⟨σ.1.face2, σ.2⟩))
    (coordinate (J.2.2 ⟨σ.1.face0, σ.2⟩))
    (theoryCouponDual (castIndex (ι := splitIndex T)
      (h.label σ.1.face3 ((σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1)).trans_eq σ.2).ne
        ((σ.1.2.2.1.trans σ.1.2.2.2.1).trans_eq σ.2).ne
        (σ.1.2.2.2.1.trans_eq σ.2).ne).symm rfl rfl rfl (β.2 σ.1)))

/-- The product of the models over the tetrahedra at `v`. -/
def stageModels (h : AgreeOff v γ β) (J : StageJunctions v γ β j) : ℂ :=
  (∏ᶠ σ, firstStageModel B o h J σ) * (∏ᶠ σ, secondStageModel B o h J σ) *
    (∏ᶠ σ, thirdStageModel B o h J σ) * ∏ᶠ σ, fourthStageModel B o h J σ

open Classical in
/-- **The common form of the stage of `v` and of the plaquettes at `v`**: from the state `γ` with
`v` at the top to the state `β` with `v` at the bottom. -/
def stageModel (v : Fin τ.numVertices)
    (γ β : CraneYetter.State τ (splitIndex T)) : ℂ :=
  if h : AgreeOff v γ β then
    ∑ᶠ j : EdgeAt v → M, (∏ᶠ e, (T.qdim (j e) : ℂ)) *
      ∑ᶠ J : StageJunctions v γ β j, stageModels B o h J
  else 0

end

end LatticeConjectures
