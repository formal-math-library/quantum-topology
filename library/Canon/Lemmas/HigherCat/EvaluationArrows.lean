/-
Values of coherent maps of Γ-objects at degenerate cells.
-/
import Canon.HigherCat.LaxArrow
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CoherentEdge
import Canon.Lemmas.HigherCat.InvertibleTriangle

/-!
# Values of symmetric monoidal functors at cells

A vertex `η` of the level `k` of `symmMonoidalFun A B` has a value at every vertex `x` of a
level `l` of `A⟨1⟩` and every morphism `c : l ⟶ k` of multi-indices.  These values are natural
in `k`, and natural in `l` up to paths.  Along a line `M` of multi-indices they give arrows and
triangles of the simplicial space `M.op ⋙ B⟨1⟩`.

## Main definitions

* `HigherCat.symmMonoidalFun.evalCell B x c`: the value at `x` and `c`.
* `HigherCat.symmMonoidalFun.evalDegenerate B q c`: the value at the degenerate cell of an
  object `q` and `c`.

## Main statements

* `HigherCat.symmMonoidalFun.evalAt_postcompObj`: values of composites with natural
  transformations.
* `HigherCat.symmMonoidalFun.isInvertible_evalDegenerate`: a cell with inverses on both sides
  has invertible values at degenerate cells.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {n : ℕ}

namespace symmMonoidalFun

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
  (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The value of the cells of multi-index `k` of the functor space at a vertex `x` of the level
`l` of `A⟨1⟩` paired with the cell `c : l ⟶ k` of the walking cell. -/
def evalCell {k : (Fin n → SimplexCategory)ᵒᵖ} {l : Fin n → SimplexCategory}
    (x : ((A.obj (1 : ℕ)).obj (op l)) _⦋0⦌) (c : l ⟶ k.unop) :
    (symmMonoidalFun A B).obj k ⟶ (B.obj (1 : ℕ)).obj (op l) :=
  coherentNat.evalAt (F := Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj k.unop))
    (((1 : ℕ), op l) : SegalGamma × _) ⟨x, ULift.up (Quot.mk _ c)⟩

/-- The value of the cells of multi-index `k` at the degenerate cell of an object `q` paired
with the cell `c`. -/
def evalDegenerate {k : (Fin n → SimplexCategory)ᵒᵖ} {l : Fin n → SimplexCategory}
    (q : (A.obj (1 : ℕ)).Obj) (c : l ⟶ k.unop) :
    (symmMonoidalFun A B).obj k ⟶ (B.obj (1 : ℕ)).obj (op l) :=
  evalCell B (((A.obj (1 : ℕ)).map (toZero l).op).app (op ⦋0⦌) q) c

/-- The value of a composite with a natural transformation is the image of the value. -/
theorem evalAt_postcompObj {B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (g : B ⟶ B')
    (Z : (symmMonoidalFun A B).Obj) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (evalAt B' k p).app (op ⦋0⦌) (postcompObj g Z) =
      ((g.app (1 : ℕ)).app k).app (op ⦋0⦌) ((evalAt B k p).app (op ⦋0⦌) Z) :=
  congrArg (fun φ => φ.app (op ⦋0⦌) Z)
    (coherentNat.postcomp_evalAt
      (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
      (Functor.uncurry.map g) (((1 : ℕ), k) : SegalGamma × _)
      ⟨p, ULift.up (Quot.mk _ (toZero k.unop))⟩)

/-- Values are natural in the multi-index of the evaluated cells. -/
theorem map_comp_evalCell {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k')
    {l : Fin n → SimplexCategory} (x : ((A.obj (1 : ℕ)).obj (op l)) _⦋0⦌)
    (c : l ⟶ k'.unop) :
    (symmMonoidalFun A B).map f ≫ evalCell B x c = evalCell B x (c ≫ f.unop) :=
  coherentNat.precomp_evalAt _ _ _

/-- Values are natural in the cell of the source up to paths. -/
theorem π₀_mk_map_evalCell {k : (Fin n → SimplexCategory)ᵒᵖ}
    {l l' : Fin n → SimplexCategory} (g : l' ⟶ l) (x : ((A.obj (1 : ℕ)).obj (op l)) _⦋0⦌)
    (c : l ⟶ k.unop) (η : ((symmMonoidalFun A B).obj k) _⦋0⦌) :
    SSet.π₀.mk (((B.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) ((evalCell B x c).app (op ⦋0⦌) η)) =
      SSet.π₀.mk ((evalCell B (((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) x) (g ≫ c)).app
        (op ⦋0⦌) η) := by
  let F := Functor.uncurry.obj A ⊗
    (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} n).obj k.unop)
  let f := (Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ).map g.op
  let z : (F.obj (((1 : ℕ), op l) : SegalGamma × _)) _⦋0⦌ := ⟨x, ULift.up (Quot.mk _ c)⟩
  let e := coherentNat.edge (F := F) η f z
  have h₀ : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      ((B.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) ((evalCell B x c).app (op ⦋0⦌) η) := by
    have h := congrArg SSet.yonedaEquiv (coherentNat.const_zero_comp_edge η f z)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] at h
    refine h.trans ?_
    rw [show (Functor.uncurry.obj B).map f = (B.obj (1 : ℕ)).map g.op from
      uncurry_map_sectR B g.op]
    rfl
  have hz : (F.map f).app (op ⦋0⦌) z =
      ⟨((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) x, ULift.up (Quot.mk _ (g ≫ c))⟩ := by
    refine Prod.ext ?_ rfl
    exact congrArg (fun t => t.app (op ⦋0⦌) x) (uncurry_map_sectR A g.op)
  have h₁ : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      (evalCell B (((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) x) (g ≫ c)).app (op ⦋0⦌) η := by
    have h := congrArg SSet.yonedaEquiv (coherentNat.const_one_comp_edge η f z)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hz] at h
    exact h
  rw [← h₀, ← h₁]
  refine (SSet.mapπ₀_mk e _).symm.trans (Eq.trans ?_ (SSet.mapπ₀_mk e _))
  have hv : ∀ i : Fin 2, vertex (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) i =
      SSet.stdSimplex.obj₀Equiv.symm i := fun i => rfl
  exact congrArg (SSet.mapπ₀ e)
    (((congrArg SSet.π₀.mk (hv 0)).symm.trans (π₀_mk_vertex_eq _ 0 1)).trans
      (congrArg SSet.π₀.mk (hv 1)))

/-- Values at degenerate cells are natural in the multi-index of the evaluated cells. -/
theorem evalDegenerate_map {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k')
    {l : Fin n → SimplexCategory} (q : (A.obj (1 : ℕ)).Obj) (c : l ⟶ k'.unop)
    (η : ((symmMonoidalFun A B).obj k) _⦋0⦌) :
    (evalDegenerate B q c).app (op ⦋0⦌) (((symmMonoidalFun A B).map f).app (op ⦋0⦌) η) =
      (evalDegenerate B q (c ≫ f.unop)).app (op ⦋0⦌) η :=
  congrArg (fun t => t.app (op ⦋0⦌) η) (map_comp_evalCell B f _ c)

/-- Values at degenerate cells are natural in the cell of the source up to paths. -/
theorem π₀_mk_map_evalDegenerate {k : (Fin n → SimplexCategory)ᵒᵖ}
    {l l' : Fin n → SimplexCategory} (g : l' ⟶ l) (q : (A.obj (1 : ℕ)).Obj)
    (c : l ⟶ k.unop) (η : ((symmMonoidalFun A B).obj k) _⦋0⦌) :
    SSet.π₀.mk (((B.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
        ((evalDegenerate B q c).app (op ⦋0⦌) η)) =
      SSet.π₀.mk ((evalDegenerate B q (g ≫ c)).app (op ⦋0⦌) η) := by
  have h : ((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
        (((A.obj (1 : ℕ)).map (toZero l).op).app (op ⦋0⦌) q) =
      ((A.obj (1 : ℕ)).map (toZero l').op).app (op ⦋0⦌) q := by
    rw [hom_zeroIndex_ext (toZero l') (g ≫ toZero l), op_comp, Functor.map_comp]
    rfl
  exact (π₀_mk_map_evalCell B g _ c η).trans
    (congrArg (fun a => SSet.π₀.mk ((evalCell B a (g ≫ c)).app (op ⦋0⦌) η)) h)

variable (M : SimplexCategory ⥤ (Fin n → SimplexCategory))

/-- A cell `θ` on a line `M` of multi-indices whose values at the degenerate cells of an object
are, up to paths, the first side of the values of one triangle and the second side of those of
another, with long sides degenerate, has invertible values at these cells. -/
theorem isInvertible_evalDegenerate (hS : IsSegalSpace (M.op ⋙ B.obj (1 : ℕ)))
    (q : (A.obj (1 : ℕ)).Obj)
    (θ : ((symmMonoidalFun A B).obj (op (M.obj ⦋1⦌))) _⦋0⦌)
    (τ τ' : ((symmMonoidalFun A B).obj (op (M.obj ⦋2⦌))) _⦋0⦌)
    {k : (Fin n → SimplexCategory)ᵒᵖ} (c c' : M.obj ⦋0⦌ ⟶ k.unop)
    (ξ ξ' : ((symmMonoidalFun A B).obj k) _⦋0⦌)
    (h₂ : SSet.π₀.mk ((evalDegenerate B q (M.map (SimplexCategory.δ 2))).app (op ⦋0⦌) τ) =
      SSet.π₀.mk ((evalDegenerate B q (𝟙 _)).app (op ⦋0⦌) θ))
    (h₁ : SSet.π₀.mk ((evalDegenerate B q (M.map (SimplexCategory.δ 1))).app (op ⦋0⦌) τ) =
      SSet.π₀.mk ((evalDegenerate B q (M.map (SimplexCategory.σ 0) ≫ c)).app (op ⦋0⦌) ξ))
    (h₀' : SSet.π₀.mk ((evalDegenerate B q (M.map (SimplexCategory.δ 0))).app (op ⦋0⦌) τ') =
      SSet.π₀.mk ((evalDegenerate B q (𝟙 _)).app (op ⦋0⦌) θ))
    (h₁' : SSet.π₀.mk ((evalDegenerate B q (M.map (SimplexCategory.δ 1))).app (op ⦋0⦌) τ') =
      SSet.π₀.mk ((evalDegenerate B q (M.map (SimplexCategory.σ 0) ≫ c')).app (op ⦋0⦌) ξ')) :
    IsInvertible (M.op ⋙ B.obj (1 : ℕ))
      ((evalDegenerate B q (𝟙 (M.obj ⦋1⦌))).app (op ⦋0⦌) θ) := by
  let Y : SimplicialObject SSet.{u} := M.op ⋙ B.obj (1 : ℕ)
  let T (s : ((symmMonoidalFun A B).obj (op (M.obj ⦋2⦌))) _⦋0⦌) : (Y _⦋2⦌) _⦋0⦌ :=
    (evalDegenerate B q (𝟙 (M.obj ⦋2⦌))).app (op ⦋0⦌) s
  have face : ∀ s (j : Fin 3), SSet.π₀.mk ((Y.δ j).app (op ⦋0⦌) (T s)) =
      SSet.π₀.mk ((evalDegenerate B q (M.map (SimplexCategory.δ j))).app (op ⦋0⦌) s) := by
    intro s j
    refine (π₀_mk_map_evalDegenerate B (M.map (SimplexCategory.δ j)) q (𝟙 _) s).trans ?_
    exact congrArg (fun c => SSet.π₀.mk ((evalDegenerate B q c).app (op ⦋0⦌) s))
      (Category.comp_id _)
  have deg : ∀ (d : M.obj ⦋0⦌ ⟶ k.unop) (x : ((symmMonoidalFun A B).obj k) _⦋0⦌) (a),
      SSet.π₀.mk a = SSet.π₀.mk ((evalDegenerate B q
        (M.map (SimplexCategory.σ 0) ≫ d)).app (op ⦋0⦌) x) → IsInvertible Y a := by
    intro d x a ha
    refine (isInvertible_congr_of_π₀_mk_eq hS.1 ?_).2
      (isInvertible_degenerate Y ((evalDegenerate B q d).app (op ⦋0⦌) x))
    exact ha.trans (π₀_mk_map_evalDegenerate B (M.map (SimplexCategory.σ 0)) q d x).symm
  refine (isInvertible_congr_of_π₀_mk_eq hS.1 ((face τ 2).trans h₂)).1
    (isInvertible_of_triangles hS (T τ) (T τ') ?_ ?_ ?_)
  · exact deg c ξ _ ((face τ 1).trans h₁)
  · exact deg c' ξ' _ ((face τ' 1).trans h₁')
  · exact ((face τ 2).trans h₂).trans ((face τ' 0).trans h₀').symm

end symmMonoidalFun

end HigherCat
