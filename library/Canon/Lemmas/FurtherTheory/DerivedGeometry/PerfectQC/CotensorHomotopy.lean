import Canon.Lemmas.Algebra.SimplicialModules.Cotensor

/-!
# The homotopy of two multiplications

An element of level one of a simplicial ring gives, on every simplicial module, a natural map to
the paths whose values at the two vertices are the multiplications by the faces of the element.
So multiplications by elements of level zero in the same component agree up to paths.

## Main definitions and results

* `SimplicialDifferential.pathMul h`, with `vertexEval_pathMulComplex`.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}

/-- The paths of the multiplications by an element of level one. -/
def pathMulApp (h : A.obj (op ⦋1⦌))
    (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :
    M ⟶ cotensorObj M ⦋1⦌ :=
  PresheafOfModules.homMk
    { app := fun q => AddCommGrpCat.ofHom
        { toFun := fun x => (⟨fun m α β =>
            (show (A ⋙ forget₂ CommRingCat RingCat).obj (op m) from A.map α.op h) • M.map β.op x,
            fun m m' θ α β => by
              refine (M.map_smul θ.op _ _).trans ?_
              refine congrArg₂ (fun (s : (A ⋙ forget₂ CommRingCat RingCat).obj (op m'))
                (y : M.obj (op m')) => s • y) ?_ ?_
              · exact (ConcreteCategory.congr_hom (A.map_comp α.op θ.op) h).symm
              · exact (ConcreteCategory.congr_hom (M.presheaf.map_comp β.op θ.op) x).symm⟩ :
              naturalFamilies M ⦋1⦌ q)
          map_zero' := family_ext M ⦋1⦌ fun m α β =>
            (congrArg ((show (A ⋙ forget₂ CommRingCat RingCat).obj (op m) from A.map α.op h) • ·)
              (map_zero (M.presheaf.map β.op).hom)).trans
              (smul_zero (A := M.obj (op m))
                (show (A ⋙ forget₂ CommRingCat RingCat).obj (op m) from A.map α.op h))
          map_add' := fun x y => family_ext M ⦋1⦌ fun m α β =>
            (congrArg _ (map_add (M.presheaf.map β.op).hom x y)).trans (smul_add _ _ _) }
      naturality := fun q q' η => AddCommGrpCat.ext fun x => family_ext M ⦋1⦌ fun m α β =>
        congrArg _ (ConcreteCategory.congr_hom (M.presheaf.map_comp η β.op) x).symm }
    fun q r x => family_ext M ⦋1⦌ fun m α β => by
      let a : (A ⋙ forget₂ CommRingCat RingCat).obj (op m) := A.map α.op h
      let b : (A ⋙ forget₂ CommRingCat RingCat).obj (op m) := A.map β.op r
      change a • M.map β.op (r • x) = b • a • M.map β.op x
      refine (congrArg (a • ·) (M.map_smul β.op r x)).trans ?_
      exact ((smul_smul _ _ _).trans (congrArg (· • _)
        (mul_comm (G := A.obj (op m)) _ _))).trans (smul_smul _ _ _).symm

/-- The values of the paths. -/
theorem valueAt_pathMulApp (h : A.obj (op ⦋1⦌))
    (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) {q : SimplexCategoryᵒᵖ}
    (x : M.obj q) {m : SimplexCategory} (α : m ⟶ ⦋1⦌) (β : m ⟶ q.unop) :
    valueAt M ⦋1⦌ ((pathMulApp h M).app q x) α β =
      (show (A ⋙ forget₂ CommRingCat RingCat).obj (op m) from A.map α.op h) • M.map β.op x :=
  rfl

/-- The paths are natural in the module. -/
def pathMul (h : A.obj (op ⦋1⦌)) :
    𝟭 (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) ⟶ cotensor ⦋1⦌ where
  app M := pathMulApp h M
  naturality M N g := PresheafOfModules.hom_ext fun q => ModuleCat.hom_ext (LinearMap.ext
    fun x => cotensor_ext N ⦋1⦌ fun m α β => by
      refine (congrArg _ (PresheafOfModules.naturality_apply g β.op x).symm).trans ?_
      exact ((g.app (op m)).hom.map_smul _ _).symm)

/-- The paths, on complexes. -/
def pathMulComplex (h : A.obj (op ⦋1⦌)) (K : ModuleComplex A) :
    K ⟶ (cotensorComplex ⦋1⦌).obj K where
  f n := (pathMul h).app (K.X n)
  comm' n m _ := ((pathMul h).naturality (K.d n m)).symm

/-- At a vertex the paths multiply by the face of the element there. -/
theorem vertexEval_pathMulComplex (h : A.obj (op ⦋1⦌)) (v : ⦋0⦌ ⟶ ⦋1⦌) (K : ModuleComplex A)
    (n : ℤ) (q : SimplexCategoryᵒᵖ) (x : (K.X n).obj q) :
    ((pathMulComplex h K ≫ vertexEvalComplex v K).f n).app q x =
      (show (A ⋙ forget₂ CommRingCat RingCat).obj q from
        A.map (SimplexCategory.const q.unop ⦋0⦌ 0).op (A.map v.op h)) • x := by
  change valueAt (K.X n) ⦋1⦌ ((pathMulApp h (K.X n)).app q x) (toVertex q.unop v) (𝟙 q.unop) = _
  rw [valueAt_pathMulApp]
  refine congrArg₂ (fun (s : (A ⋙ forget₂ CommRingCat RingCat).obj q) (y : (K.X n).obj q) => s • y)
    ?_ (ConcreteCategory.congr_hom ((K.X n).presheaf.map_id q) x :)
  exact ConcreteCategory.congr_hom
    (A.map_comp v.op (SimplexCategory.const q.unop ⦋0⦌ 0).op) h

end SimplicialDifferential

end
