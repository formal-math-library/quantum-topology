import Canon.Lemmas.HigherCat.RowsAmbientChains
import Canon.Lemmas.InfinityCat.AlgebraCellValues

/-!
# Values of composite algebras at maps from the corolla

For one row, the `Γ`-object of composite algebras has, at `⟨1⟩`, composite algebras in the row with
their maps.  At a map from the corolla to their shape such an algebra has a value in the underlying
infinity-category.

## Main definitions and results

* `HigherCat.rowsAmbient.cornerValue h f`: the values at `f`.
* `HigherCat.rowsAmbient.cornerValue_map`: they are natural.
* `HigherCat.rowsAmbient.nonempty_edge_cornerValue`: the values of a chain are joined by edges.
* `HigherCat.rowsAmbient.exists_algValue_eq`: they are the values of an algebra.
-/

universe v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace HigherCat.rowsAmbient

open InfinityCat ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.StrongArrows

variable {𝒱 : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ SSet.{v}}

/-- A single row is the row at the empty multi-index. -/
def toRow (𝒱 : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ SSet.{v}) (L : Fin 0 → SimplexCategory) :
    𝒱.obj (op L) ⟶ 𝒱.obj (op (zeroIndex 0)) :=
  𝒱.map (Quiver.Hom.op (show zeroIndex 0 ⟶ L from fun i => i.elim0))

/-- The map to the row at the empty multi-index is natural. -/
theorem map_comp_toRow {L L' : Fin 0 → SimplexCategory} (g : L ⟶ L') :
    𝒱.map g.op ≫ toRow 𝒱 L = toRow 𝒱 L' := by
  rw [toRow, ← 𝒱.map_comp, ← op_comp]
  exact congrArg (fun f => 𝒱.map (Quiver.Hom.op f)) (funext fun i => i.elim0)

variable (π : 𝒱 ⟶ (Functor.const _).obj NFin.{v})

/-- The map to the row at the empty multi-index lies over the pointed finite sets. -/
theorem toRow_comp (L : Fin 0 → SimplexCategory) :
    toRow 𝒱 L ≫ π.app (op (zeroIndex 0)) = π.app (op L) :=
  (π.naturality _).trans (Category.comp_id _)

variable {n : ℕ} {K K' : Fin (n + 1 + 0) → SimplexCategory}

/-- The object of `Δⁿ_{/I}` given by a map from the corolla. -/
def cornerVertex {I : Fin n → SimplexCategory} (f : DeltaN.corolla.{v} n ⟶ DeltaN.of I) :
    (NDelta.over.{v} I) _⦋0⦌ :=
  nerveEquiv.symm (op (Over.mk f))

/-- It lies over the corolla. -/
theorem overProj_cornerVertex {I : Fin n → SimplexCategory}
    (f : DeltaN.corolla.{v} n ⟶ DeltaN.of I) :
    (NDelta.overProj I).app _ (cornerVertex f) = NDelta.corolla n :=
  ComposableArrows.ext₀ rfl

variable {π} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1 + 0)} {ι : Y ⟶ rowsAmbient 𝒱 n}
  (h : IsAlgRowsEmbedding π ι)

/-- The value of a composite algebra at a map from the corolla, in the underlying
infinity-category. -/
noncomputable def cornerValue (f : DeltaN.corolla.{v} n ⟶
    DeltaN.of ((initFunctor n).obj ((takeFunctor (n + 1) 0).obj K))) :
    (Y.obj (1 : ℕ)).obj (op K) ⟶ (underlying (π.app (op (zeroIndex 0))) : SSet.{v}) :=
  Subcomplex.lift ((ι.app (1 : ℕ)).app (op K) ≫ firstValue (cornerVertex f) ≫ toRow 𝒱 _)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, Category.assoc, toRow_comp, comp_firstValue_comp_proj _ h,
        overProj_cornerVertex, NDelta.cut_corolla]))

/-- The values in the total space of the row. -/
theorem cornerValue_ι (f : DeltaN.corolla.{v} n ⟶
    DeltaN.of ((initFunctor n).obj ((takeFunctor (n + 1) 0).obj K))) :
    cornerValue h f ≫ (underlying (π.app (op (zeroIndex 0)))).ι =
      (ι.app (1 : ℕ)).app (op K) ≫ firstValue (cornerVertex f) ≫ toRow 𝒱 _ :=
  Subcomplex.lift_ι _ _

/-- A map of shapes composes the maps from the corolla. -/
theorem overFunctor_cornerVertex {I I' : Fin n → SimplexCategory} (g : I ⟶ I')
    (f : DeltaN.corolla.{v} n ⟶ DeltaN.of I) :
    ((NDelta.overFunctor.{v} n).map g).app _ (cornerVertex f) =
      cornerVertex (f ≫ (DeltaN.lift.{v} n).map g) :=
  ComposableArrows.ext₀ rfl

/-- The values of a chain of maps between composite algebras, in the underlying
infinity-category. -/
theorem exists_chain (y : ((Y.obj (1 : ℕ)).obj (op K')) _⦋0⦌) (f' : DeltaN.corolla.{v} n ⟶
      DeltaN.of ((initFunctor n).obj ((takeFunctor (n + 1) 0).obj K'))) :
    ∃ C : stdSimplex.{v}.obj ((takeFunctor (n + 1) 0).obj K' (Fin.last n)) ⟶
        (underlying (π.app (op (zeroIndex 0))) : SSet.{v}),
      ∀ {K : Fin (n + 1 + 0) → SimplexCategory} (α : K ⟶ K') (f : DeltaN.corolla.{v} n ⟶
          DeltaN.of ((initFunctor n).obj ((takeFunctor (n + 1) 0).obj K))),
        f ≫ (DeltaN.lift.{v} n).map ((initFunctor n).map ((takeFunctor (n + 1) 0).map α)) = f' →
          (cornerValue h f).app _ (((Y.obj (1 : ℕ)).map α.op).app _ y) =
            C.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ _
              (((takeFunctor (n + 1) 0).map α (Fin.last n)).toOrderHom 0))) := by
  refine ⟨Subcomplex.lift (values (cornerVertex f') (((ι.app (1 : ℕ)).app (op K')).app _ y) ≫
    toRow 𝒱 _) (range_le_fibre _ _ _ (by
      rw [Category.assoc, toRow_comp, values_comp_proj _ h, overProj_cornerVertex,
        NDelta.cut_corolla])), ?_⟩
  rintro K α f rfl
  refine Subtype.ext ?_
  have e : ((ι.app (1 : ℕ)).app (op K)).app _ (((Y.obj (1 : ℕ)).map α.op).app _ y) =
      (((rowsAmbient 𝒱 n).obj (1 : ℕ)).map α.op).app _ (((ι.app (1 : ℕ)).app (op K')).app _ y) :=
    congrArg (fun ψ => ψ.app (op ⦋0⦌) y) ((ι.app (1 : ℕ)).naturality α.op)
  let x' := ((ι.app (1 : ℕ)).app (op K')).app _ y
  let v : (stdSimplex.{v}.obj ((takeFunctor (n + 1) 0).obj K (Fin.last n))) _⦋0⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have e₁ : (values (cornerVertex f)
      ((((rowsAmbient 𝒱 n).obj (1 : ℕ)).map α.op).app _ x')).app _ v =
      (𝒱.map ((dropFunctor (n + 1) 0).map α).op).app _ ((values (cornerVertex (f ≫
        (DeltaN.lift.{v} n).map ((initFunctor n).map ((takeFunctor (n + 1) 0).map α)))) x').app _
          ((stdSimplex.{v}.map ((takeFunctor (n + 1) 0).map α (Fin.last n))).app _ v)) := by
    rw [values_map, overFunctor_cornerVertex]
    rfl
  have e₂ := (congrArg ((firstValue (cornerVertex f)).app _) e).trans
    ((firstValue_app _ _).trans e₁)
  refine (congrArg ((toRow 𝒱 _).app _) e₂).trans ?_
  have e₃ (z) : (toRow 𝒱 _).app (op ⦋0⦌) ((𝒱.map ((dropFunctor (n + 1) 0).map α).op).app _ z) =
      (toRow 𝒱 _).app (op ⦋0⦌) z :=
    congrArg (fun φ => φ.app (op ⦋0⦌) z) (map_comp_toRow ((dropFunctor (n + 1) 0).map α))
  refine (e₃ _).trans (congrArg (fun w => (toRow 𝒱 _).app (op ⦋0⦌) ((values _ x').app _ w)) ?_)
  exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (by ext; rfl))

/-- The values at maps from the corolla are natural. -/
theorem cornerValue_map (g : K ⟶ K')
    (hg : ((takeFunctor (n + 1) 0).map g (Fin.last n)).toOrderHom 0 = 0)
    (f : DeltaN.corolla.{v} n ⟶
      DeltaN.of ((initFunctor n).obj ((takeFunctor (n + 1) 0).obj K)))
    (y : ((Y.obj (1 : ℕ)).obj (op K')) _⦋0⦌) :
    (cornerValue h f).app _ (((Y.obj (1 : ℕ)).map g.op).app _ y) =
      (cornerValue h (f ≫ (DeltaN.lift.{v} n).map
        ((initFunctor n).map ((takeFunctor (n + 1) 0).map g)))).app _ y := by
  obtain ⟨C, hC⟩ := exists_chain h y
    (f ≫ (DeltaN.lift.{v} n).map ((initFunctor n).map ((takeFunctor (n + 1) 0).map g)))
  have h₁ := hC (𝟙 K') (f ≫ (DeltaN.lift.{v} n).map
    ((initFunctor n).map ((takeFunctor (n + 1) 0).map g))) (by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      exact Category.comp_id _)
  rw [op_id, CategoryTheory.Functor.map_id] at h₁
  refine (hC g f rfl).trans (Eq.trans ?_ h₁.symm)
  rw [hg]
  rfl

/-- The values at the vertices of a chain are joined by edges. -/
theorem nonempty_edge_cornerValue (α β : K ⟶ K')
    (hαβ : ((takeFunctor (n + 1) 0).map α (Fin.last n)).toOrderHom 0 ≤
      ((takeFunctor (n + 1) 0).map β (Fin.last n)).toOrderHom 0)
    (f : DeltaN.corolla.{v} n ⟶
      DeltaN.of ((initFunctor n).obj ((takeFunctor (n + 1) 0).obj K)))
    (hf : f ≫ (DeltaN.lift.{v} n).map ((initFunctor n).map ((takeFunctor (n + 1) 0).map α)) =
      f ≫ (DeltaN.lift.{v} n).map ((initFunctor n).map ((takeFunctor (n + 1) 0).map β)))
    (y : ((Y.obj (1 : ℕ)).obj (op K')) _⦋0⦌) :
    Nonempty (Edge ((cornerValue h f).app _ (((Y.obj (1 : ℕ)).map α.op).app _ y))
      ((cornerValue h f).app _ (((Y.obj (1 : ℕ)).map β.op).app _ y))) := by
  obtain ⟨C, hC⟩ := exists_chain h y _
  rw [hC α f hf, hC β f rfl]
  let J := (takeFunctor (n + 1) 0).obj K' (Fin.last n)
  let e : Edge (X := stdSimplex.{v}.obj J)
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ J _))
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ J _)) :=
    Edge.mk (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe _ _ hαβ))
      (congrArg stdSimplex.objEquiv.symm (SimplexCategory.eq_const_of_zero
        (SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe _ _ hαβ)))
      (congrArg stdSimplex.objEquiv.symm (SimplexCategory.eq_const_of_zero
        (SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe _ _ hαβ)))
  exact ⟨e.map C⟩

section One

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + 1 + 0)} {ι : Y ⟶ rowsAmbient 𝒱 1}
  (h : IsAlgRowsEmbedding π ι) {C : SSet.{v}} {t : C ⟶ 𝒱.obj (op (zeroIndex 0))}
  {K : Fin (1 + 1 + 0) → SimplexCategory}

/-- The values of a composite algebra are those of its first algebra. -/
theorem cornerValue_eq_algValue {y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {A : NDelta.over.{v} ((initFunctor 1).obj ((takeFunctor (1 + 1) 0).obj K)) ⟶ C}
    (e : A ≫ t ≫ 𝒱.map (toZero _).op = firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y))
    (f : DeltaN.corolla.{v} 1 ⟶
      DeltaN.of ((initFunctor 1).obj ((takeFunctor (1 + 1) 0).obj K))) :
    ((cornerValue h f).app _ y).1 = algValue t A (Over.mk f) := by
  have e₁ := evalVertex_comp_app (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
    (cornerVertex f) (gammaVertex (𝟙 _)) (((ι.app (1 : ℕ)).app (op K)).app _ y)
  have e₂ : (firstValue (cornerVertex f)).app _ (((ι.app (1 : ℕ)).app (op K)).app _ y) =
      (𝒱.map (toZero _).op).app _ (algValue t A (Over.mk f)) :=
    e₁.trans (congrArg (fun φ => φ.app (op ⦋0⦌) (cornerVertex f)) e).symm
  have e₃ (L : Fin 0 → SimplexCategory) : 𝒱.map (toZero L).op ≫ toRow 𝒱 L = 𝟙 _ := by
    rw [toRow, ← 𝒱.map_comp, ← op_comp, ← 𝒱.map_id]
    exact congrArg (fun f => 𝒱.map (Quiver.Hom.op f)) (funext fun i => i.elim0)
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) y) (cornerValue_ι h f)).trans ?_
  refine (congrArg ((toRow 𝒱 _).app _) e₂).trans ?_
  exact congrArg (fun φ => φ.app (op ⦋0⦌) (algValue t A (Over.mk f))) (e₃ _)

/-- The values of a composite algebra are those of an algebra. -/
theorem exists_algValue_eq (hq : InfinityCat.IsSymmetricMonoidal (π.app (op (zeroIndex 0))))
    {p : C ⟶ NDelta.{v} 1} (sq : IsPullback t p (π.app (op (zeroIndex 0))) (NDelta.cut.{v} 1))
    (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    ∃ A, IsDeltaAlg (NDelta.overProj ((initFunctor 1).obj ((takeFunctor (1 + 1) 0).obj K))) p A ∧
      ∀ f, ((cornerValue h f).app _ y).1 = algValue t A (Over.mk f) := by
  obtain ⟨A, hA, e⟩ := exists_eq_firstAlgebra h hq sq y
  exact ⟨A, hA, cornerValue_eq_algValue h e⟩

end One

end HigherCat.rowsAmbient
