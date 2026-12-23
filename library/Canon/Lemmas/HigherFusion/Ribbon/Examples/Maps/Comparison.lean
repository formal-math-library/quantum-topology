import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Choices
import Canon.Lemmas.HigherFusion.Ribbon.Examples.ParityExample

/-!
# The comparison of maps of cells with maps of grids

Along a chain of operators the maps of the largest cell are read on the grid of the smallest by
the middle choices of the cells of the chain, with the paths of choices between them as
coherence: as the choices form a contractible space there is only one class of paths.

## Main definitions and results

* `HigherFusion.MapsExample.chainValue σ`: the comparison along a chain.
* `HigherFusion.MapsExample.isCoherent_compareMap`: these form a coherent family.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HigherBord HigherCat
open scoped FundamentalGroupoid

noncomputable section

namespace HigherFusion.MapsExample

/-- The product of fundamental groupoids in that of a product. -/
abbrev toProduct (A B : Type) [TopologicalSpace A] [TopologicalSpace B] :
    FundamentalGroupoid A × FundamentalGroupoid B ⥤ FundamentalGroupoid (A × B) :=
  FundamentalGroupoidFunctor.prodToProdTop (TopCat.of A) (TopCat.of B)

/-- It is natural. -/
theorem toProduct_naturality {A B A' B' : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace A'] [TopologicalSpace B'] (f : C(A, A')) (g : C(B, B')) :
    (FundamentalGroupoid.map f).prod (FundamentalGroupoid.map g) ⋙ toProduct A' B' =
      toProduct A B ⋙ FundamentalGroupoid.map (f.prodMap g) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨p, q⟩
  induction p using Quotient.inductionOn with
  | h p => induction q using Quotient.inductionOn with
    | h q => exact heq_of_eq (congrArg Quotient.mk'' (Path.ext rfl))

/-- In a simply connected space morphisms of the fundamental groupoid are unique. -/
theorem subsingleton_hom {S : Type} [TopologicalSpace S] [SimplyConnectedSpace S]
    (x y : FundamentalGroupoid S) : Subsingleton (x ⟶ y) :=
  ⟨fun p q => Quotient.inductionOn₂ p q fun γ γ' =>
    Quotient.sound (SimplyConnectedSpace.paths_homotopic γ γ')⟩

/-- Functors into the fundamental groupoid of a simply connected space with equal objects are
equal. -/
theorem functor_ext_simplyConnected {C S : Type} [SmallCategory C] [TopologicalSpace S]
    [SimplyConnectedSpace S] {F G : C ⥤ FundamentalGroupoid S}
    (h : ∀ x, (F.obj x).as = (G.obj x).as) : F = G :=
  CategoryTheory.Functor.ext (fun x => FundamentalGroupoid.ext (h x))
    fun _ _ _ => (subsingleton_hom _ _).elim _ _

/-- Readings that agree on spaces agree on fundamental groupoids. -/
theorem reading_restrict {A A' B B' G G' I J : Type} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace G] [TopologicalSpace G']
    [SmallCategory I] [SmallCategory J] (P : C(A, A')) (E' : C(A' × B', G')) (R : C(G', G))
    (E : C(A × B, G)) (T : C(B', B))
    (h : R.comp (E'.comp (P.prodMap (ContinuousMap.id _))) =
      E.comp ((ContinuousMap.id _).prodMap T))
    (F' : J ⥤ FundamentalGroupoid B') (F : I ⥤ FundamentalGroupoid B) (j : J ⥤ I)
    (hF : F' ⋙ FundamentalGroupoid.map T = j ⋙ F) :
    (FundamentalGroupoid.map P).prod (𝟭 J) ⋙
        ((𝟭 _).prod F' ⋙ toProduct _ _ ⋙ FundamentalGroupoid.map E') ⋙ FundamentalGroupoid.map R =
      (𝟭 _).prod j ⋙ (𝟭 _).prod F ⋙ toProduct _ _ ⋙ FundamentalGroupoid.map E := by
  have hP := toProduct_naturality P (ContinuousMap.id B')
  have hT := toProduct_naturality (ContinuousMap.id A) T
  rw [FundamentalGroupoid.map_id] at hP hT
  calc (FundamentalGroupoid.map P).prod (𝟭 J) ⋙
        ((𝟭 _).prod F' ⋙ toProduct _ _ ⋙ FundamentalGroupoid.map E') ⋙ FundamentalGroupoid.map R
      = (𝟭 _).prod F' ⋙ ((FundamentalGroupoid.map P).prod (𝟭 _) ⋙ toProduct A' B') ⋙
          FundamentalGroupoid.map E' ⋙ FundamentalGroupoid.map R := rfl
    _ = (𝟭 _).prod F' ⋙ toProduct A B' ⋙
          FundamentalGroupoid.map (R.comp (E'.comp (P.prodMap (ContinuousMap.id _)))) := by
        rw [hP, FundamentalGroupoid.map_comp, FundamentalGroupoid.map_comp]
        rfl
    _ = (𝟭 _).prod F' ⋙ ((𝟭 _).prod (FundamentalGroupoid.map T) ⋙ toProduct A B) ⋙
          FundamentalGroupoid.map E := by
        rw [h, hT, FundamentalGroupoid.map_comp]
        rfl
    _ = (𝟭 _).prod (j ⋙ F) ⋙ toProduct A B ⋙ FundamentalGroupoid.map E := by
        rw [← hF]
        rfl
    _ = _ := rfl

variable {X : Type} [TopologicalSpace X] {o : X} {n : ℕ} (σ : ComposableArrows BoxCellᵒᵖ n)

/-- The operator from the smallest cell of a chain to a cell. -/
abbrev fromLast (i : Fin (n + 1)) : σ.right.unop ⟶ (σ.obj i).unop :=
  (σ.map (homOfLE (Fin.le_last i))).unop

/-- The two operators compose to that of the chain. -/
theorem fromLast_comp_toFirst (i : Fin (n + 1)) :
    fromLast σ i ≫ ParityExample.toFirst σ i = σ.hom.unop :=
  congrArg Quiver.Hom.unop ((σ.map_comp (homOfLE (Fin.zero_le i))
    (homOfLE (Fin.le_last i))).symm.trans (congrArg σ.map (Subsingleton.elim _ _)))

/-- The middle choice of a cell of a chain. -/
def chainChoice (i : Fin (n + 1)) : Choice σ.hom.unop :=
  pull (fromLast σ i) (fromLast_comp_toFirst σ i)
    (push (ParityExample.toFirst σ i) (Category.id_comp _) (middle (𝟙 (σ.obj i).unop)))

/-- The middle choices of the cells of a chain, with the paths between them. -/
def choices : Fin (n + 1) ⥤ FundamentalGroupoid (Choice σ.hom.unop) where
  obj i := ⟨chainChoice σ i⟩
  map {i j} _ := ⟦PathConnectedSpace.somePath (chainChoice σ i) (chainChoice σ j)⟧
  map_id _ := (subsingleton_hom _ _).elim _ _
  map_comp _ _ := (subsingleton_hom _ _).elim _ _

variable (o) in
/-- The comparison along a chain. -/
def chainValue :
    FundamentalGroupoid (CellMaps X o σ.left.unop.cell) × Fin (n + 1) ⥤
      FundamentalGroupoid (GridMaps X o ⦋σ.right.unop.cell.len 0⦌ ⦋σ.right.unop.cell.len 1⦌) :=
  (𝟭 _).prod (choices σ) ⋙ toProduct _ _ ⋙ FundamentalGroupoid.map (evaluate o σ.hom.unop)

variable (o) in
/-- The map of the comparison on a chain. -/
def compareMap : (BoxCell.toPicture.op ⋙ values X o ⋙ nerveFunctor).obj σ.left ⊗
    (Δ[n] ⊗ (Δ[0] : SSet.{0})) ⟶ (BoxCell.toIndex.op ⋙ delooping X o).obj σ.right :=
  ParityExample.nerveSquare (chainValue o σ)

variable {σ}

/-- A restricted chain reads the pulled back maps as the chain reads the maps. -/
theorem chainValue_restrict {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    let τ : ComposableArrows BoxCellᵒᵖ k := (nerve BoxCellᵒᵖ).map θ.op σ
    let w := σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))
    (FundamentalGroupoid.map (pullback (X := X) o (Picture.tube (BoxCell.toPicture.map
        (ParityExample.toFirst σ (θ.toOrderHom 0)))))).prod (𝟭 (Fin (k + 1))) ⋙
      chainValue o τ ⋙ FundamentalGroupoid.map (restrictGrid o
        (BoxCell.toIndex.map w.unop 0) (BoxCell.toIndex.map w.unop 1)) =
      (𝟭 _).prod θ.toOrderHom.monotone.functor ⋙ chainValue (X := X) o σ := by
  intro τ w
  let e := ParityExample.toFirst σ (θ.toOrderHom 0)
  have hc : w.unop ≫ τ.hom.unop ≫ e = σ.hom.unop := congrArg Quiver.Hom.unop
    ((congrArg (· ≫ w) (σ.map_comp (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
      (homOfLE (θ.toOrderHom.monotone (Fin.zero_le (Fin.last k))))).symm).trans
      ((σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _))))
  let T : C(Choice τ.hom.unop, Choice σ.hom.unop) :=
    (pull w.unop hc).comp (push e rfl)
  have heval : (restrictGrid o (BoxCell.toIndex.map w.unop 0)
      (BoxCell.toIndex.map w.unop 1)).comp ((evaluate (X := X) o τ.hom.unop).comp
        ((pullback o (Picture.tube (BoxCell.toPicture.map e))).prodMap (ContinuousMap.id _))) =
      (evaluate o σ.hom.unop).comp ((ContinuousMap.id _).prodMap T) := by
    refine ContinuousMap.ext fun z => ?_
    exact ((evaluate_pull w.unop hc z.1 (push e rfl z.2)).trans
      (congrArg _ (evaluate_push e rfl z.1 z.2))).symm
  have hch : choices τ ⋙ FundamentalGroupoid.map T = θ.toOrderHom.monotone.functor ⋙ choices σ := by
    refine functor_ext_simplyConnected fun i => ?_
    change T (chainChoice τ i) = chainChoice σ (θ.toOrderHom i)
    have h₁ : ParityExample.toFirst σ (θ.toOrderHom i) = ParityExample.toFirst τ i ≫ e :=
      congrArg Quiver.Hom.unop ((congrArg σ.map (Subsingleton.elim _ _)).trans
        (σ.map_comp (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
          (homOfLE (θ.toOrderHom.monotone (Fin.zero_le i)))))
    have h₂ : fromLast σ (θ.toOrderHom i) = w.unop ≫ fromLast τ i :=
      congrArg Quiver.Hom.unop ((congrArg σ.map (Subsingleton.elim _ _)).trans
        (σ.map_comp (homOfLE (θ.toOrderHom.monotone (Fin.le_last i)))
          (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))))
    have key : ∀ (u : (σ.obj (θ.toOrderHom i)).unop ⟶ σ.left.unop)
        (d : σ.right.unop ⟶ (σ.obj (θ.toOrderHom i)).unop) (hd : d ≫ u = σ.hom.unop),
        u = ParityExample.toFirst τ i ≫ e → d = w.unop ≫ fromLast τ i →
        T (chainChoice τ i) = pull d hd (push u (Category.id_comp u)
          (middle (𝟙 (σ.obj (θ.toOrderHom i)).unop))) := by
      rintro _ _ hd rfl rfl
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact (ExtSimplex.map_comp ((ParityExample.toFirst τ i).1.1 : _ → _) (e.1.1 : _ → _) _).symm
    exact key _ _ (fromLast_comp_toFirst σ (θ.toOrderHom i)) h₁ h₂
  exact reading_restrict (pullback o (Picture.tube (BoxCell.toPicture.map e)))
    (evaluate (X := X) o τ.hom.unop) _ (evaluate o σ.hom.unop) T heval (choices τ) (choices σ) _ hch

variable (X o) in
/-- The maps on chains form a coherent family. -/
theorem isCoherent_compareMap :
    CoherentFamily.IsCoherent (F := BoxCell.toPicture.op ⋙ values X o ⋙ nerveFunctor)
      (G := BoxCell.toIndex.op ⋙ delooping X o) (K := (Δ[0] : SSet.{0}))
      fun _ σ => compareMap o σ := by
  intro k n θ σ
  exact ParityExample.nerveSquare_restrict θ _ _ (chainValue_restrict (σ := σ) θ)

end HigherFusion.MapsExample

end
