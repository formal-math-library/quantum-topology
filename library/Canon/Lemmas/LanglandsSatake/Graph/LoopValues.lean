import Canon.LanglandsSatake.GraphComposition
import Canon.LanglandsStatement.Satake.SchubertVariety
import Canon.Lemmas.LanglandsSatake.Graph.LoopRelations
import Canon.Lemmas.LanglandsSatake.Graph.RelationOrth

/-!
# The values of the action and composition of graphs on loops

On the points of loops over any field the action of graphs on the lattice ambient is left
multiplication, its value at the trivial lattice the projection to the lattice, and composition
of graphs multiplication of loops.

## Main results

* `LanglandsSatake.graphPoint_loopPoint_graphAct`: `(Γ_g, h Λ₀) ↦ g h Λ₀`.
* `LanglandsSatake.graphPoint_graphLattice`: `Γ_g ↦ g Λ₀`.
* `LanglandsSatake.graphPoint_graphPair`: `(Γ_g, h Λ₀) ↦ (g Λ₀, g h Λ₀)`.
* `LanglandsSatake.graphPoint_graphComp_factor`: `(Γ_g, Γ_h) ↦ Γ_{g h}`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement
open LanglandsStatement.MatrixRealisation (subspacePoint)

universe u

namespace LanglandsSatake

variable {k : Type u} [CommRing k]

/-- The kernel of a matrix is the orthogonal of the span of its rows. -/
theorem ker_mulVecLin_eq_orth {K : Type*} [Field K] {ι : Type*} [Fintype ι] {d : ℕ}
    (M : Matrix (Fin d) ι K) :
    LinearMap.ker M.mulVecLin = Grassmannian.orth (Submodule.span K (Set.range M.row)) := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Grassmannian.mem_orth]
  refine ⟨fun h w hw => ?_, fun h => funext fun i => ?_⟩
  · induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      rw [dotProduct_comm]
      exact congrFun h i
    | zero => exact dotProduct_zero v
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]
  · have := h _ (Submodule.subset_span ⟨i, rfl⟩)
    rwa [dotProduct_comm] at this

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {K : Type u} [Field K] [Algebra k K]

/-- The point of a subspace has the orthogonal of the subspace as equations. -/
theorem isPointOf_subspacePoint {ι : Type u} [Fintype ι] (W : Submodule K (ι → K))
    (h : Module.finrank K W < Fintype.card ι + 1) :
    IsPointOf (subspacePoint (k := k) W h).left (Grassmannian.orth W) := by
  obtain ⟨hJ, hspan⟩ := (Grassmannian.exists_frame W).choose_spec.choose_spec
  refine ⟨⟨_, h⟩, ⟨Grassmannian.chartPoint (k := k) (Grassmannian.exists_frame W).choose _ hJ,
    Grassmannian.point_toBase _ _ _ _⟩, ?_, rfl⟩
  exact (pointsEquiv_chartPoint _ _ _ _).trans
    ((ker_mulVecLin_eq_orth _).trans (congrArg _ hspan))

/-- Equal maps over `k` from the spectrum of a field are points of the same subspace. -/
theorem isPointOf_left_of_eq {ι : Type u} [Fintype ι] {W : Submodule K (ι → K)}
    {h : Module.finrank K W < Fintype.card ι + 1}
    {f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ latticeFactor k ι}
    (e : f = subspacePoint W h) : IsPointOf f.left (Grassmannian.orth W) :=
  e ▸ isPointOf_subspacePoint W h

/-- The factors of the point of a graph are those of its subspaces. -/
theorem graphPoint_factor {M N : ℕ} (g : LoopGroup k H K) (hg : ρ.IsBounded N g)
    (j : Fin ρ.count) :
    graphPoint ρ M N g hg ≫ Pi.π _ j ≫ graphFactorι k (ρ.Slots j M) (ρ.Slots j (M + N)) =
      subspacePoint (graphWindow ρ M (M + N) g j) (finrank_graphWindow_lt ρ M (M + N) g j) := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Pi.lift_π _ j))).trans ?_
  ext1
  have := isOpenImmersion_graphFactorι k (ρ.Slots j M) (ρ.Slots j (M + N))
  exact IsOpenImmersion.lift_fac _ _ _

/-- The factors of the point of a loop are those of its windows. -/
theorem loopPoint_factor (N : ℕ) (g : LoopGroup k H K) (j : Fin ρ.count) :
    ρ.loopPoint N g ≫ Pi.π _ j = subspacePoint (ρ.window N g j) (ρ.finrank_window_lt N g j) :=
  Pi.lift_π _ j

/-- **The action of the graph of `g` on the lattice of `h` is `g h Λ₀`.** -/
theorem graphPoint_loopPoint_graphAct {M N : ℕ} {g h : LoopGroup k H K} (hg : ρ.IsBounded N g)
    (hh : ρ.IsBounded M h) :
    prod.lift (graphPoint ρ M N g hg) (ρ.loopPoint M h) ≫ graphAct ρ M (M + N) =
      ρ.loopPoint (M + N) (g * h) := by
  refine Pi.hom_ext _ _ fun j => Eq.trans ?_ (loopPoint_factor ρ (M + N) (g * h) j).symm
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ j))).trans ?_
  refine (prod.lift_map_assoc _ _ _ _ _).trans ?_
  ext1
  refine IsPointOf.unique ?_ (isPointOf_subspacePoint _ _)
  have hN : IsPointOf ((prod.lift (graphPoint ρ M N g hg ≫ Pi.π _ j)
      (ρ.loopPoint M h ≫ Pi.π _ j)).left ≫
        (prod.fst ≫ graphFactorι k (ρ.Slots j M) (ρ.Slots j (M + N))).left)
      (Grassmannian.orth (graphWindow ρ M (M + N) g j)) := by
    rw [← Over.comp_left, prod.lift_fst_assoc]
    exact isPointOf_left_of_eq ((Category.assoc _ _ _).trans (graphPoint_factor ρ g hg j))
  have hV : IsPointOf ((prod.lift (graphPoint ρ M N g hg ≫ Pi.π _ j)
      (ρ.loopPoint M h ≫ Pi.π _ j)).left ≫
        (prod.snd : _ ⟶ latticeFactor k (ρ.Slots j M)).left)
      (Grassmannian.orth (ρ.window M h j)) := by
    rw [← Over.comp_left, prod.lift_snd]
    exact isPointOf_left_of_eq (loopPoint_factor ρ M h j)
  rw [Over.comp_left]
  convert isPointOf_imageHom hN hV using 1
  ext η
  rw [mem_orth_relationImage_iff
    (fun w => (exists_graphWindow_window_iff ρ rfl hg hh j).symm), mem_relationImage]

/-- The window of the trivial lattice is defined over the ground field. -/
theorem extendSubmodule_window_one (N : ℕ) (j : Fin ρ.count) :
    Grassmannian.extendSubmodule K (ρ.window N (1 : LoopGroup k H k) j) =
      ρ.window N (1 : LoopGroup k H K) j := by
  have hgen : ∀ bi : Fin (ρ.size j) × ℕ,
      Grassmannian.vectorMap K (fun p : ρ.Slots j N =>
        (ρ.matrix (1 : LoopGroup k H k) j p.down.1 bi.1).coeff ((p.down.2.1 : ℤ) - N - bi.2)) =
        fun p : ρ.Slots j N =>
          (ρ.matrix (1 : LoopGroup k H K) j p.down.1 bi.1).coeff ((p.down.2.1 : ℤ) - N - bi.2) := by
    intro bi
    funext p
    rw [show ρ.matrix (1 : LoopGroup k H k) j = 1 from
      HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j),
      show ρ.matrix (1 : LoopGroup k H K) j = 1 from
        HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)]
    simp only [Grassmannian.vectorMap, Matrix.one_apply]
    by_cases h : p.down.1 = bi.1 <;>
      simp [h, HahnSeries.coeff_one, apply_ite (algebraMap k K)]
  apply le_antisymm
  · rw [Grassmannian.extendSubmodule, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, MatrixRealisation.window] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨bi, rfl⟩ := hv
      exact hgen bi ▸ Submodule.subset_span ⟨bi, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
    | smul c v _ hv =>
      rw [map_smul, ← algebraMap_smul K c]
      exact Submodule.smul_mem _ _ hv
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨bi, rfl⟩
    exact (congrArg (· ∈ Grassmannian.extendSubmodule K (ρ.window N (1 : LoopGroup k H k) j))
      (hgen bi)).mp
      (Grassmannian.vectorMap_mem_extendSubmodule (Submodule.subset_span ⟨bi, rfl⟩))

/-- The constant map to the trivial lattice at the spectrum of a field. -/
theorem originMap_spec (M : ℕ) :
    originMap ρ (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))) M =
      ρ.loopPoint M (1 : LoopGroup k H K) := by
  refine Pi.hom_ext _ _ fun j => Eq.trans ?_ (loopPoint_factor ρ M 1 j).symm
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (loopPoint_factor ρ M 1 j))).trans ?_
  ext1
  refine IsPointOf.unique ?_ (isPointOf_subspacePoint _ _)
  have key := (isPointOf_subspacePoint (k := k) (ρ.window M (1 : LoopGroup k H k) j)
    (ρ.finrank_window_lt M 1 j)).map K
  rw [Grassmannian.extendSubmodule_orth, extendSubmodule_window_one ρ M j] at key
  exact key

/-- **The lattice of the graph of `g` is `g Λ₀`.** -/
theorem graphPoint_graphLattice {M N : ℕ} {g : LoopGroup k H K} (hg : ρ.IsBounded N g) :
    graphPoint ρ M N g hg ≫ graphLattice ρ M (M + N) = ρ.loopPoint (M + N) g := by
  have ho : graphPoint ρ M N g hg ≫ originMap ρ (graphAmbient ρ M (M + N)) M =
      ρ.loopPoint M (1 : LoopGroup k H K) := by
    rw [← originMap_spec ρ M, originMap, originMap, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext1
    exact Over.w (graphPoint ρ M N g hg)
  rw [graphLattice, ← Category.assoc, prod.comp_lift, Category.comp_id, ho,
    graphPoint_loopPoint_graphAct ρ hg (isBounded_one ρ M), mul_one]

/-- The projection takes the closed point of the graph of a loop to that of its lattice. -/
theorem graphLattice_graphPoint_closedPoint [IsAlgClosed k] {M N : ℕ} {g : LoopGroup k H k}
    (hg : ρ.IsBounded N g) :
    (graphLattice ρ M (M + N)).left.base
        ((graphPoint ρ M N g hg).left.base (IsLocalRing.closedPoint k)) =
      ρ.loopClosedPoint (M + N) g := by
  rw [MatrixRealisation.loopClosedPoint, ← graphPoint_graphLattice ρ hg]
  rfl

/-- **The pair map at a graph and a lattice**: `(Γ_g, h Λ₀) ↦ (g Λ₀, g h Λ₀)`. -/
theorem graphPoint_graphPair {M N : ℕ} {g h : LoopGroup k H K} (hg : ρ.IsBounded N g)
    (hh : ρ.IsBounded M h) :
    prod.lift (graphPoint ρ M N g hg) (ρ.loopPoint M h) ≫ graphPair ρ M (M + N) =
      prod.lift (ρ.loopPoint (M + N) g) (ρ.loopPoint (M + N) (g * h)) := by
  rw [graphPair, prod.comp_lift, prod.lift_fst_assoc, graphPoint_graphLattice,
    graphPoint_loopPoint_graphAct ρ hg hh]

/-- **The composite of the graphs of `g` and `h` is that of `g h`**, on every factor. -/
theorem graphPoint_graphComp_factor {M N N' : ℕ} {g h : LoopGroup k H K}
    (hg : ρ.IsBounded N' g) (hh : ρ.IsBounded N h) (j : Fin ρ.count) :
    prod.lift (graphPoint ρ (M + N) N' g hg) (graphPoint ρ M N h hh) ≫
        graphComp ρ M (M + N) (M + N + N') ≫ Pi.π _ j ≫
          graphFactorι k (ρ.Slots j M) (ρ.Slots j (M + N + N')) =
      subspacePoint (graphWindow ρ M (M + N + N') (g * h) j)
        (finrank_graphWindow_lt ρ M (M + N + N') (g * h) j) := by
  rw [graphComp]
  erw [Pi.lift_π_assoc, Category.assoc, prod.lift_map_assoc]
  ext1
  refine IsPointOf.unique ?_ (isPointOf_subspacePoint _ _)
  have hN' : IsPointOf ((prod.lift (graphPoint ρ (M + N) N' g hg ≫ Pi.π _ j)
      (graphPoint ρ M N h hh ≫ Pi.π _ j)).left ≫
        (prod.fst ≫ graphFactorι k (ρ.Slots j (M + N)) (ρ.Slots j (M + N + N'))).left)
      (Grassmannian.orth (graphWindow ρ (M + N) (M + N + N') g j)) := by
    rw [← Over.comp_left, prod.lift_fst_assoc]
    exact isPointOf_left_of_eq ((Category.assoc _ _ _).trans (graphPoint_factor ρ g hg j))
  have hN : IsPointOf ((prod.lift (graphPoint ρ (M + N) N' g hg ≫ Pi.π _ j)
      (graphPoint ρ M N h hh ≫ Pi.π _ j)).left ≫
        (prod.snd ≫ graphFactorι k (ρ.Slots j M) (ρ.Slots j (M + N))).left)
      (Grassmannian.orth (graphWindow ρ M (M + N) h j)) := by
    rw [← Over.comp_left, prod.lift_snd_assoc]
    exact isPointOf_left_of_eq ((Category.assoc _ _ _).trans (graphPoint_factor ρ h hh j))
  rw [Over.comp_left]
  convert isPointOf_compHom hN' hN using 1
  ext x
  rw [← Sum.elim_comp_inl_inr x, mem_orth_relationComp_iff
    (fun u w => (exists_graphWindow_comp_iff ρ rfl rfl hh hg j).symm), mem_relationComp]

end LanglandsSatake

end
