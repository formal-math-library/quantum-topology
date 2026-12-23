import Canon.Lemmas.FurtherTheory.QCModule.ModuleObjects
import Canon.Lemmas.FurtherTheory.RelativeTensor.SelfTensorProduct
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelColimits
import Canon.Lemmas.FoundationalLemmas.GoodDelta.OrdinalProduct
import Canon.Lemmas.InfinityCat.Boundary

/-!
# A functor that is the tensor product on pairs but is not balanced

Let `G` be an ordered monoid with greatest element `1`.  On the bar construction of its two actions
on itself there is the functor `(x, a₁, …, aₙ, y) ↦ (x * a₁ * ⋯ * aₙ * y) * (a₁ * ⋯ * aₙ)`.  It is
the product on pairs `(x, y)`, but it does not invert the coCartesian edges.

## Main results

* `FurtherTheory.UnbalancedProduct.exists_unbalanced`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace FurtherTheory.UnbalancedProduct

open InfinityCat InfinityCat.MonoidBar FoundationalLemmas.GoodDelta

variable {G : Type u} [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]

/-- The product of all entries of a family. -/
noncomputable def total (v : (nerve (OrderedElements (orderedBarFunctor G))) _⦋0⦌) : G :=
  segProd (k := ((nerveEquiv v).base.unop.shape 0).len) (nerveEquiv v).val 0
    ((nerveEquiv v).base.unop.shape 0).len

/-- If `1` is the greatest element, the product of all entries grows along the maps of the bar
construction. -/
theorem segProd_le_segProd_barMap (h : ∀ a : G, a ≤ 1) {m k : ℕ}
    (φ : Fin (m + 1) →o Fin (k + 1)) (x : Fin k → G) :
    segProd x 0 k ≤ segProd (barMap φ x) 0 m := by
  rw [segProd_barMap φ x 0 m (Nat.zero_le _) le_rfl,
    ← segProd_mul x (Nat.zero_le (φ (Fin.last m))) (Fin.is_le _),
    ← segProd_mul x (Nat.zero_le (φ 0)) (Fin.le_def.1 (φ.monotone (Fin.zero_le (Fin.last m))))]
  exact (mul_le_of_le_one_right' (h _)).trans (mul_le_of_le_one_left' (h _))

/-- If `1` is the greatest element, the product of all entries grows along every morphism. -/
theorem total_le (h : ∀ a : G, a ≤ 1) (e : (nerve (OrderedElements (orderedBarFunctor G))) _⦋1⦌) :
    total ((nerve (OrderedElements (orderedBarFunctor G))).δ 1 e) ≤
      total ((nerve (OrderedElements (orderedBarFunctor G))).δ 0 e) := by
  obtain ⟨⟨b, x⟩, ⟨c, y⟩, ⟨f, hf⟩, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (segProd_le_segProd_barMap h (f.unop 0).toOrderHom x).trans (segProd_le_segProd hf 0 _)

/-- The family of `[1]` with the one entry `a`. -/
def single (a : G) : (nerve (OrderedElements (orderedBarFunctor G))) _⦋0⦌ :=
  nerveEquiv.symm ⟨op (DeltaN.corolla 1), fun _ : Fin 1 => a⟩

/-- Each of the two cells of `[2]` gives a coCartesian edge from `(a, a)` to `a`. -/
theorem exists_isCoCartesianEdge_single (a : G) (c : Fin 2) :
    ∃ e : (nerve (OrderedElements (orderedBarFunctor G))) _⦋1⦌,
      IsCoCartesianEdge (orderedBarProj G) e ∧
        (nerve (OrderedElements (orderedBarFunctor G))).δ 0 e = single a ∧
          (orderedBarProj G).app _ e = (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => c).edge := by
  let w : Fin 2 → G := fun _ => a
  have h : (orderedBarFunctor G).map (DeltaN.cellHom.{u} (fun _ => ⦋2⦌) fun _ => c).op w =
      (fun _ => a : Fin 1 → G) :=
    funext fun j => orderedBarFunctor_map_cellHom (fun _ => ⦋2⦌) (fun _ => c) w j
  refine ⟨ComposableArrows.mk₁ (show (⟨op (DeltaN.of fun _ => ⦋2⦌), w⟩ :
      OrderedElements (orderedBarFunctor G)) ⟶ ⟨op (DeltaN.corolla 1), fun _ : Fin 1 => a⟩ from
        ⟨(DeltaN.cellHom.{u} (fun _ => ⦋2⦌) fun _ => c).op, h.le⟩),
    (OrderedElements.isCoCartesianEdge_iff _ _).2 h, ComposableArrows.ext₀ rfl, ?_⟩
  exact CategoryTheory.nerveMap_app_mk₁ _ _

variable (G) in
/-- The bar construction of the two actions of `G` on itself. -/
noncomputable abbrev bar : SSet.{u} :=
  pullback (leftModuleOfFunctor.toAlgebra (reversedMonoidal (orderedBarProj G)) (𝟙 _))
    (leftModuleOfFunctor.toAlgebra (orderedBarProj G) (𝟙 _))

/-- The first cell of `[2]` forgets the marked last entry. -/
theorem cellEdge_zero :
    (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)).edge =
      ihomEdge (NDelta.markedArrow.{u}.app _ (NDelta.corolla 1)) := by
  refine Eq.symm ((ihomEdge_markedArrow _).trans ?_)
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
  refine congrArg Quiver.Hom.op (funext fun k => ?_)
  ext i : 3
  fin_cases i <;> rfl

/-- Every element is the scalar of an object of the bar construction over `[1]`. -/
theorem exists_object (a : G) : ∃ z : (bar G) _⦋0⦌,
    (leftModuleOfFunctor.toAlgebra (reversedMonoidal (orderedBarProj G)) (𝟙 _)).app _
      ((pullback.fst _ _ : bar G ⟶ _).app _ z) = single a := by
  obtain ⟨e, he, h₀, hb⟩ := exists_isCoCartesianEdge_single a 0
  obtain ⟨y, hy, -⟩ := ModuleObjects.exists_vertex (q := orderedBarProj G) (f := 𝟙 _) (single a) he h₀
    (hb.trans cellEdge_zero)
  obtain ⟨e', he', h₀', hb'⟩ := exists_isCoCartesianEdge_single a 1
  have hr : (reversedMonoidal (orderedBarProj G)).app _ (single a) = NDelta.corolla 1 :=
    NDelta.reverse_app_pt fun _ => ⦋1⦌
  obtain ⟨x, hx, -⟩ := ModuleObjects.exists_vertex (q := reversedMonoidal (orderedBarProj G))
    (f := 𝟙 _) (single a) ((ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff _ _).2 he') h₀'
    (((congrArg ((NDelta.reverse 1).app _) hb').trans ((NDelta.reverse_app_cellEdge_two 1).trans
      cellEdge_zero)).trans (congrArg (fun v => ihomEdge (NDelta.markedArrow.app _ v)) hr.symm))
  obtain ⟨z, hz, -⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (leftModuleOfFunctor.toAlgebra (reversedMonoidal (orderedBarProj G)) (𝟙 _))
    (leftModuleOfFunctor.toAlgebra (orderedBarProj G) (𝟙 _))) (Δ := op ⦋0⦌) x y (hx.trans hy.symm)
  exact ⟨z, (congrArg _ hz).trans hx⟩

/-- The element of an object does not change along an invertible edge. -/
theorem elementVal_eq_of_isInvertibleEdge {x y : (orderedUnderlying G) _⦋0⦌} {e : Edge x y}
    (he : InfinityCat.IsInvertibleEdge e) : elementVal x = elementVal y := by
  have h {x y : (orderedUnderlying G) _⦋0⦌} (e : Edge x y) : elementVal x ≤ elementVal y := by
    have := nerve_le_of_edge (underlyingIso G).hom e.edge
    rwa [e.src_eq, e.tgt_eq] at this
  obtain ⟨g, -⟩ := he
  exact le_antisymm (h e) (h g)

/-- The product of the entries of a family over `[0]` is `1`. -/
theorem total_eq_one {v : (nerve (OrderedElements (orderedBarFunctor G))) _⦋0⦌}
    (hv : (orderedBarProj G).app _ v = NDelta.pt fun _ => ⦋0⦌) : total v = 1 := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
  have hb : x.base = op (DeltaN.of fun _ => ⦋0⦌) := nerveEquiv.symm.injective
    ((CategoryTheory.nerveMap_app_mk₀ _ _).symm.trans hv)
  have hl : (x.base.unop.shape 0).len = 0 := by rw [hb]
  exact (congrArg (segProd (k := (x.base.unop.shape 0).len) x.val 0) hl).trans (segProd_self _ 0)

/-- The product of the entries of a family over `[1]` is its entry. -/
theorem total_single (a : G) : total (single a) = a :=
  segProd_succ (k := 1) (fun _ => a) 0 Nat.one_pos

variable (G) in
/-- The map of the bar construction to `N(Δᵒᵖ)`. -/
noncomputable abbrev toBase : bar G ⟶ NDelta.{u} 1 :=
  barToBase (orderedBarProj G)
    (leftModuleOfFunctor.toAlgebra (reversedMonoidal (orderedBarProj G)) (𝟙 _))
    (leftModuleOfFunctor.toAlgebra (orderedBarProj G) (𝟙 _))

variable (G) in
/-- The scalars of an object of the bar construction. -/
noncomputable abbrev scalars : bar G ⟶ nerve (OrderedElements (orderedBarFunctor G)) :=
  pullback.fst _ _ ≫ leftModuleOfFunctor.toAlgebra (reversedMonoidal (orderedBarProj G)) (𝟙 _)

theorem scalars_comp : scalars G ≫ orderedBarProj G = toBase G :=
  Category.assoc _ _ _

variable (G) in
/-- The bar construction is a coCartesian fibration over `N(Δᵒᵖ)`. -/
theorem isCoCartesianFibration_toBase : IsCoCartesianFibration (toBase G) := by
  have hp : IsDeltaMonoidal 1 (orderedBarProj G) := isDeltaMonoidal_orderedBarProj G
  have hl := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hp (f := 𝟙 _)
    ⟨Category.id_comp _, fun _ he => he⟩
  have hr := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp.reversedMonoidal
    hp.reversedMonoidal (f := 𝟙 _) ⟨Category.id_comp _, fun _ he => he⟩
  exact (StableRelativeTensor.isCoCartesianFibration_and_components hp.isCoCartesianFibration
    (RightTensored.isCoCartesianFibration hr) hl.isCoCartesianFibration
    (RightTensored.isCoCartesianEdge_map hr) hl.isCoCartesianEdge_map hl.isIsofibration).1

/-- **A functor that is the tensor product on pairs but is not balanced.**  Let `P` be a functor to
`G` on the bar construction that inverts the coCartesian edges.  If `1` is the greatest element of
`G` and `G` is cancellative and not trivial, then some functor agrees with `P` over `[0]` without
inverting every coCartesian edge. -/
theorem exists_unbalanced [IsLeftCancelMul G] (h : ∀ a : G, a ≤ 1) {a : G} (ha : a ≠ 1)
    {P : bar G ⟶ (orderedUnderlying G)}
    (hP : ∀ e, IsCoCartesianEdge (toBase G) e →
      InfinityCat.IsInvertibleEdge (Edge.mk' (P.app _ e))) :
    ∃ F : bar G ⟶ orderedUnderlying G,
      (fibre (toBase G) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ F =
          (fibre (toBase G) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P ∧
        ∃ e, IsCoCartesianEdge (toBase G) e ∧
          ¬ InfinityCat.IsInvertibleEdge (Edge.mk' (F.app _ e)) := by
  let val : (bar G) _⦋0⦌ → G := fun z => elementVal (P.app _ z) * total ((scalars G).app _ z)
  have hval : ∀ e : (bar G) _⦋1⦌, val ((bar G).δ 1 e) ≤ val ((bar G).δ 0 e) := fun e => by
    refine mul_le_mul' (nerve_le_of_edge (P ≫ (underlyingIso G).hom) e) ?_
    rw [δ_naturality_apply, δ_naturality_apply]
    exact total_le h _
  let F : bar G ⟶ orderedUnderlying G := nerveHomMk val hval ≫ (underlyingIso G).inv
  have hF : ∀ z, elementVal (F.app _ z) = val z := fun z => by
    have e : F ≫ (underlyingIso G).hom = nerveHomMk val hval := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (congrArg (fun φ : bar G ⟶ nerve G => nerveEquiv (φ.app _ z)) e).trans
      ((congrArg nerveEquiv (nerveHomMk_app_zero val hval z)).trans (Equiv.apply_symm_apply _ _))
  have h₀ : ∀ z, (toBase G).app _ z = NDelta.pt (fun _ => ⦋0⦌) → val z = elementVal (P.app _ z) :=
    fun z hz => (congrArg (_ * ·) (total_eq_one ((congrArg (fun φ => φ.app (op ⦋0⦌) z)
      scalars_comp).trans hz))).trans (mul_one _)
  refine ⟨F, ?_, ?_⟩
  · refine (cancel_mono (underlyingIso G).hom).1 (nerve_hom_ext fun v => nerveEquiv.injective ?_)
    exact (hF v.1).trans (h₀ v.1 ((vertex_mem_fibre_iff _ _ _).1 v.2))
  · obtain ⟨z, hz⟩ := exists_object a
    obtain ⟨e, he₁, heb, hec⟩ := (isCoCartesianFibration_toBase G).2 z
      (NDelta.edgeOf.{u} (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).edge (by
        rw [Edge.src_eq, ← scalars_comp]
        exact (congrArg ((orderedBarProj G).app _) hz).symm)
    refine ⟨e, hec, fun hi => ha ?_⟩
    have hz' : (toBase G).app _ ((bar G).δ 0 e) = NDelta.pt fun _ => ⦋0⦌ := by
      rw [δ_naturality_apply, heb, Edge.tgt_eq]
    have e₁ := elementVal_eq_of_isInvertibleEdge hi
    have e₂ := elementVal_eq_of_isInvertibleEdge (hP e hec)
    rw [← δ_naturality_apply, ← δ_naturality_apply, he₁] at e₁ e₂
    rw [hF, hF, h₀ _ hz', ← e₂] at e₁
    refine mul_left_cancel (a := elementVal (P.app _ z)) (Eq.trans ?_ (e₁.trans (mul_one _).symm))
    exact congrArg (_ * ·) ((total_single a).symm.trans (congrArg total hz.symm))

end FurtherTheory.UnbalancedProduct
