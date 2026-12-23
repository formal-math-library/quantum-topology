import Canon.Lemmas.FoundationalLemmas.RegularBimodule.FromHomotopies
import Canon.Lemmas.InfinityCat.BarContraction.Composite
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCone
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.InertAssociative
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.RegularBimodule.WithoutMiddle
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# The algebra that acts on an algebra from both sides

Let the left module `N` be an algebra `A` as a bimodule over itself.  The cells of the double of an
interval other than the middle one are two copies of its cells, the second one read backwards.  So
the values of `A` on them are pairs of values of `A` and of the opposite algebra, and the tensor
products of these pairs are the values of the algebra that acts on `N`.

## Main definitions and results

* `InfinityCat.MirroredPair.IsTransport`, with `IsTransport.trans` and `IsTransport.of_comp`.
* `InfinityCat.MirroredPair.exists_halves`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherTheory

namespace InfinityCat.MirroredPair

section Homotopy

attribute [local instance] uliftCategory

variable {J : Type u} [Category.{0} J]

/-- The map to the associative ∞-operad of a functor to the associative operad. -/
def toAss (F : J ⥤ Assoc) : nerve J ⟶ assNerve.{u} where
  app _ := ↾fun x ↦ ULift.up (x ⋙ F)

/-- The homotopy of a natural transformation. -/
def homotopy {F G : J ⥤ Assoc} (α : F ⟶ G) : nerve J ⊗ Δ[1] ⟶ assNerve.{u} :=
  nerveHomotopy (Functor.whiskerRight α (ULift.upFunctor : Assoc ⥤ ULift.{u} Assoc)) ≫
    toAss ULift.downFunctor

variable {F G : J ⥤ Assoc} (α : F ⟶ G)

@[reassoc]
theorem ι₀_homotopy : ι₀ ≫ homotopy α = toAss F := by
  rw [homotopy, ι₀_nerveHomotopy_assoc]
  rfl

@[reassoc]
theorem ι₁_homotopy : ι₁ ≫ homotopy α = toAss G := by
  rw [homotopy, ι₁_nerveHomotopy_assoc]
  rfl

theorem component_homotopy (j : J) :
    SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ homotopy α) =
      ULift.up (ComposableArrows.mk₁ (α.app j)) := by
  refine (congrArg ((toAss (ULift.downFunctor : ULift.{u} Assoc ⥤ Assoc)).app _)
    (component_nerveHomotopy _ j)).trans (ULift.ext _ _ ?_)
  exact ComposableArrows.ext₁ rfl rfl (((Category.id_comp _).trans (Category.comp_id _)).symm)

end Homotopy

/-- Homotopies to the nerve of a category with equal ends and components are equal. -/
theorem homotopy_ext {J D : Type u} [Category.{0} J] [Category.{0} D]
    {H H' : nerve J ⊗ Δ[1] ⟶ nerve D} (h₀ : ι₀ ≫ H = ι₀ ≫ H') (h₁ : ι₁ ≫ H = ι₁ ≫ H')
    (h : ∀ j : J, SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ H) =
      SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ H')) : H = H' := by
  refine cylinder_hom_ext h₀ h₁ fun x ↦ ?_
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
  exact (component_eq_app_σ _ _).symm.trans ((h j).trans (component_eq_app_σ _ _))

variable {J : Type u} [Category.{0} J] {F G : J ⥤ Assoc} (α : F ⟶ G)

/-- On pointed finite sets it is the nerve of the underlying functor. -/
theorem toAss_comp_forgetMap (F : J ⥤ Assoc) :
    toAss F ≫ AssociativeCut.forgetMap.{u} = nerveMap (F ⋙ AssociativeCut.forgetOrders.{u}) :=
  rfl

/-- On pointed finite sets it is the homotopy of the underlying transformation. -/
theorem homotopy_comp_forgetMap : homotopy α ≫ AssociativeCut.forgetMap =
    nerveHomotopy (Functor.whiskerRight α AssociativeCut.forgetOrders.{u}) := by
  refine homotopy_ext (D := FinPtd.{u})
    ((ι₀_homotopy_assoc α _).trans ((toAss_comp_forgetMap F).trans (ι₀_nerveHomotopy _).symm))
    ((ι₁_homotopy_assoc α _).trans ((toAss_comp_forgetMap G).trans (ι₁_nerveHomotopy _).symm))
    fun j ↦ ?_
  refine ((congrArg (AssociativeCut.forgetMap.app _) (component_homotopy α j)).trans ?_).trans
    (component_nerveHomotopy _ j).symm
  exact ComposableArrows.ext₁ rfl rfl (((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- A homotopy with coCartesian components over one side of a prism of the base factors through
every such homotopy over the first side with the same start. -/
theorem exists_factor_over {X S K : SSet.{u}} {q : X ⟶ S} [Quasicategory S]
    (hq : IsCoCartesianFibration q) (a c : K ⊗ Δ[1] ⟶ X) (hac : ι₀ ≫ a = ι₀ ≫ c)
    (π : K ⊗ Δ[2] ⟶ S) (h₂ : K ◁ stdSimplex.δ 2 ≫ π = a ≫ q) (h₁ : K ◁ stdSimplex.δ 1 ≫ π = c ≫ q)
    (ha : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ a)))
    (hc : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ c))) :
    ∃ b : K ⊗ Δ[1] ⟶ X, b ≫ q = K ◁ stdSimplex.δ 0 ≫ π ∧ ι₀ ≫ b = ι₁ ≫ a ∧ ι₁ ≫ b = ι₁ ≫ c ∧
      ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ b)) := by
  have hι : ι₀ ≫ K ◁ stdSimplex.δ 0 ≫ π = (ι₁ ≫ a) ≫ q := by
    rw [← Category.assoc, ι₀_whiskerLeft_δ_zero, Category.assoc, h₂, Category.assoc]
  obtain ⟨d, hdq, hd₀, hd⟩ := hq.exists_coCartesian_homotopy (ι₁ ≫ a) _ hι
  obtain ⟨c', hc'q, hc'₀, hc'₁, hc'⟩ :=
    exists_composite_over hq.1 a d hd₀.symm π h₂ hdq.symm ha hd
  obtain ⟨e, he₀, he₁, heq, he⟩ := hq.exists_invertible_between_ends c' c
    (h₁.symm.trans hc'q.symm) (hac.symm.trans hc'₀.symm) hc' hc
  obtain ⟨b, hb₀, hb₁, hbq, hb⟩ := exists_coCartesian_composite hq.1 d e (hc'₁.symm.trans he₀.symm)
    (heq.trans (congrArg (fst _ _ ≫ ·) (by
      rw [← Category.assoc, hc'₁, Category.assoc]))) hd
    (isCoCartesianEdge_component_of_isInvertibleTransformation hq he)
  exact ⟨b, hbq.trans hdq, hb₀.trans hd₀, hb₁.trans he₁, hb⟩

/-- The objects `b` are the ends of a transport of the objects `a` along the pointed maps `α`. -/
def IsTransport {V : SSet.{u}} (q : V ⟶ NFin.{u}) {J : Type u} [Category.{0} J]
    {F G : J ⥤ FinPtd.{u}} (α : F ⟶ G) (a b : nerve J ⟶ V) : Prop :=
  ∃ d : nerve J ⊗ Δ[1] ⟶ V, d ≫ q = nerveHomotopy α ∧ ι₀ ≫ d = a ∧ ι₁ ≫ d = b ∧
    ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ d))

namespace IsTransport

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {J : Type u} [Category.{0} J]
  {F G H : J ⥤ FinPtd.{u}} {α : F ⟶ G} {β : G ⟶ H} {a b c : nerve J ⟶ V}

/-- Transports compose. -/
theorem trans (hq : InnerFibration q) (h : IsTransport q α a b) (h' : IsTransport q β b c) :
    IsTransport q (α ≫ β) a c := by
  obtain ⟨d, hdq, rfl, hd₁, hd⟩ := h
  obtain ⟨e, heq, he₀, rfl, he⟩ := h'
  obtain ⟨f, hfq, hf₀, hf₁, hf⟩ := exists_composite_over hq d e (hd₁.trans he₀.symm)
    (nervePrism α β) ((δ_two_nervePrism α β).trans hdq.symm)
    ((δ_zero_nervePrism α β).trans heq.symm) hd he
  exact ⟨f, hfq.trans (δ_one_nervePrism α β), hf₀, hf₁, hf⟩

/-- A transport along a composite is one from the ends of any transport along the first map. -/
theorem of_comp (hq : IsCoCartesianFibration q) (h : IsTransport q α a b)
    (h' : IsTransport q (α ≫ β) a c) : IsTransport q β b c := by
  obtain ⟨d, hdq, rfl, rfl, hd⟩ := h
  obtain ⟨e, heq, he₀, rfl, he⟩ := h'
  obtain ⟨f, hfq, hf₀, hf₁, hf⟩ := exists_factor_over hq d e he₀.symm (nervePrism α β)
    ((δ_two_nervePrism α β).trans hdq.symm) ((δ_one_nervePrism α β).trans heq.symm) hd he
  exact ⟨f, hfq.trans (δ_zero_nervePrism α β), hf₀, hf₁, hf⟩

end IsTransport

/-- Morphisms of the associative operad whose fibres are single elements are inert. -/
theorem isInert_forgetOrders {m n : Assoc} (f : m ⟶ n) (h : ∀ y, ∃ x, Ass.Hom.fibre f y = [x]) :
    FinPtd.IsInert (AssociativeCut.forgetOrders.{u}.map f) := fun y ↦ by
  obtain ⟨x, hx⟩ := h y
  exact ⟨x, (f.mem_fibre x y).1 (hx ▸ List.mem_singleton_self x),
    fun i hi ↦ List.mem_singleton.1 (hx ▸ (f.mem_fibre i y).2 hi)⟩

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {A : assNerve.{u} ⟶ V}

/-- An algebra carries the homotopy of a transformation that forgets entries to a transport. -/
theorem isTransport_homotopy (hA : IsOperadMap AssociativeCut.forgetMap q A)
    (h : ∀ j y, ∃ x, Ass.Hom.fibre (α.app j) y = [x]) :
    IsTransport q (Functor.whiskerRight α AssociativeCut.forgetOrders.{u}) (toAss F ≫ A)
      (toAss G ≫ A) := by
  refine ⟨homotopy α ≫ A, ?_, ι₀_homotopy_assoc α A, ι₁_homotopy_assoc α A, fun x ↦ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (homotopy α ≫ ·) hA.1).trans
      (homotopy_comp_forgetMap α))
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
    have he : SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ homotopy α ≫ A) =
        A.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ (α.app j))) :=
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
        ((SSet.yonedaEquiv_comp _ _).trans (congrArg (A.app _) (component_homotopy α j)))
    rw [he]
    exact (hA.2 _ (isInertEdgeOver_forgetMap (isInert_forgetOrders _ (h j)))).2

/-- The first copy in the values of an algebra on pairs is the algebra. -/
theorem isTransport_first (hA : IsOperadMap AssociativeCut.forgetMap q A) :
    IsTransport q (Functor.whiskerLeft (DeltaN.cut.{u} 1) (PointwiseTensor.copy 0))
      (toAss (cells ⋙ functor) ≫ A) (AssociativeCut.simplexMap ≫ cutNerve ≫ A) := by
  rw [AssociativeCut.cut_eq]
  exact isTransport_homotopy (Functor.whiskerLeft cells first) hA fun _ _ ↦ ⟨_, rfl⟩

/-- The second copy in the values of an algebra on pairs is the opposite algebra. -/
theorem isTransport_second (hA : IsOperadMap AssociativeCut.forgetMap q A) :
    IsTransport q (Functor.whiskerLeft (DeltaN.cut.{u} 1) (PointwiseTensor.copy 1))
      (toAss (cells ⋙ functor) ≫ A)
      (AssociativeCut.simplexMap ≫ cutNerve ≫ SSet.oppositeAlgebra A) := by
  rw [AssociativeCut.cut_eq]
  exact isTransport_homotopy (Functor.whiskerLeft cells second) hA fun _ _ ↦ ⟨_, rfl⟩

/-- Forgetting the middle cell of a double leaves the values of the algebra on pairs. -/
theorem isTransport_withoutMiddle (hA : IsOperadMap AssociativeCut.forgetMap q A) :
    IsTransport q (Functor.whiskerRight withoutMiddle AssociativeCut.forgetOrders.{u})
      (nerveMap DeltaN.double.op ≫ AssociativeCut.simplexMap ≫ cutNerve ≫ A)
      (toAss (cells ⋙ functor) ≫ A) :=
  isTransport_homotopy withoutMiddle hA fun _ _ ↦ ⟨_, rfl⟩

/-- Leaving out the marked entry of a family is a transport. -/
theorem isTransport_toOperad (hq : IsCoCartesianFibration q)
    (N : NDelta.{u} 1 ⟶ (selfTensored (pullback.snd q (NDelta.cut.{u} 1)) : SSet.{u}))
    (hN : N ≫ selfTensored.toBase _ = 𝟙 _) :
    IsTransport q (Functor.whiskerRight
        (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _) (DeltaN.cut.{u} 1))
      (N ≫ selfTensored.source _ ≫ pullback.fst q (NDelta.cut.{u} 1))
      (N ≫ selfTensored.toOperad _ ≫ pullback.fst q (NDelta.cut.{u} 1)) := by
  let p := pullback.snd q (NDelta.cut.{u} 1)
  let l : NDelta.{u} 1 ⊗ Δ[1] ⟶ pullback q (NDelta.cut.{u} 1) :=
    lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry (N ≫ (selfTensored p).ι)
  have hlp : l ≫ p =
      nerveHomotopy (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _) := by
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc, selfTensored.ι_map,
      reassoc_of% hN, NDelta.markedArrow, MonoidalClosed.uncurry_curry]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (CartesianMonoidalCategory.hom_ext _ (𝟙 _) ?_ ?_)).trans (Category.id_comp _)) <;> simp
  have hs {X Y Z W : SSet.{u}} (f : X ⟶ Y) (g : X ⟶ Z) (h : Z ⊗ Y ⟶ W) :
      lift f g ≫ lift (snd _ _) (fst _ _) ≫ h = lift g f ≫ h := by
    rw [comp_lift_assoc, lift_snd, lift_fst]
  have hl (i : Fin 2) : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l =
      N ≫ (selfTensored p).ι ≫ arrowEnd _ i := by
    rw [hs, lift_const_uncurry, Category.assoc]
  refine ⟨l ≫ pullback.fst q (NDelta.cut.{u} 1), ?_, ?_, ?_, fun x ↦ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ NDelta.cut.{u} 1) hlp).trans
        (nerveHomotopy_whiskerRight _ _))))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst q _) (hl 0)).trans
      (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst q _) (hl 1)).trans
      (Category.assoc _ _ _))
  · have hx : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ l ≫ pullback.fst q _) =
        (pullback.fst q (NDelta.cut.{u} 1)).app _ (ihomEdge ((N ≫ (selfTensored p).ι).app _ x)) :=
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
        ((SSet.yonedaEquiv_comp _ _).trans (congrArg _
          ((congrArg SSet.yonedaEquiv (hs _ _ _)).trans (ihomEdge_app _ x).symm)))
    exact hx ▸ (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
      (IsPullback.of_hasPullback q _) _).2 (selfTensored.isCoCartesianEdge_vertex (N.app _ x))

/-- A cell of a double other than the middle one is folded to the smaller of it and its mirror
image. -/
theorem fold_dropVal {n : ℕ} (i : Fin (2 * n + 1)) (y : Fin n) :
    ((dropVal n i).bind fun k ↦ some (finProdFinEquiv.symm k).2) = some y ↔
      min (i : ℕ) (2 * n - i) = y := by
  rw [dropVal]
  have := i.2
  have := y.2
  split_ifs <;> simp only [Option.bind_some, Option.bind_none, Equiv.symm_apply_apply,
    Option.some.injEq, Fin.ext_iff, false_iff, reduceCtorEq] <;> omega

/-- Pairing the mirrored cells of a double and forgetting the marked one sends a cell to the smaller
of it and its mirror image. -/
theorem pairing_skipMarked {X : (DeltaN.{u} 1)ᵒᵖ}
    (i : Fin (DeltaN.numCells (DeltaN.double.obj X.unop).shape))
    (j : Fin (DeltaN.numCells X.unop.shape)) :
    (DeltaN.pairing ≫ Functor.whiskerRight
        (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _) (DeltaN.cut.{u} 1)).app X i =
      some j ↔ min (i : ℕ) (2 * (X.unop.shape 0).len - i) = j := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv (DeltaN.double.obj X.unop).shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv X.unop.shape).surjective j
  rw [DeltaN.cellEquiv_one, DeltaN.cellEquiv_one]
  have h : (DeltaN.pairing ≫ Functor.whiskerRight
      (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _) (DeltaN.cut.{u} 1)).app X
        (DeltaN.cellEquiv (DeltaN.double.obj X.unop).shape c) =
      (DeltaN.cut.{u} 1).map (DeltaN.skipMarked.app X.unop).op
        (DeltaN.cellEquiv (DeltaN.addMarked.obj X.unop).shape fun k ↦
          DeltaN.pairCell (X.unop.shape k).len (c k)) :=
    congrArg (fun c' : DeltaN.Cell (DeltaN.double.obj X.unop).shape ↦
      (DeltaN.cut.{u} 1).map (DeltaN.skipMarked.app X.unop).op
        (DeltaN.cellEquiv (DeltaN.addMarked.obj X.unop).shape fun k ↦
          DeltaN.pairCell (X.unop.shape k).len (c' k))) (Equiv.symm_apply_apply _ c)
  refine (Eq.congr_left h).trans ((DeltaN.cut_map_eq_some_iff (DeltaN.skipMarked.app X.unop) _
    d).trans (Fin.forall_fin_one.trans ?_))
  change (Fin.last _).succAbove (d 0).castSucc ≤ (DeltaN.pairCell _ (c 0)).castSucc ∧
    (DeltaN.pairCell _ (c 0)).succ ≤ (Fin.last _).succAbove (d 0).succ ↔ _
  rw [Fin.succAbove_last]
  change (d 0 : ℕ) ≤ min (c 0 : ℕ) (2 * (X.unop.shape 0).len - c 0) ∧
    min (c 0 : ℕ) (2 * (X.unop.shape 0).len - c 0) + 1 ≤ (d 0 : ℕ) + 1 ↔ _
  omega

/-- Pointed maps with the same values are equal. -/
theorem heq_of_values {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    {g : FinPtd.of.{u} a ⟶ FinPtd.of b} {g' : FinPtd.of.{u} a' ⟶ FinPtd.of b'}
    (h : ∀ (i : Fin a) (j : Fin b), g i = some j ↔ g' (Fin.cast ha i) = some (Fin.cast hb j)) :
    HEq g g' := by
  subst ha hb
  exact heq_of_eq (funext fun i ↦ Option.ext fun j ↦ h i j)

/-- Forgetting the middle cell of a double and folding the two halves is pairing the mirrored cells
and forgetting the marked one. -/
theorem nerveHomotopy_withoutMiddle_fold :
    nerveHomotopy (Functor.whiskerRight withoutMiddle AssociativeCut.forgetOrders.{u} ≫
      Functor.whiskerLeft (cells ⋙ AssociativeCut.forgetOrders) PointwiseTensor.fold) =
    nerveHomotopy (DeltaN.pairing ≫ Functor.whiskerRight
      (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _) (DeltaN.cut.{u} 1)) := by
  have hN (X : DeltaN.{u} 1) : (X.shape 0).len = DeltaN.numCells X.shape :=
    (Fin.prod_univ_one fun k ↦ (X.shape k).len).symm
  refine nerveHomotopy_congr (congrArg (DeltaN.double.op ⋙ ·) AssociativeCut.cut_eq.symm)
    AssociativeCut.cut_eq.symm fun X ↦ heq_of_values.{u} (hN (DeltaN.double.obj X.unop)) (hN X.unop)
      fun i j ↦ ?_
  exact (fold_dropVal i j).trans (pairing_skipMarked (Fin.cast _ i) (Fin.cast _ j)).symm

/-- **The two halves of a bimodule.** Let `N` be the algebra `A` as a bimodule over itself. There is
a family of objects over two copies of the cells whose first copy is `A`, whose second copy is the
opposite algebra, and which folds to the algebra that acts on `N`. -/
theorem exists_halves [hq : IsSymmetricMonoidal q] (hA : IsOperadMap AssociativeCut.forgetMap q A)
    {B N} (hB : B.1 ≫ pullback.fst q (NDelta.cut.{u} 1) = AssociativeCut.simplexMap ≫ cutNerve ≫ A)
    (hN : IsRegularBimodule q B N) :
    ∃ E : NDelta.{u} 1 ⟶ V,
      IsTransport q (Functor.whiskerLeft (DeltaN.cut.{u} 1) (PointwiseTensor.copy 0)) E
        (AssociativeCut.simplexMap ≫ cutNerve ≫ A) ∧
      IsTransport q (Functor.whiskerLeft (DeltaN.cut.{u} 1) (PointwiseTensor.copy 1)) E
        (AssociativeCut.simplexMap ≫ cutNerve ≫ SSet.oppositeAlgebra A) ∧
      IsTransport q (Functor.whiskerLeft (DeltaN.cut.{u} 1) PointwiseTensor.fold) E
        (N.1 ≫ selfTensored.toOperad _ ≫ pullback.fst q (NDelta.cut.{u} 1)) := by
  refine ⟨_, isTransport_first hA, isTransport_second hA, ?_⟩
  have := isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) hq
  have hN' : N.1 ≫ selfTensored.toBase _ = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans N.2.isAlgebra.1
  obtain ⟨k, hkq, h₀, h₁, hk⟩ := IsTransport.trans hq.isCoCartesianFibration.1 hN
    (isTransport_toOperad hq.isCoCartesianFibration N.1 hN')
  rw [AssociativeCut.cut_eq]
  exact (isTransport_withoutMiddle hA).of_comp hq.isCoCartesianFibration
    ⟨k, hkq.trans nerveHomotopy_withoutMiddle_fold.symm, h₀.trans (congrArg (_ ≫ ·) hB), h₁, hk⟩

end InfinityCat.MirroredPair
