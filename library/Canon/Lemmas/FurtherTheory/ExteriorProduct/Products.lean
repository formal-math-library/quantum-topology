import Canon.InfinityCat.ExteriorProduct
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Balance

/-!
# Exterior products in a monoidal infinity-category

For monoidal functors `hB : B ⟶ E` and `hC : C ⟶ E` that agree on `A` an exterior product exists
and is unique up to natural equivalence.  On pairs `(b, c)` it is `hB b ⊗ hC c`, and it inverts the
edges of the bar construction that are coCartesian over the base.  Followed by a monoidal functor
`e : E ⟶ E'` it is the exterior product of `hB ≫ e` and `hC ≫ e`.

## Main results

* `FurtherTheory.ExteriorProduct.exists_isExteriorProduct`
* `FurtherTheory.ExteriorProduct.isExteriorProduct_iff`
* `FurtherTheory.ExteriorProduct.value_pair`
* `FurtherTheory.ExteriorProduct.value_barEnds`
* `FurtherTheory.ExteriorProduct.isInvertibleEdge_app`
* `FurtherTheory.ExteriorProduct.isExteriorProduct_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.ExteriorProduct

/-- The outer arrows start at the interval with two further vertices. -/
theorem outerArrow_arrowEnd_zero :
    NDelta.outerArrow.{u} ≫ arrowEnd _ 0 = NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked.{u} := by
  rw [NDelta.outerArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact (ι₀_nerveHomotopy _).trans rfl

/-- The outer arrows end at `[1]`. -/
theorem outerArrow_arrowEnd_one :
    NDelta.outerArrow.{u} ≫ arrowEnd _ 1 = SSet.const (NDelta.corolla 1) := by
  rw [NDelta.outerArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  refine (ι₁_nerveHomotopy _).trans ?_
  exact nerveMap_const (op (DeltaN.corolla.{u} 1))

/-- The edge of the outer arrow at `[0]` is the long edge of `[2]`. -/
theorem ihomEdge_outerArrow_zero :
    ihomEdge (NDelta.outerArrow.{u}.app _ (NDelta.pt fun _ => ⦋0⦌)) =
      (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 3))).edge :=
  (ihomEdge_curry_nerveHomotopy _ (op (DeltaN.of fun _ => ⦋0⦌))).trans
    (congrArg (fun φ => ComposableArrows.mk₁ φ)
      (congrArg Quiver.Hom.op (funext fun k => by ext i : 3; fin_cases i <;> rfl)))

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E}

/-- The values of the squares lie in the underlying infinity-category. -/
theorem value_comp (qE : E ⟶ NDelta.{u} 1) :
    exteriorSquares.value qE ≫ qE = SSet.const (NDelta.corolla 1) := by
  have h := congrArg (· ≫ snd _ _) (pullback.condition :
    pullback.fst _ _ ≫ _ = (pullback.snd _ _ : exteriorSquares qE ⟶ _) ≫ _)
  simp only [Category.assoc, lift_snd] at h
  rw [exteriorSquares.value, Category.assoc, Category.assoc, ← map_arrowEnd,
    reassoc_of% h, outerArrow_arrowEnd_one, comp_const, comp_const]

/-- The objects of the bar construction with a square on their images and a tensor product of its
entries are trivially fibred over the objects. -/
theorem trivialFibrations_fst (hE : IsDeltaMonoidal 1 qE) (hhB : IsMonoidalFunctor qB qE hB)
    (hhC : IsMonoidalFunctor qC qE hC) (hfg : f ≫ hB = g ≫ hC) :
    trivialFibrations
      (pullback.fst (functorBar.sides qB qC f g hB hC) (exteriorSquares.sides qE)) :=
  trivialFibrations_bar hE outerArrow_arrowEnd_zero hhB hhC hfg

/-- **An exterior product exists** for every commutative square of monoidal functors to a monoidal
infinity-category. -/
theorem exists_isExteriorProduct (hE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f)
    (hg : IsMonoidalFunctor p qC g) (hhB : IsMonoidalFunctor qB qE hB)
    (hhC : IsMonoidalFunctor qC qE hC) (hfg : f ≫ hB = g ≫ hC) :
    ∃ P, IsExteriorProduct qB qC qE f g hB hC p P := by
  obtain ⟨P, hP⟩ := exists_value hE.isCoCartesianFibration
    (trivialFibrations_fst hE hhB hhC hfg) (value_comp qE)
  exact ⟨P, hf, hg, hhB, hhC, hfg, (hP P).2 (areNaturallyEquivalent_refl P)⟩

/-- **Exterior products are unique**: in a monoidal infinity-category the exterior products are the
maps naturally equivalent to one of them. -/
theorem isExteriorProduct_iff (hE : IsDeltaMonoidal 1 qE)
    {P P' : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P) :
    IsExteriorProduct qB qC qE f g hB hC p P' ↔ AreNaturallyEquivalent P P' := by
  have := hE.isCoCartesianFibration.1
  have := quasicategory_fibre qE (NDelta.corolla 1)
  obtain ⟨hf, hg, hhB, hhC, hfg, h⟩ := hP
  obtain ⟨P₀, hP₀⟩ := exists_value hE.isCoCartesianFibration
    (trivialFibrations_fst hE hhB hhC hfg) (value_comp qE)
  exact ⟨fun h' => ((hP₀ P).1 h).symm.trans ((hP₀ P').1 h'.2.2.2.2.2),
    fun h' => ⟨hf, hg, hhB, hhC, hfg, (hP₀ P').2 (((hP₀ P).1 h).trans h')⟩⟩

variable {T : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
  (deltaUnderlying 1 qE : SSet.{u})} {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}

/-- **The exterior product of a pair is the tensor product of its images**: on a family of pairs
`(b, c)`, of objects of the bar construction over `[0]`, an exterior product is `hB b ⊗ hC c`. -/
theorem value_pair (hT : IsMonoidalProduct qE T) (hP : IsExteriorProduct qB qC qE f g hB hC p P)
    {K : SSet.{u}} (k : K ⟶ functorBar qB qC f g)
    (hk : k ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.toAlgebra qB f ≫ p =
      SSet.const (NDelta.pt fun _ => ⦋0⦌)) {b c : K ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hb : b ≫ (deltaUnderlying 1 qE).ι =
      k ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.source qB f ≫ hB)
    (hc : c ≫ (deltaUnderlying 1 qE).ι =
      k ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.source qC g ≫ hC) :
    AreNaturallyEquivalent (CartesianMonoidalCategory.lift b c ≫ T) (k ≫ P) :=
  areNaturallyEquivalent_value hT outerArrow_arrowEnd_zero outerArrow_arrowEnd_one
    ihomEdge_outerArrow_zero hP.1.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2 k hk hb hc

/-- The images in `E` of the marked objects of `B` and of `C` form two maps to the underlying
infinity-category. -/
theorem exists_markedImages (hf : f ≫ qB = p) (hg : g ≫ qC = p) (hhB : hB ≫ qE = qB)
    (hhC : hC ≫ qE = qC) :
    ∃ (b : (tensoredUnderlying p (rightModuleOfFunctor.toAlgebra qB f) : SSet.{u}) ⟶
        (deltaUnderlying 1 qE : SSet.{u}))
      (c : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra qC g) : SSet.{u}) ⟶
        (deltaUnderlying 1 qE : SSet.{u})),
      b ≫ (deltaUnderlying 1 qE).ι =
          (tensoredUnderlying p _).ι ≫ rightModuleOfFunctor.source qB f ≫ hB ∧
        c ≫ (deltaUnderlying 1 qE).ι =
          (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source qC g ≫ hC := by
  have hb : ((tensoredUnderlying p (rightModuleOfFunctor.toAlgebra qB f)).ι ≫
      rightModuleOfFunctor.source qB f ≫ hB) ≫ qE = SSet.const (NDelta.corolla 1) := by
    have h : rightModuleOfFunctor.source qB f ≫ qB =
        (rightModuleOfFunctor.toAlgebra qB f ≫ p) ≫ NDelta.addMarkedFirst := by
      rw [rightModuleOfFunctor.source, Category.assoc, rightSelfTensored.source_comp, ← hf]
      exact (pullback.condition_assoc (g := rightSelfTensored.toOperad qB)
        (qB ≫ NDelta.addMarkedFirst)).symm
    rw [Category.assoc, Category.assoc, hhB, h, ← Category.assoc, fibre_ι_comp, SSet.const_comp]
    exact congrArg SSet.const (nerveEquiv.injective rfl)
  have hc : ((tensoredUnderlying p (leftModuleOfFunctor.toAlgebra qC g)).ι ≫
      leftModuleOfFunctor.source qC g ≫ hC) ≫ qE = SSet.const (NDelta.corolla 1) := by
    have h : leftModuleOfFunctor.source qC g ≫ qC =
        (leftModuleOfFunctor.toAlgebra qC g ≫ p) ≫ NDelta.addMarked := by
      rw [leftModuleOfFunctor.source, Category.assoc, selfTensored.source_comp, ← hg]
      exact (pullback.condition_assoc (g := selfTensored.toOperad qC)
        (qC ≫ NDelta.addMarked)).symm
    rw [Category.assoc, Category.assoc, hhC, h, ← Category.assoc, fibre_ι_comp, SSet.const_comp]
    exact congrArg SSet.const (nerveEquiv.injective rfl)
  exact ⟨Subcomplex.lift _ (range_le_fibre qE _ _ hb), Subcomplex.lift _ (range_le_fibre qE _ _ hc),
    Subcomplex.lift_ι _ _, Subcomplex.lift_ι _ _⟩

/-- The first projection of the bar construction over `[0]`. -/
theorem barEnds_fst {M N : SSet.{u}} (r : M ⟶ A) (l : N ⟶ A) :
    barEnds p r l ≫ fst _ _ ≫ (tensoredUnderlying p r).ι =
      (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ pullback.fst r l :=
  rfl

/-- The second projection of the bar construction over `[0]`. -/
theorem barEnds_snd {M N : SSet.{u}} (r : M ⟶ A) (l : N ⟶ A) :
    barEnds p r l ≫ snd _ _ ≫ (tensoredUnderlying p l).ι =
      (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ pullback.snd r l :=
  rfl

/-- **Over `[0]` an exterior product is the tensor product** of the images of the two marked
objects. -/
theorem value_barEnds (hT : IsMonoidalProduct qE T)
    (hP : IsExteriorProduct qB qC qE f g hB hC p P)
    {b : (tensoredUnderlying p (rightModuleOfFunctor.toAlgebra qB f) : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})}
    {c : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra qC g) : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})}
    (hb : b ≫ (deltaUnderlying 1 qE).ι =
      (tensoredUnderlying p _).ι ≫ rightModuleOfFunctor.source qB f ≫ hB)
    (hc : c ≫ (deltaUnderlying 1 qE).ι =
      (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source qC g ≫ hC) :
    AreNaturallyEquivalent
      (barEnds p (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g) ≫
        (b ⊗ₘ c) ≫ T)
      ((fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g)) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P) := by
  have h := value_pair hT hP (fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
    (leftModuleOfFunctor.toAlgebra qC g)) (NDelta.pt fun _ => ⦋0⦌)).ι (fibre_ι_comp _ _)
    (b := barEnds p _ _ ≫ fst _ _ ≫ b) (c := barEnds p _ _ ≫ snd _ _ ≫ c) ?_ ?_
  · rwa [← comp_lift, Category.assoc, lift_fst_comp_snd_comp] at h
  · rw [Category.assoc, Category.assoc, hb, reassoc_of% barEnds_fst]
  · rw [Category.assoc, Category.assoc, hc, reassoc_of% barEnds_snd]

/-- **An exterior product is balanced**: it carries the edges of the bar construction that are
coCartesian over the base to invertible edges. -/
theorem isInvertibleEdge_app (hE : IsDeltaMonoidal 1 qE) (hp : IsCoCartesianFibration p)
    (hqB : IsCoCartesianFibration qB) (hqC : IsCoCartesianFibration qC)
    (hP : IsExteriorProduct qB qC qE f g hB hC p P) {e : (functorBar qB qC f g) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) e) :
    IsInvertibleEdge (Edge.mk' (P.app _ e)) := by
  obtain ⟨hf, hg, hhB, hhC, hfg, h⟩ := hP
  exact isInvertibleEdge_app_of_value hE outerArrow_arrowEnd_zero outerArrow_arrowEnd_one hp hqB hqC
    hf hg hhB hhC hfg h he

section Composites

variable {E' : SSet.{u}} {qE' : E' ⟶ NDelta.{u} 1} {e : E ⟶ E'}

/-- A monoidal functor maps the action from the right on the source to that on the target. -/
theorem range_rightSelfTensored_le (he : IsMonoidalFunctor qE qE' e) :
    Subcomplex.range ((rightSelfTensored qE).ι ≫ (ihom (Δ[1] : SSet.{u})).map e) ≤
      rightSelfTensored qE' := by
  refine rightSelfTensored.range_le _ ?_ fun y => ?_
  · rw [Category.assoc, ← Functor.map_comp, he.1, rightSelfTensored.ι_map]
    simp only [Category.assoc, reassoc_of% (map_arrowEnd e 1), he.1]
    simp [rightSelfTensored.toBase, rightSelfTensored.toOperad]
  · rw [NatTrans.comp_app_apply, ihomEdge_map_app]
    exact he.2 _ (rightSelfTensored.isCoCartesianEdge_vertex y)

/-- A monoidal functor maps the action from the left on the source to that on the target, as a
monoidal functor. -/
theorem exists_selfTensoredMap (he : IsMonoidalFunctor qE qE' e) (hE : IsCoCartesianFibration qE)
    (hE' : IsCoCartesianFibration qE') :
    ∃ S : (selfTensored qE : SSet.{u}) ⟶ selfTensored qE',
      S ≫ (selfTensored qE').ι = (selfTensored qE).ι ≫ (ihom (Δ[1] : SSet.{u})).map e ∧
        S ≫ selfTensored.source qE' = selfTensored.source qE ≫ e ∧
          IsMonoidalFunctor (selfTensored.toBase qE) (selfTensored.toBase qE') S := by
  have hr : Subcomplex.range ((selfTensored qE).ι ≫ (ihom (Δ[1] : SSet.{u})).map e) ≤
      selfTensored qE' := by
    refine selfTensored.range_le _ ?_ fun y => ?_
    · rw [Category.assoc, ← Functor.map_comp, he.1, selfTensored.ι_map]
      simp only [Category.assoc, reassoc_of% (map_arrowEnd e 1), he.1]
      simp [selfTensored.toBase, selfTensored.toOperad]
    · rw [NatTrans.comp_app_apply, ihomEdge_map_app]
      exact he.2 _ (selfTensored.isCoCartesianEdge_vertex y)
  have hs : Subcomplex.lift _ hr ≫ selfTensored.source qE' = selfTensored.source qE ≫ e := by
    rw [selfTensored.source, reassoc_of% Subcomplex.lift_ι _ hr, map_arrowEnd, selfTensored.source,
      Category.assoc]
  refine ⟨Subcomplex.lift _ hr, Subcomplex.lift_ι _ _, hs, ?_, fun x hx =>
    selfTensored.isCoCartesianEdge_toBase hE' ?_⟩
  · rw [selfTensored.toBase, selfTensored.toOperad, Category.assoc,
      reassoc_of% Subcomplex.lift_ι _ hr, reassoc_of% (map_arrowEnd e 1), he.1]
    rfl
  · rw [← NatTrans.comp_app_apply, hs, NatTrans.comp_app_apply]
    exact he.2 _ (selfTensored.isCoCartesianEdge_source hE hx)

/-- A monoidal functor carries the squares of exterior products to squares, with their sides and
values. -/
theorem exists_exteriorSquaresMap (he : IsMonoidalFunctor qE qE' e)
    (hE : IsCoCartesianFibration qE) (hE' : IsCoCartesianFibration qE') :
    ∃ M : exteriorSquares qE ⟶ exteriorSquares qE',
      M ≫ exteriorSquares.sides qE' = exteriorSquares.sides qE ≫
        ((ihom (Δ[1] : SSet.{u})).map e ⊗ₘ (ihom (Δ[1] : SSet.{u})).map e) ∧
      M ≫ exteriorSquares.value qE' = exteriorSquares.value qE ≫ e := by
  obtain ⟨S, hSι, hS₀, hS⟩ := exists_selfTensoredMap he hE hE'
  let R : (rightSelfTensored (selfTensored.toBase qE) : SSet.{u}) ⟶
      rightSelfTensored (selfTensored.toBase qE') :=
    Subcomplex.lift _ (range_rightSelfTensored_le hS)
  have hRι : R ≫ (rightSelfTensored (selfTensored.toBase qE')).ι =
      (rightSelfTensored (selfTensored.toBase qE)).ι ≫ (ihom (Δ[1] : SSet.{u})).map S :=
    Subcomplex.lift_ι _ _
  have hR₁ : R ≫ rightSelfTensored.toOperad (selfTensored.toBase qE') =
      rightSelfTensored.toOperad (selfTensored.toBase qE) ≫ S := by
    rw [rightSelfTensored.toOperad, reassoc_of% hRι, map_arrowEnd]
    rfl
  have hR₀ : R ≫ rightSelfTensored.source (selfTensored.toBase qE') =
      rightSelfTensored.source (selfTensored.toBase qE) ≫ S := by
    rw [rightSelfTensored.source, reassoc_of% hRι, map_arrowEnd]
    rfl
  have hc : Subcomplex.range ((coCartesianArrows qE).ι ≫ (ihom (Δ[1] : SSet.{u})).map e) ≤
      coCartesianArrows qE' :=
    range_le_fullSubcomplex _ fun y => by
      rw [Set.mem_ofPred_eq, NatTrans.comp_app_apply, ihomEdge_map_app]
      exact he.2 _ ((vertex_mem_fullSubcomplex_iff _).1 y.2)
  let M : exteriorSquares qE ⟶ exteriorSquares qE' :=
    pullback.map _ _ _ _ (Subcomplex.lift _ hc) R
      (e ⊗ₘ 𝟙 ((ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1)))
      (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
          rw [reassoc_of% Subcomplex.lift_ι _ hc, map_arrowEnd]
        · simp only [Category.assoc, tensorHom_snd, lift_snd, Category.comp_id]
          rw [reassoc_of% Subcomplex.lift_ι _ hc, ← Functor.map_comp, he.1])
      (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
          rw [reassoc_of% hR₀, hS₀]
        · simp only [Category.assoc, tensorHom_snd, lift_snd, Category.comp_id]
          rw [rightSelfTensored.toBase, rightSelfTensored.toBase, Category.assoc,
            Category.assoc, reassoc_of% hR₁, reassoc_of% hS.1])
  refine ⟨M, ?_, ?_⟩
  · have hS₁ : S ≫ selfTensored.toOperad qE' = selfTensored.toOperad qE ≫ e := by
      rw [selfTensored.toOperad, reassoc_of% hSι, map_arrowEnd, selfTensored.toOperad,
        Category.assoc]
    rw [exteriorSquares.sides, exteriorSquares.sides, pullback.lift_snd_assoc, Category.assoc,
      Category.assoc, lift_map]
    refine congrArg (pullback.snd _ _ ≫ ·) ((comp_lift _ _ _).trans ?_)
    rw [reassoc_of% hRι, reassoc_of% hR₁, hSι]
    simp only [Category.assoc, ← Functor.map_comp, hS₁]
  · rw [exteriorSquares.value, exteriorSquares.value, pullback.lift_fst_assoc,
      Category.assoc, Category.assoc, Category.assoc, reassoc_of% Subcomplex.lift_ι _ hc,
      map_arrowEnd]

/-- **An exterior product followed by a monoidal functor is an exterior product.** -/
theorem isExteriorProduct_comp (hE : IsDeltaMonoidal 1 qE) (hE' : IsDeltaMonoidal 1 qE')
    (he : IsMonoidalFunctor qE qE' e) (hP : IsExteriorProduct qB qC qE f g hB hC p P) :
    IsExteriorProduct qB qC qE' f g (hB ≫ e) (hC ≫ e) p
      (P ≫ fibreMap e he.1 (NDelta.corolla 1)) := by
  have := hE.isCoCartesianFibration.1
  have := hE'.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_of_innerFibration qE
  have := quasicategory_of_innerFibration qE'
  obtain ⟨hf, hg, hhB, hhC, hfg, h⟩ := hP
  have comp : ∀ {D : SSet.{u}} {qD : D ⟶ NDelta.{u} 1} {d : D ⟶ E},
      IsMonoidalFunctor qD qE d → IsMonoidalFunctor qD qE' (d ≫ e) := fun {D qD d} hd =>
    ⟨by rw [Category.assoc, he.1, hd.1], fun x hx => he.2 _ (hd.2 x hx)⟩
  have hfg' : f ≫ hB ≫ e = g ≫ hC ≫ e := by rw [reassoc_of% hfg]
  obtain ⟨M, hM, hMv⟩ := exists_exteriorSquaresMap he hE.isCoCartesianFibration
    hE'.isCoCartesianFibration
  obtain ⟨x, hx, hn⟩ := (areNaturallyEquivalent_iff_exists
    (trivialFibrations_fst hE hhB hhC hfg)).1 h
  refine ⟨hf, hg, comp hhB, comp hhC, hfg', (areNaturallyEquivalent_iff_exists
    (trivialFibrations_fst hE' (comp hhB) (comp hhC) hfg')).2 ⟨x ≫ M, ?_, ?_⟩⟩
  · rw [Category.assoc, hM, reassoc_of% hx]
    simp [functorBar.sides, lift_map]
  · rw [Category.assoc, hMv, Category.assoc, show fibreMap e he.1 (NDelta.corolla 1) ≫
      (deltaUnderlying 1 qE').ι = (deltaUnderlying 1 qE).ι ≫ e from Subcomplex.lift_ι _ _]
    simpa only [Category.assoc] using hn.comp_right e

end Composites

end FurtherTheory.ExteriorProduct
