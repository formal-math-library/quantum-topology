import Canon.HigherCat.FibreCategory
import Canon.Lemmas.HigherCat.FibreCategory
import Canon.Lemmas.HigherCat.MonoidNerveComplete
import Canon.Lemmas.HigherCat.PointedPair

/-!
# The simplices with given vertices of the double nerve of a preordered monoid

The double nerve of a preordered monoid has one object, so its simplices of dimension `m` with
given vertices are, up to weak equivalence, all of them: chains of `m` elements. Between two of
them there is at most one path component of arrows, and one exactly when they are comparable.

## Main definitions

* `HigherCat.monoidFibre.chain`: the chain under a simplex with given vertices.
* `HigherCat.monoidFibre.value`: the element of an arrow.

## Main statements

* `HigherCat.monoidFibre.nonempty_hom_iff`, `subsingleton_hom`, `exists_chain_eq`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- The space of arrows of the 1-uple simplicial space of a simplicial space is its mapping
space at the only index. -/
theorem homSpace_ofSimplicial_obj_zero (W : SimplicialObject SSet.{u}) (a b : (W _⦋0⦌) _⦋0⦌) :
    ((ofSimplicial.obj W).homSpace a b).obj (op (zeroIndex 0)) = mapSpace W a b := by
  have h : (lift ((ofSimplicial.obj W).objPoint a) ((ofSimplicial.obj W).objPoint b)).app
      (op (zeroIndex 0)) = lift (SSet.const a) (SSet.const b) := by
    refine (rfl : _ = (lift (SSet.const ((ofSimplicial.obj W).objZero a))
      (SSet.const ((ofSimplicial.obj W).objZero b)) :
        Δ[0] ⟶ W _⦋0⦌ ⊗ W _⦋0⦌)).trans ?_
    rw [ofSimplicial_objZero, ofSimplicial_objZero]
  exact congrArg (hoPullback _) h

namespace monoidFibre

variable {M : Type u} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- The double nerve as a 2-uple simplicial space with discrete levels. -/
abbrev space (M : Type u) [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M] :
    NUpleSimplicialSpace.{u} (0 + 2) :=
  monoidNerveSet M ⋙ discrete

/-- The double nerve is a 2-fold Segal space, whatever the units of the monoid. -/
theorem isNFoldSegal_space : IsNFoldSegal (space M) := by
  refine (isNFoldSegal_comp_discrete_iff _).2 ⟨fun i k => ?_, fun i k l => ?_⟩
  · fin_cases i
    · exact monoidColumn.isStrictSegal M (k 1).len
    · exact orderNerve.isStrictSegal (MonoidChain M (k 0).len)
  · fin_cases i
    · have hs := monoidNerveSet_subsingleton M
        ((freezeFunctor (0 : Fin 2) k).obj (zeroIndex 2)) rfl
      have ht := monoidNerveSet_subsingleton M ((freezeFunctor (0 : Fin 2) k).obj l) rfl
      exact ⟨fun a b _ => hs.elim a b, fun b =>
        ⟨OrderHom.const _ (MonoidChain.ofList [] _), ht.elim _ b⟩⟩
    · exact (Function.bijective_id :
        Function.Bijective (id : (Fin 1 →o MonoidChain M (k 0).len) → _))

/-- The projection of the simplices with given vertices to all simplices is a weak equivalence,
there being one object. -/
theorem isWeakEquivalence_fst (hS : IsNFoldSegal (space M)) {m : ℕ}
    (a : Fin (m + 1) → (space M).Obj) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((hoPullbackFunctor.fst ((space M).vertices m)
      ((space M).vertexPoint a)).app k) := by
  have h₀ : IsWeakEquivalence (toUnit (((space M).curry _⦋0⦌).obj k)) := by
    have h := monoidNerveSet_subsingleton M ((consFunctor 1).obj (⦋0⦌, k.unop)) rfl
    refine (isWeakEquivalence_toUnit_discrete_iff _).2
      ⟨{ default := OrderHom.const _ (MonoidChain.ofList [] _), uniq := fun b => ?_ }⟩
    exact h.elim b _
  have hK : ∀ p : ℕ, IsWeakEquivalence
      (toUnit ((nestedPower p ((space M).curry _⦋0⦌)).obj k)) := by
    intro p
    induction p with
    | zero => exact h₀
    | succ p ih =>
      have : SSet.KanComplex (𝟙_ SSet.{u}) := kanComplex_of_isTerminal isTerminalTensorUnit
      have : SSet.KanComplex (((space M).curry _⦋0⦌).obj k) := hS.kanComplex_nestedPower k 0
      have := hS.kanComplex_nestedPower k p
      have e : toUnit ((nestedPower (p + 1) ((space M).curry _⦋0⦌)).obj k) =
          (toUnit (((space M).curry _⦋0⦌).obj k) ⊗ₘ
            toUnit ((nestedPower p ((space M).curry _⦋0⦌)).obj k)) ≫ (λ_ (𝟙_ SSet.{u})).hom :=
        toUnit_unique _ _
      rw [e]
      exact (isWeakEquivalence_tensorHom_of_kanComplex h₀ ih).comp (isWeakEquivalence_of_isIso _)
  have : SSet.KanComplex (((space M).curry _⦋m⦌).obj k) := discrete_kanComplex _
  have := hS.kanComplex_nestedPower k m
  exact isWeakEquivalence_hoPullback_fst_of_toUnit (hK m) _ _

/-- The chain under a simplex with given vertices. -/
noncomputable def chain {m : ℕ} {a : Fin (m + 1) → (space M).Obj}
    (f : FibreCat (space M) a) : MonoidChain M m :=
  orderNerve.pt (P := MonoidChain M m)
    (objMap (hoPullbackFunctor.fst ((space M).vertices m) ((space M).vertexPoint a)) f)

/-- Between two objects of the category of components of the level of chains there is at most
one morphism, and one exactly when the chains are comparable. -/
theorem hom_level (hS : IsNFoldSegal (space M)) {m : ℕ}
    (f g : ComponentCat ((space M).curry _⦋m⦌)) :
    Subsingleton (f ⟶ g) ∧
      (Nonempty (f ⟶ g) ↔ orderNerve.pt (P := MonoidChain M m) f ≤ orderNerve.pt g) := by
  have hV : IsNFoldSegal ((space M).curry _⦋m⦌) := hS.curry_obj ⦋m⦌
  let P := MonoidChain M m
  have e := homSpace_ofSimplicial_obj_zero (((space M).curry _⦋m⦌).zeroSlice)
    (((space M).curry _⦋m⦌).objZero f) (((space M).curry _⦋m⦌).objZero g)
  let s : ((orderSpace P) _⦋0⦌) _⦋0⦌ := ((space M).curry _⦋m⦌).objZero f
  let t : ((orderSpace P) _⦋0⦌) _⦋0⦌ := ((space M).curry _⦋m⦌).objZero g
  have E : SSet.π₀ (mapSpace (orderSpace P) s t) ≃ (f ⟶ g) :=
    (Equiv.cast (congrArg SSet.π₀ e).symm).trans (componentHomEquiv hV f g)
  refine ⟨⟨fun u v => E.symm.injective (eq_of_heq ?_)⟩, ?_⟩
  · exact (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (HoArrow.ext_order
      (u := (⟨s, t, E.symm u⟩ : HoArrow (orderSpace P)))
      (v := ⟨s, t, E.symm v⟩) rfl rfl)).2)).2
  · refine ⟨fun ⟨u⟩ => ?_, fun h => ?_⟩
    · exact (HoArrow.exists_src_tgt_iff s t).1 ⟨⟨s, t, E.symm u⟩, rfl, rfl⟩
    · obtain ⟨⟨s', t', w⟩, hs, ht⟩ := (HoArrow.exists_src_tgt_iff s t).2 h
      subst hs ht
      exact ⟨E w⟩

/-- Between two simplices with given vertices there is at most one morphism. -/
theorem subsingleton_hom (hS : IsNFoldSegal (space M)) {m : ℕ}
    {a : Fin (m + 1) → (space M).Obj} (f g : FibreCat (space M) a) : Subsingleton (f ⟶ g) := by
  let p := componentMap (hoPullbackFunctor.fst ((space M).vertices m) ((space M).vertexPoint a))
  have : p.IsEquivalence := isEquivalence_componentMap (hS.vertexFibre a) (hS.curry_obj ⦋m⦌) _
    (isWeakEquivalence_fst hS a)
  exact ⟨fun u v => p.map_injective ((hom_level hS _ _).1.elim _ _)⟩

/-- There is a morphism between two simplices with given vertices exactly when their chains are
comparable. -/
theorem nonempty_hom_iff (hS : IsNFoldSegal (space M)) {m : ℕ}
    {a : Fin (m + 1) → (space M).Obj} (f g : FibreCat (space M) a) :
    Nonempty (f ⟶ g) ↔ chain f ≤ chain g := by
  let p := componentMap (hoPullbackFunctor.fst ((space M).vertices m) ((space M).vertexPoint a))
  have : p.IsEquivalence := isEquivalence_componentMap (hS.vertexFibre a) (hS.curry_obj ⦋m⦌) _
    (isWeakEquivalence_fst hS a)
  refine Iff.trans ⟨fun ⟨u⟩ => ⟨p.map u⟩, fun ⟨v⟩ => ⟨p.preimage v⟩⟩ (hom_level hS _ _).2

/-- Monotone maps of vertices restrict the chains. -/
theorem chain_faceFunctor {l m : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) {a : Fin (m + 1) → (space M).Obj}
    {b : Fin (l + 1) → (space M).Obj} (h : ∀ i, b i = a (φ.toOrderHom i))
    (f : FibreCat (space M) a) :
    chain (((space M).faceFunctor φ h).obj f) = MonoidChain.reindex φ.toOrderHom (chain f) := by
  have e : ((space M).vertexFibreMap φ h).app (op (zeroIndex 1)) ≫
      hoPullback.fst (((space M).vertices l).app _) (((space M).vertexPoint b).app _) =
      hoPullback.fst (((space M).vertices m).app _) (((space M).vertexPoint a).app _) ≫
        ((space M).curry.map φ.op).app (op (zeroIndex 1)) := by
    dsimp only [vertexFibreMap, hoPullbackFunctor.map]
    exact hoPullback.map_fst _ _ _ _ _
  exact congrArg (fun c => orderNerve.pt (P := MonoidChain M l) c)
    (congrArg (fun t => t.app (op ⦋0⦌) f) e)

/-- The powers of the level of objects have one point. -/
theorem subsingleton_nestedPower_obj (m : ℕ) :
    Subsingleton (nestedPower m ((space M).curry _⦋0⦌)).Obj := by
  induction m with
  | zero => exact monoidNerveSet_subsingleton M ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)) rfl
  | succ m ih =>
    have h := monoidNerveSet_subsingleton M ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)) rfl
    exact ⟨fun x y => Prod.ext (h.elim _ _) (ih.elim _ _)⟩

/-- Every chain lies under a simplex with any given vertices. -/
theorem exists_chain_eq {m : ℕ} (a : Fin (m + 1) → (space M).Obj) (c : MonoidChain M m) :
    ∃ f : FibreCat (space M) a, chain f = c := by
  let x : (((space M).curry _⦋m⦌).obj (op (zeroIndex 1))) _⦋0⦌ := OrderHom.const _ c
  have w : SSet.yonedaEquiv.symm x ≫ ((space M).vertices m).app (op (zeroIndex 1)) =
      𝟙 Δ[0] ≫ ((space M).vertexPoint a).app (op (zeroIndex 1)) :=
    SSet.yonedaEquiv.injective ((subsingleton_nestedPower_obj m).elim _ _)
  refine ⟨SSet.yonedaEquiv (hoPullback.lift w), congrArg (orderNerve.pt (P := MonoidChain M m))
    (a₂ := x) ?_⟩
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (Equiv.apply_symm_apply _ x))

/-- The element of an arrow. -/
noncomputable def value {a b : (space M).Obj} (f : ArrowCat (space M) a b) : M :=
  (chain f).1 0 1

/-- There is a 2-morphism between two arrows exactly when their elements are comparable. -/
theorem nonempty_hom_iff_value (hS : IsNFoldSegal (space M)) {a b : (space M).Obj}
    (f g : ArrowCat (space M) a b) : Nonempty (f ⟶ g) ↔ value f ≤ value g :=
  (nonempty_hom_iff hS f g).trans (MonoidChain.le_iff_one _ _)

/-- Every element is the element of an arrow. -/
theorem exists_value_eq (a b : (space M).Obj) (x : M) :
    ∃ f : ArrowCat (space M) a b, value f = x := by
  obtain ⟨f, hf⟩ := exists_chain_eq ![a, b] (MonoidChain.ofList [x] 1)
  exact ⟨f, (congrArg (fun c : MonoidChain M 1 => c.1 0 1) hf).trans
    (MonoidChain.ofList_one_entry x)⟩

/-- The element of the long edge of a triangle is the product of those of its edges. -/
theorem value_longEdge {a b c : (space M).Obj} (t : FibreCat (space M) ![a, b, c]) :
    value (((space M).longEdge a b c).obj t) =
      value (((space M).firstEdge a b c).obj t) * value (((space M).secondEdge a b c).obj t) := by
  have e : ∀ (i j : Fin 3) (hij : i ≤ j),
      value (((space M).edgeFunctor ![a, b, c] i j hij).obj t) = (chain t).1 i j :=
    fun i j hij => congrArg (fun d : MonoidChain M 1 => d.1 0 1) (chain_faceFunctor _ _ t)
  have h := (chain t).2.2 0 1 2 (by decide) (by decide)
  rw [← e 0 1 (by decide), ← e 1 2 (by decide), ← e 0 2 (by decide)] at h
  exact h.symm

end monoidFibre

/-- Monotone self-maps of a partial order are partially ordered pointwise. -/
instance MonotoneEnd.instPartialOrder {P : Type u} [PartialOrder P] :
    PartialOrder (MonotoneEnd P) :=
  PartialOrder.lift MonotoneEnd.toOrderHom fun ⟨_⟩ ⟨_⟩ h => congrArg MonotoneEnd.mk h

namespace monoidFibre

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- Isomorphic arrows have one element. -/
theorem value_eq_of_iso (hS : IsNFoldSegal (space M)) {a b : (space M).Obj}
    {f g : ArrowCat (space M) a b} (e : f ≅ g) : value f = value g :=
  le_antisymm ((nonempty_hom_iff_value hS f g).1 ⟨e.hom⟩)
    ((nonempty_hom_iff_value hS g f).1 ⟨e.inv⟩)

end monoidFibre

end HigherCat
