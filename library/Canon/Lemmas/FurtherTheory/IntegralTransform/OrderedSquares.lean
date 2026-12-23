import Canon.InfinityCat.IntegralTransform
import Canon.Lemmas.FurtherTheory.IntegralTransform.OrderedTranslation
import Canon.Lemmas.InfinityCat.CompositeIso

/-!
# The squares of a transform for an ordered monoid

In the monoidal infinity-category of an ordered monoid the squares of an integral transform are
coCartesian, so a square is determined by its top family `z`: its object is `z` without the last
entry, its kernel is the last entry, and it ends at the family in which the last two entries are
multiplied.

## Main results

* `FurtherTheory.IntegralTransform.Ordered.ends_of_orderedSquare`: the ends of a square.
-/

noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open MonoidalClosed

open InfinityCat InfinityCat.MonoidBar

namespace FurtherTheory.IntegralTransform.Ordered

/-- A coCartesian edge of ordered elements ends at the image of its start. -/
theorem δ_zero_of_isCoCartesianEdge {B : Type} [Category.{0} B] {F : B ⥤ PartOrd.{0}}
    {e : (nerve (OrderedElements F)) _⦋1⦌}
    (he : IsCoCartesianEdge (nerveMap (OrderedElements.π F)) e) {X Y : B} {a : F.obj X}
    {f : X ⟶ Y} (h₀ : (nerve (OrderedElements F)).δ 1 e =
      nerveEquiv.symm (⟨X, a⟩ : OrderedElements F))
    (h : (nerveMap (OrderedElements.π F)).app _ e = ComposableArrows.mk₁ f) :
    (nerve (OrderedElements F)).δ 0 e =
      nerveEquiv.symm (⟨Y, F.map f a⟩ : OrderedElements F) := by
  let g : (⟨X, a⟩ : OrderedElements F) ⟶ ⟨Y, F.map f a⟩ := ⟨f, le_rfl⟩
  obtain rfl : e = ComposableArrows.mk₁ g :=
    coCartesianEdge_ext he ((OrderedElements.isCoCartesianEdge_iff F g).2 rfl)
      (h₀.trans (ComposableArrows.ext₀ rfl))
      (h.trans (nerveMap_app_mk₁ (OrderedElements.π F) g).symm)
  exact ComposableArrows.ext₀ rfl

variable (M : Type) [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- The families lie over the base of the action. -/
theorem toFamilies_familiesBase :
    toFamilies M ≫ familiesBase M = selfTensored.toBase (orderedBarProj M) :=
  IsPullback.lift_snd _ _ _ _

/-- The families are the sources of the action. -/
theorem toFamilies_markedSource :
    toFamilies M ≫ nerveMap (markedSource M) = selfTensored.source (orderedBarProj M) :=
  IsPullback.lift_fst _ _ _ _

/-- The families forget as the action does. -/
theorem toFamilies_markedTarget :
    toFamilies M ≫ nerveMap (markedTarget M) = selfTensored.toOperad (orderedBarProj M) := by
  rw [← ofFamilies_toOperad, ← Category.assoc]
  exact (congrArg (· ≫ _) (familiesIso M).hom_inv_id).trans (Category.id_comp _)

/-- An object of the base is given by its length. -/
theorem exists_eq_of (X : (DeltaN.{0} 1)ᵒᵖ) : ∃ n, X = op (DeltaN.of fun _ => ⦋n⦌) := by
  obtain ⟨⟨I⟩⟩ := X
  exact ⟨(I 0).len, congrArg (fun J => op (DeltaN.of J))
    (funext fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl)⟩

/-- The edge from a family over `[n + 2]` to its last entry takes the last entry. -/
theorem map_lastInterval (X : (DeltaN.{0} 1)ᵒᵖ)
    (z : Fin ((X.unop.shape 0).len + 2) → M) :
    (orderedBarFunctor M).map ((NatTrans.op DeltaN.lastInterval.{0} :
      (DeltaN.addMarked ⋙ DeltaN.addMarked).op ⟶ _).app X) z =
        fun _ : Fin 1 => z (Fin.last _) := by
  obtain ⟨n, rfl⟩ := exists_eq_of X
  change Fin (n + 2) → M at z
  funext (i : Fin 1)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact segProd_succ z (n + 1) (Nat.lt_succ_self _)

/-- The edge that forgets the marked element multiplies the last two entries. -/
theorem map_addMarked_skipMarked (X : (DeltaN.{0} 1)ᵒᵖ)
    (z : Fin ((X.unop.shape 0).len + 2) → M) :
    (markedBar M).map ((NatTrans.op DeltaN.skipMarked.{0} : DeltaN.addMarked.op ⟶ 𝟭 _).app X) z =
      mulLast (n := (X.unop.shape 0).len) (z (Fin.last _)) fun i => z i.castSucc := by
  obtain ⟨n, rfl⟩ := exists_eq_of X
  change Fin (n + 2) → M at z
  let ψ : (⦋n + 1⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ :=
    SimplexCategory.addTop.map (SimplexCategory.δ (Fin.last (n + 1)))
  have hδ : ∀ j : Fin (n + 1), (Fin.last (n + 1)).succAbove j = j.castSucc := fun j =>
    Fin.succAbove_last_apply j
  have hψ : ∀ j : Fin (n + 1), (ψ.toOrderHom j.castSucc : ℕ) = j := fun j =>
    (congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc _ j)).trans
      (congrArg Fin.val (hδ j))
  have hψ' : (ψ.toOrderHom (Fin.last (n + 1)) : ℕ) = n + 2 :=
    congrArg Fin.val (SimplexCategory.addTop_map_apply_last _)
  funext (j : Fin (n + 1))
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change segProd z (ψ.toOrderHom (Fin.last n).castSucc : ℕ)
      (ψ.toOrderHom (Fin.last n).succ : ℕ) =
        mulLast (n := n) (z (Fin.last _)) (fun i => z i.castSucc) (Fin.last n)
    rw [hψ, Fin.succ_last, hψ', Fin.val_last, mulLast, if_pos (Fin.val_last n),
      ← segProd_mul z (Nat.le_succ _) (Nat.le_succ _),
      segProd_succ z _ (by omega), segProd_succ z _ (Nat.lt_succ_self _)]
    rfl
  · change segProd z (ψ.toOrderHom i.castSucc.castSucc : ℕ)
      (ψ.toOrderHom i.castSucc.succ : ℕ) =
        mulLast (n := n) (z (Fin.last _)) (fun i => z i.castSucc) i.castSucc
    rw [hψ, ← Fin.castSucc_succ, hψ, mulLast, if_neg (by simp only [Fin.val_castSucc]; omega)]
    exact segProd_succ z _ (by simp only [Fin.val_castSucc]; omega)

/-- The ends of a square: its object, its kernel and its end, from its top family. -/
theorem ends_of_orderedSquare (s : transformSquares (orderedBarProj M) _⦋0⦌) :
    ∃ (X : (DeltaN.{0} 1)ᵒᵖ) (z : Fin ((X.unop.shape 0).len + 2) → M),
      (selfTensored.toBase (selfTensored.toBase (orderedBarProj M))).app _
          ((pullback.snd _ _ : transformSquares (orderedBarProj M) ⟶ _).app _ s) =
        nerveEquiv.symm X ∧
      (arrowEnd _ 0).app _ ((transformSquares.inputs (orderedBarProj M)).app _ s).1 =
        nerveEquiv.symm (⟨DeltaN.addMarked.op.obj X, fun i => z i.castSucc⟩ :
          OrderedElements (orderedBarFunctor M)) ∧
      ((transformSquares.inputs (orderedBarProj M)).app _ s).2 =
        nerveEquiv.symm (⟨op (DeltaN.corolla 1), fun _ : Fin 1 => z (Fin.last _)⟩ :
          OrderedElements (orderedBarFunctor M)) ∧
      (toFamilies M).app _ ((transformSquares.output (orderedBarProj M)).app _ s) =
        nerveEquiv.symm (⟨X, mulLast (n := (X.unop.shape 0).len) (z (Fin.last _))
          fun i => z i.castSucc⟩ : OrderedElements (markedBar M)) := by
  let qE := orderedBarProj M
  let t := (pullback.snd _ _ : transformSquares qE ⟶ _).app _ s
  let ε := (pullback.fst _ _ : transformSquares qE ⟶ _).app _ s
  have hc := congrArg (fun φ => φ.app (op ⦋0⦌) s) (pullback.condition :
    (pullback.fst _ _ : transformSquares qE ⟶ _) ≫ _ = pullback.snd _ _ ≫ _)
  obtain ⟨X, hX⟩ := nerveEquiv.symm.surjective
    ((selfTensored.toBase (selfTensored.toBase qE)).app _ t)
  obtain ⟨⟨Y, z⟩, hz⟩ := nerveEquiv.symm.surjective
    ((toFamilies M).app _ ((selfTensored.source (selfTensored.toBase qE)).app _ t))
  obtain rfl : Y = DeltaN.addMarked.op.obj X := by
    refine nerveEquiv.symm.injective ?_
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) t) (selfTensored.source_comp
      (p := selfTensored.toBase qE))
    refine Eq.trans ?_ ((congrArg (fun φ => φ.app (op ⦋0⦌)
      ((selfTensored.source (selfTensored.toBase qE)).app _ t))
        (toFamilies_familiesBase M)).trans (h.trans ((congrArg ((NDelta.addMarked).app _)
          hX.symm).trans (nerveMap_app_mk₀ _ _))))
    rw [NatTrans.comp_app_apply, ← hz]
    exact (ComposableArrows.ext₀ rfl)
  refine ⟨X, z, hX.symm, ?_, ?_, ?_⟩
  · refine (congrArg (fun φ => φ.app (op ⦋0⦌) t.1)
      (map_arrowEnd (selfTensored.toOperad qE) 0)).trans ?_
    refine (congrArg (fun φ => φ.app (op ⦋0⦌)
      ((selfTensored.source (selfTensored.toBase qE)).app _ t))
        (toFamilies_markedTarget M).symm).trans ?_
    rw [NatTrans.comp_app_apply, ← hz]
    refine ComposableArrows.ext₀ (congrArg (OrderedElements.mk _) ?_)
    exact MonoidNerve.barMap_δ_last M z
  · have htop : (arrowEnd _ 0).app _ ε.1 = nerveEquiv.symm
        (⟨DeltaN.addMarked.op.obj (DeltaN.addMarked.op.obj X), z⟩ :
          OrderedElements (orderedBarFunctor M)) := by
      refine (congrArg Prod.fst hc).trans ((congrArg (fun φ => φ.app (op ⦋0⦌)
        ((selfTensored.source (selfTensored.toBase qE)).app _ t))
          (toFamilies_markedSource M).symm).trans ?_)
      rw [NatTrans.comp_app_apply, ← hz]
      exact ComposableArrows.ext₀ rfl
    have hp : qE.app _ (ihomEdge ε.1) = ComposableArrows.mk₁ ((NatTrans.op
        DeltaN.lastInterval.{0} : (DeltaN.addMarked ⋙ DeltaN.addMarked).op ⟶ _).app X) := by
      rw [← ihomEdge_map_app, show ((ihom (Δ[1] : SSet.{0})).map qE).app _ ε.1 =
        (NDelta.lastIntervalArrow.{0}).app (op ⦋0⦌) (nerveEquiv.symm X) from
          (congrArg Prod.snd hc).trans
            (congrArg ((NDelta.lastIntervalArrow.{0}).app (op ⦋0⦌)) hX.symm)]
      exact ihomEdge_curry_nerveHomotopy _ X
    refine ((ihomEdge_δ_zero_eq ε.1).symm.trans (δ_zero_of_isCoCartesianEdge
      (F := orderedBarFunctor M) ((vertex_mem_fullSubcomplex_iff _).1 ε.2)
      ((ihomEdge_δ_one_eq ε.1).trans htop) hp)).trans ?_
    exact congrArg (fun a => nerveEquiv.symm (OrderedElements.mk _ a)) (map_lastInterval M X z)
  · have he : IsCoCartesianEdge (familiesBase M) ((toFamilies M).app _ (ihomEdge t.1)) :=
      IsCoCartesianEdge.map_iso_over (familiesIso M) (toFamilies_familiesBase M)
        (selfTensored.isCoCartesianEdge_vertex t)
    have hstart : (families M).δ 1 ((toFamilies M).app _ (ihomEdge t.1)) =
        nerveEquiv.symm (⟨DeltaN.addMarked.op.obj X, z⟩ : OrderedElements (markedBar M)) :=
      ((δ_naturality_apply (toFamilies M) 1 _).symm.trans
        (congrArg _ (ihomEdge_δ_one_eq t.1))).trans hz.symm
    have hbase : (familiesBase M).app _ ((toFamilies M).app _ (ihomEdge t.1)) =
        ComposableArrows.mk₁
          ((NatTrans.op DeltaN.skipMarked.{0} : DeltaN.addMarked.op ⟶ 𝟭 _).app X) := by
      rw [← NatTrans.comp_app_apply, toFamilies_familiesBase, ← ihomEdge_map_app,
        show ((ihom (Δ[1] : SSet.{0})).map (selfTensored.toBase qE)).app _ t.1 =
          (NDelta.markedArrow.{0}).app (op ⦋0⦌) (nerveEquiv.symm X) from
            t.2.2.trans (congrArg ((NDelta.markedArrow.{0}).app (op ⦋0⦌)) hX.symm)]
      exact ihomEdge_curry_nerveHomotopy _ X
    refine ((congrArg ((toFamilies M).app _) (ihomEdge_δ_zero_eq t.1).symm).trans
      (δ_naturality_apply (toFamilies M) 0 _)).trans
      ((δ_zero_of_isCoCartesianEdge he hstart hbase).trans ?_)
    exact congrArg (fun a => nerveEquiv.symm (OrderedElements.mk _ a))
      (map_addMarked_skipMarked M X z)

variable (N : Type) [Monoid N] [PartialOrder N] [MulLeftMono N] [MulRightMono N]

/-- An object of the monoidal category of `N` at `κ`, as a family. -/
theorem scalar_val (κ : N) : (OrderedAction.scalar N κ).1 =
    nerveEquiv.symm (⟨op (DeltaN.corolla 1), fun _ : Fin 1 => κ⟩ :
      OrderedElements (orderedBarFunctor N)) :=
  (OrderedAction.fibrePt_val _).trans (ComposableArrows.ext₀ rfl)

end FurtherTheory.IntegralTransform.Ordered
