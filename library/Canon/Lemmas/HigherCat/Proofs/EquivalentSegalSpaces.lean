import Canon.HigherCat.DwyerKan.Proofs.CompletionExtension
import Canon.HigherCat.UnivalentCompletion
import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Columns
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.Proofs.SegalDescent
import Canon.Lemmas.TangleGeneral.BaseChangeFibres

/-!
# Equivalences of the `∞`-categories that simplicial spaces present

Two flagged `(∞, n)`-categories present equivalent `(∞, n)`-categories when they have the same
univalent completion.  A simplicial space with the Segal condition presents a flagged `∞`-category.
A map of simplicial spaces that is fully faithful and meets every path component of objects gives an
equivalence of the presented `∞`-categories.

## Main definitions

* `HigherCat.InfinityEquivalence X Y`: the equivalences of the `(∞, n)`-categories that flagged
  `(∞, n)`-categories present.
* `HigherCat.flagged`: the flagged `∞`-category that a simplicial space presents.

## Main results

* `HigherCat.InfinityEquivalence.exists_of_isFullyFaithfulAt`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherCat

/-- An equivalence of the `(∞, n)`-categories that two flagged `(∞, n)`-categories present: a common
univalent completion. -/
structure InfinityEquivalence {n : ℕ} (X Y : NUpleSimplicialSpace.{u} n) where
  /-- The `(∞, n)`-category. -/
  target : NUpleSimplicialSpace.{u} n
  /-- It completes the first flagged `(∞, n)`-category. -/
  left : X ⟶ target
  /-- It completes the second flagged `(∞, n)`-category. -/
  right : Y ⟶ target
  isUnivalentCompletion_left : IsUnivalentCompletion left
  isUnivalentCompletion_right : IsUnivalentCompletion right

namespace InfinityEquivalence

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n}

/-- The equivalence matches the diagram `x` in the first flagged `(∞, n)`-category, an object or a
chain of arrows for instance, with the diagram `y` of the same shape in the second. -/
def Matches (e : InfinityEquivalence X Y) {K} (x : (X.obj K) _⦋0⦌) (y : (Y.obj K) _⦋0⦌) : Prop :=
  SSet.π₀.mk ((e.left.app K).app _ x) = SSet.π₀.mk ((e.right.app K).app _ y)

/-- The inverse equivalence. -/
def symm (e : InfinityEquivalence X Y) : InfinityEquivalence Y X where
  target := e.target
  left := e.right
  right := e.left
  isUnivalentCompletion_left := e.isUnivalentCompletion_right
  isUnivalentCompletion_right := e.isUnivalentCompletion_left

/-- Equivalences have composites. -/
theorem exists_trans (e : InfinityEquivalence X Y) (e' : InfinityEquivalence Y Z) :
    ∃ f : InfinityEquivalence X Z, ∀ {K} (x : (X.obj K) _⦋0⦌) (y : (Y.obj K) _⦋0⦌)
      (z : (Z.obj K) _⦋0⦌), e.Matches x y → e'.Matches y z → f.Matches x z := by
  obtain ⟨T, i, i', hT, hi, hi', h⟩ := IsCompletion.exists_common_target
    e.isUnivalentCompletion_right e'.isUnivalentCompletion_left
  have kT : ∀ K, SSet.KanComplex (T.obj K) := fun K => hT.2.1 K.unop
  have comp : ∀ {W M : NUpleSimplicialSpace.{u} n} {c : W ⟶ M} {j : M ⟶ T},
      IsCompletion c → (∀ K, IsWeakEquivalence (j.app K)) → IsCompletion (c ≫ j) :=
    fun hc hj => ⟨hc.1, hT, hc.2.2.comp_of_isNFoldSegal
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (fun K => hc.2.1.2.1 K.unop) kT hj) hT.1⟩
  refine ⟨⟨T, e.left ≫ i, e'.right ≫ i', comp e.isUnivalentCompletion_left hi,
    comp e'.isUnivalentCompletion_right hi'⟩, fun {K} x y z hxy hyz => ?_⟩
  exact (congrArg (SSet.mapπ₀ (i.app K)) hxy).trans ((h K y).trans
    (congrArg (SSet.mapπ₀ (i'.app K)) hyz))

/-- A Dwyer–Kan equivalence gives an equivalence of `(∞, n)`-categories. -/
theorem exists_of_isDwyerKanEquivalence {f : X ⟶ Y} (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y)
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hf : IsDwyerKanEquivalence f) :
    ∃ e : InfinityEquivalence X Y, ∀ {K} (x : (X.obj K) _⦋0⦌),
      e.Matches x ((f.app K).app _ x) := by
  obtain ⟨M, c, hc⟩ := Checks.HigherCatDuals.exists_isCompletion hY kY
  exact ⟨⟨M, f ≫ c, c, ⟨hX, hc.2.1, hf.comp_of_isNFoldSegal hc.2.2 hc.2.1.1⟩, hc⟩, fun _ => rfl⟩

end InfinityEquivalence

/-- The Segal condition for a simplicial space is that for `1`-fold Segal spaces. -/
theorem isNFoldSegal_of_hasSegalSquares {W : NUpleSimplicialSpace.{u} 1}
    (kW : ∀ K, SSet.KanComplex (W.obj K)) (h : ∀ k, HasSegalSquares (W.slice 0 k)) :
    IsNFoldSegal W := by
  refine ⟨fun i k => ?_, fun i k K => ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨fun n => kW _, h k⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have e : ∀ L L' : Fin 1 → SimplexCategory, Subsingleton
        ((freezeFunctor 0 k).obj L ⟶ (freezeFunctor 0 k).obj L') := fun L L' => ⟨fun f g =>
      funext fun j => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _⟩
    have : IsIso ((freezeFunctor 0 k).map (toZero K)) :=
      ⟨(freezeFunctor 0 k).map fun _ => SimplexCategory.const ⦋0⦌ _ 0, (e _ _).elim _ _,
        (e _ _).elim _ _⟩
    exact isWeakEquivalence_of_isIso (W.map ((freezeFunctor 0 k).map (toZero K)).op)

variable {X Y Z : SimplicialObject SSet.{u}} {φ : X ⟶ Y}

/-- The flagged `∞`-category that a simplicial space with the Segal condition presents: its levels
are replaced by Kan complexes. -/
def flagged : SimplicialObject SSet.{u} ⥤ NUpleSimplicialSpace.{u} 1 :=
  (Functor.whiskeringRight _ _ _).obj kanReplacement ⋙ ofSimplicial

/-- The replacement of the levels by Kan complexes. -/
def toKan (X : SimplicialObject SSet.{u}) : X ⟶ X ⋙ kanReplacement :=
  Functor.whiskerLeft X kanReplacementUnit

/-- The points of the spaces of a simplicial space, as chains of arrows in the presented flagged
`∞`-category. -/
def toFlagged {m : ℕ} (x : (X _⦋m⦌) _⦋0⦌) : ((flagged.obj X).obj (op fun _ => ⦋m⦌)) _⦋0⦌ :=
  ((toKan X).app (op ⦋m⦌)).app (op ⦋0⦌) x

theorem isWeakEquivalence_toKan (X : SimplicialObject SSet.{u}) (a : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((toKan X).app a) :=
  isWeakEquivalence_kanReplacementUnit_app _

theorem toKan_naturality (φ : X ⟶ Y) :
    φ ≫ toKan Y = toKan X ≫ Functor.whiskerRight φ kanReplacement :=
  NatTrans.ext (funext fun a => kanReplacementUnit.naturality (φ.app a))

theorem kanComplex_flagged_obj (X : SimplicialObject SSet.{u}) (K) :
    SSet.KanComplex ((flagged.obj X).obj K) :=
  kanComplex_kanReplacement_obj _

/-- The presented flagged `∞`-category satisfies the Segal condition. -/
theorem isNFoldSegal_flagged (h : HasSegalSquares X) : IsNFoldSegal (flagged.obj X) :=
  isNFoldSegal_of_hasSegalSquares (kanComplex_flagged_obj X) fun _ =>
    (hasSegalSquares_iff_of_isWeakEquivalence (isWeakEquivalence_toKan X)).1 h

/-- The chains in the presented flagged `∞`-categories are natural. -/
theorem flagged_map_toFlagged (φ : X ⟶ Y) {m : ℕ} (x : (X _⦋m⦌) _⦋0⦌) :
    ((flagged.map φ).app _).app _ (toFlagged x) = toFlagged ((φ.app (op ⦋m⦌)).app _ x) :=
  (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (toKan_naturality φ) (op ⦋m⦌)) (op ⦋0⦌)) x).symm

/-- Every object of the presented flagged `∞`-category lies in the path component of one of the
simplicial space. -/
theorem exists_mk_toFlagged (x : (flagged.obj X).Obj) :
    ∃ x' : (X _⦋0⦌) _⦋0⦌, SSet.π₀.mk (toFlagged x') = SSet.π₀.mk x := by
  obtain ⟨c, hc⟩ := (isWeakEquivalence_toKan X (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨x', rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨x', hc⟩

theorem mk_toFlagged_eq {m : ℕ} {x x' : (X _⦋m⦌) _⦋0⦌} :
    SSet.π₀.mk (toFlagged x) = SSet.π₀.mk (toFlagged x') ↔ SSet.π₀.mk x = SSet.π₀.mk x' :=
  ⟨fun h => (isWeakEquivalence_toKan X (op ⦋m⦌)).bijective_mapπ₀.1 h,
    fun h => congrArg (SSet.mapπ₀ ((toKan X).app (op ⦋m⦌))) h⟩

/-- Weak equivalences in every degree remain such. -/
theorem isWeakEquivalence_flagged_map (h : ∀ a, IsWeakEquivalence (φ.app a)) (K) :
    IsWeakEquivalence ((flagged.map φ).app K) :=
  .of_comp_left (isWeakEquivalence_toKan X (op (K.unop 0)))
    ((congrArg IsWeakEquivalence (NatTrans.congr_app (toKan_naturality φ) (op (K.unop 0)))).mp
      ((h _).comp (isWeakEquivalence_toKan Y _)))

/-- The power of a simplicial set by the vertices of an edge is its square. -/
instance isIso_lift_vertexPower (A : SSet.{u}) :
    IsIso (lift (vertexPower.π (op ⦋1⦌) A 0) (vertexPower.π (op ⦋1⦌) A 1)) :=
  ⟨vertexPower.lift _ ![fst A A, snd A A],
    vertexPower.hom_ext fun v => by fin_cases v <;> rfl,
    CartesianMonoidalCategory.hom_ext _ _ (by simp; rfl) (by simp; rfl)⟩

/-- A map that is fully faithful in degree one induces weak equivalences of the spaces of arrows. -/
theorem isDwyerKanEquivalence_homSpaceMap_flagged (h : IsFullyFaithfulAt φ (op ⦋1⦌))
    (x x' : (flagged.obj X).Obj) : IsDwyerKanEquivalence (homSpaceMap (flagged.map φ) x x') := by
  have hk := (isFullyFaithfulAt_iff_of_isWeakEquivalence (toKan_naturality φ)
    (isWeakEquivalence_toKan X) (isWeakEquivalence_toKan Y) (op ⦋1⦌)).1 h
  let F := X ⋙ kanReplacement
  let G := Y ⋙ kanReplacement
  let ψ : F ⟶ G := Functor.whiskerRight φ kanReplacement
  let s : ∀ Z : SimplicialObject SSet.{u}, Z _⦋1⦌ ⟶ Z _⦋0⦌ ⊗ Z _⦋0⦌ := fun Z =>
    lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  have ws : ψ.app (op ⦋1⦌) ≫ s G = s F ≫ (ψ.app (op ⦋0⦌) ⊗ₘ ψ.app (op ⦋0⦌)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [s]) (by simp [s])
  have hp : IsHomotopyPullback (ψ.app (op ⦋1⦌)) (s F) (s G)
      (ψ.app (op ⦋0⦌) ⊗ₘ ψ.app (op ⦋0⦌)) := by
    refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_of_isIso (lift (vertexPower.π (op ⦋1⦌) _ 0)
        (vertexPower.π (op ⦋1⦌) _ 1))) (isWeakEquivalence_of_isIso (lift
          (vertexPower.π (op ⦋1⦌) _ 0) (vertexPower.π (op ⦋1⦌) _ 1))) ?_ ?_ ?_ ?_ hk.w ws).1 hk
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact CartesianMonoidalCategory.hom_ext _ _ (by simp [s]; rfl) (by simp [s]; rfl)
    · exact CartesianMonoidalCategory.hom_ext _ _ (by simp [s]; rfl) (by simp [s]; rfl)
    · exact CartesianMonoidalCategory.hom_ext _ _ (by simp; rfl) (by simp; rfl)
  have kF : ∀ a, SSet.KanComplex (F.obj a) := fun a => kanComplex_kanReplacement_obj _
  have kG : ∀ a, SSet.KanComplex (G.obj a) := fun a => kanComplex_kanReplacement_obj _
  have := kanComplex_stdSimplex_zero.{u}
  have : SSet.KanComplex (F _⦋0⦌ ⊗ F _⦋0⦌) := kanComplex_tensor _ _
  have : SSet.KanComplex (G _⦋0⦌ ⊗ G _⦋0⦌) := kanComplex_tensor _ _
  have h₀ : ∀ y, ((flagged.obj X).objPoint y ≫ (curryMap (flagged.map φ)).app (op ⦋0⦌)).app
      (op (zeroIndex 0)) = ((flagged.obj Y).objPoint (objMap (flagged.map φ) y)).app _ := fun y =>
    NatTrans.congr_app (objPoint_comp_curryMap _ y) _
  exact TangleGeneral.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback (I := Δ[0]) hp
    (CartesianMonoidalCategory.hom_ext _ _ (h₀ x) (h₀ x'))

namespace InfinityEquivalence

/-- A map that is fully faithful in degree one and meets every path component of objects gives an
equivalence of `∞`-categories. -/
theorem exists_of_isFullyFaithfulAt (hX : HasSegalSquares X) (hY : HasSegalSquares Y)
    (h : IsFullyFaithfulAt φ (op ⦋1⦌)) (hs : Function.Surjective (SSet.mapπ₀ (φ.app (op ⦋0⦌)))) :
    ∃ e : InfinityEquivalence (flagged.obj X) (flagged.obj Y), ∀ {m} (x : (X _⦋m⦌) _⦋0⦌),
      e.Matches (toFlagged x) (toFlagged ((φ.app (op ⦋m⦌)).app _ x)) := by
  obtain ⟨e, he⟩ := exists_of_isDwyerKanEquivalence (f := flagged.map φ) (isNFoldSegal_flagged hX)
    (isNFoldSegal_flagged hY) (kanComplex_flagged_obj Y)
      (AdditionalLemmas.Completion.isDwyerKanEquivalence_of_surjective (kanComplex_flagged_obj Y)
        (surjective_mapπ₀_of_isWeakEquivalence (NatTrans.congr_app (toKan_naturality φ) (op ⦋0⦌))
          (isWeakEquivalence_toKan Y _) hs) (isDwyerKanEquivalence_homSpaceMap_flagged h))
  exact ⟨e, fun x => flagged_map_toFlagged φ x ▸ he _⟩

end InfinityEquivalence

end HigherCat

end
