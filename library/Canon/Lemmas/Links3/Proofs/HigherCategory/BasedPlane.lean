/-
The based plane of a diagram is its iterated looping.
-/
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.Nerve
import Canon.TangleGeneral.Values.Proofs.Pointed.Plane

/-!
# The based plane and iterated looping

`TangleGeneral.Values.basedPlane j X x` takes `j` times the strict fibre of the two ends of the
first direction over an object.  The official `HigherCat.NUpleSimplicialSpace.iteratedLooping` takes
the homotopy fibre, the space of arrows from the object to itself.  For an injectively fibrant
diagram the two ends are a fibration, so the strict fibre maps to the homotopy fibre by a levelwise
weak equivalence, which sends the degenerate loop to the identity arrow.  Hence the based plane and
the iterated looping agree up to a levelwise weak equivalence.

The based plane is written for `j + 2` directions and the looping for `2 + j`; the directions are
the same, in the same order.

## Main results

* `Published3.Links.BasedPlane.objMap_toHomSpace`: the degenerate loop is the identity arrow.
* `Published3.Links.BasedPlane.exists_toIteratedLooping`: the agreement.
* `Published3.Links.BasedPlane.exists_forall_not_isWeakEquivalence`: Kan levels do not suffice.
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (objMap iteratedLooping iteratedLoopingMap)
open TangleGeneral.Values (loopFibre loopPoint basedPlane toHoFibre)

namespace Published3.Links.BasedPlane

/-- Multi-indices of equal lengths `p` and `q`: the same entries, in the same order. -/
def renumber {p q : ℕ} (e : p = q) : (Fin q → SimplexCategory) ⥤ (Fin p → SimplexCategory) :=
  Functor.pi' fun i => Pi.eval (fun _ : Fin q => SimplexCategory) (Fin.cast e i)

/-- The strict fibre of the two ends, in the space of arrows of an object. -/
abbrev toHomSpace {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1)) (x : X.Obj) :
    loopFibre X x ⟶ X.homSpace x x :=
  toHoFibre X x

/-- The degenerate loop is the identity arrow. -/
theorem objMap_toHomSpace {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1)) (x : X.Obj) :
    objMap (toHomSpace X x) (loopPoint X x) = X.idHom x := by
  have h := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm (loopPoint X x))
    ((toHomSpace X x).app (op (zeroIndex n)))
  rw [Equiv.apply_symm_apply] at h
  have w := NatTrans.congr_app (TangleGeneral.Values.isPullback_loopFibre X x).w (op (zeroIndex n))
  refine h.symm.trans (congrArg SSet.yonedaEquiv ((hoPullback.comp_lift w _).trans
    (hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))))
  let K := (consFunctor n).obj (⦋1⦌, zeroIndex n)
  let K₀ := (consFunctor n).obj (⦋0⦌, zeroIndex n)
  let f : K ⟶ K₀ := (consFunctor n).map ((SimplexCategory.σ (0 : Fin 1), 𝟙 _) :
    ((⦋1⦌, zeroIndex n) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex n))
  have e : X.map (toZero K).op = X.map (toZero K₀).op ≫ X.map f.op :=
    (congrArg (fun g => X.map (Quiver.Hom.op g)) (hom_zeroIndex_ext _ (f ≫ toZero K₀))).trans
      (X.map_comp (toZero K₀).op f.op)
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm))
  refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ((congrArg (fun g => g.app (op ⦋0⦌) x)
    e).trans (congrArg ((X.map f.op).app (op ⦋0⦌)) ?_))
  exact (SSet.yonedaEquiv_const _).symm

/-- One looping, when the number of the directions is written in another way. -/
theorem exists_toHomSpace {p q : ℕ} (e : p = q) (e' : p + 1 = q + 1)
    {X : NUpleSimplicialSpace.{0} (p + 1)} (hX : Canon.IsInjectivelyFibrant X) (x : X.Obj) :
    ∃ f : (renumber e).op ⋙ loopFibre X x ⟶
        NUpleSimplicialSpace.homSpace ((renumber e').op ⋙ X) x x,
      objMap f (loopPoint X x) = NUpleSimplicialSpace.idHom ((renumber e').op ⋙ X) x ∧
        ∀ K, HigherCat.IsWeakEquivalence (f.app K) := by
  subst e
  exact ⟨toHomSpace X x, objMap_toHomSpace X x,
    TangleGeneral.Values.isWeakEquivalence_toHoFibre x hX⟩

/-- **The based plane is the iterated looping.**  For an injectively fibrant diagram with `j + 2`
directions the based plane at an object maps by a levelwise weak equivalence to the official
`j`-fold looping at the object. -/
theorem exists_toIteratedLooping (j : ℕ) {X : NUpleSimplicialSpace.{0} (j + 2)}
    (hX : Canon.IsInjectivelyFibrant X) (x : X.Obj) :
    ∃ f : basedPlane j X x ⟶ iteratedLooping j ((renumber (Nat.add_comm j 2)).op ⋙ X) x,
      ∀ K, HigherCat.IsWeakEquivalence (f.app K) := by
  induction j with
  | zero => exact ⟨𝟙 X, fun K => isWeakEquivalence_id _⟩
  | succ j ih =>
    have hL := TangleGeneral.Values.isInjectivelyFibrant_loopFibre X x hX
    obtain ⟨f, hf⟩ := ih hL (loopPoint X x)
    obtain ⟨g, hg, hg'⟩ := exists_toHomSpace (Nat.add_comm j 2) (Nat.add_comm (j + 1) 2) hX x
    exact ⟨f ≫ iteratedLoopingMap j g hg, fun K => (hf K).comp
      (isWeakEquivalence_iteratedLoopingMap_app j g hg
        (fun K => hL.kanComplex_obj _)
        (kanComplex_homSpace_obj (n := 2 + j)
          (X := (renumber (Nat.add_comm (j + 1) 2)).op ⋙ X) (fun M => hX.kanComplex_obj _) x x)
        hg' K)⟩

/-- Kan levels do not suffice for the agreement.  For the constant diagram on the nerve of a group
with two elements every level of the based plane is connected, and the levels of the looping have
two path components. -/
theorem exists_forall_not_isWeakEquivalence :
    ∃ (X : NUpleSimplicialSpace.{0} (1 + 2)) (x : X.Obj), (∀ K, SSet.KanComplex (X.obj K)) ∧
      ∀ f : basedPlane 1 X x ⟶ iteratedLooping 1 ((renumber (Nat.add_comm 1 2)).op ⋙ X) x,
        ∀ K, ¬ HigherCat.IsWeakEquivalence (f.app K) := by
  let G := Multiplicative (ZMod 2)
  let x : (nerve (SingleObj G)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)
  refine ⟨NUpleSimplicialSpace.const 3 (nerve (SingleObj G)), x,
    fun _ => kanComplex_nerve_of_groupoid _, fun f K hf => ?_⟩
  obtain ⟨a, ha⟩ := GroupNerve.arrowClass_surjective (G := G)
    (CartesianMonoidalCategory.lift (SSet.const x) (SSet.const x)) (Multiplicative.ofAdd 1)
  obtain ⟨b, hb⟩ := GroupNerve.arrowClass_surjective (G := G)
    (CartesianMonoidalCategory.lift (SSet.const x) (SSet.const x)) 1
  obtain ⟨u, hu⟩ := hf.bijective_mapπ₀.2 a
  obtain ⟨v, hv⟩ := hf.bijective_mapπ₀.2 b
  have huv : u = v := by
    induction u with | _ u
    induction v with | _ v
    exact congrArg _ (Subtype.ext (Subsingleton.elim (α := (nerve (SingleObj G)) _⦋0⦌) _ _))
  have hab : a = b := hu.symm.trans ((congrArg _ huv).trans hv)
  exact absurd (ha.symm.trans ((congrArg _ hab).trans hb)) (by decide)

end Published3.Links.BasedPlane
