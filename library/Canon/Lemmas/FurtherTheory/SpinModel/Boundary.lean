/-
Networks with shaded outer region in the spin model.
-/
import Canon.Lemmas.FurtherTheory.SpinModel.Dimension
import Canon.Lemmas.PlanarAlgebra.SelfLabelled
import Canon.PlanarAlgebra.AnnularTL.SubfactorAction

/-!
# Networks with shaded outer region in the spin model

With `Q` spins, closed networks with unshaded outer region present scalars only, but those with
shaded outer region present a space of dimension `Q`: their state sum is a function of the spin of
the outer region, and each function occurs.  So for two spins or more the spin model is a general
planar algebra but not a planar algebra.

## Main results

* `FurtherTheory.SpinModel.levelSpace_shaded`: closed networks with shaded outer region present the
  whole of the level one.
* `FurtherTheory.SpinModel.finrank_levelSpace`: the dimensions of the spaces of all boundaries.
* `FurtherTheory.SpinModel.isPlanar_iff`: the spin model is a planar algebra only for one spin.
-/

open PlanarAlgebraB

noncomputable section

namespace FurtherTheory.SpinModel

variable {K : Type*} {I : Type*}

/-- A closed string with one box, in a shaded region. -/
def boxedLoop (x : I → K) : List (Slice (Label K I)) :=
  [Slice.cap 0, Slice.box 1 (⟨x, rfl⟩ : Label K I 1), Slice.cup 0]

theorem valid_boxedLoop (x : I → K) : Valid true 0 (boxedLoop x) 0 :=
  ⟨le_rfl, ⟨le_rfl, rfl⟩, le_rfl, rfl⟩

variable [Fintype I] [DecidableEq I]

section CommRing

variable [CommRing K] {t t' : K}

/-- The state sum of a closed string with one box in a shaded region: the label of the box at the
spin of this region. -/
theorem wordOp_boxedLoop (t t' : K) (x : I → K) :
    wordOp t t' true (boxedLoop x) = (t' * t') • boxOp x 0 := by
  change cutOp t' 0 ∘ₗ boxOp x (0 + 1) ∘ₗ joinOp t' 0 = _
  rw [← LinearMap.comp_assoc, cutOp_comp_boxOp_succ, LinearMap.comp_assoc]
  refine LinearMap.ext fun f => funext fun r => ?_
  have h' : double 0 r 0 = double 0 r (0 + 1) := rfl
  simp only [LinearMap.comp_apply, boxOp_apply, cutOp_apply, joinOp_apply, if_pos h', drop_double,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A network with shaded outer region has the same state sum on the right of a string. -/
theorem eval_addStrandLeft (htt : t * t' = 1) (T : TangleB (Label K I) true 0 0) :
    eval htt false 1 T.addStrandLeft = eval htt true 0 T := by
  obtain ⟨w⟩ := T
  exact (wordOp_map_shift t t' false 1 w.1).trans (tailOp_zero _)

/-- An element of the level one is presented by one closed string with one box, on the right of a
string. -/
theorem exists_smul_eval_eq [Nonempty I] (htt : t * t' = 1) (y : level I htt 1) :
    ∃ x : I → K, (t * t) • eval htt false 1
      (TangleB.ofWord (boxedLoop x) (valid_boxedLoop x)).addStrandLeft = y.1 := by
  obtain ⟨z, hz⟩ := (range_kernelOp htt 1).ge y.2
  refine ⟨fun c => z (fun _ => c, Fin.elim0), ?_⟩
  rw [eval_addStrandLeft, eval_ofWord, wordOp_boxedLoop, smul_smul, mul_mul_mul_comm, htt,
    one_mul, one_smul, ← hz]
  refine LinearMap.ext fun f => funext fun r => ?_
  rw [kernelOp_apply, boxOp_apply]
  have h : ∀ β : Fin (1 / 2) → I, fill β r = r := fun β => funext fun n => dif_neg (by omega)
  simp only [h]
  rw [Fintype.sum_subsingleton _ (Fin.elim0 : Fin (1 / 2) → I)]
  refine congrArg (z · * f r) (Prod.ext (funext fun i => congrArg r ?_) rfl)
  have := i.2
  omega

/-- **Closed networks with shaded outer region present the whole of the level one.** -/
theorem levelSpace_shaded [Nonempty I] (htt : t * t' = 1) :
    (presentation I htt).levelSpace (.empty true) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨x, hx⟩ := exists_smul_eval_eq htt y
  let a : MonoidAlgebra K (TangleB (Label K I) true 0 0) :=
    MonoidAlgebra.single (TangleB.ofWord (boxedLoop x) (valid_boxedLoop x)) (t * t)
  have ha : evalAlg htt 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft a) = y.1 := by
    rw [MonoidAlgebra.mapDomain_single]
    exact (MonoidAlgebra.lift_single _ _ _).trans hx
  exact ⟨a, Subtype.ext ha⟩

/-- The space of each boundary is the whole level in which it lies. -/
theorem levelSpace_eq_top [Nonempty I] (htt : t * t' = 1) :
    ∀ a, (presentation I htt).levelSpace a = ⊤
  | .empty false => LinearMap.range_eq_top.2 ((presentation I htt).surjective 0)
  | .empty true => levelSpace_shaded htt
  | .marked k => LinearMap.range_eq_top.2 ((presentation I htt).surjective k)

/-- The tangles with a straight string present the whole of the level one. -/
theorem straight_eq_top [Nonempty I] (htt : t * t' = 1) :
    (presentation I htt).straight 1 1 = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨x, hx⟩ := exists_smul_eval_eq htt y
  have h : (presentation I htt).toFun 1 (MonoidAlgebra.of K _
      (TangleB.ofWord (boxedLoop x) (valid_boxedLoop x)).addStrandLeft) ∈
        (presentation I htt).straight 1 1 := by
    refine Algebra.subset_adjoin ⟨(boxedLoop x).map (Slice.shift 1), _, fun p hp => ?_, rfl⟩
    obtain rfl : p = 0 := by omega
    rfl
  have e : y = (t * t) • (presentation I htt).toFun 1 (MonoidAlgebra.of K _
      (TangleB.ofWord (boxedLoop x) (valid_boxedLoop x)).addStrandLeft) :=
    Subtype.ext (hx.symm.trans (congrArg ((t * t) • ·) (evalAlg_of htt _).symm))
  exact e ▸ Subalgebra.smul_mem _ h _

/-- **The spin model labelled by its own elements**: each box has its label as value.  The space of
each boundary is again the whole level in which it lies. -/
theorem exists_selfLabelled [Nonempty I] (htt : t * t' = 1) :
    ∃ Ψ : Presentation K (fun k => level I htt k) (fun k => level I htt k) (incl I htt),
      (∀ (k : ℕ) (x : level I htt k), Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) ∧
        ∀ a, Ψ.levelSpace a = ⊤ := by
  obtain ⟨Ψ, hΨ, h⟩ := (presentation I htt).exists_selfLabelled
  refine ⟨Ψ, hΨ, ?_⟩
  rintro ((_ | _) | k)
  · exact LinearMap.range_eq_top.2 (Ψ.surjective 0)
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨x, hx⟩ := exists_smul_eval_eq htt y
    let f := fun (j : ℕ) (l : Label K I j) =>
      (presentation I htt).toFun j (MonoidAlgebra.of K _ (TangleB.box l))
    let T := TangleB.ofWord (boxedLoop x) (valid_boxedLoop x)
    let a := MonoidAlgebra.single (TangleB.relabel f T) (t * t)
    have ha : Ψ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft a) = y := by
      have e : MonoidAlgebra.single (TangleB.relabel f T.addStrandLeft) (t * t) =
          (t * t) • MonoidAlgebra.of K _ (TangleB.relabel f T.addStrandLeft) := by
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one]
      rw [MonoidAlgebra.mapDomain_single]
      refine ((congrArg (Ψ.toFun 1) e).trans (map_smul (Ψ.toFun 1) _ _)).trans ?_
      refine (congrArg ((t * t) • ·) (h 1 T.addStrandLeft).symm).trans ?_
      exact Subtype.ext ((congrArg ((t * t) • ·) (evalAlg_of htt _)).trans hx)
    exact ⟨a, ha⟩
  · exact LinearMap.range_eq_top.2 (Ψ.surjective k)

/-- The value of a closed string in an unshaded region. -/
theorem eval_closeRight_unshaded (htt : t * t' = 1) :
    eval htt false 0 (TangleB.closeRight (1 : TangleB (Label K I) false 1 1)) =
      (t * t * Fintype.card I) • 1 := by
  change startOp t 0 ∘ₗ endOp t 0 = _
  refine LinearMap.ext fun f => funext fun r => ?_
  simp only [LinearMap.comp_apply, startOp_apply, endOp_apply, drop_put, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The value of a closed string in a shaded region. -/
theorem eval_closeRight_shaded (htt : t * t' = 1) :
    eval htt true 0 (TangleB.closeRight (1 : TangleB (Label K I) true 1 1)) = (t' * t') • 1 := by
  change cutOp t' 0 ∘ₗ joinOp t' 0 = _
  refine LinearMap.ext fun f => funext fun r => ?_
  have h' : double 0 r 0 = double 0 r (0 + 1) := rfl
  simp only [LinearMap.comp_apply, cutOp_apply, joinOp_apply, if_pos h', drop_double, one_mul,
    LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

end CommRing

section Field

variable [Field K] [Nonempty I] {t t' : K}

/-- **The dimensions of the spaces of all boundaries.**  With `Q` spins these are `1` for closed
networks with unshaded outer region, `Q` for those with shaded outer region and `Q ^ k` for `k` end
points on each edge. -/
theorem finrank_levelSpace (htt : t * t' = 1) (a : AnnularTL.ShadedObj) :
    Module.finrank K ((presentation I htt).levelSpace a) = Fintype.card I ^ levelIndex a := by
  rw [levelSpace_eq_top, finrank_top, finrank_level]

theorem finrank_straight (htt : t * t' = 1) :
    Module.finrank K ((presentation I htt).straight 1 1) = Fintype.card I := by
  rw [straight_eq_top, Subalgebra.topEquiv.toLinearEquiv.finrank_eq]
  exact (finrank_level htt 1).trans (pow_one _)

/-- **The spin model is a planar algebra only for one spin.** -/
theorem isPlanar_iff (htt : t * t' = 1) :
    (presentation I htt).IsPlanar ↔ Fintype.card I = 1 := by
  have ht : t * t ≠ 0 := mul_self_ne_zero.2 (left_ne_zero_of_mul_eq_one htt)
  have ht' : t' * t' ≠ 0 := mul_self_ne_zero.2 (right_ne_zero_of_mul_eq_one htt)
  refine ⟨fun h => (finrank_straight htt).symm.trans h.2.1, fun h =>
    ⟨(finrank_level htt 0).trans (pow_zero _), (finrank_straight htt).trans h, fun h₀ => ?_,
      fun h₁ => ?_⟩⟩
  · have e := (eval_closeRight_unshaded (I := I) htt).symm.trans
      ((evalAlg_of htt _).symm.trans (congrArg Subtype.val h₀))
    rw [h, Nat.cast_one, mul_one] at e
    exact (smul_ne_zero ht one_ne_zero) e
  · have e := (eval_closeRight_shaded (I := I) htt).symm.trans
      ((eval_addStrandLeft htt _).symm.trans
        ((evalAlg_of htt _).symm.trans (congrArg Subtype.val h₁)))
    exact (smul_ne_zero ht' one_ne_zero) e

end Field

end FurtherTheory.SpinModel

end
