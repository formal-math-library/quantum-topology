/-
The number of rings round an edge.
-/
import Canon.Lemmas.LatticeConjectures.CarrierCard
import Canon.Lemmas.LatticeConjectures.Modular.Ring
import Canon.Lemmas.LatticeConjectures.Modular.StateSum

/-!
# The number of rings round an edge

There are as many rings round an edge with the bundle `S` as there are splittings of a label `a`
into `S` and `a`, over all `a`: chains with outer gaps `g` and `h` are counted by the splittings
of `g` into the word and `h`, and the fusion rules move the gaps to one label. This is what makes
the orthogonal rings a basis of the edge.

## Main results

* `LatticeConjectures.Modular.card_chain`: the number of chains.
* `LatticeConjectures.Modular.card_ringIndex`: the number of rings.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u w

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The number of basis vectors of a product with a simple object. -/
theorem card_carrier_tensor_simpleObj (X : T.Obj) (a c : M) :
    Fintype.card ((X ⊗ simpleObj T a).carrier c) =
      ∑ e, Fintype.card (X.carrier e) * Fintype.card (T.V e a c) := by
  simp [card_carrier_tensor, card_carrier_simpleObj]

variable {α : Type w} {pt : α → M × Bool}

/-- There are as many chains with outer gaps `g` and `h` as splittings of `g` into the word and
`h`. -/
theorem card_chain (l : List α) (g h : M) :
    Fintype.card (Chain T pt l g h) =
      Fintype.card ((pointsObj T pt l ⊗ simpleObj T h).carrier g) := by
  have key := congrArg (fun f => Matrix.trace (f g))
    (sum_adjointHom_chainVec_comp (pt := pt) (T := T) l h)
  have hterm : ∀ (g' : M) (c : Chain T pt l g' h),
      Matrix.trace ((adjointHom (chainVec c) ≫ chainVec c) g) =
        if g = g' then (1 : ℂ) else 0 := by
    intro g' c
    have h1 := congrArg (fun f => Matrix.trace (f g)) (chainVec_comp_adjointHom c c)
    simp only [if_true, one_smul] at h1
    refine (Matrix.trace_mul_comm _ _).trans (h1.trans ?_)
    refine (Matrix.trace_one (R := ℂ)).trans ?_
    rw [card_carrier_simpleObj]
    split_ifs <;> simp
  simp only [Obj.sum_apply, Matrix.trace_sum, hterm] at key
  rw [Finset.sum_eq_single g (fun g' _ hg' => by simp [Ne.symm hg']) (by simp)] at key
  simp only [if_pos, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at key
  exact Nat.cast_injective (R := ℂ) (key.trans (Matrix.trace_one (R := ℂ)))

variable (T) in
/-- The two bracketings of three labels have as many trees. -/
theorem sum_card_V_mul_card_V (x y a : M) :
    ∑ e, Fintype.card (T.V x y e) * Fintype.card (T.V e a a) =
      ∑ f, Fintype.card (T.V x f a) * Fintype.card (T.V y a f) := by
  have h : Fintype.card (Σ e, T.V x y e × T.V e a a) =
      Fintype.card (Σ f, T.V x f a × T.V y a f) :=
    Matrix.square_of_invertible (Matrix.of (T.F x y a a))
      (Matrix.of (T.F x y a a)).conjTranspose
      (by ext l l'; simpa [Matrix.mul_apply, Matrix.one_apply] using T.F_mul_star x y a a l l')
      (by ext r r'; simpa [Matrix.mul_apply, Matrix.one_apply] using T.star_F_mul x y a a r r')
  simpa only [Fintype.card_sigma, Fintype.card_prod] using h

/-- A label is in `x g` as often as the dual of `g` is in `x` and the dual of that label. -/
theorem card_V_dual_dual (B : T.Braiding) (x g h : M) :
    Fintype.card (T.V x g h) = Fintype.card (T.V x (T.dual h) (T.dual g)) := by
  rw [card_V_dual_right T x g h, T.card_V_dual_left h, card_V_comm B]

variable {pb : α → M × Bool} {lb lt : List α}

/-- There are as many rings as vectors in the basis of the edge. -/
theorem card_ringIndex (B : T.Braiding) :
    Fintype.card (RingIndex T pb pt lb lt) = ∑ a, Fintype.card
      (((tensor T.Obj).obj (ringBundle T pb pt lb lt) ⊗ simpleObj T a).carrier a) := by
  have key : ∀ x y, (∑ a, ∑ e, Fintype.card (T.V x y e) * Fintype.card (T.V e a a)) =
      ∑ g, ∑ h, Fintype.card (T.V x (T.dual h) (T.dual g)) * Fintype.card (T.V y h g) := by
    intro x y
    simp only [sum_card_V_mul_card_V]
    rw [Finset.sum_comm]
    simp only [← card_V_dual_dual B]
  calc _ = ∑ g, ∑ h, ∑ x, ∑ y, Fintype.card ((pointsObj T pb lb).carrier x) *
        Fintype.card ((pointsObj T pt lt).carrier y) *
          (Fintype.card (T.V x (T.dual h) (T.dual g)) * Fintype.card (T.V y h g)) := by
        simp only [Fintype.card_sigma, Fintype.card_prod, card_chain,
          card_carrier_tensor_simpleObj, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ =>
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = ∑ x, ∑ y, Fintype.card ((pointsObj T pb lb).carrier x) *
        Fintype.card ((pointsObj T pt lt).carrier y) *
          ∑ g, ∑ h, Fintype.card (T.V x (T.dual h) (T.dual g)) * Fintype.card (T.V y h g) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm_cycle]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm_cycle]
    _ = _ := by
        simp only [← key, Finset.mul_sum]
        rw [Finset.sum_comm_cycle]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [card_carrier_tensor_simpleObj, Finset.sum_comm_cycle]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [tensor_obj, card_carrier_tensor, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

end LatticeConjectures.Modular
