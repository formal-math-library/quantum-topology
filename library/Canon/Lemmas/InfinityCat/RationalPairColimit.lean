import Canon.Lemmas.InfinityCat.ModulePairLinear
import Canon.Lemmas.InfinityCat.RationalModulePairs
import Mathlib.RingTheory.IsTensorProduct

/-!
# The tensor product of modules as a colimit of multilinear maps

Let `β : M × N ⟶ P` make `P` the tensor product of the modules `M` and `N` over a commutative
algebra `R` over `ℚ`.  The values of the pair `(M, N)` at the injective maps out of two points map
to `P` by their products, and every other such cocone of multilinear maps factors uniquely through
`P`: as each injective map has a retraction, the cocone is determined by its bilinear map on
`M × N`, and the two products with a scalar at a third point show that this map is balanced.

## Main results

* `InfinityCat.FurtherTheory.RationalAlgebra.existsUnique_desc`
-/

open CategoryTheory MonoidalCategory Opposite
open FoundationalLemmas.TensorPresentable
open FoundationalLemmas.TensorPresentable.RatVect hiding index

noncomputable section

namespace InfinityCat.FurtherTheory.RationalAlgebra

/-- Every injective map out of the pair has a retraction. -/
theorem nonempty_hom_pair (x : TwoPointed.{1}) : Nonempty (x ⟶ TwoPointed.pair) := by
  refine ⟨MorphismProperty.Under.homMk
    (fun j => some (if x.hom (1 : Fin 2) = some j then (1 : Fin 2) else (0 : Fin 2)))
    (funext fun (i : Fin 2) => ?_) fun _ => Option.some_ne_none _⟩
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (x.prop.1 i)
  change (x.hom i).bind _ = some i
  rw [hj]
  refine congrArg some ?_
  match i with
  | 0 => exact if_neg fun h => one_ne_zero (α := Fin 2) (x.prop.2 (h.trans hj.symm))
  | 1 => exact if_pos hj

/-- The image of an element under a linear map. -/
theorem elements_comp_single {V W : Vect} (g : V ⟶ W) (v : V) :
    elements (X := fun _ : Fin 1 => V) (fun _ => v) ≫ single.map g =
      elements (X := fun _ : Fin 1 => W) fun _ => g v :=
  RatVect.hom_ext (funext fun i => i.elim0) fun _ _ => rfl

/-- Multilinear maps to one space are determined by their values at elements. -/
theorem hom_single_ext {n : ℕ} {X : Fin n → Vect} {b : Vect}
    {f g : (⟨n, X⟩ : RatVect.Fam) ⟶ single.obj b} (hf : f.index = fun _ => some (0 : Fin 1))
    (hg : g.index = fun _ => some (0 : Fin 1)) (h : ∀ t, elements t ≫ f = elements t ≫ g) :
    f = g := by
  obtain ⟨α, f⟩ := f
  obtain ⟨α', g⟩ := g
  obtain rfl : α = _ := hf
  obtain rfl : α' = _ := hg
  refine RatVect.hom_ext rfl fun (k : Fin 1) v => ?_
  obtain rfl := Subsingleton.elim k 0
  exact congrArg (fun f : (⟨0, Fin.elim0⟩ : RatVect.Fam) ⟶ single.obj b =>
    f.map (0 : Fin 1) fun i => i.1.elim0) (h fun j => v ⟨j, rfl⟩)

/-- A multilinear map of all members of a family is additive in each of them. -/
theorem map_update_add_of_over {n : ℕ} {X : Fin n → Vect} {b : Vect} {α : Fin n → Option (Fin 1)}
    (hα : α = fun _ => some 0) (f : MultilinearMap ℚ (fun i : Over α 0 => X i.1) b) (t : ∀ j, X j)
    (j : Fin n) (x y : X j) : f (fun i => Function.update t j (x + y) i.1) =
      f (fun i => Function.update t j x i.1) + f fun i => Function.update t j y i.1 := by
  subst hα
  have e (z : X j) : (fun i : Over (fun _ : Fin n => some (0 : Fin 1)) 0 =>
      Function.update t j z i.1) = Function.update (fun i : Over _ 0 => t i.1) ⟨j, rfl⟩ z :=
    Function.update_comp_eq_of_injective' t Subtype.val_injective (⟨j, rfl⟩ : Over _ 0) z
  rw [e, e, e]
  exact f.map_update_add _ _ _ _

variable {R M N P : Type} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module ℚ M] [Module R M]
  [IsScalarTower ℚ R M] [AddCommGroup N] [Module ℚ N] [Module R N] [IsScalarTower ℚ R N]
  [AddCommGroup P] [Module ℚ P] [Module R P] [IsScalarTower ℚ R P] {β : M →ₗ[R] N →ₗ[R] P}

/-- The images of elements under a product. -/
theorem elements_comp_pairProduct {m n : ℕ} (α : Fin m → Option (Fin n)) (b : Fin m → Bool × Bool)
    (c : Fin n → Bool × Bool) (t : ∀ j, pairMember R M N P (b j)) :
    elements t ≫ (⟨α, pairProduct β α b c⟩ : (⟨m, fun j => pairMember R M N P (b j)⟩ :
      RatVect.Fam) ⟶ ⟨n, fun k => pairMember R M N P (c k)⟩) = elements fun k =>
        PairExt.coeff β (c k) (∏ i, if α i = some k then PairExt.incl β (b i) (t i) else 1) :=
  RatVect.hom_ext (funext fun i => i.elim0) fun k _ =>
    congrArg (PairExt.coeff β (c k)) (prod_over α k fun i => PairExt.incl β (b i) (t i))

/-! ### Elements of the two modules and a scalar -/

/-- Elements of the two modules. -/
def pairElements (m : M) (n : N) :
    ∀ j : Fin 2, pairMember R M N P (pairMarks (TwoPointed.toUnder.obj TwoPointed.pair) j) :=
  Fin.cons m (Fin.cons n finZeroElim)

/-- Elements of the two modules and a scalar. -/
def tripleElements (m : M) (n : N) (r : R) :
    ∀ j : Fin 3, pairMember R M N P (pairMarks (TwoPointed.toUnder.obj TwoPointed.triple) j) :=
  Fin.cons m (Fin.cons n (Fin.cons r finZeroElim))

/-- The images of elements of the two modules and a scalar. -/
theorem elements_triple_comp {y : Under (FinPtd.of.{1} 2)}
    (g : TwoPointed.toUnder.obj TwoPointed.triple ⟶ y) (m : M) (n : N) (r : R) :
    elements (tripleElements m n r) ≫ (pairValues β).map g =
      elements fun k => PairExt.coeff β (pairMarks y k)
        ((if g.right (0 : Fin 3) = some k then PairExt.mk β 0 m 0 0 else 1) *
          (if g.right (1 : Fin 3) = some k then PairExt.mk β 0 0 n 0 else 1) *
            if g.right (2 : Fin 3) = some k then PairExt.mk β r 0 0 0 else 1) := by
  refine (elements_comp_pairProduct _ _ _ _).trans (congrArg elements (funext fun k => ?_))
  rw [← PairExt.incl_left, ← PairExt.incl_right, ← PairExt.incl_scalar]
  exact congrArg (PairExt.coeff β _) (Fin.prod_univ_three _)

/-- Forgetting the scalar. -/
theorem tripleElements_toPair (m : M) (n : N) (r : R) :
    elements (tripleElements m n r) ≫ (pairValues β).map TwoPointed.tripleToPair =
      elements (pairElements m n) :=
  (elements_triple_comp _ m n r).trans (congrArg elements (funext fun (k : Fin 2) => by
    match k with
    | 0 =>
      refine (congrArg (PairExt.coeff β (true, false)) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
        (if_pos rfl) (if_neg nofun)) (if_neg nofun))).trans ?_
      rw [mul_one, mul_one]
      rfl
    | 1 =>
      refine (congrArg (PairExt.coeff β (false, true)) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
        (if_neg nofun) (if_pos rfl)) (if_neg nofun))).trans ?_
      rw [mul_one, one_mul]
      rfl))

/-- Forgetting the elements of the modules. -/
theorem tripleElements_toScalar (m : M) (n : N) (r : R) :
    elements (tripleElements m n r) ≫ (pairValues β).map TwoPointed.tripleToScalar =
      elements (X := fun _ : Fin 1 => ModuleCat.of ℚ R) fun _ => r :=
  (elements_triple_comp _ m n r).trans (congrArg elements (funext fun (k : Fin 1) => by
    obtain rfl := Subsingleton.elim k 0
    refine (congrArg (PairExt.coeff β (false, false)) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (if_neg nofun) (if_neg nofun)) (if_pos rfl))).trans ?_
    rw [one_mul, one_mul]
    rfl))

/-- The product of the scalar with the element of the first module. -/
theorem tripleElements_absorb_zero (m : M) (n : N) (r : R) :
    elements (tripleElements m n r) ≫
        (pairValues β).map (TwoPointed.toUnder.map (TwoPointed.absorb 0)) =
      elements (pairElements (r • m) n) :=
  (elements_triple_comp _ m n r).trans (congrArg elements (funext fun (k : Fin 2) => by
    match k with
    | 0 =>
      refine (congrArg (PairExt.coeff β (true, false)) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
        (if_pos rfl) (if_neg nofun)) (if_pos rfl))).trans ?_
      rw [mul_one, PairExt.mk_mul]
      change (0 : R) • (0 : M) + r • m = r • m
      rw [smul_zero, zero_add]
    | 1 =>
      refine (congrArg (PairExt.coeff β (false, true)) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
        (if_neg nofun) (if_pos rfl)) (if_neg nofun))).trans ?_
      rw [mul_one, one_mul]
      rfl))

/-- The product of the scalar with the element of the second module. -/
theorem tripleElements_absorb_one (m : M) (n : N) (r : R) :
    elements (tripleElements m n r) ≫
        (pairValues β).map (TwoPointed.toUnder.map (TwoPointed.absorb 1)) =
      elements (pairElements m (r • n)) :=
  (elements_triple_comp _ m n r).trans (congrArg elements (funext fun (k : Fin 2) => by
    match k with
    | 0 =>
      refine (congrArg (PairExt.coeff β (true, false)) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
        (if_pos rfl) (if_neg nofun)) (if_neg nofun))).trans ?_
      rw [mul_one, mul_one]
      rfl
    | 1 =>
      refine (congrArg (PairExt.coeff β (false, true)) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
        (if_neg nofun) (if_pos rfl)) (if_pos rfl))).trans ?_
      rw [one_mul, PairExt.mk_mul]
      change (0 : R) • (0 : N) + r • n = r • n
      rw [smul_zero, zero_add]))

/-! ### The colimit -/

variable (β) in
/-- The product of the values of the pair at an injective map. -/
def pairLeg (x : TwoPointed.{1}) :
    (TwoPointed.toUnder ⋙ pairValues β).obj x ⟶ single.obj (ModuleCat.of ℚ P) :=
  ⟨fun _ => some (0 : Fin 1), pairProduct β (fun _ => some (0 : Fin 1))
    (pairMarks (TwoPointed.toUnder.obj x)) fun _ => (true, true)⟩

/-- The product of elements of the two modules. -/
theorem pairElements_pairLeg (m : M) (n : N) :
    elements (pairElements m n) ≫ pairLeg β TwoPointed.pair =
      elements (X := fun _ : Fin 1 => ModuleCat.of ℚ P) fun _ => β m n := by
  refine (elements_comp_pairProduct _ _ _ _).trans (congrArg elements
    (funext fun (k : Fin 1) => ?_))
  obtain rfl := Subsingleton.elim k 0
  refine (congrArg (PairExt.coeff β (true, true)) ((Fin.prod_univ_two _).trans
    (congrArg₂ (· * ·) ((if_pos rfl).trans (PairExt.incl_left β m))
      ((if_pos rfl).trans (PairExt.incl_right β n))))).trans ?_
  rw [PairExt.mk_mul]
  change (0 : R) • (0 : P) + (0 : R) • (0 : P) + (β m n + β 0 0) = β m n
  rw [smul_zero, map_zero, add_zero, zero_add, add_zero]

/-- **The tensor product of modules as a colimit.** -/
theorem existsUnique_desc (h : IsTensorProduct β)
    {c : TwoPointed.toUnder ⋙ pairValues β ⟶
      (Functor.const _).obj (single.obj (ModuleCat.of ℚ P))} (hc : ∀ x, c.app x = pairLeg β x)
    {b : Vect} (γ : TwoPointed.toUnder ⋙ pairValues β ⟶ (Functor.const _).obj (single.obj b))
    (hγ : ∀ x, (γ.app x).index = (c.app x).index) :
    ∃! g : ModuleCat.of ℚ P ⟶ b, ∀ x, c.app x ≫ single.map g = γ.app x := by
  replace hγ : ∀ x, (γ.app x).index = fun _ => some (0 : Fin 1) := fun x => by
    rw [hγ, hc]
    rfl
  let x₀ : TwoPointed.{1} := TwoPointed.pair
  -- the bilinear map of the other cocone
  let Φ (t : ∀ j : Fin 2, pairMember R M N P (pairMarks (TwoPointed.toUnder.obj x₀) j)) : b :=
    (γ.app x₀).map (0 : Fin 1) fun i => t i.1
  have hΦ : ∀ m n, elements (pairElements m n) ≫ γ.app x₀ =
      elements (X := fun _ : Fin 1 => b) fun _ => Φ (pairElements m n) := fun m n =>
    RatVect.hom_ext (funext fun i => i.elim0) fun (k : Fin 1) _ => by
      obtain rfl := Subsingleton.elim k 0
      rfl
  have hbal : ∀ (r : R) m n, Φ (pairElements (r • m) n) = Φ (pairElements m (r • n)) :=
    fun r m n => by
      have e (a : Fin 2) : (elements (tripleElements m n r) ≫ (pairValues β).map
          (TwoPointed.toUnder.map (TwoPointed.absorb a))) ≫ γ.app x₀ =
            elements (tripleElements m n r) ≫ γ.app TwoPointed.triple :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((γ.naturality (TwoPointed.absorb a)).trans (Category.comp_id _)))
      exact congrFun (elements_injective ((hΦ _ n).symm.trans
        ((congrArg (· ≫ γ.app x₀) (tripleElements_absorb_zero m n r).symm).trans
          ((e 0).trans ((e 1).symm.trans ((congrArg (· ≫ γ.app x₀)
            (tripleElements_absorb_one m n r)).trans (hΦ m _))))))) (0 : Fin 1)
  have hadd : ∀ t (j : Fin 2) x y, Φ (Function.update t j (x + y)) =
      Φ (Function.update t j x) + Φ (Function.update t j y) :=
    map_update_add_of_over (hγ x₀) ((γ.app x₀).map (0 : Fin 1))
  have h₀ (m m' : M) (n : N) : Function.update (pairElements (P := P) (R := R) m n) (0 : Fin 2) m' =
      pairElements m' n := funext fun (j : Fin 2) => by fin_cases j <;> rfl
  have h₁ (m : M) (n n' : N) : Function.update (pairElements (P := P) (R := R) m n) (1 : Fin 2) n' =
      pairElements m n' := funext fun (j : Fin 2) => by fin_cases j <;> rfl
  let f : M →+ N →+ b := AddMonoidHom.mk' (fun m =>
    AddMonoidHom.mk' (fun n => Φ (pairElements m n)) fun n n' =>
      (congrArg Φ (h₁ m n _)).symm.trans ((hadd _ 1 n n').trans
        (congrArg₂ (· + ·) (congrArg Φ (h₁ m n _)) (congrArg Φ (h₁ m n _))))) fun m m' =>
    AddMonoidHom.ext fun n => (congrArg Φ (h₀ m _ n)).symm.trans ((hadd _ 0 m m').trans
      (congrArg₂ (· + ·) (congrArg Φ (h₀ m _ n)) (congrArg Φ (h₀ m _ n))))
  -- the map out of the tensor product
  let g : P →+ b := (TensorProduct.liftAddHom f hbal).comp h.equiv.symm.toLinearMap.toAddMonoidHom
  have hg : ∀ m n, g (β m n) = Φ (pairElements m n) := fun m n =>
    congrArg (TensorProduct.liftAddHom f hbal) (h.equiv_symm_apply m n)
  have key (g' : ModuleCat.of ℚ P ⟶ b) : (∀ x, c.app x ≫ single.map g' = γ.app x) ↔
      ∀ m n, g' (β m n) = Φ (pairElements m n) := by
    have hC (m : M) (n : N) : elements (pairElements m n) ≫ c.app x₀ ≫ single.map g' =
        elements (X := fun _ : Fin 1 => b) fun _ => g' (β m n) := by
      rw [hc]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ single.map g')
        (pairElements_pairLeg m n)).trans (elements_comp_single g' (β m n)))
    refine ⟨fun hg' m n => congrFun (elements_injective ((hC m n).symm.trans
      ((congrArg (_ ≫ ·) (hg' x₀)).trans (hΦ m n)))) (0 : Fin 1), fun hg' x => ?_⟩
    obtain ⟨u⟩ := nonempty_hom_pair x
    have e : c.app x₀ ≫ single.map g' = γ.app x₀ := by
      refine hom_single_ext (by rw [hc]; rfl) (hγ _) fun t => ?_
      obtain ⟨m, n, rfl⟩ : ∃ m n, pairElements m n = t :=
        ⟨t (0 : Fin 2), t (1 : Fin 2), funext fun (j : Fin 2) => by fin_cases j <;> rfl⟩
      exact (hC m n).trans ((congrArg (fun v => elements (X := fun _ : Fin 1 => b) fun _ => v)
        (hg' m n)).trans (hΦ m n).symm)
    refine (congrArg (· ≫ single.map g')
      ((c.naturality u).trans (Category.comp_id _)).symm).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans
      ((γ.naturality u).trans (Category.comp_id _)))
  refine ⟨ModuleCat.ofHom g.toRatLinearMap, (key _).2 hg, fun g' hg' => ?_⟩
  ext p
  refine h.inductionOn p ?_ ?_ ?_
  · exact (map_zero g'.hom).trans (map_zero g).symm
  · exact fun m n => ((key _).1 hg' m n).trans (hg m n).symm
  · exact fun p p' hp hp' =>
      (map_add g'.hom _ _).trans ((congrArg₂ (· + ·) hp hp').trans (map_add g _ _).symm)

end InfinityCat.FurtherTheory.RationalAlgebra
