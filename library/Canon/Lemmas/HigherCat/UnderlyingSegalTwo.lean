import Canon.HigherCat.NFold
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherCat.VertexPowerSegal

/-!
# The Segal conditions of the underlying 2-fold Segal space

The underlying 2-fold Segal space of a 2-uple Segal space whose levels are Kan complexes
satisfies the Segal condition in both directions.

The route is the following. The step in the first direction replaces each level of a simplicial
object `S` in n-uple simplicial spaces by a levelwise homotopy fibre product of three diagrams:
the levels of `S`, powers of the levels of `S_0`, and powers of the lowest level of `S_0`. In
the first direction, with the later indices fixed, these three diagrams are a slice of `S` and
two simplicial spaces of powers of a Kan complex, which are Segal spaces. In a later direction,
with the first index fixed, they are a slice of a level of `S`, the levelwise powers of a slice
of `S_0`, and a constant simplicial space. A levelwise homotopy fibre product of Segal spaces
with Kan complexes as levels is a Segal space.

## Main statements

* `HigherCat.isSegalSpace_restrictObjects_comp_evaluation`: the step in the first direction
  keeps the Segal condition in the first direction.
* `HigherCat.isSegalSpace_slice_restrictObjects_obj`: the step in the first direction keeps the
  Segal conditions in the later directions.
* `HigherCat.isNUpleSegal_underlyingSegal_two`: the Segal conditions of the underlying 2-fold
  Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

section Levelwise

variable {J : Type*} [Category J] {F₀ G₀ H₀ : J ⥤ SSet.{u}}

/-- A levelwise homotopy fibre product of diagrams, restricted along a functor from the opposite
of the simplex category, is a Segal space when the three restricted diagrams are Segal
spaces. -/
theorem isSegalSpace_comp_hoPullbackFunctor (Φ : SimplexCategoryᵒᵖ ⥤ J) (f : F₀ ⟶ H₀)
    (g : G₀ ⟶ H₀) (sF : IsSegalSpace (Φ ⋙ F₀)) (sH : IsSegalSpace (Φ ⋙ H₀))
    (sG : IsSegalSpace (Φ ⋙ G₀)) : IsSegalSpace (Φ ⋙ hoPullbackFunctor f g) :=
  isSegalSpace_hoPullbackFunctor (Functor.whiskerLeft Φ f) (Functor.whiskerLeft Φ g) sF sH sG

end Levelwise

section Index

variable {n : ℕ}

/-- Inserting a simplex at the first place of a multi-index is putting it in front of the later
entries. -/
theorem sliceFunctor_zero_eq (K : Fin (n + 1) → SimplexCategory) :
    sliceFunctor 0 K = Prod.sectL SimplexCategory (fun j : Fin n => K j.succ) ⋙ consFunctor n := by
  refine Functor.pi_ext _ _ fun j => ?_
  induction j using Fin.cases with
  | zero =>
    show (if (0 : Fin (n + 1)) = 0 then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (K 0)) = _
    rw [if_pos rfl]
    rfl
  | succ j =>
    show (if j.succ = 0 then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (K j.succ)) = _
    rw [if_neg (Fin.succ_ne_zero j)]
    rfl

/-- Every multi-index of length `n + 1` is its first entry put in front of its later entries. -/
theorem consAt_obj_succ (K : Fin (n + 1) → SimplexCategory) :
    (consAt n (K 0)).obj (fun j : Fin n => K j.succ) = K :=
  funext (Fin.cases rfl fun _ => rfl)

end Index

section JoinFirst

variable {n : ℕ} (V : SimplicialObject (NUpleSimplicialSpace.{u} n))

/-- The first direction of the (n+1)-uple simplicial space made from a simplicial object `V` in
n-uple simplicial spaces: if, for fixed later indices, the levels of `V` form a Segal space, so
does the slice in the first direction. -/
theorem isSegalSpace_slice_zero_joinFirst (K : Fin (n + 1) → SimplexCategory)
    (h : IsSegalSpace (V ⋙ (evaluation _ _).obj (op fun j : Fin n => K j.succ))) :
    IsSegalSpace (((joinFirst n).obj V).slice 0 K) := by
  have e : V ⋙ (evaluation _ _).obj (op fun j : Fin n => K j.succ) ≅
      (Prod.sectL SimplexCategory (fun j : Fin n => K j.succ) ⋙ consFunctor n).op ⋙
        (joinFirst n).obj V :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro a b φ
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      show (V.map φ).app (op fun j : Fin n => K j.succ) =
        (V.map φ).app (op fun j : Fin n => K j.succ) ≫
          (V.obj b).map (𝟙 (op fun j : Fin n => K j.succ))
      rw [CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm)
  have h' := h.of_iso e
  rw [← sliceFunctor_zero_eq] at h'
  exact h'

/-- The level `a` in the first direction of the (n+1)-uple simplicial space made from a
simplicial object `V` in n-uple simplicial spaces is `V_a`. -/
def joinFirstCurryObjIso (a : SimplexCategory) :
    V.obj (op a) ≅ ((joinFirst n).obj V).curry.obj (op a) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro k l ψ
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (V.obj (op a)).map ψ = (V.map (𝟙 (op a))).app k ≫ (V.obj (op a)).map ψ
    rw [CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).symm)

/-- The later directions of the (n+1)-uple simplicial space made from a simplicial object `V` in
n-uple simplicial spaces: a slice in a later direction is a slice of a level of `V`. -/
theorem isSegalSpace_slice_succ_joinFirst (i : Fin n) (K : Fin (n + 1) → SimplexCategory)
    (h : IsSegalSpace ((V.obj (op (K 0))).slice i fun j : Fin n => K j.succ)) :
    IsSegalSpace (((joinFirst n).obj V).slice i.succ K) := by
  have h' : IsSegalSpace ((((joinFirst n).obj V).curry.obj (op (K 0))).slice i
      fun j : Fin n => K j.succ) :=
    h.of_iso (Functor.isoWhiskerLeft (sliceFunctor i fun j : Fin n => K j.succ).op
      (joinFirstCurryObjIso V (K 0)))
  rw [NUpleSimplicialSpace.slice_curry_obj, consAt_obj_succ] at h'
  exact h'

end JoinFirst

section Restrict

variable {n : ℕ} (S : SimplicialObject (NUpleSimplicialSpace.{u} n))

/-- The step in the first direction keeps the Segal condition in the first direction: if the
levels `κ` of `S` form a Segal space and the lowest level of `S_0` is a Kan complex, the levels
`κ` of the result form a Segal space. -/
theorem isSegalSpace_restrictObjects_comp_evaluation (κ : Fin n → SimplexCategory)
    (h₀ : SSet.KanComplex ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))))
    (sS : IsSegalSpace (S ⋙ (evaluation _ _).obj (op κ))) :
    IsSegalSpace ((restrictObjects n).obj S ⋙ (evaluation _ _).obj (op κ)) := by
  have : SSet.KanComplex ((S.obj (op ⦋0⦌)).obj (op κ)) := sS.1 0
  refine isSegalSpace_comp_hoPullbackFunctor (Prod.sectR S _ ⋙ Prod.sectL _ (op κ)) _ _
    ?_ ?_ ?_
  · have e : S ⋙ (evaluation _ _).obj (op κ) ≅
        (Prod.sectR S _ ⋙ Prod.sectL _ (op κ)) ⋙ simplicialLevels n :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro a b φ
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (S.map φ).app (op κ) =
          ((𝟙 S : S ⟶ S).app a ≫ S.map φ).app (op κ) ≫ (S.obj b).map (𝟙 (op κ))
        simp)
    exact sS.of_iso e
  · have e : vertexPower.flip.obj ((S.obj (op ⦋0⦌)).obj (op κ)) ≅
        (Prod.sectR S _ ⋙ Prod.sectL _ (op κ)) ⋙ Functor.uncurry.obj (Functor.uncurry.obj
          ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌) ⋙
            vertexPowers n)) :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro a b φ
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (vertexPower.map φ).app ((S.obj (op ⦋0⦌)).obj (op κ)) =
          ((((vertexPowers n).map ((𝟙 S : S ⟶ S).app (op ⦋0⦌))).app a ≫
            ((vertexPowers n).obj (S.obj (op ⦋0⦌))).map φ).app (op κ)) ≫
            (((vertexPowers n).obj (S.obj (op ⦋0⦌))).obj b).map (𝟙 (op κ))
        simp
        rfl)
    exact (isSegalSpace_vertexPower_flip_obj _).of_iso e
  · have e : vertexPower.flip.obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))) ≅
        (Prod.sectR S _ ⋙ Prod.sectL _ (op κ)) ⋙ Functor.uncurry.obj (Functor.uncurry.obj
          ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌) ⋙
            ((evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{u}).obj (op (zeroIndex n)) ⋙
              Functor.const (Fin n → SimplexCategory)ᵒᵖ) ⋙ vertexPowers n)) :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro a b φ
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (vertexPower.map φ).app ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))) =
          ((((vertexPowers n).map ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
              (((𝟙 S : S ⟶ S).app (op ⦋0⦌)).app (op (zeroIndex n))))).app a ≫
            ((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
              ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).map φ).app (op κ)) ≫
            (((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
              ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).obj b).map (𝟙 (op κ))
        simp
        rfl)
    exact (isSegalSpace_vertexPower_flip_obj _).of_iso e

/-- The step in the first direction keeps the Segal conditions in the later directions: a
slice of a level of the result is a Segal space when the corresponding slices of that level of
`S` and of `S_0` are Segal spaces and the lowest level of `S_0` is a Kan complex. -/
theorem isSegalSpace_slice_restrictObjects_obj (a : SimplexCategoryᵒᵖ) (i : Fin n)
    (κ : Fin n → SimplexCategory)
    (h₀ : SSet.KanComplex ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))))
    (sS : IsSegalSpace ((S.obj a).slice i κ))
    (sS₀ : IsSegalSpace ((S.obj (op ⦋0⦌)).slice i κ)) :
    IsSegalSpace ((((restrictObjects n).obj S).obj a).slice i κ) := by
  have := kanComplex_vertexPower a ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n)))
  refine isSegalSpace_comp_hoPullbackFunctor ((sliceFunctor i κ).op ⋙ Prod.sectR (S, a) _) _ _
    ?_ ?_ ?_
  · have e : (S.obj a).slice i κ ≅
        ((sliceFunctor i κ).op ⋙ Prod.sectR (S, a) _) ⋙ simplicialLevels n :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro b b' β
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (S.obj a).map ((sliceFunctor i κ).op.map β) =
          ((𝟙 S : S ⟶ S).app a ≫ S.map (𝟙 a)).app _ ≫
            (S.obj a).map ((sliceFunctor i κ).op.map β)
        simp)
    exact sS.of_iso e
  · have e : (S.obj (op ⦋0⦌)).slice i κ ⋙ vertexPower.obj a ≅
        ((sliceFunctor i κ).op ⋙ Prod.sectR (S, a) _) ⋙ Functor.uncurry.obj
          (Functor.uncurry.obj
            ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌) ⋙
              vertexPowers n)) :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro b b' β
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map ((sliceFunctor i κ).op.map β)) =
          (((vertexPowers n).map ((𝟙 S : S ⟶ S).app (op ⦋0⦌))).app a ≫
            ((vertexPowers n).obj (S.obj (op ⦋0⦌))).map (𝟙 a)).app _ ≫
            (((vertexPowers n).obj (S.obj (op ⦋0⦌))).obj a).map ((sliceFunctor i κ).op.map β)
        simp
        rfl)
    exact (isSegalSpace_comp_vertexPower_obj sS₀ a).of_iso e
  · have e : (Functor.const SimplexCategoryᵒᵖ).obj
          ((vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n)))) ≅
        ((sliceFunctor i κ).op ⋙ Prod.sectR (S, a) _) ⋙ Functor.uncurry.obj
          (Functor.uncurry.obj
            ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌) ⋙
              ((evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{u}).obj (op (zeroIndex n)) ⋙
                Functor.const (Fin n → SimplexCategory)ᵒᵖ) ⋙ vertexPowers n)) :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro b b' β
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show 𝟙 ((vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n)))) =
          (((vertexPowers n).map ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
              (((𝟙 S : S ⟶ S).app (op ⦋0⦌)).app (op (zeroIndex n))))).app a ≫
            ((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
              ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).map (𝟙 a)).app _ ≫
            (((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
              ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).obj a).map
                ((sliceFunctor i κ).op.map β)
        simp
        rfl)
    exact (isSegalSpace_const _).of_iso e

end Restrict

universe w₁ w₂ w₃ z₁ z₂ z₃

/-- The value of a functor given as a composite of a splitting, an endofunctor of simplicial
objects, a functor on the levels and a joining. -/
theorem obj_eq_of_eq_step {A : Type w₁} [Category.{z₁} A] {D : Type w₂} [Category.{z₂} D]
    {E : Type w₃} [Category.{z₃} E] (P : A ⥤ SimplicialObject D)
    (R : SimplicialObject D ⥤ SimplicialObject D) (U : D ⥤ D) (J : SimplicialObject D ⥤ E)
    {F : A ⥤ E}
    (hF : F = P ⋙ R ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ D D).obj U ⋙ J) (X : A) :
    F.obj X = J.obj (R.obj (P.obj X) ⋙ U) := by
  subst hF
  rfl

/-- The underlying n-fold Segal space in at least two directions is the composite of splitting
off the first direction, the step in it, the underlying (n-1)-fold Segal spaces of the levels and
joining.  Stated with `n + 1 + 1`, which keeps the kernel from evaluating the functors. -/
theorem underlyingSegal_succ_succ (n : ℕ) :
    underlyingSegal.{u} (n + 1 + 1) = splitFirst (n + 1) ⋙ restrictObjects (n + 1) ⋙
      (Functor.whiskeringRight _ _ _).obj (underlyingSegal (n + 1)) ⋙ joinFirst (n + 1) :=
  underlyingSegal.eq_3 n

/-- The underlying n-fold Segal space joins the underlying (n-1)-fold Segal spaces of the
levels of the step. -/
theorem underlyingSegal_obj_succ_succ (n : ℕ) (X : NUpleSimplicialSpace.{u} (n + 1 + 1)) :
    (underlyingSegal (n + 1 + 1)).obj X = (joinFirst (n + 1)).obj
      ((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X) ⋙ underlyingSegal (n + 1)) :=
  obj_eq_of_eq_step (F := underlyingSegal (n + 1 + 1)) (splitFirst (n + 1))
    (restrictObjects (n + 1)) (underlyingSegal (n + 1)) (joinFirst (n + 1))
    (underlyingSegal.eq_3 n) X

private theorem isNUpleSegal_underlyingSegal_two_aux (X : NUpleSimplicialSpace.{u} (0 + 1 + 1))
    (hK : ∀ k, SSet.KanComplex (X.obj (op k))) (hX : IsNUpleSegal X) :
    IsNUpleSegal ((underlyingSegal (0 + 1 + 1)).obj X) := by
  rw [underlyingSegal_obj_succ_succ 0 X]
  intro i K
  induction i using Fin.cases with
  | zero =>
    refine isSegalSpace_slice_zero_joinFirst _ K ?_
    refine isSegalSpace_restrictObjects_comp_evaluation ((splitFirst (0 + 1)).obj X) _ (hK _) ?_
    have h := hX 0 K
    rw [NUpleSimplicialSpace.slice, sliceFunctor_zero_eq] at h
    exact h
  | succ i =>
    refine isSegalSpace_slice_succ_joinFirst _ i K ?_
    refine isSegalSpace_slice_restrictObjects_obj ((splitFirst (0 + 1)).obj X) (op (K 0)) i _
      (hK _) ?_ ?_
    · have h := hX i.succ ((consAt (0 + 1) (K 0)).obj fun j => K j.succ)
      rw [← NUpleSimplicialSpace.slice_curry_obj] at h
      exact h
    · have h := hX i.succ ((consAt (0 + 1) ⦋0⦌).obj fun j => K j.succ)
      rw [← NUpleSimplicialSpace.slice_curry_obj] at h
      exact h

/-- The underlying 2-fold Segal space of a 2-uple Segal space whose levels are Kan complexes
satisfies the Segal condition in both directions. -/
theorem isNUpleSegal_underlyingSegal_two (X : NUpleSimplicialSpace.{u} 2)
    (hK : ∀ k, SSet.KanComplex (X.obj (op k))) (hX : IsNUpleSegal X) :
    IsNUpleSegal ((underlyingSegal 2).obj X) :=
  isNUpleSegal_underlyingSegal_two_aux X hK hX

end HigherCat
