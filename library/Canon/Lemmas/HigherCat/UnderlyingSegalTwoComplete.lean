import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.HigherCat.UnderlyingSegalTwo

/-!
# Completeness of the underlying 2-fold Segal space

The underlying 2-fold Segal space of a 2-uple Segal space `X` keeps the completeness conditions
of `X`.

In the second direction, with the first index `a` fixed, its slice is a levelwise homotopy
fibre product of three simplicial spaces: the slice of `X` at `a`, the powers of the slice of
`X` at `0` by the vertices of `⦋a⦌`, and a constant simplicial space. Homotopy fibre products
and powers of complete Segal spaces are complete Segal spaces, and a constant simplicial space
on a Kan complex is one.

In the first direction, with the second index `0`, the homotopy fibre product is taken along an
identity map, so its projection to `X` is an isomorphism as soon as the lowest level of `X` has
only constant paths, for instance when it is discrete.

## Main statements

* `HigherCat.isCompleteSegalSpace_comp_vertexPower_obj`: levelwise powers of a complete Segal
  space by the vertices of a simplex form a complete Segal space.
* `HigherCat.satisfiesCSS_underlyingSegal_two_one`: completeness in the second direction.
* `HigherCat.satisfiesCSS_underlyingSegal_two_zero`: completeness in the first direction, when
  the lowest level has only constant paths.
* `HigherCat.isCompleteNFoldSegal_underlyingSegal_two`: the underlying 2-fold Segal space of a
  2-uple Segal space that is complete in both directions and whose lowest level has only
  constant paths is a complete 2-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-! ### Powers of complete Segal spaces -/

section VertexPower

/-- The power of a simplicial set by the one vertex of `⦋0⦌` is the simplicial set itself. -/
def vertexPowerZeroIso (A : SSet.{u}) : (vertexPower.obj (op ⦋0⦌)).obj A ≅ A where
  hom := vertexPower.π (op ⦋0⦌) A 0
  inv := vertexPower.lift (op ⦋0⦌) fun _ => 𝟙 A
  hom_inv_id := vertexPower.hom_ext fun v => by
    obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  inv_hom_id := rfl

/-- The power of a simplicial set by the vertices of `⦋k + 1⦌` is its product with the power
by the vertices of `⦋k⦌`: the factor of the first vertex is split off. -/
def vertexPowerSuccIso (k : ℕ) (A : SSet.{u}) :
    (vertexPower.obj (op ⦋k + 1⦌)).obj A ≅ A ⊗ (vertexPower.obj (op ⦋k⦌)).obj A where
  hom := lift (vertexPower.π (op ⦋k + 1⦌) A 0)
    (vertexPower.lift (op ⦋k⦌) fun v => vertexPower.π (op ⦋k + 1⦌) A v.succ)
  inv := vertexPower.lift (op ⦋k + 1⦌)
    (Fin.cases (fst _ _) fun v => snd _ _ ≫ vertexPower.π (op ⦋k⦌) A v)
  hom_inv_id := vertexPower.hom_ext fun v => by
    induction v using Fin.cases with
    | zero => rfl
    | succ v => rfl
  inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ rfl rfl

/-- If `S` is a complete Segal space, then so is the simplicial space of the powers of the
levels of `S` by the vertices of a simplex. -/
theorem isCompleteSegalSpace_comp_vertexPower_obj {S : SimplicialObject SSet.{u}}
    (hS : IsCompleteSegalSpace S) (a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace (S ⋙ vertexPower.obj a) := by
  have key : ∀ k : ℕ, IsCompleteSegalSpace (S ⋙ vertexPower.obj (op ⦋k⦌)) := by
    intro k
    induction k with
    | zero =>
      exact hS.of_iso (NatIso.ofComponents (fun j => (vertexPowerZeroIso (S.obj j)).symm)
        (fun φ => rfl))
    | succ k ih =>
      exact (isCompleteSegalSpace_tensor hS ih).of_iso
        (NatIso.ofComponents (fun j => (vertexPowerSuccIso k (S.obj j)).symm) (fun φ => by
          refine vertexPower.hom_ext fun v => ?_
          induction v using Fin.cases with
          | zero => rfl
          | succ v => rfl))
  exact key a.unop.len

end VertexPower

/-! ### The later directions -/

section Levelwise

variable {J : Type*} [Category J] {F₀ G₀ H₀ : J ⥤ SSet.{u}}

/-- A levelwise homotopy fibre product of diagrams, restricted along a functor from the opposite
of the simplex category, is a complete Segal space when the three restricted diagrams are
complete Segal spaces. -/
theorem isCompleteSegalSpace_comp_hoPullbackFunctor (Φ : SimplexCategoryᵒᵖ ⥤ J) (f : F₀ ⟶ H₀)
    (g : G₀ ⟶ H₀) (sF : IsCompleteSegalSpace (Φ ⋙ F₀)) (sH : IsCompleteSegalSpace (Φ ⋙ H₀))
    (sG : IsCompleteSegalSpace (Φ ⋙ G₀)) : IsCompleteSegalSpace (Φ ⋙ hoPullbackFunctor f g) :=
  isCompleteSegalSpace_hoPullbackFunctor (Functor.whiskerLeft Φ f) (Functor.whiskerLeft Φ g)
    sF sH sG

end Levelwise

section JoinFirst

variable {n : ℕ} (V : SimplicialObject (NUpleSimplicialSpace.{u} n))

/-- The later directions of the (n+1)-uple simplicial space made from a simplicial object `V` in
n-uple simplicial spaces: a slice in a later direction is a complete Segal space when the
corresponding slice of a level of `V` is one. -/
theorem isCompleteSegalSpace_slice_succ_joinFirst (i : Fin n)
    (K : Fin (n + 1) → SimplexCategory)
    (h : IsCompleteSegalSpace ((V.obj (op (K 0))).slice i fun j : Fin n => K j.succ)) :
    IsCompleteSegalSpace (((joinFirst n).obj V).slice i.succ K) := by
  have h' : IsCompleteSegalSpace ((((joinFirst n).obj V).curry.obj (op (K 0))).slice i
      fun j : Fin n => K j.succ) :=
    h.of_iso (Functor.isoWhiskerLeft (sliceFunctor i fun j : Fin n => K j.succ).op
      (joinFirstCurryObjIso V (K 0)))
  rw [NUpleSimplicialSpace.slice_curry_obj, consAt_obj_succ] at h'
  exact h'

/-- The first direction of the (n+1)-uple simplicial space made from a simplicial object `V` in
n-uple simplicial spaces: if, for fixed later indices, the levels of `V` form a complete Segal
space, so does the slice in the first direction. -/
theorem isCompleteSegalSpace_slice_zero_joinFirst (K : Fin (n + 1) → SimplexCategory)
    (h : IsCompleteSegalSpace (V ⋙ (evaluation _ _).obj (op fun j : Fin n => K j.succ))) :
    IsCompleteSegalSpace (((joinFirst n).obj V).slice 0 K) := by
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

end JoinFirst

section Restrict

variable {n : ℕ} (S : SimplicialObject (NUpleSimplicialSpace.{u} n))

/-- The step in the first direction keeps completeness in the later directions: a slice of a
level of the result is a complete Segal space when the corresponding slices of that level of
`S` and of `S_0` are complete Segal spaces and the lowest level of `S_0` is a Kan complex. -/
theorem isCompleteSegalSpace_slice_restrictObjects_obj (a : SimplexCategoryᵒᵖ) (i : Fin n)
    (κ : Fin n → SimplexCategory)
    (h₀ : SSet.KanComplex ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))))
    (sS : IsCompleteSegalSpace ((S.obj a).slice i κ))
    (sS₀ : IsCompleteSegalSpace ((S.obj (op ⦋0⦌)).slice i κ)) :
    IsCompleteSegalSpace ((((restrictObjects n).obj S).obj a).slice i κ) := by
  have := kanComplex_vertexPower a ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n)))
  refine isCompleteSegalSpace_comp_hoPullbackFunctor
    ((sliceFunctor i κ).op ⋙ Prod.sectR (S, a) _) _ _ ?_ ?_ ?_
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
    exact (isCompleteSegalSpace_comp_vertexPower_obj sS₀ a).of_iso e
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
    exact ((isCompleteSegalSpace_const_iff _).2 this).of_iso e

/-- Over a base with only constant paths, the projection of the homotopy fibre product of `f`
with an isomorphism `g` to the source of `f` is an isomorphism. -/
theorem HasConstantPaths.isIso_hoPullback_fst {X Y Z : SSet.{u}} (hZ : HasConstantPaths Z)
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsIso g] : IsIso (hoPullback.fst f g) := by
  have w : 𝟙 X ≫ f = (f ≫ inv g) ≫ g := by
    rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨hoPullback.lift w, ?_, hoPullback.lift_fst w⟩
  apply hoPullback.hom_ext
  · rw [Category.assoc, hoPullback.lift_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hoPullback.lift_snd, Category.id_comp, ← Category.assoc,
      hZ.hoPullback_condition f g, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, hoPullback.lift_path, Category.id_comp, Category.id_comp,
      ← Category.assoc, hoPullback.condition₀, Category.assoc, hZ.ev_comp_const,
      Category.comp_id]

/-- A power, by the vertices of a simplex, of a simplicial set with only constant paths has only
constant paths. -/
theorem hasConstantPaths_vertexPower_obj {A : SSet.{u}} (hA : HasConstantPaths A)
    (a : SimplexCategoryᵒᵖ) : HasConstantPaths ((vertexPower.obj a).obj A) := by
  intro K Φ
  refine vertexPower.hom_ext fun v => ?_
  simpa only [Category.assoc] using hA K (Φ ≫ vertexPower.π a A v)

/-- The only morphism from the zero multi-index to itself is the identity. -/
theorem toZero_zeroIndex (n : ℕ) : toZero (zeroIndex n) = 𝟙 (zeroIndex n) :=
  funext fun _ => SimplexCategory.hom_zero_zero _

/-- At the lowest level of the later directions, the step in the first direction changes
nothing up to isomorphism when the lowest level of `S_0` has only constant paths: the
projection to `S` is an isomorphism there. -/
theorem isIso_restrictObjectsι_app_app_app_zeroIndex
    (h₀ : HasConstantPaths ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))))
    (a : SimplexCategoryᵒᵖ) :
    IsIso ((((restrictObjectsι n).app S).app a).app (op (zeroIndex n))) := by
  rw [restrictObjectsι_app_app_app]
  have hi : IsIso ((vertexPower.obj a).map
      ((S.obj (op ⦋0⦌)).map (toZero (op (zeroIndex n)).unop).op)) := by
    have e : (S.obj (op ⦋0⦌)).map (toZero (op (zeroIndex n)).unop).op = 𝟙 _ := by
      show (S.obj (op ⦋0⦌)).map (toZero (zeroIndex n)).op = 𝟙 _
      rw [toZero_zeroIndex]
      exact (S.obj (op ⦋0⦌)).map_id _
    rw [e, (vertexPower.obj a).map_id]
    infer_instance
  exact (hasConstantPaths_vertexPower_obj h₀ a).isIso_hoPullback_fst _ _

/-- The step in the first direction keeps completeness in the first direction at the lowest
level of the later directions, when the lowest level of `S_0` has only constant paths. -/
theorem isCompleteSegalSpace_restrictObjects_comp_evaluation_zeroIndex
    (h₀ : HasConstantPaths ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))))
    (sS : IsCompleteSegalSpace (S ⋙ (evaluation _ _).obj (op (zeroIndex n)))) :
    IsCompleteSegalSpace
      ((restrictObjects n).obj S ⋙ (evaluation _ _).obj (op (zeroIndex n))) := by
  have hi : ∀ a, IsIso ((Functor.whiskerRight ((restrictObjectsι n).app S)
      ((evaluation _ _).obj (op (zeroIndex n)))).app a) :=
    fun a => isIso_restrictObjectsι_app_app_app_zeroIndex S h₀ a
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight ((restrictObjectsι n).app S)
      ((evaluation _ _).obj (op (zeroIndex n))))
  exact sS.of_iso (asIso (Functor.whiskerRight ((restrictObjectsι n).app S)
      ((evaluation _ _).obj (op (zeroIndex n))))).symm

end Restrict

/-! ### The underlying 2-fold Segal space -/

/-- At the last place nothing comes after: the multi-index is unchanged. -/
theorem zeroAfter_last {n : ℕ} (K : Fin (n + 1) → SimplexCategory) :
    zeroAfter (Fin.last n) K = K :=
  funext fun j => if_neg (not_lt.2 (Fin.le_last j))

/-- The underlying 2-fold Segal space is the result of the step in the first direction.  Stated
with `0 + 1 + 1`, which keeps the kernel from evaluating the functors. -/
private theorem underlyingSegal_obj_two (X : NUpleSimplicialSpace.{u} (0 + 1 + 1)) :
    (underlyingSegal (0 + 1 + 1)).obj X =
      (joinFirst (0 + 1)).obj ((restrictObjects (0 + 1)).obj ((splitFirst (0 + 1)).obj X)) := by
  rw [underlyingSegal_obj_succ_succ 0 X, show underlyingSegal.{u} (0 + 1) = 𝟭 _ from rfl,
    Functor.comp_id]

private theorem satisfiesCSS_underlyingSegal_two_one_aux
    (X : NUpleSimplicialSpace.{u} (0 + 1 + 1)) (h : SatisfiesCSS X 1) :
    SatisfiesCSS ((underlyingSegal (0 + 1 + 1)).obj X) 1 := by
  have h' : ∀ K : Fin (0 + 1 + 1) → SimplexCategory, IsCompleteSegalSpace (X.slice 1 K) :=
    fun K => by
      have hK := h K
      rwa [show zeroAfter (1 : Fin (0 + 1 + 1)) K = K from zeroAfter_last K] at hK
  rw [underlyingSegal_obj_two]
  intro K
  rw [show zeroAfter (1 : Fin (0 + 1 + 1)) K = K from zeroAfter_last K]
  have h1 : ∀ a : SimplexCategory, IsCompleteSegalSpace
      ((((splitFirst (0 + 1)).obj X).obj (op a)).slice 0 fun j => K j.succ) := fun a => by
    have h : IsCompleteSegalSpace
        (X.slice (0 : Fin (0 + 1)).succ ((consAt (0 + 1) a).obj fun j => K j.succ)) := h' _
    rw [← NUpleSimplicialSpace.slice_curry_obj] at h
    exact h
  refine isCompleteSegalSpace_slice_succ_joinFirst
    ((restrictObjects (0 + 1)).obj ((splitFirst (0 + 1)).obj X)) (0 : Fin (0 + 1)) K ?_
  refine isCompleteSegalSpace_slice_restrictObjects_obj ((splitFirst (0 + 1)).obj X) (op (K 0))
    0 _ ?_ (h1 (K 0)) (h1 ⦋0⦌)
  have hz : (sliceFunctor (0 : Fin (0 + 1)) fun j => K j.succ).obj ⦋0⦌ = zeroIndex (0 + 1) := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have hk : SSet.KanComplex ((((splitFirst (0 + 1)).obj X).obj (op ⦋0⦌)).obj
      (op ((sliceFunctor (0 : Fin (0 + 1)) fun j => K j.succ).obj ⦋0⦌))) := (h1 ⦋0⦌).1.1 0
  rwa [hz] at hk

/-- The underlying 2-fold Segal space of a 2-uple simplicial space that satisfies the
completeness condition in the second direction, for every value of the first index, satisfies
it too. -/
theorem satisfiesCSS_underlyingSegal_two_one (X : NUpleSimplicialSpace.{u} 2)
    (h : SatisfiesCSS X 1) : SatisfiesCSS ((underlyingSegal 2).obj X) 1 :=
  satisfiesCSS_underlyingSegal_two_one_aux X h

private theorem satisfiesCSS_underlyingSegal_two_zero_aux
    (X : NUpleSimplicialSpace.{u} (0 + 1 + 1))
    (h₀ : HasConstantPaths (X.obj (op (zeroIndex (0 + 1 + 1))))) (h : SatisfiesCSS X 0) :
    SatisfiesCSS ((underlyingSegal (0 + 1 + 1)).obj X) 0 := by
  rw [underlyingSegal_obj_two]
  intro K
  refine isCompleteSegalSpace_slice_zero_joinFirst
    ((restrictObjects (0 + 1)).obj ((splitFirst (0 + 1)).obj X)) (zeroAfter 0 K) ?_
  have hK := h K
  rw [NUpleSimplicialSpace.slice, sliceFunctor_zero_eq] at hK
  have e : (fun j : Fin (0 + 1) => zeroAfter 0 K j.succ) = zeroIndex (0 + 1) :=
    funext fun j => if_pos (Fin.succ_pos j)
  rw [e] at hK ⊢
  have e₂ : (consFunctor (0 + 1)).obj (⦋0⦌, zeroIndex (0 + 1)) = zeroIndex (0 + 1 + 1) :=
    funext (Fin.cases rfl fun _ => rfl)
  refine isCompleteSegalSpace_restrictObjects_comp_evaluation_zeroIndex
    ((splitFirst (0 + 1)).obj X) ?_ hK
  show HasConstantPaths (X.obj (op ((consFunctor (0 + 1)).obj (⦋0⦌, zeroIndex (0 + 1)))))
  rw [e₂]
  exact h₀

/-- The underlying 2-fold Segal space of a 2-uple simplicial space whose lowest level has only
constant paths and that satisfies the completeness condition in the first direction satisfies
it too. -/
theorem satisfiesCSS_underlyingSegal_two_zero (X : NUpleSimplicialSpace.{u} 2)
    (h₀ : HasConstantPaths (X.obj (op (zeroIndex 2)))) (h : SatisfiesCSS X 0) :
    SatisfiesCSS ((underlyingSegal 2).obj X) 0 :=
  satisfiesCSS_underlyingSegal_two_zero_aux X h₀ h

/-- The underlying 2-fold Segal space of a 2-uple Segal space that satisfies the completeness
condition in both directions and whose lowest level has only constant paths is a complete
2-fold Segal space. -/
theorem isCompleteNFoldSegal_underlyingSegal_two (X : NUpleSimplicialSpace.{u} 2)
    (hX : IsNUpleSegal X) (h₀ : HasConstantPaths (X.obj (op (zeroIndex 2))))
    (hc : ∀ i, SatisfiesCSS X i) : IsCompleteNFoldSegal ((underlyingSegal 2).obj X) := by
  have hK : ∀ k, SSet.KanComplex (X.obj k) := fun k => hX.kanComplex_obj 0 k.unop
  have hF := isNFoldSegal_underlyingSegal 2 X hK hX
  refine ⟨hF, fun k => hF.1.kanComplex_obj 0 k, fun i => ?_⟩
  induction i using Fin.cases with
  | zero => exact satisfiesCSS_underlyingSegal_two_zero X h₀ (hc 0)
  | succ i =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact satisfiesCSS_underlyingSegal_two_one X (hc 1)

/-- The underlying 2-fold Segal space of a 2-uple Segal space with discrete levels that
satisfies the completeness condition in both directions is a complete 2-fold Segal space. -/
theorem isCompleteNFoldSegal_underlyingSegal_two_comp_discrete
    (V : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u) (hX : IsNUpleSegal (V ⋙ discrete))
    (hc : ∀ i, SatisfiesCSS (V ⋙ discrete) i) :
    IsCompleteNFoldSegal ((underlyingSegal 2).obj (V ⋙ discrete)) :=
  isCompleteNFoldSegal_underlyingSegal_two _ hX (hasConstantPaths_discrete _) hc

end HigherCat
