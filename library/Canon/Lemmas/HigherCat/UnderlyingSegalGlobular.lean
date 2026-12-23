import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.Lemmas.HigherCat.OrderedBar
import Canon.Lemmas.HigherCat.HoPullbackOfIso

/-!
# The underlying n-fold Segal space is an n-fold Segal space

The underlying n-fold Segal space of an n-uple Segal space whose levels are Kan complexes is
globular, hence an n-fold Segal space, for every `n`.

The route is an induction on `n` through the recursive construction. The step in the first
direction replaces each level `S_a` of a simplicial object `S` in n-uple simplicial spaces by
a levelwise homotopy fibre product over a power of `S_0`, the other factor being the same power
of the lowest level of `S_0`; the underlying n-fold Segal space is then taken levelwise.

* Behind a `0` at the first place, the levels of the result are the underlying n-fold Segal
  space of the level `0` of the step. That level is essentially constant, since the projection
  of the homotopy fibre product to the power of the lowest level of `S_0` is a weak homotopy
  equivalence there; and the underlying n-fold Segal space keeps essentially constant diagrams
  essentially constant.
* Behind a `0` at a later place, the levels of the result are the levels, behind the
  corresponding `0`, of the underlying n-fold Segal space of a level of the step, which is
  globular by induction.

That the underlying n-fold Segal space keeps essentially constant diagrams essentially constant
is again an induction: when `S_0` is essentially constant the projection from the step to `S`
is a levelwise weak homotopy equivalence, and the underlying n-fold Segal space takes levelwise
weak homotopy equivalences between diagrams of Kan complexes to levelwise weak homotopy
equivalences.

## Main statements

* `HigherCat.isWeakEquivalence_underlyingSegal_map_app`: the underlying n-fold Segal space is
  homotopy invariant.
* `HigherCat.isEssentiallyConstant_underlyingSegal`: it keeps essentially constant diagrams
  essentially constant.
* `HigherCat.isEssentiallyConstant_freezeFunctor_underlyingSegal`: it is globular.
* `HigherCat.isNFoldSegal_underlyingSegal`: the underlying n-fold Segal space of an n-uple
  Segal space whose levels are Kan complexes is an n-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

section EssentiallyConstant

variable {n : ℕ} {W W' : NUpleSimplicialSpace.{u} n}

/-- In an essentially constant diagram every structure map is a weak homotopy equivalence. -/
theorem IsEssentiallyConstant.isWeakEquivalence_map_op (h : IsEssentiallyConstant W)
    {y z : Fin n → SimplexCategory} (f : y ⟶ z) : IsWeakEquivalence (W.map f.op) := by
  have e : (toZero z).op ≫ f.op = (toZero y).op := by
    rw [← op_comp]
    exact congrArg Quiver.Hom.op (hom_zeroIndex_ext _ _)
  have h' := h y
  rw [← e, W.map_comp] at h'
  exact IsWeakEquivalence.of_comp_left (h z) h'

/-- A diagram that maps to an essentially constant diagram by weak homotopy equivalences,
compatibly with the degeneracy maps from the level `(0, …, 0)`, is essentially constant. -/
theorem isEssentiallyConstant_of_forall_isWeakEquivalence (τ : ∀ k, W.obj k ⟶ W'.obj k)
    (hτ : ∀ k, IsWeakEquivalence (τ k))
    (hn : ∀ l, W.map (toZero l).op ≫ τ (op l) = τ (op (zeroIndex n)) ≫ W'.map (toZero l).op)
    (h : IsEssentiallyConstant W') : IsEssentiallyConstant W := by
  intro l
  refine IsWeakEquivalence.of_comp_right (hτ (op l)) ?_
  rw [hn]
  exact (hτ _).comp (h l)

/-- A diagram isomorphic to an essentially constant diagram is essentially constant. -/
theorem IsEssentiallyConstant.of_iso (e : W ≅ W') (h : IsEssentiallyConstant W) :
    IsEssentiallyConstant W' :=
  isEssentiallyConstant_of_forall_isWeakEquivalence (fun k => e.inv.app k)
    (fun _ => isWeakEquivalence_of_isIso _) (fun _ => e.inv.naturality _) h

end EssentiallyConstant

section Freeze

variable {n : ℕ}

/-- Freezing at the first place forgets the first entry and puts `0` in front of the later
entries. -/
theorem freezeFunctor_zero_eq (K : Fin (n + 1) → SimplexCategory) :
    freezeFunctor 0 K =
      Functor.pi' (fun j : Fin n => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ) ⋙
        consAt n ⦋0⦌ := by
  refine Functor.pi_ext _ _ fun j => ?_
  induction j using Fin.cases with
  | zero =>
    show (if (0 : Fin (n + 1)) < 0 then (Functor.const _).obj (K 0)
      else if (0 : Fin (n + 1)) = 0 then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0) = _
    rw [if_neg (lt_irrefl _), if_pos rfl]
    rfl
  | succ j =>
    show (if j.succ < 0 then (Functor.const _).obj (K j.succ)
      else if j.succ = 0 then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ) = _
    rw [if_neg (Fin.not_lt_zero _), if_neg (Fin.succ_ne_zero j)]
    rfl

/-- Freezing at a later place forgets the first entry, freezes the later entries and puts the
first entry of the frozen multi-index in front. -/
theorem freezeFunctor_succ_eq (i : Fin n) (K : Fin (n + 1) → SimplexCategory) :
    freezeFunctor i.succ K =
      Functor.pi' (fun j : Fin n => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ) ⋙
        freezeFunctor i (fun j : Fin n => K j.succ) ⋙ consAt n (K 0) := by
  refine Functor.pi_ext _ _ fun j => ?_
  induction j using Fin.cases with
  | zero =>
    show (if (0 : Fin (n + 1)) < i.succ then (Functor.const _).obj (K 0)
      else if (0 : Fin (n + 1)) = i.succ then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0) = _
    rw [if_pos (Fin.succ_pos i)]
    rfl
  | succ j =>
    show (if j.succ < i.succ then (Functor.const _).obj (K j.succ)
      else if j.succ = i.succ then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ) =
      Functor.pi' (fun j : Fin n => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ) ⋙
        (if j < i then (Functor.const _).obj (K j.succ)
        else if j = i then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin n => SimplexCategory) j)
    by_cases h : j < i
    · rw [if_pos h, if_pos (Fin.succ_lt_succ_iff.2 h)]
      rfl
    · rw [if_neg h, if_neg (fun h' => h (Fin.succ_lt_succ_iff.1 h'))]
      by_cases h' : j = i
      · rw [if_pos h', if_pos (congrArg Fin.succ h')]
        rfl
      · rw [if_neg h', if_neg (fun h'' => h' (Fin.succ_inj.1 h''))]
        rfl

/-- An essentially constant diagram stays essentially constant when a first index is added on
which it does not depend. -/
theorem IsEssentiallyConstant.pi'_eval_succ_op_comp {W : NUpleSimplicialSpace.{u} n}
    (h : IsEssentiallyConstant W) :
    IsEssentiallyConstant
      ((Functor.pi' (fun j : Fin n =>
        Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ)).op ⋙ W) :=
  fun _ => h.isWeakEquivalence_map rfl _

variable (V : SimplicialObject (NUpleSimplicialSpace.{u} n))

/-- Behind a `0` at the first place, the (n+1)-uple simplicial space made from a simplicial
object `V` in n-uple simplicial spaces is essentially constant when `V_0` is. -/
theorem isEssentiallyConstant_freezeFunctor_zero_joinFirst (K : Fin (n + 1) → SimplexCategory)
    (h : IsEssentiallyConstant (V.obj (op ⦋0⦌))) :
    IsEssentiallyConstant ((freezeFunctor 0 K).op ⋙ (joinFirst n).obj V) := by
  rw [freezeFunctor_zero_eq]
  exact (h.of_iso (joinFirstCurryObjIso V ⦋0⦌)).pi'_eval_succ_op_comp

/-- Behind a `0` at a later place, the (n+1)-uple simplicial space made from a simplicial object
`V` in n-uple simplicial spaces is essentially constant when the level of `V` at the first entry
of the frozen multi-index is essentially constant behind the corresponding `0`. -/
theorem isEssentiallyConstant_freezeFunctor_succ_joinFirst (i : Fin n)
    (K : Fin (n + 1) → SimplexCategory)
    (h : IsEssentiallyConstant
      ((freezeFunctor i fun j : Fin n => K j.succ).op ⋙ V.obj (op (K 0)))) :
    IsEssentiallyConstant ((freezeFunctor i.succ K).op ⋙ (joinFirst n).obj V) := by
  rw [freezeFunctor_succ_eq]
  exact (h.of_iso (Functor.isoWhiskerLeft (freezeFunctor i fun j : Fin n => K j.succ).op
    (joinFirstCurryObjIso V (K 0)))).pi'_eval_succ_op_comp

end Freeze

section Restrict

variable {n : ℕ}

/-- The step in the first direction takes a levelwise weak homotopy equivalence between
simplicial objects whose levels are Kan complexes to a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_restrictObjects_map_app_app
    {S S' : SimplicialObject (NUpleSimplicialSpace.{u} n)} (σ : S ⟶ S')
    (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k))
    (hS' : ∀ a k, SSet.KanComplex ((S'.obj a).obj k))
    (hσ : ∀ a k, IsWeakEquivalence ((σ.app a).app k)) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((((restrictObjects n).map σ).app a).app k) := by
  have := hS
  have := hS'
  have h₁ : SSet.KanComplex ((vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj k)) :=
    kanComplex_vertexPower _ _
  have h₂ : SSet.KanComplex
      ((vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n)))) :=
    kanComplex_vertexPower _ _
  have h₁' : SSet.KanComplex ((vertexPower.obj a).obj ((S'.obj (op ⦋0⦌)).obj k)) :=
    kanComplex_vertexPower _ _
  have h₂' : SSet.KanComplex
      ((vertexPower.obj a).obj ((S'.obj (op ⦋0⦌)).obj (op (zeroIndex n)))) :=
    kanComplex_vertexPower _ _
  have hα : IsWeakEquivalence
      ((σ.app a ≫ S'.map (𝟙 a)).app k ≫ (S'.obj a).map (𝟙 k)) := by
    have e : (σ.app a ≫ S'.map (𝟙 a)).app k ≫ (S'.obj a).map (𝟙 k) = (σ.app a).app k := by
      simp
    rw [e]
    exact hσ a k
  have hγ : IsWeakEquivalence
      ((((vertexPowers n).map (σ.app (op ⦋0⦌))).app a ≫
        ((vertexPowers n).obj (S'.obj (op ⦋0⦌))).map (𝟙 a)).app k ≫
        (((vertexPowers n).obj (S'.obj (op ⦋0⦌))).obj a).map (𝟙 k)) := by
    have e : (((vertexPowers n).map (σ.app (op ⦋0⦌))).app a ≫
          ((vertexPowers n).obj (S'.obj (op ⦋0⦌))).map (𝟙 a)).app k ≫
          (((vertexPowers n).obj (S'.obj (op ⦋0⦌))).obj a).map (𝟙 k) =
        (vertexPower.obj a).map ((σ.app (op ⦋0⦌)).app k) := by
      simp only [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    rw [e]
    exact (hσ _ _).vertexPower_map a
  have hβ : IsWeakEquivalence
      ((((vertexPowers n).map ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
        ((σ.app (op ⦋0⦌)).app (op (zeroIndex n))))).app a ≫
        ((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
          ((S'.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).map (𝟙 a)).app k ≫
        (((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
          ((S'.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).obj a).map (𝟙 k)) := by
    have e : (((vertexPowers n).map ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
          ((σ.app (op ⦋0⦌)).app (op (zeroIndex n))))).app a ≫
          ((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
            ((S'.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).map (𝟙 a)).app k ≫
          (((vertexPowers n).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
            ((S'.obj (op ⦋0⦌)).obj (op (zeroIndex n))))).obj a).map (𝟙 k) =
        (vertexPower.obj a).map ((σ.app (op ⦋0⦌)).app (op (zeroIndex n))) := by
      simp only [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    rw [e]
    exact (hσ _ _).vertexPower_map a
  exact @isWeakEquivalence_hoPullback_map_of_isWeakEquivalence _ _ _ _ _ _ _ _ _ _ _ _ _
    hα hβ hγ
    ((Functor.uncurry.map (Functor.uncurry.map (vertexMaps n))).naturality
      (Prod.mkHom (Prod.mkHom σ (𝟙 a)) (𝟙 k))).symm
    ((Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft
      ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌))
      (Functor.whiskerRight (zeroDegeneracies n) (vertexPowers n))))).naturality
      (Prod.mkHom (Prod.mkHom σ (𝟙 a)) (𝟙 k))).symm
    (hS a k) h₂ h₁ (hS' a k) h₂' h₁'

end Restrict

/-- The underlying n-fold Segal space is homotopy invariant: it takes a levelwise weak homotopy
equivalence between n-uple simplicial spaces whose levels are Kan complexes to a levelwise weak
homotopy equivalence. -/
theorem isWeakEquivalence_underlyingSegal_map_app :
    ∀ (n : ℕ) (Z Z' : NUpleSimplicialSpace.{u} n) (f : Z ⟶ Z'),
      (∀ k, SSet.KanComplex (Z.obj k)) → (∀ k, SSet.KanComplex (Z'.obj k)) →
      (∀ k, IsWeakEquivalence (f.app k)) →
      ∀ k, IsWeakEquivalence (((underlyingSegal n).map f).app k) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ h k => h k
  | succ m ih =>
    cases m with
    | zero => exact fun _ _ _ _ _ h k => h k
    | succ n =>
      intro Z Z' f hZ hZ' h k
      have hS : ∀ a k, SSet.KanComplex ((((splitFirst (n + 1)).obj Z).obj a).obj k) :=
        fun a k => hZ (op ((consFunctor (n + 1)).obj (a.unop, k.unop)))
      have hS' : ∀ a k, SSet.KanComplex ((((splitFirst (n + 1)).obj Z').obj a).obj k) :=
        fun a k => hZ' (op ((consFunctor (n + 1)).obj (a.unop, k.unop)))
      have hσ : ∀ a k, IsWeakEquivalence ((((splitFirst (n + 1)).map f).app a).app k) :=
        fun a k => h (op ((consFunctor (n + 1)).obj (a.unop, k.unop)))
      have key := ih _ _
        (((restrictObjects (n + 1)).map ((splitFirst (n + 1)).map f)).app (op (k.unop 0)))
        (fun k' => kanComplex_restrictObjects_obj_obj _ hS _ k')
        (fun k' => kanComplex_restrictObjects_obj_obj _ hS' _ k')
        (fun k' => isWeakEquivalence_restrictObjects_map_app_app _ hS hS' hσ _ k')
        (op fun j => k.unop j.succ)
      exact key

section Projection

variable {n : ℕ} (S : SimplicialObject (NUpleSimplicialSpace.{u} n))

/-- At every level, the projection from the step in the first direction is the projection of
the homotopy fibre product to its first factor. -/
theorem restrictObjectsι_app_app_app (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (((restrictObjectsι n).app S).app a).app k =
      hoPullback.fst ((((vertexMaps n).app S).app a).app k)
        ((vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op)) := by
  refine Eq.trans (b := (hoPullback.fst _ _ ≫ 𝟙 _) ≫ 𝟙 _) rfl ?_
  rw [Category.comp_id, Category.comp_id]
  rfl

/-- The projection from the step in the first direction is a weak homotopy equivalence at a
level `(a, k)` whenever the degeneracy map from the lowest level of `S_0` to its level `k` is one
and the spaces involved are Kan complexes. -/
theorem isWeakEquivalence_restrictObjectsι_app_app_app
    (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k)) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ)
    (h : IsWeakEquivalence ((S.obj (op ⦋0⦌)).map (toZero k.unop).op)) :
    IsWeakEquivalence ((((restrictObjectsι n).app S).app a).app k) := by
  rw [restrictObjectsι_app_app_app]
  have := hS
  have h₁ : SSet.KanComplex ((vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj k)) :=
    kanComplex_vertexPower _ _
  have h₂ : SSet.KanComplex
      ((vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n)))) :=
    kanComplex_vertexPower _ _
  exact @isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ _ _ _ _
    (h.vertexPower_map a) (hS a k) h₂ h₁

/-- A point of `S_0` is its own only vertex in the first direction: at every level, the vertex
map of `S_0` is an isomorphism onto the 1-fold power. -/
theorem isIso_vertexMaps_app_app_zero (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsIso ((((vertexMaps n).app S).app (op ⦋0⦌)).app k) := by
  have h : ∀ v : Fin 1, S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ v).op = 𝟙 _ := fun v => by
    rw [SimplexCategory.hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋0⦌ v)]
    exact S.map_id _
  refine ⟨⟨{ app := fun d => ↾fun s => s 0 }, ?_, ?_⟩⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (fun t => (ConcreteCategory.hom ((t.app k).app d)) x) (h 0)
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => funext fun v => ?_)
    obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (fun t => (ConcreteCategory.hom ((t.app k).app d)) (s 0)) (h 0)

/-- The level `0` of the step in the first direction is essentially constant: every level of
it is weakly equivalent to the lowest level of `S_0`, compatibly with the degeneracy maps. -/
theorem isEssentiallyConstant_restrictObjects_obj_zero :
    IsEssentiallyConstant (((restrictObjects n).obj S).obj (op ⦋0⦌)) := by
  have := isIso_vertexMaps_app_app_zero S
  refine isEssentiallyConstant_of_forall_isWeakEquivalence
    (W' := (Functor.const _).obj
      ((vertexPower.obj (op ⦋0⦌)).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n)))))
    (fun k => hoPullback.snd ((((vertexMaps n).app S).app (op ⦋0⦌)).app k)
      ((vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op)))
    (fun k => isWeakEquivalence_hoPullback_snd_of_isIso _ _) (fun l => ?_) ?_
  · refine (hoPullback.map_snd _ _ _
      ((Functor.uncurry.map (Functor.uncurry.map (vertexMaps n))).naturality
        (Prod.mkHom (𝟙 (S, op ⦋0⦌)) (toZero l).op)).symm
      ((Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft
        ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌))
        (Functor.whiskerRight (zeroDegeneracies n) (vertexPowers n))))).naturality
        (Prod.mkHom (𝟙 (S, op ⦋0⦌)) (toZero l).op)).symm).trans ?_
    refine congrArg (hoPullback.snd _ _ ≫ ·) ?_
    simp only [Functor.uncurry_obj_obj, Functor.comp_obj, evaluation_obj_obj, prod_id,
      Functor.uncurry_obj_map, Functor.comp_map, evaluation_obj_map, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Functor.const_obj_map]
    exact (vertexPower.obj (op ⦋0⦌)).map_id _
  · intro l
    exact isWeakEquivalence_id _

/-- When `S_0` is essentially constant, the projection from the step in the first direction is
a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_restrictObjectsι_app_app_app_of_isEssentiallyConstant
    (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k))
    (h₀ : IsEssentiallyConstant (S.obj (op ⦋0⦌))) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((((restrictObjectsι n).app S).app a).app k) :=
  isWeakEquivalence_restrictObjectsι_app_app_app S hS a k (h₀ k.unop)

/-- When `S_0` is essentially constant, the step in the first direction has the same structure
maps in the first direction as `S`, up to weak homotopy equivalence. -/
theorem isWeakEquivalence_restrictObjects_obj_map_app
    (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k))
    (h₀ : IsEssentiallyConstant (S.obj (op ⦋0⦌))) {a a' : SimplexCategoryᵒᵖ} (φ : a ⟶ a')
    (k : (Fin n → SimplexCategory)ᵒᵖ) (hφ : IsWeakEquivalence ((S.map φ).app k)) :
    IsWeakEquivalence ((((restrictObjects n).obj S).map φ).app k) := by
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_restrictObjectsι_app_app_app_of_isEssentiallyConstant S hS h₀ a' k) ?_
  have e : (((restrictObjects n).obj S).map φ).app k ≫
      (((restrictObjectsι n).app S).app a').app k =
      (((restrictObjectsι n).app S).app a).app k ≫ (S.map φ).app k :=
    congrArg (fun t => t.app k) (((restrictObjectsι n).app S).naturality φ)
  rw [e]
  exact (isWeakEquivalence_restrictObjectsι_app_app_app_of_isEssentiallyConstant S hS h₀ a
    k).comp hφ

/-- When `S_0` and `S_a` are essentially constant, so is the level `a` of the step in the first
direction. -/
theorem isEssentiallyConstant_restrictObjects_obj_obj
    (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k))
    (h₀ : IsEssentiallyConstant (S.obj (op ⦋0⦌))) (a : SimplexCategoryᵒᵖ)
    (ha : IsEssentiallyConstant (S.obj a)) :
    IsEssentiallyConstant (((restrictObjects n).obj S).obj a) :=
  isEssentiallyConstant_of_forall_isWeakEquivalence
    (fun k => (((restrictObjectsι n).app S).app a).app k)
    (fun k => isWeakEquivalence_restrictObjectsι_app_app_app_of_isEssentiallyConstant S hS h₀ a k)
    (fun _ => (((restrictObjectsι n).app S).app a).naturality _) ha

end Projection

/-- A simplicial object in n-uple simplicial spaces is essentially constant when its maps to the
level `0` and those of each level are weak equivalences. -/
theorem isEssentiallyConstant_joinFirst {n : ℕ}
    (W : SimplexCategoryᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (h₁ : ∀ l : Fin (n + 2) → SimplexCategory, IsWeakEquivalence
      ((W.map (toZero l 0).op).app (op fun j => zeroIndex (n + 2) j.succ)))
    (h₂ : ∀ l : Fin (n + 2) → SimplexCategory, IsWeakEquivalence
      ((W.obj (op (l 0))).map (Quiver.Hom.op fun j => toZero l j.succ))) :
    IsEssentiallyConstant ((joinFirst (n + 1)).obj W) :=
  fun l => (h₁ l).comp (h₂ l)

/-- The underlying n-fold Segal space of an essentially constant n-uple simplicial space whose
levels are Kan complexes is essentially constant. -/
theorem isEssentiallyConstant_underlyingSegal :
    ∀ (n : ℕ) (Z : NUpleSimplicialSpace.{u} n), (∀ k, SSet.KanComplex (Z.obj k)) →
      IsEssentiallyConstant Z → IsEssentiallyConstant ((underlyingSegal n).obj Z) := by
  intro n
  induction n with
  | zero => exact fun _ _ h => h
  | succ m ih =>
    cases m with
    | zero => exact fun _ _ h => h
    | succ n =>
      intro Z hZ h
      rw [underlyingSegal_obj_succ_succ n Z]
      have hS : ∀ a k, SSet.KanComplex ((((splitFirst (n + 1)).obj Z).obj a).obj k) :=
        fun a k => hZ (op ((consFunctor (n + 1)).obj (a.unop, k.unop)))
      have hSa : ∀ a, IsEssentiallyConstant (((splitFirst (n + 1)).obj Z).obj a) :=
        fun a k => h.isWeakEquivalence_map_op
          ((consFunctor (n + 1)).map (Prod.mkHom (𝟙 a.unop) (toZero k)))
      have hSφ : ∀ {a a' : SimplexCategoryᵒᵖ} (φ : a ⟶ a') (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
          IsWeakEquivalence ((((splitFirst (n + 1)).obj Z).map φ).app k) :=
        fun φ k => h.isWeakEquivalence_map_op
          ((consFunctor (n + 1)).map (Prod.mkHom φ.unop (𝟙 k.unop)))
      exact isEssentiallyConstant_joinFirst _
        (fun l => isWeakEquivalence_underlyingSegal_map_app (n + 1) _ _
          (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj Z)).map (toZero l 0).op)
          (fun k' => kanComplex_restrictObjects_obj_obj _ hS _ k')
          (fun k' => kanComplex_restrictObjects_obj_obj _ hS _ k')
          (fun k' => isWeakEquivalence_restrictObjects_obj_map_app _ hS (hSa _) _ k' (hSφ _ k')) _)
        fun l => (ih (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj Z)).obj (op (l 0)))
          (fun k' => kanComplex_restrictObjects_obj_obj _ hS _ k')
          (isEssentiallyConstant_restrictObjects_obj_obj _ hS (hSa _) _
            (hSa _))).isWeakEquivalence_map_op (fun j => toZero l j.succ)

/-- The underlying n-fold Segal space of an n-uple simplicial space whose levels are Kan
complexes is globular: behind a `0` at any place it is essentially constant. -/
theorem isEssentiallyConstant_freezeFunctor_underlyingSegal :
    ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} n), (∀ k, SSet.KanComplex (X.obj k)) →
      ∀ (i : Fin n) (K : Fin n → SimplexCategory),
        IsEssentiallyConstant ((freezeFunctor i K).op ⋙ (underlyingSegal n).obj X) := by
  intro n
  induction n with
  | zero => exact fun _ _ i _ => i.elim0
  | succ m ih =>
    cases m with
    | zero => 
      intro X _ i K
      obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
      exact isEssentiallyConstant_freeze_last _ K
    | succ n =>
      intro X hX i K
      rw [underlyingSegal_obj_succ_succ n X]
      have hS : ∀ a k, SSet.KanComplex ((((splitFirst (n + 1)).obj X).obj a).obj k) :=
        fun a k => hX (op ((consFunctor (n + 1)).obj (a.unop, k.unop)))
      induction i using Fin.cases with
      | zero =>
        refine isEssentiallyConstant_freezeFunctor_zero_joinFirst
          ((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X) ⋙ underlyingSegal (n + 1))
          K ?_
        exact isEssentiallyConstant_underlyingSegal (n + 1)
          (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X)).obj (op ⦋0⦌))
          (fun k' => kanComplex_restrictObjects_obj_obj _ hS _ k')
          (isEssentiallyConstant_restrictObjects_obj_zero _)
      | succ i =>
        refine isEssentiallyConstant_freezeFunctor_succ_joinFirst
          ((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X) ⋙ underlyingSegal (n + 1))
          i K ?_
        exact ih
          (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X)).obj (op (K 0)))
          (fun k' => kanComplex_restrictObjects_obj_obj _ hS _ k') i (fun j => K j.succ)

/-- The underlying n-fold Segal space of an n-uple Segal space whose levels are Kan complexes
is an n-fold Segal space. -/
theorem isNFoldSegal_underlyingSegal (n : ℕ) (X : NUpleSimplicialSpace.{u} n)
    (hK : ∀ k, SSet.KanComplex (X.obj k)) (hX : IsNUpleSegal X) :
    IsNFoldSegal ((underlyingSegal n).obj X) :=
  ⟨isNUpleSegal_underlyingSegal n X hK hX,
    isEssentiallyConstant_freezeFunctor_underlyingSegal n X hK⟩

end HigherCat
