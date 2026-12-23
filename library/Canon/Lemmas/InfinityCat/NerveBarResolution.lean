/-
The free resolution of a constant functor on a small category.
-/
import Canon.Lemmas.Algebra.Homology.LastExtraDegeneracy
import Canon.Lemmas.InfinityCat.RelativeNerveSections
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The bar resolution of a constant functor

For a small category `I` the chains of `I` with a morphism from the last object to `i` form, as
`i` varies, a simplicial functor of sets.  Their free modules form a resolution of the constant
functor at the ring by projective functors: a chain over `i` extends by `i` itself, an extra
degeneracy at the last vertex (Gabriel–Zisman, *Calculus of fractions and homotopy theory*,
Appendix II).  Hence natural maps out of it compute derived limits.

## Main definitions and results

* `InfinityCat.RelativeNerve.freeModule`: free modules, in any universe above the ring.
* `InfinityCat.RelativeNerve.barSimplicial`: the free modules on the chains over objects.
* `InfinityCat.RelativeNerve.barResolution`: the projective resolution of the constant functor.
-/

universe v u

open CategoryTheory Limits SSet Simplicial Opposite AlgebraicTopology InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.RelativeNerve

variable (k : Type v) [Ring k]

/-- The free module on a type. -/
def freeModule : Type u ⥤ ModuleCat.{max u v} k where
  obj X := ModuleCat.of k (X →₀ k)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain k k (f : _ → _))
  map_id _ := by
    ext1
    exact Finsupp.lmapDomain_id _ _
  map_comp f g := by
    ext1
    exact Finsupp.lmapDomain_comp _ _ (f : _ → _) (g : _ → _)

/-- Maps out of a free module agree when they agree on the basis. -/
theorem freeModule_hom_ext {X : Type u} {M : ModuleCat.{max u v} k}
    {f g : (freeModule k).obj X ⟶ M}
    (h : ∀ x : X, f.hom (Finsupp.single x 1) = g.hom (Finsupp.single x 1)) : f = g :=
  ModuleCat.hom_ext (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (h x))

/-- The free functor sends a basis vector to a basis vector. -/
theorem freeModule_map_single {X Y : Type u} (f : X ⟶ Y) (x : X) :
    ((freeModule.{v, u} k).map f).hom (Finsupp.single x 1) = Finsupp.single (f x) 1 :=
  Finsupp.mapDomain_single

/-- Two maps of bases, applied in turn to a basis vector. -/
theorem map_single_trans {X Y Z : Type u} (f : X → Y) (g : Y → Z) (x : X) :
    ((freeModule.{v, u} k).map (↾g)).hom
        (((freeModule.{v, u} k).map (↾f)).hom (Finsupp.single x 1)) = Finsupp.single (g (f x)) 1 :=
  (congrArg ((freeModule.{v, u} k).map (↾g)).hom (freeModule_map_single k (↾f) x)).trans
    (freeModule_map_single k (↾g) (f x))

variable (I : Type u) [SmallCategory I]

/-- The free modules on the chains over objects, a simplicial functor to modules. -/
def barSimplicial : SimplicialObject (I ⥤ ModuleCat.{max u v} k) :=
  (overSimplices (𝟙 (nerve I))).flip ⋙ (Functor.whiskeringRight _ _ _).obj (freeModule k)

/-- The constant functor at the ring. -/
abbrev constantRing : I ⥤ ModuleCat.{max u v} k :=
  (Functor.const I).obj (ModuleCat.of k (ULift.{u} k))

/-- The sum of the coefficients. -/
def coefficientSum (X : Type u) : (freeModule k).obj X ⟶ ModuleCat.of k (ULift.{u} k) :=
  ModuleCat.ofHom
    (ULift.moduleEquiv.symm.toLinearMap ∘ₗ Finsupp.linearCombination k fun _ : X => (1 : k))

theorem coefficientSum_single {X : Type u} (x : X) :
    (coefficientSum.{v, u} k X).hom (Finsupp.single x 1) = ULift.up 1 := by
  change ULift.moduleEquiv.symm (Finsupp.linearCombination k (fun _ : X => (1 : k))
    (Finsupp.single x 1)) = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

/-- The augmented free modules on the chains over objects. -/
def barAugmented : SimplicialObject.Augmented (I ⥤ ModuleCat.{max u v} k) where
  left := barSimplicial k I
  right := constantRing k I
  hom :=
    { app := fun _ =>
        { app := fun _ => coefficientSum k _
          naturality := fun _ _ g => freeModule_hom_ext k fun x =>
            (congrArg (coefficientSum k _).hom (freeModule_map_single k _ x)).trans
              ((coefficientSum_single k _).trans (coefficientSum_single k x).symm) }
      naturality := fun _ _ f => by
        ext i : 2
        exact freeModule_hom_ext k fun x =>
          (congrArg (coefficientSum k _).hom (freeModule_map_single k _ x)).trans
            ((coefficientSum_single k _).trans (coefficientSum_single k x).symm) }

variable {I}

/-! ### Extending a chain over an object by the object -/

/-- Adding a terminal object to a preorder leaves it thin. -/
instance subsingleton_hom_withTerminal {n : ℕ} (a b : WithTerminal (Fin n)) :
    Subsingleton (a ⟶ b) := by
  cases a with
  | star =>
    cases b with
    | star => exact inferInstanceAs (Subsingleton PUnit)
    | of b => exact inferInstanceAs (Subsingleton PEmpty)
  | of a =>
    cases b with
    | star => exact inferInstanceAs (Subsingleton PUnit)
    | of b => exact inferInstanceAs (Subsingleton (a ⟶ b))

/-- The object that a vertex of the longer chain gives. -/
def addTerminalObj (n : ℕ) : Fin (n + 2) → WithTerminal (Fin (n + 1)) :=
  Fin.lastCases .star .of

theorem addTerminalObj_castSucc {n : ℕ} (j : Fin (n + 1)) :
    addTerminalObj n j.castSucc = .of j :=
  Fin.lastCases_castSucc (motive := fun _ => WithTerminal (Fin (n + 1))) j

theorem addTerminalObj_last (n : ℕ) : addTerminalObj n (Fin.last (n + 1)) = .star :=
  Fin.lastCases_last (motive := fun _ => WithTerminal (Fin (n + 1)))

theorem nonempty_hom_addTerminalObj {n : ℕ} {a b : Fin (n + 2)} (h : a ≤ b) :
    Nonempty (addTerminalObj n a ⟶ addTerminalObj n b) := by
  induction b using Fin.lastCases with
  | last => exact ⟨WithTerminal.starTerminal.from _ ≫ eqToHom (addTerminalObj_last n).symm⟩
  | cast b =>
    induction a using Fin.lastCases with
    | last => exact absurd h (not_le.mpr (Fin.castSucc_lt_last b))
    | cast a =>
      exact ⟨eqToHom (addTerminalObj_castSucc a) ≫
        WithTerminal.incl.map (homOfLE (Fin.castSucc_le_castSucc_iff.mp h)) ≫
          eqToHom (addTerminalObj_castSucc b).symm⟩

/-- The last vertex added to a chain, as the terminal object. -/
def addTerminal (n : ℕ) : Fin (n + 2) ⥤ WithTerminal (Fin (n + 1)) where
  obj := addTerminalObj n
  map f := (nonempty_hom_addTerminalObj (leOfHom f)).some
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem addTerminal_obj_castSucc {n : ℕ} (j : Fin (n + 1)) :
    (addTerminal n).obj j.castSucc = .of j :=
  addTerminalObj_castSucc j

theorem addTerminal_obj_last (n : ℕ) : (addTerminal n).obj (Fin.last (n + 1)) = .star :=
  addTerminalObj_last n

variable {n : ℕ} {i : I}

/-- The functor out of a chain with a terminal object added, given by a morphism from the last
object. -/
def liftLast (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i) :
    WithTerminal (Fin (n + 1)) ⥤ I :=
  WithTerminal.lift c (fun x => c.map (homOfLE (Fin.le_last x)) ≫ f) fun x y g => by
    rw [← Category.assoc, ← c.map_comp]
    rfl

/-- A chain extended by an object along a morphism from its last object. -/
def extendChain (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i) :
    ComposableArrows I (n + 1) :=
  addTerminal n ⋙ liftLast c f

theorem extendChain_obj_last (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i) :
    (extendChain c f).obj (Fin.last (n + 1)) = i :=
  congrArg (liftLast c f).obj (addTerminal_obj_last n)

/-- The chain over `i` extended by `i`. -/
def extendOver (x : OverSimplex (𝟙 (nerve I)) i ⦋n⦌) : OverSimplex (𝟙 (nerve I)) i ⦋n + 1⦌ :=
  ⟨extendChain x.simplex x.hom, eqToHom (extendChain_obj_last x.simplex x.hom)⟩

/-- The vertex `i` over itself. -/
def vertexOver (i : I) : OverSimplex (𝟙 (nerve I)) i ⦋0⦌ :=
  ⟨ComposableArrows.mk₀ i, 𝟙 i⟩

/-- The objects of an extended chain other than the last are those of the chain. -/
theorem extendChain_obj_castSucc (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i)
    (j : Fin (n + 1)) : (extendChain c f).obj j.castSucc = c.obj j :=
  congrArg (liftLast c f).obj (addTerminal_obj_castSucc j)

/-- The morphisms of an extended chain between objects of the chain. -/
theorem extendChain_map_castSucc (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i)
    {a b : Fin (n + 1)} (g : a.castSucc ⟶ b.castSucc) :
    (extendChain c f).map g = eqToHom (extendChain_obj_castSucc c f a) ≫
      c.map (homOfLE (Fin.castSucc_le_castSucc_iff.mp (leOfHom g))) ≫
        eqToHom (extendChain_obj_castSucc c f b).symm := by
  have h : (addTerminal n).map g = eqToHom (addTerminal_obj_castSucc a) ≫
      WithTerminal.incl.map (homOfLE (Fin.castSucc_le_castSucc_iff.mp (leOfHom g))) ≫
        eqToHom (addTerminal_obj_castSucc b).symm := Subsingleton.elim _ _
  refine (congrArg (liftLast c f).map h).trans ?_
  refine ((liftLast c f).map_comp _ _).trans ?_
  rw [eqToHom_map]
  refine congrArg (eqToHom _ ≫ ·) ?_
  refine ((liftLast c f).map_comp _ _).trans ?_
  exact congrArg (c.map _ ≫ ·) (eqToHom_map _ _)

/-- The morphisms of an extended chain to the added object. -/
theorem extendChain_map_last (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i)
    {a : Fin (n + 1)} (g : a.castSucc ⟶ Fin.last (n + 1)) :
    (extendChain c f).map g = eqToHom (extendChain_obj_castSucc c f a) ≫
      (c.map (homOfLE (Fin.le_last a)) ≫ f) ≫ eqToHom (extendChain_obj_last c f).symm := by
  have h : (addTerminal n).map g = eqToHom (addTerminal_obj_castSucc a) ≫
      WithTerminal.starTerminal.from (WithTerminal.incl.obj a) ≫
        eqToHom (addTerminal_obj_last n).symm := Subsingleton.elim _ _
  refine (congrArg (liftLast c f).map h).trans ?_
  refine ((liftLast c f).map_comp _ _).trans ?_
  rw [eqToHom_map]
  refine congrArg (eqToHom _ ≫ ·) ?_
  refine ((liftLast c f).map_comp _ _).trans ?_
  exact congrArg ((c.map _ ≫ f) ≫ ·) (eqToHom_map _ _)

/-- Two morphisms that are conjugates of equal morphisms by equalities are conjugates. -/
theorem eq_conj_of_eq {A B A' B' U V : I} {L : A ⟶ B} {R : A' ⟶ B'} {X Y : U ⟶ V}
    {a : A = U} {b : V = B} {a' : A' = U} {b' : V = B'} (hL : L = eqToHom a ≫ X ≫ eqToHom b)
    (hR : R = eqToHom a' ≫ Y ≫ eqToHom b') (hXY : X = Y) (p : A = A') (q : B' = B) :
    L = eqToHom p ≫ R ≫ eqToHom q := by
  subst hXY hL hR a' b' a b
  simp

/-- A simplex over `i` of the nerve from a chain and a morphism. -/
abbrev overChain (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i) :
    OverSimplex (𝟙 (nerve I)) i ⦋n⦌ :=
  ⟨c, f⟩

/-- Equality of simplices over `i` of the nerve. -/
theorem overChain_ext {c c' : ComposableArrows I n} {f : c.obj (Fin.last n) ⟶ i}
    {f' : c'.obj (Fin.last n) ⟶ i} (h : c = c')
    (h' : f = eqToHom (Functor.congr_obj h (Fin.last n)) ≫ f') :
    overChain c f = overChain c' f' := by
  subst h
  rw [eqToHom_refl, Category.id_comp] at h'
  rw [h']

/-- Restriction of a chain over `i`. -/
theorem overChain_restrict {m : ℕ} (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i)
    (ψ : ⦋m⦌ ⟶ ⦋n⦌) :
    (overChain c f).restrict ψ = overChain (c.whiskerLeft ψ.toOrderHom.monotone.functor)
      (c.map (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last m)))) ≫ f) :=
  congrArg (fun g => OverSimplex.mk _ (g ≫ f)) (Category.id_comp _)

/-- The morphisms of an extended chain out of vertices of the chain, up to equalities. -/
theorem extendChain_map_of_eq (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i)
    {a' b' : Fin (n + 2)} {a b : Fin (n + 1)} (ha : a' = a.castSucc) (hb : b' = b.castSucc)
    (g : a' ⟶ b') (hab : a ≤ b) :
    (extendChain c f).map g =
      eqToHom ((congrArg (extendChain c f).obj ha).trans (extendChain_obj_castSucc c f a)) ≫
        c.map (homOfLE hab) ≫ eqToHom ((congrArg (extendChain c f).obj hb).trans
          (extendChain_obj_castSucc c f b)).symm := by
  subst ha hb
  exact extendChain_map_castSucc c f g

/-- The morphisms of an extended chain to the added object, up to equalities. -/
theorem extendChain_map_last_of_eq (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i)
    {a' b' : Fin (n + 2)} {a : Fin (n + 1)} (ha : a' = a.castSucc) (hb : b' = Fin.last (n + 1))
    (g : a' ⟶ b') :
    (extendChain c f).map g =
      eqToHom ((congrArg (extendChain c f).obj ha).trans (extendChain_obj_castSucc c f a)) ≫
        (c.map (homOfLE (Fin.le_last a)) ≫ f) ≫ eqToHom ((congrArg (extendChain c f).obj hb).trans
          (extendChain_obj_last c f)).symm := by
  subst ha hb
  exact extendChain_map_last c f g

/-- The morphisms of an extended chain between copies of the added object. -/
theorem extendChain_map_last_last (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i)
    {a' b' : Fin (n + 2)} (ha : a' = Fin.last (n + 1)) (hb : b' = Fin.last (n + 1))
    (g : a' ⟶ b') :
    (extendChain c f).map g =
      eqToHom (congrArg (extendChain c f).obj (ha.trans hb.symm)) := by
  subst ha hb
  exact (congrArg _ (Subsingleton.elim g (𝟙 _))).trans ((extendChain c f).map_id _)

theorem extendOver_restrict_last_aux (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i) :
    (overChain (extendChain c f) (eqToHom (extendChain_obj_last c f))).restrict
      (SimplexCategory.δ (Fin.last (n + 1))) = overChain c f := by
  have hobj : ∀ j : Fin (n + 1),
      (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom j = j.castSucc :=
    fun j => Fin.succAbove_last_apply j
  refine (overChain_restrict (n := n + 1) (extendChain c f) _ _).trans (overChain_ext ?_ ?_)
  · refine CategoryTheory.Functor.ext (fun j => ?_) fun a b g => ?_
    · exact (congrArg (extendChain c f).obj (hobj j)).trans (extendChain_obj_castSucc c f j)
    · exact extendChain_map_of_eq c f (hobj a) (hobj b) _ (leOfHom g)
  · refine (congrArg (· ≫ _)
      (extendChain_map_last_of_eq c f (hobj (Fin.last n)) rfl _)).trans ?_
    have e : c.map (homOfLE (Fin.le_last (Fin.last n))) ≫ f = f := by
      rw [show homOfLE (Fin.le_last (Fin.last n)) = 𝟙 (Fin.last n) from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [e]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id f)))))

/-- Forgetting the added object gives the chain back. -/
theorem extendOver_restrict_last (x : OverSimplex (𝟙 (nerve I)) i ⦋n⦌) :
    (extendOver x).restrict (SimplexCategory.δ (Fin.last (n + 1))) = x :=
  extendOver_restrict_last_aux x.simplex x.hom

/-- An extended chain along an extended operator is the extension of the chain along the
operator. -/
theorem extendChain_whiskerLeft {m : ℕ} (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i)
    (φ : Fin (m + 1) →o Fin (n + 1)) (φ' : Fin (m + 2) →o Fin (n + 2))
    (h : ∀ j : Fin (m + 1), φ' j.castSucc = (φ j).castSucc)
    (h' : φ' (Fin.last (m + 1)) = Fin.last (n + 1))
    (f' : (c.whiskerLeft φ.monotone.functor).obj (Fin.last m) ⟶ i)
    (hf : f' = c.map (homOfLE (Fin.le_last (φ (Fin.last m)))) ≫ f) :
    (extendChain c f).whiskerLeft φ'.monotone.functor =
      extendChain (c.whiskerLeft φ.monotone.functor) f' := by
  have hlast : (extendChain c f).obj (φ' (Fin.last (m + 1))) = i :=
    (congrArg (extendChain c f).obj h').trans (extendChain_obj_last c f)
  refine CategoryTheory.Functor.ext (fun j => ?_) fun a b g => ?_
  · induction j using Fin.lastCases with
    | last => exact hlast.trans (extendChain_obj_last (c.whiskerLeft φ.monotone.functor) f').symm
    | cast j =>
      exact ((congrArg (extendChain c f).obj (h j)).trans (extendChain_obj_castSucc c f _)).trans
        (extendChain_obj_castSucc (c.whiskerLeft φ.monotone.functor) f' j).symm
  · induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last =>
        exact eq_conj_of_eq (X := 𝟙 i) (a := hlast) (b := hlast.symm)
          ((extendChain_map_last_last c f h' h' _).trans
            (by rw [Category.id_comp, eqToHom_trans]))
          ((extendChain_map_last_last (c.whiskerLeft φ.monotone.functor) f' rfl rfl g).trans
            (show eqToHom _ = eqToHom (extendChain_obj_last (c.whiskerLeft φ.monotone.functor) f') ≫
              𝟙 i ≫ eqToHom (extendChain_obj_last (c.whiskerLeft φ.monotone.functor) f').symm
              by rw [Category.id_comp, eqToHom_trans])) rfl _ _
      | cast a =>
        refine eq_conj_of_eq (extendChain_map_last_of_eq c f (h a) h' _)
          (extendChain_map_last (c.whiskerLeft φ.monotone.functor) f' g) ?_ _ _
        subst hf
        exact (congrArg (· ≫ f) (c.map_comp (homOfLE (φ.monotone (Fin.le_last a)))
          (homOfLE (Fin.le_last (φ (Fin.last m)))))).trans (Category.assoc _ _ _)
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd (leOfHom g) (not_le.mpr (Fin.castSucc_lt_last b))
      | cast a =>
        have hab : a ≤ b := Fin.castSucc_le_castSucc_iff.mp (leOfHom g)
        exact eq_conj_of_eq (extendChain_map_of_eq c f (h a) (h b) _ (φ.monotone hab))
          (extendChain_map_castSucc (c.whiskerLeft φ.monotone.functor) f' g) rfl _ _

theorem extendOver_restrict_aux {m : ℕ} (c : ComposableArrows I n) (f : c.obj (Fin.last n) ⟶ i)
    (ψ : ⦋m⦌ ⟶ ⦋n⦌) (ψ' : ⦋m + 1⦌ ⟶ ⦋n + 1⦌)
    (h : ∀ j : Fin (m + 1), ψ'.toOrderHom j.castSucc = (ψ.toOrderHom j).castSucc)
    (h' : ψ'.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1)) :
    (overChain (extendChain c f) (eqToHom (extendChain_obj_last c f))).restrict ψ' =
      extendOver ((overChain c f).restrict ψ) := by
  refine (overChain_restrict (n := n + 1) (extendChain c f) _ ψ').trans ?_
  refine Eq.trans ?_ (congrArg extendOver (overChain_restrict c f ψ)).symm
  refine overChain_ext (extendChain_whiskerLeft c f ψ.toOrderHom ψ'.toOrderHom h h' _ rfl) ?_
  refine (congrArg (· ≫ _) (extendChain_map_last_last c f h' rfl _)).trans ?_
  exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm

/-- Extending commutes with restricting along an operator extended by the last vertices. -/
theorem extendOver_restrict {m : ℕ} (x : OverSimplex (𝟙 (nerve I)) i ⦋n⦌) (ψ : ⦋m⦌ ⟶ ⦋n⦌)
    (ψ' : ⦋m + 1⦌ ⟶ ⦋n + 1⦌)
    (h : ∀ j : Fin (m + 1), ψ'.toOrderHom j.castSucc = (ψ.toOrderHom j).castSucc)
    (h' : ψ'.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1)) :
    (extendOver x).restrict ψ' = extendOver (x.restrict ψ) :=
  extendOver_restrict_aux x.simplex x.hom ψ ψ' h h'

theorem extendOver_restrict_zero_aux (c : ComposableArrows I 0) (f : c.obj (Fin.last 0) ⟶ i) :
    (overChain (extendChain c f) (eqToHom (extendChain_obj_last c f))).restrict
      (SimplexCategory.δ 0) = vertexOver i := by
  have h : (SimplexCategory.δ (0 : Fin 2)).toOrderHom (Fin.last 0) = Fin.last 1 := rfl
  refine (overChain_restrict (n := 1) (extendChain c f) _ _).trans
    (overChain_ext (c' := ComposableArrows.mk₀ i) (ComposableArrows.ext₀ ?_) ?_)
  · exact (congrArg (extendChain c f).obj h).trans (extendChain_obj_last c f)
  · refine (congrArg (· ≫ _) (extendChain_map_last_last c f h rfl _)).trans ?_
    exact (eqToHom_trans _ (extendChain_obj_last c f)).trans (Category.comp_id _).symm

/-- The extension of a vertex starts at the vertex over itself. -/
theorem extendOver_restrict_zero (x : OverSimplex (𝟙 (nerve I)) i ⦋0⦌) :
    (extendOver x).restrict (SimplexCategory.δ 0) = vertexOver i :=
  extendOver_restrict_zero_aux x.simplex x.hom

/-! ### The resolution -/

variable (I) in
/-- The augmented free modules on the chains over one object. -/
abbrev barAugmentedAt (i : I) : SimplicialObject.Augmented (ModuleCat.{max u v} k) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj ((evaluation I _).obj i)).obj (barAugmented k I)

/-- Extending by the object is an extra degeneracy at the last vertex. -/
def lastExtraDegeneracy (i : I) : (barAugmentedAt k I i).LastExtraDegeneracy where
  s' := ModuleCat.ofHom (Finsupp.lsingle (vertexOver i) ∘ₗ ULift.moduleEquiv.toLinearMap)
  s n := (freeModule k).map (↾extendOver (n := n) (i := i))
  s'_comp_ε := by
    ext1
    apply LinearMap.ext
    rintro ⟨r⟩
    change (ULift.moduleEquiv (R := k)).symm (Finsupp.linearCombination k
      (fun _ : OverSimplex (𝟙 (nerve I)) i ⦋0⦌ => (1 : k)) (Finsupp.single (vertexOver i) r)) = _
    rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]
    rfl
  s₀_comp_δ₀ := freeModule_hom_ext k fun x =>
    (map_single_trans k (extendOver (n := 0) (i := i))
      (fun y => y.restrict (SimplexCategory.δ 0)) x).trans
      ((congrArg (Finsupp.single · 1) (extendOver_restrict_zero x)).trans
        (congrArg (fun z : ULift.{u} k => Finsupp.single (vertexOver i) (ULift.moduleEquiv (R := k) z))
          (coefficientSum_single k x)).symm)
  s_comp_δ_last n := freeModule_hom_ext k fun x =>
    (map_single_trans k (extendOver (n := n) (i := i))
      (fun y => y.restrict (SimplexCategory.δ (Fin.last (n + 1)))) x).trans
      (congrArg (Finsupp.single · 1) (extendOver_restrict_last x))
  s_comp_δ_castSucc n j := freeModule_hom_ext k fun x =>
    (map_single_trans k (extendOver (n := n + 1) (i := i))
      (fun y => y.restrict (SimplexCategory.δ j.castSucc)) x).trans
      ((congrArg (Finsupp.single · 1)
        (extendOver_restrict x (SimplexCategory.δ j) (SimplexCategory.δ j.castSucc)
          (fun _ => Fin.castSucc_succAbove_castSucc)
          (Fin.succAbove_ne_last_last (Fin.castSucc_lt_last j).ne))).trans
        (map_single_trans k
          (fun y : OverSimplex (𝟙 (nerve I)) i ⦋n + 1⦌ => y.restrict (SimplexCategory.δ j))
          (extendOver (n := n) (i := i)) x).symm)

/-- A free module on the simplices over objects is projective among functors. -/
theorem projective_barSimplicial (n : SimplexCategoryᵒᵖ) :
    Projective ((barSimplicial k I).obj n) where
  factors {M N} f e _ := by
    have surj : ∀ i, Function.Surjective (e.app i).hom :=
      fun i => (ModuleCat.epi_iff_surjective (e.app i)).mp inferInstance
    choose y hy using fun a : (nerve I).obj n => surj _
      ((f.app (lastObj (𝟙 (nerve I)) (k := n.unop) a)).hom
        (Finsupp.single (⟨a, 𝟙 _⟩ : OverSimplex (𝟙 (nerve I)) _ n.unop) 1))
    let g : (barSimplicial k I).obj n ⟶ M :=
      { app := fun i => ModuleCat.ofHom (Finsupp.linearCombination k
          fun x : OverSimplex (𝟙 (nerve I)) i n.unop => (M.map x.hom).hom (y x.simplex))
        naturality := fun i j h => freeModule_hom_ext k
          fun (x : OverSimplex (𝟙 (nerve I)) i n.unop) => by
          change (Finsupp.linearCombination k fun z : OverSimplex (𝟙 (nerve I)) j n.unop =>
              (M.map z.hom).hom (y z.simplex)) (((freeModule k).map
                (↾fun z : OverSimplex (𝟙 (nerve I)) i n.unop =>
                  (⟨z.simplex, z.hom ≫ h⟩ : OverSimplex (𝟙 (nerve I)) j n.unop))).hom
              (Finsupp.single x 1)) = (M.map h).hom ((Finsupp.linearCombination k
                fun z : OverSimplex (𝟙 (nerve I)) i n.unop => (M.map z.hom).hom (y z.simplex))
              (Finsupp.single x 1))
          refine (congrArg _ (freeModule_map_single k _ x)).trans ?_
          rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
            one_smul]
          change (M.map (x.hom ≫ h)).hom _ = _
          rw [M.map_comp]
          rfl }
    refine ⟨g, ?_⟩
    ext i : 2
    refine freeModule_hom_ext k fun (x : OverSimplex (𝟙 (nerve I)) i n.unop) => ?_
    change (e.app i).hom ((Finsupp.linearCombination k
      fun z : OverSimplex (𝟙 (nerve I)) i n.unop => (M.map z.hom).hom (y z.simplex))
        (Finsupp.single x 1)) = (f.app i).hom (Finsupp.single x 1)
    rw [Finsupp.linearCombination_single, one_smul]
    refine (congrArg (fun q => q.hom (y x.simplex)) (e.naturality x.hom)).trans ?_
    change (N.map x.hom).hom ((e.app _).hom (y x.simplex)) = _
    rw [hy]
    refine (congrArg (fun q => q.hom (Finsupp.single
      (⟨x.simplex, 𝟙 _⟩ : OverSimplex (𝟙 (nerve I)) _ n.unop) (1 : k)))
        (f.naturality x.hom)).symm.trans ?_
    exact congrArg (f.app i).hom ((freeModule_map_single k _ _).trans
      (congrArg (Finsupp.single · 1) (OverSimplex.ext rfl rfl)))

variable (I) in
/-- The projective resolution of the constant functor by free modules on chains over objects. -/
def barResolution : ProjectiveResolution (constantRing k I) where
  complex := AlternatingFaceMapComplex.obj (barSimplicial k I)
  projective n := projective_barSimplicial k (op ⦋n⦌)
  π := AlternatingFaceMapComplex.ε.app (barAugmented k I)
  quasiIso := by
    refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun i => ?_
    let F : (I ⥤ ModuleCat.{max u v} k) ⥤ ModuleCat.{max u v} k := (evaluation I _).obj i
    let e₁ : (F.mapHomologicalComplex _).obj (AlternatingFaceMapComplex.obj (barSimplicial k I)) ≅
        AlternatingFaceMapComplex.obj (SimplicialObject.Augmented.drop.obj (barAugmentedAt k I i)) :=
      HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun a b hab => by
        obtain rfl : b + 1 = a := hab
        refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
        change (AlternatingFaceMapComplex.obj
            (SimplicialObject.Augmented.drop.obj (barAugmentedAt k I i))).d (b + 1) b =
          F.map ((AlternatingFaceMapComplex.obj (barSimplicial k I)).d (b + 1) b)
        rw [AlternatingFaceMapComplex.obj_d_eq, AlternatingFaceMapComplex.obj_d_eq, F.map_sum]
        exact Finset.sum_congr rfl fun j _ => (F.map_zsmul (f := (barSimplicial k I).δ j)).symm
    let e₂ : (F.mapHomologicalComplex _).obj
        ((ChainComplex.single₀ _).obj (constantRing k I)) ≅
          (ChainComplex.single₀ _).obj
            (SimplicialObject.Augmented.point.obj (barAugmentedAt k I i)) :=
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).app
        (constantRing k I)
    have h : (F.mapHomologicalComplex _).map
        (AlternatingFaceMapComplex.ε.app (barAugmented k I)) =
        e₁.hom ≫ (lastExtraDegeneracy k i).homotopyEquiv.hom ≫ e₂.inv := by
      refine HomologicalComplex.Hom.ext (funext fun n => ?_)
      cases n with
      | zero =>
        change ((barAugmented k I).hom.app (op ⦋0⦌)).app i = 𝟙 _ ≫
          (AlternatingFaceMapComplex.ε.app (barAugmentedAt k I i)).f 0 ≫ e₂.inv.f 0
        rw [Category.id_comp]
        simp [e₂, AlternatingFaceMapComplex.ε_app_f_zero]
        rfl
      | succ n =>
        apply IsZero.eq_of_tgt
        exact F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero n))
    have : QuasiIso ((lastExtraDegeneracy k i).homotopyEquiv.hom ≫ e₂.inv) := inferInstance
    exact (congrArg (fun q => QuasiIso q) h).mpr
      (quasiIso_comp e₁.hom ((lastExtraDegeneracy k i).homotopyEquiv.hom ≫ e₂.inv))

end InfinityCat.RelativeNerve
