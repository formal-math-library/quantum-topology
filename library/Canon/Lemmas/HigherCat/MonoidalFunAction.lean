/-
Properties of the action of a simplicial group on symmetric monoidal functors.
-/
import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.HigherCat.DiscreteAction
import Canon.Lemmas.HigherCat.CoherentNat
import Mathlib.Algebra.Group.Action.End

/-!
# Lemmas on the action of a simplicial group on symmetric monoidal functors

The translate of a family of maps by a constant simplex of the group evaluates at a vertex as
the family at the translate of the vertex by the inverse, and the translate of the family of a
natural transformation by any simplex of the group evaluates as the transformation on the
translates of the vertex by the inverses; translation commutes with
precomposition with equivariant transformations and with postcomposition, and fixes the
families of the transformations that are constant on orbits. For the space of symmetric
monoidal functors this gives the value of a translated functor at an object, the equivariance of
the structure maps, fixed objects, and an object of a constant example that is moved.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

section Translate

variable {D : Type} [SmallCategory D] (G : SSet.{u}) [GrpObj G] {F C : D ⥤ SSet.{u}}
  [∀ d, ModObj G (F.obj d)] {K : SSet.{u}}

/-- The value at a vertex of the translate of a family by a constant simplex of the group is
the value of the family at the translate of the vertex by the inverse. -/
theorem CoherentFamily.evalAt_translate_const (g : G _⦋0⦌) (d : D) (x : F.obj d _⦋0⦌)
    (φ : CoherentFamily F C K) :
    (φ.translate G (SSet.const g)).evalAt d x =
      φ.evalAt d (smulApp G (F.obj d) (invApp G g) x) := by
  have h : lift (SSet.const x) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ≫
        actionTwist G (F.obj d) Δ[0] (SSet.const g) =
      lift (SSet.const (smulApp G (F.obj d) (invApp G g) x))
        (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) := by
    refine NatTrans.ext (funext fun c => ?_)
    ext k
    refine Prod.ext ?_ rfl
    change smulApp G (F.obj d) (invApp G (G.map _ g)) ((F.obj d).map _ x) =
      (F.obj d).map _ (smulApp G (F.obj d) (invApp G g) x)
    rw [map_smulApp, map_invApp]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ 0 (ComposableArrows.mk₀ d)) h)

/-- The family of a natural transformation that is constant on the orbits of the group is its
own translate. -/
theorem CoherentFamily.translate_ofNatTrans [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)]
    (α : F ⟶ C)
    (hα : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj d).obj c),
      (α.app d).app c (smulApp G (F.obj d) g x) = (α.app d).app c x)
    (γ : K ⟶ G) :
    (CoherentFamily.ofNatTrans α K).translate G γ = CoherentFamily.ofNatTrans α K := by
  funext n σ
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  change (α.app σ.right).app c ((F.map σ.hom).app c
      (smulApp G (F.obj σ.left) (invApp G (γ.app c x.2.2)) x.1)) =
    (α.app σ.right).app c ((F.map σ.hom).app c x.1)
  rw [(isModHom_iff_smulApp G _ _ (F.map σ.hom)).1 inferInstance, hα]

/-- The value at a vertex `x` of the translate, by any map `γ` from the parameters to the group,
of the family of a natural transformation `α`: at a simplex `k` of the parameter object it is
the image under `α` of the translate by `(γ k)⁻¹` of the degenerate simplex on `x`. -/
theorem CoherentFamily.evalAt_translate_ofNatTrans (α : F ⟶ C) (γ : K ⟶ G) (d : D)
    (x : F.obj d _⦋0⦌) (c : SimplexCategoryᵒᵖ) (k : K.obj c) :
    (((CoherentFamily.ofNatTrans α K).translate G γ).evalAt d x).app c k =
      (α.app d).app c (smulApp G (F.obj d) (invApp G (γ.app c k))
        ((F.obj d).map (c.unop.const ⦋0⦌ 0).op x)) := by
  change (α.app d).app c ((F.map (𝟙 d)).app c _) = _
  rw [F.map_id]
  rfl

/-- Translation commutes with precomposition with an equivariant transformation. -/
theorem CoherentFamily.translate_precomp {F' : D ⥤ SSet.{u}} [∀ d, ModObj G (F'.obj d)]
    (α : F' ⟶ F) [∀ d, IsModHom G (α.app d)] (γ : K ⟶ G) (φ : CoherentFamily F C K) :
    (φ.translate G γ).precomp α = (φ.precomp α).translate G γ := by
  funext n σ
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ φ n σ) (whiskerRight_actionTwist G Δ[n] (α.app σ.left) γ)).trans
      (Category.assoc _ _ _))

end Translate

section Degenerate

/-- The map from a standard simplex to a simplicial set that corresponds to the degenerate
simplex on a vertex is the constant map at that vertex. -/
theorem yonedaEquiv_symm_map_const {X : SSet.{u}} (x : X _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) :
    SSet.yonedaEquiv.symm (X.map (Δ.unop.const ⦋0⦌ 0).op x) = SSet.const x := by
  rw [← SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

end Degenerate

section MonoidalFun

variable {n : ℕ} (G : SSet.{u}) [GrpObj G] (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
  [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A.obj m).obj k)]
  [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
    IsModHom G ((A.obj m).map g)]
  [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
    IsModHom G ((A.map f).app k)]

/-- The value at an object `p` of the translate of a symmetric monoidal functor by a vertex `g`
of the group is the value of the functor at `g⁻¹ • p`. -/
theorem symmMonoidalFun.evalObj_smul (g : G _⦋0⦌) (p : (A.obj (1 : ℕ)).Obj)
    (Δ : SimplexCategoryᵒᵖ) (Z : (symmMonoidalFun A B).core.obj Δ) :
    (symmMonoidalFun.evalObj B p).app Δ
        (smulApp G (symmMonoidalFun A B).core (G.map (Δ.unop.const ⦋0⦌ 0).op g) Z) =
      (symmMonoidalFun.evalObj B
        (smulApp G ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) (invApp G g) p)).app Δ Z := by
  let _ : ∀ d, ModObj G ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (op (zeroIndex n)).unop)).obj d) :=
    fun d => tensorLeftModObj G ((A.obj d.1).obj d.2) _
  rw [symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  change SSet.yonedaEquiv ((Z.1.translate G
      (SSet.yonedaEquiv.symm (G.map (Δ.unop.const ⦋0⦌ 0).op g))).evalAt _ _) = _
  rw [yonedaEquiv_symm_map_const]
  exact congrArg SSet.yonedaEquiv (CoherentFamily.evalAt_translate_const G g _ _ Z.1)

/-- The value at a cell `p` of any multi-index of the translate of a symmetric monoidal functor
by a vertex `g` of the group is the value of the functor at `g⁻¹ • p`. -/
theorem symmMonoidalFun.evalAt_smul (g : G _⦋0⦌) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun A B).core.obj Δ) :
    (symmMonoidalFun.evalAt B k p).app Δ
        (smulApp G (symmMonoidalFun A B).core (G.map (Δ.unop.const ⦋0⦌ 0).op g) Z) =
      (symmMonoidalFun.evalAt B k
        (smulApp G ((A.obj (1 : ℕ)).obj k) (invApp G g) p)).app Δ Z := by
  let _ : ∀ d, ModObj G ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (op (zeroIndex n)).unop)).obj d) :=
    fun d => tensorLeftModObj G ((A.obj d.1).obj d.2) _
  change SSet.yonedaEquiv ((Z.1.translate G
      (SSet.yonedaEquiv.symm (G.map (Δ.unop.const ⦋0⦌ 0).op g))).evalAt _ _) = _
  rw [yonedaEquiv_symm_map_const]
  exact congrArg SSet.yonedaEquiv (CoherentFamily.evalAt_translate_const G g _ _ Z.1)

/-- The value at an object `p` of the translate of the functor of a natural transformation `F`
by any simplex `γ` of the group, acting on the degenerate simplex on the functor: the image
under `F` of the translate by `γ⁻¹` of the degenerate simplex on `p`. -/
theorem symmMonoidalFun.evalObj_smul_ofNatTrans (F : A ⟶ B) (p : (A.obj (1 : ℕ)).Obj)
    (Δ : SimplexCategoryᵒᵖ) (γ : G.obj Δ) :
    (symmMonoidalFun.evalObj B p).app Δ
        (smulApp G (symmMonoidalFun A B).core γ
          ((symmMonoidalFun A B).core.map (Δ.unop.const ⦋0⦌ 0).op
            (symmMonoidalFun.ofNatTrans F))) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app Δ
        (smulApp G ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) (invApp G γ)
          (((A.obj (1 : ℕ)).obj (op (zeroIndex n))).map (Δ.unop.const ⦋0⦌ 0).op p)) := by
  let _ : ∀ d, ModObj G ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (op (zeroIndex n)).unop)).obj d) :=
    fun d => tensorLeftModObj G ((A.obj d.1).obj d.2) _
  have h := CoherentFamily.evalAt_translate_ofNatTrans G
    (F := Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (op (zeroIndex n)).unop))
    (fst _ _ ≫ Functor.uncurry.map F) (SSet.yonedaEquiv.symm γ)
    (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _)
    ⟨p, ULift.up (Quot.mk _ (toZero (zeroIndex n)))⟩ Δ (SSet.yonedaEquiv (𝟙 _))
  rw [show (SSet.yonedaEquiv.symm γ).app Δ (SSet.yonedaEquiv (𝟙 _)) = γ from
    SSet.yonedaEquiv.apply_symm_apply γ] at h
  rw [symmMonoidalFun.evalObj_eq]
  exact h

/-- A natural transformation that is constant on the orbits of the group gives an object of the
space of symmetric monoidal functors that is fixed by the vertices of the group. -/
theorem symmMonoidalFun.smul_ofNatTrans (F : A ⟶ B)
    (hF : ∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (g : G.obj c) (x : ((A.obj m).obj k).obj c),
      ((F.app m).app k).app c (smulApp G ((A.obj m).obj k) g x) = ((F.app m).app k).app c x)
    (g : G _⦋0⦌) :
    smulApp G (symmMonoidalFun A B).core g (symmMonoidalFun.ofNatTrans F) =
      symmMonoidalFun.ofNatTrans F := by
  let _ : ∀ d, ModObj G ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (op (zeroIndex n)).unop)).obj d) :=
    fun d => tensorLeftModObj G ((A.obj d.1).obj d.2) _
  let _ : ∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      IsModHom G ((Functor.uncurry.obj A ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{u} n).obj (op (zeroIndex n)).unop)).map f) :=
    fun d d' f => isModHom_tensorHom G _ ((A.map f.1).app d.2 ≫ (A.obj d'.1).map f.2) _
  refine Subtype.ext ?_
  exact CoherentFamily.translate_ofNatTrans G (fst _ _ ≫ Functor.uncurry.map F)
    (fun d c g x => hF d.1 d.2 c g (Prod.fst x)) _

/-- The structure maps of the n-uple simplicial space of symmetric monoidal functors are
equivariant. -/
theorem symmMonoidalFun.isModHom_map {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    IsModHom G ((symmMonoidalFun A B).map f) := by
  let _ : ∀ (l : (Fin n → SimplexCategory)ᵒᵖ) d, ModObj G ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj l.unop)).obj d) :=
    fun l d => tensorLeftModObj G ((A.obj d.1).obj d.2) _
  refine (isModHom_iff_smulApp G _ _ _).2 fun Δ g Z => Subtype.ext ?_
  have : ∀ d, IsModHom G ((Functor.uncurry.obj A ◁
      Functor.whiskerLeft (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        ((NUpleSimplicialSpace.cell.{u} n).map f.unop)).app d) :=
    fun d => (isModHom_iff_smulApp G _ _ _).2 fun c g x => rfl
  exact (CoherentFamily.translate_precomp G (Functor.uncurry.obj A ◁
      Functor.whiskerLeft (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        ((NUpleSimplicialSpace.cell.{u} n).map f.unop)) _ Z.1).symm

end MonoidalFun

section Example

/-- The transposition of the two booleans moves the identity functor of the constant object on
the booleans. -/
theorem swap_smul_ofNatTrans_ne (n : ℕ) :
    smulApp (discreteSSet (Equiv.Perm Bool))
        (symmMonoidalFun (constGamma n Bool) (constGamma n Bool)).core
        (discreteSSet.ofPoint _ (Equiv.swap true false))
        (symmMonoidalFun.ofNatTrans (𝟙 (constGamma n Bool))) ≠
      symmMonoidalFun.ofNatTrans (𝟙 (constGamma n Bool)) := by
  intro h
  have h1 := congrArg (fun Z => (symmMonoidalFun.evalObj (constGamma n Bool)
    (discreteSSet.ofPoint _ true : ((constGamma n Bool).obj (1 : ℕ)).Obj)).app _ Z) h
  have h2 := symmMonoidalFun.evalObj_smul (discreteSSet (Equiv.Perm Bool)) (constGamma n Bool)
    (constGamma n Bool) (discreteSSet.ofPoint _ (Equiv.swap true false))
    (discreteSSet.ofPoint _ true) (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 (constGamma n Bool)))
  have h3 := h2.symm.trans h1
  have e : ∀ p : ((constGamma n Bool).obj (1 : ℕ)).Obj,
      (symmMonoidalFun.evalObj (constGamma n Bool) p).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (constGamma n Bool))) = p :=
    fun p => by
      rw [symmMonoidalFun.evalObj_eq]
      exact coherentNat.evalAt_ofNatTrans _ _ _
  have h4 : ((Equiv.swap true false)⁻¹ • true : Bool) = true :=
    congrArg discreteSSet.toPoint ((e _).symm.trans (h3.trans (e _)))
  exact absurd h4 (by decide)

end Example

end HigherCat
