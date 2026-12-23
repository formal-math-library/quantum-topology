/-
Pairings that are equivariant in one argument, and the maps to equivariant maps that they give.
-/
import Canon.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.CoherentPairing

/-!
# Pairings that are equivariant in their second argument

A pairing `p : W × S ⟶ K` of simplicial sets, where a simplicial monoid acts on `S` and on
`K`, that is equivariant in its second argument is the same as a map from `W` to the
simplicial set of equivariant maps from `S` to `K`: a simplex `z` of `W` goes to the simplex
`s ↦ p (z, s)` of maps. The restriction of homotopy coherent natural transformations along a
pairing of diagrams is such a pairing when a simplicial group acts on the diagram and on `S`
and the pairing of diagrams does not change when the group acts on both of its arguments.

## Main definitions

* `HigherCat.equivariantHom.curry G p hp`: the map from `W` to the equivariant maps from `S`
  to `K` given by a pairing `p` that is equivariant in its second argument.
* `HigherCat.symmMonoidalFun.pair j hmap happ B`: the restriction of all symmetric monoidal
  functors along a pairing `j` of two functors from Segal's category `Γ` to n-uple simplicial
  spaces, a map from the product of the space of symmetric monoidal functors with `S`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

section Curry

variable (G : SSet.{u}) [MonObj G] {W S K : SSet.{u}} [ModObj G S] [ModObj G K]

/-- The map to the simplicial set of equivariant maps given by a pairing `p : W × S ⟶ K`
that is equivariant in its second argument: a simplex `z` of `W` goes to the simplex of maps
from `S` to `K` whose component at a simplicial operator `b` sends a simplex `s` of `S` to
`p (b z, s)`. A vertex `z` goes to the equivariant map `s ↦ p (z, s)`. -/
def equivariantHom.curry (p : W ⊗ S ⟶ K)
    (hp : ∀ (c : SimplexCategoryᵒᵖ) (w : W.obj c) (g : G.obj c) (s : S.obj c),
      p.app c (w, smulApp G S g s) = smulApp G K g (p.app c (w, s))) :
    W ⟶ (equivariantHom G S K).toSSet where
  app n := ↾fun z =>
    ⟨{ app := fun c b => ↾fun s => p.app c (W.map b z, s)
       naturality := fun {c d} θ b => by
        ext s
        exact (congrArg (fun w => p.app d (w, S.map θ s))
          (Functor.map_comp_apply W b θ z)).trans
            (congrArg (fun f => f (W.map b z, s)) (p.naturality θ)) },
      fun c b g s => hp c (W.map b z) g s⟩
  naturality n m θ := by
    ext z
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext s
    exact congrArg (fun w => p.app c (w, s)) (Functor.map_comp_apply W θ b z).symm

/-- The components of the simplex of equivariant maps that a pairing assigns to a simplex. -/
theorem equivariantHom.curry_app_app (p : W ⊗ S ⟶ K)
    (hp : ∀ (c : SimplexCategoryᵒᵖ) (w : W.obj c) (g : G.obj c) (s : S.obj c),
      p.app c (w, smulApp G S g s) = smulApp G K g (p.app c (w, s)))
    {n c : SimplexCategoryᵒᵖ} (z : W.obj n) (b : n ⟶ c) (s : S.obj c) :
    ((equivariantHom.curry G p hp).app n z).1.app c b s = p.app c (W.map b z, s) :=
  rfl

/-- The equivariant map that a pairing `p` assigns to a vertex `z` is the map
`s ↦ p (z, s)`. -/
theorem equivariantHom.curry_app_vertex (p : W ⊗ S ⟶ K)
    (hp : ∀ (c : SimplexCategoryᵒᵖ) (w : W.obj c) (g : G.obj c) (s : S.obj c),
      p.app c (w, smulApp G S g s) = smulApp G K g (p.app c (w, s)))
    (z : W _⦋0⦌) :
    ((equivariantHom.curry G p hp).app (op ⦋0⦌) z).1 =
      Functor.HomObj.ofNatTrans (lift (SSet.const z) (𝟙 S) ≫ p) := by
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext s
  have hb : b = (c.unop.const ⦋0⦌ 0).op :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  subst hb
  rfl

end Curry

section Pair

variable (G : SSet.{u}) [GrpObj G] {D : Type} [SmallCategory D] {F F' : D ⥤ SSet.{u}}
  {S : SSet.{u}} [∀ d, ModObj G (F.obj d)] [ModObj G S]

/-- The restriction of homotopy coherent natural transformations along a pairing that does
not change under the action of a simplicial group on both of its arguments is equivariant in
the second argument, for every simplex of transformations: a simplex `w` paired with `g • s`
goes to the translate by `g` of the image of `w` paired with `s`. -/
theorem coherentNat.pair_smulApp [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)]
    (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    (hinv : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj d).obj c)
      (s : S.obj c), (ι d).app c (smulApp G (F.obj d) g x, smulApp G S g s) = (ι d).app c (x, s))
    (C : D ⥤ SSet.{u}) (c : SimplexCategoryᵒᵖ) (w : (coherentNat F' C).obj c) (g : G.obj c)
    (s : S.obj c) :
    letI := coherentNat.modObj G F C
    (coherentNat.pair ι hι C).app c (w, smulApp G S g s) =
      smulApp G (coherentNat F C) g ((coherentNat.pair ι hι C).app c (w, s)) := by
  let _ := coherentNat.modObj G F C
  refine Subtype.ext ?_
  have e : (SSet.yonedaEquiv.symm (smulApp G S g s) : _ ⟶ S) =
      lift (SSet.yonedaEquiv.symm g) (SSet.yonedaEquiv.symm s) ≫
        ModObj.smul (M := G) (X := S) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    refine congrArg (fun q => (ModObj.smul (M := G) (X := S)).app c q) (Prod.ext ?_ ?_)
    · exact (SSet.yonedaEquiv.apply_symm_apply g).symm.trans
        ((congrArg SSet.yonedaEquiv (lift_fst _ _).symm).trans (SSet.yonedaEquiv_comp _ _))
    · exact (SSet.yonedaEquiv.apply_symm_apply s).symm.trans
        ((congrArg SSet.yonedaEquiv (lift_snd _ _).symm).trans (SSet.yonedaEquiv_comp _ _))
  change CoherentFamily.pair ι (SSet.yonedaEquiv.symm (smulApp G S g s)) w.1 =
    (CoherentFamily.pair ι (SSet.yonedaEquiv.symm s) w.1).translate G (SSet.yonedaEquiv.symm g)
  rw [CoherentFamily.translate_pair G ι hinv, e]

end Pair

section Identity

variable {D : Type} [SmallCategory D] {F : D ⥤ SSet.{u}} {S : SSet.{u}}

/-- At the degenerate simplices on a vertex `s` at which a pairing of a diagram with itself
is the identity, the restriction of every simplex of transformations is that simplex. -/
theorem coherentNat.pair_app_of_id (ι : ∀ d, F.obj d ⊗ S ⟶ F.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F.map f) (C : D ⥤ SSet.{u})
    (s : S _⦋0⦌)
    (hs : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (x : (F.obj d).obj c),
      (ι d).app c (x, S.map (c.unop.const ⦋0⦌ 0).op s) = x)
    (c : SimplexCategoryᵒᵖ) (w : (coherentNat F C).obj c) :
    (coherentNat.pair ι hι C).app c (w, S.map (c.unop.const ⦋0⦌ 0).op s) = w := by
  refine Subtype.ext ?_
  funext n σ
  have h : pairTwist S Δ[n] (ι σ.left)
      (SSet.yonedaEquiv.symm (S.map (c.unop.const ⦋0⦌ 0).op s)) = 𝟙 _ := by
    refine NatTrans.ext (funext fun c' => ?_)
    ext x
    refine Prod.ext ?_ rfl
    refine Eq.trans ?_ (hs σ.left c' x.1)
    refine congrArg (fun t => (ι σ.left).app c' (x.1, t)) ?_
    refine ((Functor.map_comp_apply S _ _ s).symm.trans ?_)
    refine congrArg (fun f => S.map f s) ?_
    exact Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact (congrArg (· ≫ w.1 n σ) h).trans (Category.id_comp _)

end Identity

section MonoidalFun

variable {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {S : SSet.{u}}

/-- The restriction of the symmetric monoidal functors out of `A'` along a pairing
`A⟨m⟩_K × S ⟶ A'⟨m⟩_K` compatible with all structure maps: the map of simplicial sets from
the product of the space of symmetric monoidal functors out of `A'` with `S` to the space of
symmetric monoidal functors out of `A` that sends a functor `Z` and a vertex `s` to the
functor `x ↦ Z (j (x, s))`, and simplices of functors and of `S` of the same dimension to
the simplex of functors given by this formula parameter by parameter. -/
def symmMonoidalFun.pair
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (symmMonoidalFun A' B).core ⊗ S ⟶ (symmMonoidalFun A B).core :=
  coherentNat.pair (pairKeep (F := Functor.uncurry.obj A) (F' := Functor.uncurry.obj A')
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) fun d => j d.1 d.2)
    (pairKeep_natural _ (symmMonoidalFun.pairing_natural hmap happ)) (Functor.uncurry.obj B)

/-- The restriction of one symmetric monoidal functor along a pairing is the restriction of
all of them at that functor. -/
theorem symmMonoidalFun.restrict_eq_pair
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : (symmMonoidalFun A' B).Obj) :
    symmMonoidalFun.restrict j hmap happ Z =
      lift (SSet.const Z) (𝟙 S) ≫ symmMonoidalFun.pair j hmap happ B :=
  rfl

/-- The restriction of the symmetric monoidal functors along a pairing that does not change
when a simplicial group acts on both of its arguments is equivariant in the second argument
for the action of the group on the symmetric monoidal functors out of `A`. -/
theorem symmMonoidalFun.pair_smulApp (G : SSet.{u}) [GrpObj G]
    [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A.obj m).obj k)]
    [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
      IsModHom G ((A.obj m).map g)]
    [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsModHom G ((A.map f).app k)]
    [ModObj G S]
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    (hinv : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (g : G.obj c) (x : ((A.obj m).obj K).obj c) (s : S.obj c),
      (j m K).app c (smulApp G _ g x, smulApp G S g s) = (j m K).app c (x, s))
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (c : SimplexCategoryᵒᵖ)
    (w : (symmMonoidalFun A' B).core.obj c) (g : G.obj c) (s : S.obj c) :
    (symmMonoidalFun.pair j hmap happ B).app c (w, smulApp G S g s) =
      smulApp G (symmMonoidalFun A B).core g
        ((symmMonoidalFun.pair j hmap happ B).app c (w, s)) := by
  let _ : ∀ d, ModObj G ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).obj d) :=
    fun d => tensorLeftModObj G ((A.obj d.1).obj d.2) _
  have _ : ∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      IsModHom G ((Functor.uncurry.obj A ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).map f) :=
    fun d d' f => isModHom_tensorHom G _ ((A.map f.1).app d.2 ≫ (A.obj d'.1).map f.2) _
  exact coherentNat.pair_smulApp G
    (pairKeep (F := Functor.uncurry.obj A) (F' := Functor.uncurry.obj A')
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) fun d => j d.1 d.2)
    (pairKeep_natural _ (symmMonoidalFun.pairing_natural hmap happ))
    (fun d c g x s => Prod.ext (hinv d.1 d.2 c g x.1 s) rfl) (Functor.uncurry.obj B) c w g s

/-- At the degenerate simplices on a vertex `s` at which a pairing of `A` with itself is the
identity, the restriction of every simplex of symmetric monoidal functors is that simplex. -/
theorem symmMonoidalFun.pair_app_of_id
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A.map f).app K)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (s : S _⦋0⦌)
    (hs : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (x : ((A.obj m).obj K).obj c), (j m K).app c (x, S.map (c.unop.const ⦋0⦌ 0).op s) = x)
    (c : SimplexCategoryᵒᵖ) (w : (symmMonoidalFun A B).core.obj c) :
    (symmMonoidalFun.pair j hmap happ B).app c (w, S.map (c.unop.const ⦋0⦌ 0).op s) = w :=
  coherentNat.pair_app_of_id
    (pairKeep (F := Functor.uncurry.obj A) (F' := Functor.uncurry.obj A)
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) fun d => j d.1 d.2)
    (pairKeep_natural _ (symmMonoidalFun.pairing_natural hmap happ)) _ s
    (fun d c x => Prod.ext (hs d.1 d.2 c x.1) rfl) c w

end MonoidalFun

end HigherCat
