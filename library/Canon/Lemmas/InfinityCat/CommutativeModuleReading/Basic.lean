import Canon.InfinityCat.CommutativeModule
import Canon.InfinityCat.PrLAlgebra
import Canon.Lemmas.InfinityCat.BarConeCategories
import Canon.Lemmas.InfinityCat.CommutativeModules.ProjInner
import Canon.Lemmas.InfinityCat.CommutativeModules.SemiInertFrom
import Canon.Lemmas.InfinityCat.ModuleCategory.MapOfEndsUnique

/-!
# Modules among presentable infinity-categories as tensored infinity-categories

Let `B` be a commutative algebra among presentable infinity-categories.  An object of the operad
`Mod_B(Pr^L)^⊗` over `⟨k⟩` has a family of presentable infinity-categories as value at every
semi-inert map out of `⟨k⟩`.  The products of these families are a diagram of infinity-categories,
which is that of `B` on the null maps.  So to a finite set `S` with `k` marked points belongs the
product of the copies of `B` at the points of `S` and of the members of the object at the marked
points, and forgetting the marked points is a functor to the product of the copies of `B`.  For
`k = 1` this is an infinity-category tensored over the symmetric monoidal infinity-category of `B`.

## Main definitions

* `InfinityCat.SemiInertFrom.nullMap k`, `InfinityCat.SemiInertFrom.marked p`: the null maps out of
  `⟨k⟩` and the inclusions of `⟨k⟩` as marked points.
* `InfinityCat.commutativeModulesOver.valuesOver x`: the values of a simplex of modules.
* `InfinityCat.PrLTensor.valuesDiagram x`: the diagram of the products of the values.
* `InfinityCat.PrLTensor.IsReading X p q c s r m`: the maps `s` and `r` are the object `X`.
-/

universe v w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FurtherTheory

namespace InfinityCat

namespace SemiInertFrom

variable {ι : Type} {k : ℕ}

/-- The null maps out of a pointed set. -/
def nullMap (k : ℕ) : FinPtd.{u} ⥤ SemiInertFrom.{u} k where
  obj T := mk (show FinPtd.of.{u} k ⟶ T from fun _ => none)
    (FinPtd.IsNull.isSemiInert fun _ => rfl)
  map f := homMk f rfl

/-- The map that a map of sets with marked points gives if `k` new points are kept, as last points,
and the marked point `a` is the one with number `p a` among them. -/
def keepMap (p : ι → Fin k) {m n : ℕ} (f : Fin m → MarkedPos ι n) :
    Fin (m + k) → Option (Fin (n + k)) :=
  Fin.addCases
    (fun i => (f i).map (Sum.elim (fun a => Fin.natAdd n (p a)) (Fin.castAdd k)))
    fun i => some (Fin.natAdd n i)

/-- The added points are kept. -/
theorem keepMap_natAdd (p : ι → Fin k) {m n : ℕ} (f : Fin m → MarkedPos ι n) (i : Fin k) :
    keepMap p f (Fin.natAdd m i) = some (Fin.natAdd n i) :=
  Fin.addCases_right i

/-- Keeping marked points respects identities. -/
theorem keepMap_id (p : ι → Fin k) (n : ℕ) : keepMap p (MarkedPos.elem (n := n)) = some :=
  funext (Fin.addCases (fun i => Fin.addCases_left i) fun i => keepMap_natAdd p _ i)

/-- Keeping marked points respects composition. -/
theorem keepMap_comp (p : ι → Fin k) {l m n : ℕ} (f : Fin l → MarkedPos ι m)
    (g : Fin m → MarkedPos ι n) (i : Fin (l + k)) :
    keepMap p (MarkedPos.comp f g) i = (keepMap p f i).bind (keepMap p g) := by
  induction i using Fin.addCases with
  | left i => rcases h : f i with _ | a | j <;> simp [keepMap, MarkedPos.comp, MarkedPos.bind, h]
  | right i => simp [keepMap]

/-- The functor that adds `k` points to a set and sends `⟨k⟩` to them, where the marked point `a` is
the one with number `p a` among them. -/
def marked (p : ι → Fin k) : MarkedFin.{u} ι ⥤ SemiInertFrom.{u} k where
  obj x := mk (show FinPtd.of.{u} k ⟶ FinPtd.of (x.card + k) from
    fun i => some (Fin.natAdd x.card i)) fun _ _ h _ =>
      Fin.natAdd_injective _ _ (Option.some.inj h)
  map {x y} f := homMk
    (show FinPtd.of.{u} (x.card + k) ⟶ FinPtd.of (y.card + k) from keepMap p f)
    (funext fun i => keepMap_natAdd p f i)
  map_id x := hom_ext (keepMap_id p x.card)
  map_comp f g := hom_ext (funext fun i => keepMap_comp p f g i)

/-- The map that forgets the `k` added points, natural in the set. -/
def forgetMarks (p : ι → Fin k) : marked.{u} p ⟶ MarkedFin.collapse ⋙ nullMap k where
  app x := homMk
    (show FinPtd.of.{u} (x.card + k) ⟶ FinPtd.of x.card from MarkedPos.fstPart x.card k)
    (funext fun i => show MarkedPos.fstPart x.card k (Fin.natAdd _ i) = none from
      Fin.addCases_right i)
  naturality x y f := hom_ext (funext fun i => by
    change (keepMap p f i).bind (MarkedPos.fstPart y.card k) =
      (MarkedPos.fstPart x.card k i).bind fun j => (f j).elem?
    induction i using Fin.addCases with
    | left i =>
      rcases h : f i with _ | a | j <;> simp [keepMap, MarkedPos.fstPart, h, MarkedPos.elem?]
    | right i => simp [keepMap, MarkedPos.fstPart])

/-- The family of the maps that forget the added points, as a family of arrows. -/
noncomputable def forgetArrow (p : ι → Fin k) :
    NMarked.{u} ι ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve (SemiInertFrom.{u} k)) :=
  MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ nerveHomotopy (forgetMarks p))

end SemiInertFrom

section Values

namespace SemiInertOver

variable {n : ℕ} (σ : ComposableArrows FinPtd.{u} n)

/-- The positions of semi-inert maps out of the members of a chain give their sources. -/
theorem toSimplex_comp : toSimplex σ ≫ SSet.yonedaEquiv.symm σ =
    nerveMap (toArrows σ) ≫ semiInertArrows.source := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun k l f => heq_of_eq ?_
  exact congrArg σ.map (Subsingleton.elim _ _)

/-- The semi-inert maps out of the members of a chain, in another universe. -/
def changeUniverse :
    SemiInertOver σ ⥤ SemiInertOver (σ ⋙ FinPtd.changeUniverse.{v, u} : ComposableArrows _ n) where
  obj a := ⟨{ left := a.obj.left
              right := FinPtd.changeUniverse.obj a.obj.right
              hom := a.obj.hom }, a.property⟩
  map g := ObjectProperty.homMk
    { left := g.hom.left, right := FinPtd.changeUniverse.map g.hom.right, w := g.hom.w }

end SemiInertOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  {n : ℕ} (x : (commutativeModulesOver q A : SSet.{u}) _⦋n⦌) {σ : ComposableArrows FinPtd.{u} n}
  (h : (commutativeModulesOver.proj q A).app _ x = σ)

/-- The values of a simplex of `Mod_A(C)^⊗` at the semi-inert maps out of the members of its
chain. -/
noncomputable def commutativeModulesOver.valuesOver : nerve (SemiInertOver σ) ⟶ C :=
  commutativeModules.valueMap q
    (SemiInertOver.toSimplex σ ≫ SSet.yonedaEquiv.symm x ≫ (commutativeModulesOver q A).ι)
    (nerveMap (SemiInertOver.toArrows σ))
    ((congrArg (SemiInertOver.toSimplex σ ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm h))).trans (SemiInertOver.toSimplex_comp σ))

/-- On null maps the values are those of the algebra. -/
theorem commutativeModulesOver.valuesOver_of_isNull {d : SimplexCategoryᵒᵖ}
    (y : (nerve (SemiInertOver σ)).obj d)
    (hy : (nerveMap (SemiInertOver.toArrows σ)).app d y ∈ semiInertArrows.null.obj d) :
    (commutativeModulesOver.valuesOver x h).app d y = (algebraSection q A).app d
      (semiInertArrows.target.app d ((nerveMap (SemiInertOver.toArrows σ)).app d y)) := by
  let F : nerve (SemiInertOver σ) ⟶ commutativeModules q :=
    SemiInertOver.toSimplex σ ≫ SSet.yonedaEquiv.symm x ≫ (commutativeModulesOver q A).ι
  have hF : F ≫ commutativeModules.toAlgebras q = SSet.const A := by
    rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  have h₁ : (commutativeModulesOver.valuesOver x h).app d y = (algebraEval q).app d
      ((commutativeModules.toAlgebras q).app d (F.app d y), semiInertArrows.target.app d
        ((nerveMap (SemiInertOver.toArrows σ)).app d y)) :=
    commutativeModules.value_of_mem_null (q := q) (F.app d y) _ hy _
  have h₂ : (commutativeModules.toAlgebras q).app d (F.app d y) =
      (SSet.const A : nerve (SemiInertOver σ) ⟶ _).app d y :=
    congrArg (fun φ : nerve (SemiInertOver σ) ⟶ _ => φ.app d y) hF
  rw [h₁, h₂]
  rfl

end Values

namespace PrLTensor

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}

/-- The infinity-categories of a simplex of `Mod_B(Pr^L)^⊗`: the products of its values at the
semi-inert maps out of the members of its chain. -/
noncomputable def valuesDiagram {n : ℕ} {σ : ComposableArrows FinPtd.{u} n}
    (x : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋n⦌)
    (h : (commutativeModulesOver.proj proj.{w, u} B).app _ x = σ ⋙ FinPtd.changeUniverse) :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (SemiInertOver σ)) ⟶ CatInfty.{u} :=
  liftedNerveMap (SemiInertOver.changeUniverse σ) ≫ commutativeModulesOver.valuesOver x h ≫
    inclusion ≫ CatInftyTimes.product

variable {k : ℕ} (X : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌)
  (hX : (commutativeModulesOver.proj proj.{w, u} B).app _ X = NFin.pt k)

/-- On the null maps they are those of the algebra. -/
theorem algebraDiagram_eq : algebraDiagram B =
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap (SemiInertFrom.nullMap k)) ≫
      valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of k)) X hX := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact congrArg ((inclusion ≫ CatInftyTimes.product).app d)
    (commutativeModulesOver.valuesOver_of_isNull X (σ := ComposableArrows.mk₀ (FinPtd.of k)) hX
      ((liftedNerveMap (SemiInertOver.changeUniverse _)).app d
        ((SSet.uliftFunctor.{u + 1, u}.map (nerveMap (SemiInertFrom.nullMap k))).app d x))
      fun _ _ => rfl).symm

variable {ι : Type} (p : ι → Fin k)

/-- The infinity-categories of an object `X` over `⟨k⟩` at the sets with marked points: the points
of `⟨k⟩` go to the marked ones. -/
noncomputable abbrev markedDiagram :
    SSet.uliftFunctor.{u + 1, u}.obj (NMarked.{u} ι) ⟶ CatInfty.{u} :=
  SSet.uliftFunctor.{u + 1, u}.map (nerveMap (SemiInertFrom.marked p)) ≫
    valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of k)) X hX

/-- The coCartesian edges over the maps that forget the marked points. -/
noncomputable abbrev markedArrows : SSet.{u} :=
  coCartesianArrowsOver
    (catElements.proj (valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of k)) X hX))
    (SemiInertFrom.forgetArrow p)

variable {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (c : catElements (algebraDiagram B) ⟶ V)
  (s : M ⟶ NMarked.{u} ι) (r : M ⟶ V)

/-- Let `q` be the symmetric monoidal infinity-category of the algebra `B`, by the equivalence `c`,
and let `X` be an object of `Mod_B(Pr^L)^⊗` over `⟨k⟩`.  The equivalence `m` *reads* `(s, r)` as `X`
if it leads from the infinity-categories of `X` at the sets with marked points to `M`, and `r` is
the functor that forgets the marked points: along the coCartesian edges that forget them `m ≫ r`
agrees with `c`.  The marked points are numbered by `p`.

For `k = 1` and one marked point, `(s, r)` is the module `X` over `q`.  For `k = 2` and two marked
points `M` consists of the pairs of objects of the two members of `X`. -/
def IsReading (m : catElements (markedDiagram X hX p) ⟶ M) : Prop :=
  IsClassifyingEquivalence (markedDiagram X hX p) s m ∧
    ∃ (a : markedArrows X hX p ⟶ catElements (markedDiagram X hX p))
      (z : markedArrows X hX p ⟶ catElements (algebraDiagram B)),
      a ≫ partOf rfl = coCartesianArrowsOver.start _ _ ∧
        z ≫ partOf (algebraDiagram_eq X hX) = coCartesianArrowsOver.finish _ _ ∧
          AreNaturallyEquivalentOver q (a ≫ m ≫ r) (z ≫ c)

end PrLTensor

end InfinityCat
