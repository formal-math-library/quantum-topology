/-
Pull back of sheaves of cochains.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingCycles
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.MappingCone
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddDirectImage

/-!
# Pull back of sheaves of cochains

A map `m` of spaces over a map `G` of bases pulls back cochains, so it gives a map from the sheaves
of cochains on one base to the direct image of those on the other one.

## Main definitions

* `FurtherTheory.LagrangianFloer.cochainsMap k G m`

## Main results

* `FurtherTheory.LagrangianFloer.oddCochainsMap_comp`: pull back of odd cochains along composites.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (cochainSheaf cochainPresheaf cochainSheafPullback sheafifyAdjunction
  oddPartMap oddPartMap_ι)

variable {k : Type} [Field k] {X Y Z : TopCat.{0}}

/-- Maps from the sheaves of cochains are equal if they agree on cochains. -/
theorem cochainSheaf_hom_ext {q : Over X} {D : SheafComplex k X}
    {a b : (cochainSheaf k X).obj (op q) ⟶ D}
    (h : ∀ (n : ℤ) (V : Opens X) (x : (((cochainPresheaf k X).obj (op q)).X n).obj (op V)),
      (a.f n).hom.app (op V) (((sheafifyAdjunction k X).unit.app
        (((cochainPresheaf k X).obj (op q)).X n)).app (op V) x) =
        (b.f n).hom.app (op V) (((sheafifyAdjunction k X).unit.app
          (((cochainPresheaf k X).obj (op q)).X n)).app (op V) x)) : a = b := by
  refine HomologicalComplex.hom_ext _ _ fun n =>
    ((sheafifyAdjunction k X).homEquiv _ _).injective ?_
  refine ((sheafifyAdjunction k X).homEquiv_unit _ _ _).trans
    (Eq.trans ?_ ((sheafifyAdjunction k X).homEquiv_unit _ _ _).symm)
  ext V x
  exact h n V x

/-- Pull back of sections given by cochains. -/
theorem homEquiv_cochainSheafPullback_apply (G : Y ⟶ X) (r : Over Y) (n : ℤ)
    (V : Opens X) (x : (((cochainPresheaf k X).obj (op ((Over.map G).obj r))).X n).obj (op V)) :
    (((imageAdjunction k G).homEquiv _ _ ((cochainSheafPullback k G).app (op r))).f n).hom.app
        (op V) (((sheafifyAdjunction k X).unit.app
          (((cochainPresheaf k X).obj (op ((Over.map G).obj r))).X n)).app (op V) x) =
      ((sheafifyAdjunction k Y).unit.app (((cochainPresheaf k Y).obj (op r)).X n)).app
        (op ((Opens.map G).obj V)) x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun a => a.f n)
    (homEquiv_cochainSheafPullback k G r)) (op V)) x

variable (k) in
/-- Pull back of cochains along a map of spaces over a map of bases, as a map to the direct
image. -/
def cochainsMap (G : Y ⟶ X) {q : Over X} {r : Over Y} (m : (Over.map G).obj r ⟶ q) :
    (cochainSheaf k X).obj (op q) ⟶
      (directImageFunctor k G).obj ((cochainSheaf k Y).obj (op r)) :=
  (cochainSheaf k X).map m.op ≫
    (imageAdjunction k G).homEquiv _ _ ((cochainSheafPullback k G).app (op r))

/-- The map of sheaves pulls back cochains. -/
theorem cochainsMap_apply (G : Y ⟶ X) {q : Over X} {r : Over Y} (m : (Over.map G).obj r ⟶ q) (n : ℤ)
    (V : Opens X) (x : (((cochainPresheaf k X).obj (op q)).X n).obj (op V)) :
    ((cochainsMap k G m).f n).hom.app (op V) (((sheafifyAdjunction k X).unit.app
        (((cochainPresheaf k X).obj (op q)).X n)).app (op V) x) =
      ((sheafifyAdjunction k Y).unit.app (((cochainPresheaf k Y).obj (op r)).X n)).app
        (op ((Opens.map G).obj V)) ((((cochainPresheaf k X).map m.op).f n).app (op V) x) :=
  (congrArg ((((imageAdjunction k G).homEquiv _ _
    ((cochainSheafPullback k G).app (op r))).f n).hom.app (op V)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((sheafifyAdjunction k X).unit.naturality
        (((cochainPresheaf k X).map m.op).f n)) (op V)) x).symm).trans
        (homEquiv_cochainSheafPullback_apply G r n V _)

/-- Pull back of cochains along composites. -/
theorem cochainsMap_comp (G : Y ⟶ X) (H : Z ⟶ Y) {q : Over X} {r : Over Y} {s : Over Z}
    (m : (Over.map G).obj r ⟶ q) (m' : (Over.map H).obj s ⟶ r) (m'' : (Over.map (H ≫ G)).obj s ⟶ q)
    (h : m''.left = m'.left ≫ m.left) :
    cochainsMap k G m ≫ (directImageFunctor k G).map (cochainsMap k H m') =
      cochainsMap k (H ≫ G) m'' := by
  refine cochainSheaf_hom_ext fun n V x => ?_
  refine (congrArg (((cochainsMap k H m').f n).hom.app (op ((Opens.map G).obj V)))
    (cochainsMap_apply G m n V x)).trans ?_
  refine (cochainsMap_apply H m' n _ _).trans
    (Eq.trans ?_ (cochainsMap_apply (H ≫ G) m'' n V x).symm)
  obtain rfl : m'' = (Over.map G).map m' ≫ m := Over.OverMorphism.ext h
  exact congrArg (((sheafifyAdjunction k Z).unit.app (((cochainPresheaf k Z).obj (op s)).X n)).app
    (op ((Opens.map (H ≫ G)).obj V))) (ConcreteCategory.congr_hom (congrArg
      (fun a => (a.f n).app (op V))
        ((cochainPresheaf k X).map_comp m.op ((Over.map G).map m').op)) x).symm

/-- A map over the first base, followed by the pull back of cochains. -/
theorem map_comp_cochainsMap (G : Y ⟶ X) {q q' : Over X} {r : Over Y} (a : q' ⟶ q)
    (m : (Over.map G).obj r ⟶ q') :
    (cochainSheaf k X).map a.op ≫ cochainsMap k G m = cochainsMap k G (m ≫ a) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((cochainSheaf k X).map_comp a.op m.op).symm)

/-- The pull back of cochains, followed by a map over the second base. -/
theorem cochainsMap_comp_map (G : Y ⟶ X) {q : Over X} {r r' : Over Y} (m : (Over.map G).obj r ⟶ q)
    (b : r' ⟶ r) : cochainsMap k G m ≫ (directImageFunctor k G).map ((cochainSheaf k Y).map b.op) =
      cochainsMap k G ((Over.map G).map b ≫ m) := by
  refine cochainSheaf_hom_ext fun n V x => ?_
  refine (congrArg ((((cochainSheaf k Y).map b.op).f n).hom.app (op ((Opens.map G).obj V)))
    (cochainsMap_apply G m n V x)).trans (Eq.trans ?_ (cochainsMap_apply G _ n V x).symm)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((sheafifyAdjunction k Y).unit.naturality
    (((cochainPresheaf k Y).map b.op).f n)) (op ((Opens.map G).obj V))) _).symm.trans ?_
  exact congrArg (((sheafifyAdjunction k Y).unit.app _).app (op ((Opens.map G).obj V)))
    (ConcreteCategory.congr_hom (congrArg (fun a => (a.f n).app (op V))
      ((cochainPresheaf k X).map_comp m.op ((Over.map G).map b).op)) x).symm

/-- Pull back of odd cochains is the restriction of pull back of cochains. -/
theorem oddCochainsMap_comp_map_ι (G : Y ⟶ X) {q : Over X} {τ : q ⟶ q} {r : Over Y} {σ : r ⟶ r}
    (m : (Over.map G).obj r ⟶ q) (w : (Over.map G).map σ ≫ m = m ≫ τ) :
    oddCochainsMap k G m w ≫ (directImageFunctor k G).map (oddCochainSheafι k r σ) =
      oddCochainSheafι k q τ ≫ cochainsMap k G m :=
  (oddCochainsMap_ι k G m w).trans (Category.assoc _ _ _)

/-- **Pull back of odd cochains along composites.** -/
theorem oddCochainsMap_comp (G : Y ⟶ X) (H : Z ⟶ Y) {q : Over X} {τ : q ⟶ q} {r : Over Y}
    {σ : r ⟶ r} {s : Over Z} {υ : s ⟶ s} (m : (Over.map G).obj r ⟶ q)
    (w : (Over.map G).map σ ≫ m = m ≫ τ)
    (m' : (Over.map H).obj s ⟶ r) (w' : (Over.map H).map υ ≫ m' = m' ≫ σ)
    (m'' : (Over.map (H ≫ G)).obj s ⟶ q) (w'' : (Over.map (H ≫ G)).map υ ≫ m'' = m'' ≫ τ)
    (h : m''.left = m'.left ≫ m.left) :
    oddCochainsMap k G m w ≫ (directImageFunctor k G).map (oddCochainsMap k H m' w') =
      oddCochainsMap k (H ≫ G) m'' w'' := by
  let ι := (directImageFunctor k G).map ((directImageFunctor k H).map (oddCochainSheafι k s υ))
  have hι : Mono ι := inferInstance
  refine (cancel_mono ι).1 (Eq.trans ?_ (oddCochainsMap_comp_map_ι (H ≫ G) m'' w'').symm)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (((directImageFunctor k G).map_comp _ _).symm.trans ((congrArg (directImageFunctor k G).map
      (oddCochainsMap_comp_map_ι H m' w')).trans
        ((directImageFunctor k G).map_comp _ _)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (oddCochainsMap_comp_map_ι G m w)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (cochainsMap_comp G H m m' m'' h))

/-- A map of odd parts over the first base, followed by the pull back of odd cochains. -/
theorem oddPartMap_comp_oddCochainsMap (G : Y ⟶ X) {q q' : Over X} {τ : q ⟶ q} {τ' : q' ⟶ q'}
    {r : Over Y} {σ : r ⟶ r} (a : q' ⟶ q) (wa : τ' ≫ a = a ≫ τ) (m : (Over.map G).obj r ⟶ q')
    (w : (Over.map G).map σ ≫ m = m ≫ τ') (m' : (Over.map G).obj r ⟶ q)
    (w' : (Over.map G).map σ ≫ m' = m' ≫ τ) (h : m' = m ≫ a) :
    oddPartMap (cochainSheaf k X) a wa ≫ oddCochainsMap k G m w = oddCochainsMap k G m' w' := by
  subst h
  let ι := (directImageFunctor k G).map (oddCochainSheafι k r σ)
  have hι : Mono ι := inferInstance
  refine (cancel_mono ι).1 (Eq.trans ?_ (oddCochainsMap_comp_map_ι G _ w').symm)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (oddCochainsMap_comp_map_ι G m w)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (oddPartMap_ι _ a wa)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (map_comp_cochainsMap G a m))

/-- The pull back of odd cochains, followed by a map of odd parts over the second base. -/
theorem oddCochainsMap_comp_oddPartMap (G : Y ⟶ X) {q : Over X} {τ : q ⟶ q} {r r' : Over Y}
    {σ : r ⟶ r} {σ' : r' ⟶ r'} (m : (Over.map G).obj r ⟶ q) (w : (Over.map G).map σ ≫ m = m ≫ τ)
    (b : r' ⟶ r) (wb : σ' ≫ b = b ≫ σ) (m' : (Over.map G).obj r' ⟶ q)
    (w' : (Over.map G).map σ' ≫ m' = m' ≫ τ) (h : m' = (Over.map G).map b ≫ m) :
    oddCochainsMap k G m w ≫ (directImageFunctor k G).map (oddPartMap (cochainSheaf k Y) b wb) =
      oddCochainsMap k G m' w' := by
  subst h
  let ι := (directImageFunctor k G).map (oddCochainSheafι k r' σ')
  have hι : Mono ι := inferInstance
  refine (cancel_mono ι).1 (Eq.trans ?_ (oddCochainsMap_comp_map_ι G _ w').symm)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (((directImageFunctor k G).map_comp _ _).symm.trans ((congrArg (directImageFunctor k G).map
      (oddPartMap_ι _ b wb)).trans ((directImageFunctor k G).map_comp _ _)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (oddCochainsMap_comp_map_ι G m w)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (cochainsMap_comp_map G m b))

end FurtherTheory.LagrangianFloer

end
