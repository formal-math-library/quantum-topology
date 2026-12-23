/-
The simplicial set of families with systems of transports.
-/
import Canon.InfinityFoundations.LeftFibrationCategory
import Canon.Lemmas.InfinityCat.LeftStraighten.FamilyCategory
import Canon.Lemmas.InfinityCat.LeftStraighten.System

/-!
# Families with systems of transports

A family over `S ⊗ Δ[n]` with objects over `S` and a system of transports restricts along
simplicial operators and changes base along maps `T ⟶ S`, the objects by fibre products.  Those
with a property stable under restriction form a large simplicial set over the category of
families.  For left families and left fibrations this is the middle term of the span from which
straightening is read off.

## Main definitions and results

* `InfinityCat.LeftStraighten.SystemSimplex`, with `restrict` and `baseChange`.
* `InfinityCat.LeftStraighten.systemCategory`, `systemCategoryForget`,
  `systemCategoryBaseChange`.
* `InfinityCat.LeftStraighten.leftSystems`, its map `leftSystemsToFunctors` to functors into the
  universe of left families, and `leftSystemsBaseChange_toFunctors`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SSet InfinityFoundations

namespace InfinityCat.LeftStraighten

variable {S T : SSet.{u}}

/-- A family over the product with a simplex, with objects over the base and a system. -/
structure SystemSimplex (S : SSet.{u}) (n : SimplexCategory) : Type (u + 1) where
  /-- The family. -/
  family : Family (S ⊗ Δ[n.len])
  /-- The objects over the vertices. -/
  obj : Fin (n.len + 1) → Over S
  /-- The transports. -/
  system : System family obj

namespace SystemSimplex

variable {m n l : SimplexCategory}

/-- Simplices cut out of one family along equal maps, with equal transports after the inclusion,
are equal. -/
theorem ext_pull {B : SSet.{u}} (e : Family B) {g g' : S ⊗ Δ[n.len] ⟶ B} (hg : g = g')
    {X : Fin (n.len + 1) → Over S} (σ : System (e.pull g) X) (σ' : System (e.pull g') X)
    (h : ∀ i, σ.map i ≫ e.pullMap g = σ'.map i ≫ e.pullMap g') :
    (⟨e.pull g, X, σ⟩ : SystemSimplex S n) = ⟨e.pull g', X, σ'⟩ := by
  subst hg
  obtain rfl : σ = σ' := System.ext <| funext fun i =>
    e.pull_hom_ext g ((σ.map_proj i).trans (σ'.map_proj i).symm) (h i)
  rfl

/-- The restriction of a simplex along an operator. -/
def restrict (θ : m ⟶ n) (q : SystemSimplex S n) : SystemSimplex S m :=
  ⟨q.family.pull (S ◁ SSet.stdSimplex.map θ), fun a => q.obj (θ.toOrderHom a),
    q.system.restrict θ⟩

/-- Restriction along an identity does nothing. -/
theorem restrict_id (q : SystemSimplex S n) : q.restrict (𝟙 n) = q := by
  obtain ⟨e, X, σ⟩ := q
  refine ext_pull e (g' := 𝟙 _) ?_ (σ.restrict (𝟙 n)) σ fun i => ?_
  · exact (congrArg (S ◁ ·) (SSet.stdSimplex.map_id n)).trans
      (MonoidalCategory.whiskerLeft_id _ _)
  · change σ.restrictMap (𝟙 n) i ≫ e.pullMap _ = _
    rw [System.restrictMap, Family.pullLift_pullMap]
    exact (congrArg (fun φ => (_ ◁ φ) ≫ σ.map i) (out.image_id i)).trans
      (congrArg (· ≫ σ.map i) (MonoidalCategory.whiskerLeft_id _ _) |>.trans (Category.id_comp _))

/-- Restriction along a composite is the composite of the restrictions. -/
theorem restrict_comp (θ : l ⟶ m) (θ' : m ⟶ n) (q : SystemSimplex S n) :
    q.restrict (θ ≫ θ') = (q.restrict θ').restrict θ := by
  obtain ⟨e, X, σ⟩ := q
  refine ext_pull e (g' := S ◁ SSet.stdSimplex.map θ ≫ S ◁ SSet.stdSimplex.map θ') ?_
    (σ.restrict (θ ≫ θ')) ((σ.restrict θ').restrict θ) fun i => ?_
  · exact (congrArg (S ◁ ·) (SSet.stdSimplex.map_comp θ θ')).trans
      (MonoidalCategory.whiskerLeft_comp _ _ _)
  · change σ.restrictMap (θ ≫ θ') i ≫ e.pullMap _ = _
    rw [System.restrictMap, Family.pullLift_pullMap]
    change _ = (σ.restrict θ').restrictMap θ i ≫
      (e.pull (S ◁ SSet.stdSimplex.map θ')).pullMap (S ◁ SSet.stdSimplex.map θ) ≫
        e.pullMap (S ◁ SSet.stdSimplex.map θ')
    rw [System.restrictMap, Family.pullLift_pullMap_assoc, Category.assoc]
    change _ = _ ◁ out.image θ.toOrderHom i ≫ σ.restrictMap θ' (θ.toOrderHom i) ≫ _
    rw [System.restrictMap, Family.pullLift_pullMap, ← MonoidalCategory.whiskerLeft_comp_assoc]
    exact congrArg (fun φ => (_ ◁ φ) ≫ σ.map _) (out.image_comp θ'.toOrderHom θ.toOrderHom i).symm

variable (f : T ⟶ S)

/-- The projection from a fibre product to the object. -/
def baseChangeFst (X : Over S) : (pullbackOver f X).left ⟶ X.left :=
  (fibreProduct f X).ι ≫ fst _ _

/-- The projection from a fibre product lies over the map of bases. -/
theorem baseChangeFst_hom (X : Over S) :
    baseChangeFst f X ≫ X.hom = (pullbackOver f X).hom ≫ f := by
  ext d p
  exact p.2

/-- The two maps from a fibre product times a simplicial set to the base agree. -/
theorem baseChangeFst_tensorHom (X : Over S) {K L : SSet.{u}} (φ : K ⟶ L) :
    (baseChangeFst f X ▷ K) ≫ (X.hom ⊗ₘ φ) = ((pullbackOver f X).hom ⊗ₘ φ) ≫ f ▷ L := by
  ext d z
  · exact z.1.2
  · rfl

/-- The transport of a system after change of base. -/
def baseChangeMap (q : SystemSimplex S n) (i : Fin (n.len + 1)) :
    (pullbackOver f (q.obj i)).left ⊗ out.{u} i ⟶ (q.family.pull (f ▷ Δ[n.len])).total :=
  q.family.pullLift _ ((pullbackOver f (q.obj i)).hom ⊗ₘ out.maxMap i)
    ((baseChangeFst f (q.obj i) ▷ _) ≫ q.system.map i) (by
      rw [Category.assoc, q.system.map_proj, baseChangeFst_tensorHom])

/-- The image in the family of a transport after change of base. -/
theorem baseChangeMap_pullMap (q : SystemSimplex S n) (i : Fin (n.len + 1))
    {d : SimplexCategoryᵒᵖ} (x : (pullbackOver f (q.obj i)).left.obj d) (I : (out.{u} i).obj d) :
    (q.family.pullMap (f ▷ Δ[n.len])).app d ((q.baseChangeMap f i).app d (x, I)) =
      (q.system.map i).app d ((baseChangeFst f (q.obj i)).app d x, I) :=
  congrArg (fun φ : (pullbackOver f (q.obj i)).left ⊗ out.{u} i ⟶ q.family.total =>
    φ.app d ((x, I) : ((pullbackOver f (q.obj i)).left ⊗ out.{u} i).obj d))
    (q.family.pullLift_pullMap _ _ _ _)

/-- Change of base of a simplex along a map: restrict the family and take fibre products of the
objects. -/
def baseChange (q : SystemSimplex S n) : SystemSimplex T n where
  family := q.family.pull (f ▷ Δ[n.len])
  obj i := pullbackOver f (q.obj i)
  system :=
  { map := q.baseChangeMap f
    map_proj := fun _ => Family.pullLift_proj _ _ _ _ _
    existsUnique := fun i d t ht => by
      obtain ⟨x, hx, huniq⟩ := q.system.existsUnique i ((q.family.pullMap _).app d t) ht
      have hx₁ : (q.obj i).hom.app d x = f.app d t.1.1 := by
        have h := congrArg (fun t : q.family.total.obj d => t.1.1) hx
        rwa [q.system.proj_app] at h
      refine ⟨⟨(x, t.1.1), hx₁⟩, ?_, fun x' hx' => ?_⟩
      · refine q.family.pull_total_ext _ (Prod.ext rfl ((out.maxMap_single i).trans ht.symm)) ?_
        exact (q.baseChangeMap_pullMap f i _ _).trans hx
      · refine Subtype.ext (Prod.ext (huniq _ ?_) ?_)
        · exact (q.baseChangeMap_pullMap f i _ _).symm.trans
            (congrArg ((q.family.pullMap _).app d) hx')
        · exact congrArg (fun t : (q.family.pull (f ▷ Δ[n.len])).total.obj d => t.1.1) hx'
    split := fun {i c} h {d} x I y hc hy => by
      refine q.family.pull_total_ext _ ?_ ?_
      · exact Prod.ext (congrArg
          (fun t : (q.family.pull (f ▷ Δ[n.len])).total.obj d => t.1.1) hy :)
          (out.maxMap_above I hc)
      · rw [q.baseChangeMap_pullMap, q.baseChangeMap_pullMap]
        refine q.system.split h _ I _ hc ?_
        have hy' := congrArg ((q.family.pullMap _).app d) hy
        rwa [q.baseChangeMap_pullMap, q.baseChangeMap_pullMap] at hy' }

/-- Change of base commutes with restriction. -/
theorem baseChange_restrict (θ : m ⟶ n) (q : SystemSimplex S n) :
    (q.restrict θ).baseChange f = (q.baseChange f).restrict θ := by
  obtain ⟨e, X, σ⟩ := q
  refine ext_pull e (g := f ▷ Δ[m.len] ≫ S ◁ SSet.stdSimplex.map θ)
    (g' := T ◁ SSet.stdSimplex.map θ ≫ f ▷ Δ[n.len]) (whisker_exchange _ _).symm _ _ fun i => ?_
  refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨x, I⟩ := z
  exact ((congrArg ((e.pullMap (S ◁ SSet.stdSimplex.map θ)).app d)
      ((SystemSimplex.restrict θ ⟨e, X, σ⟩).baseChangeMap_pullMap f i x I)).trans
        (σ.restrictMap_pullMap θ i _ _)).trans
    ((congrArg ((e.pullMap (f ▷ Δ[n.len])).app d)
      ((SystemSimplex.baseChange f ⟨e, X, σ⟩).system.restrictMap_pullMap θ i x I)).trans
        (SystemSimplex.baseChangeMap_pullMap f ⟨e, X, σ⟩ (θ.toOrderHom i) x _)).symm

end SystemSimplex

section Category

variable (P : ∀ n : SimplexCategory, SystemSimplex S n → Prop)
  (hP : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (q : SystemSimplex S n),
    P n q → P m (q.restrict θ))

/-- The simplicial set of simplices with systems that have a given property. -/
def systemCategory : SSet.{u + 1} where
  obj n := {q : SystemSimplex S n.unop // P n.unop q}
  map θ := ↾fun q => ⟨q.1.restrict θ.unop, hP _ _ q.2⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun q => Subtype.ext q.1.restrict_id
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun q =>
    Subtype.ext (q.1.restrict_comp θ'.unop θ.unop)

/-- Forgetting objects and transports. -/
def systemCategoryForget {F : ∀ n : SimplexCategory, Family (SSet.stdSimplex.{u}.obj n) → Prop}
    (h : ∀ (n : SimplexCategory) (q : SystemSimplex S n),
      P n q → Family.OnSimplices F q.family) :
    systemCategory P hP ⟶ Family.familyCategory F S where
  app _ := ↾fun q => ⟨q.1.family, h _ _ q.2⟩
  naturality _ _ _ := rfl

/-- Change of base of simplices with systems along a map. -/
def systemCategoryBaseChange (P' : ∀ n : SimplexCategory, SystemSimplex T n → Prop)
    (hP' : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (q : SystemSimplex T n),
      P' n q → P' m (q.restrict θ))
    (f : T ⟶ S) (h : ∀ (n : SimplexCategory) (q : SystemSimplex S n),
      P n q → P' n (q.baseChange f)) :
    systemCategory P hP ⟶ systemCategory P' hP' where
  app _ := ↾fun q => ⟨q.1.baseChange f, h _ _ q.2⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun q =>
    Subtype.ext (q.1.baseChange_restrict f θ.unop)

end Category

section Left

/-- A simplex with a system is left if its family is left and its objects are left fibrations. -/
def IsLeftSimplex (n : SimplexCategory) (q : SystemSimplex S n) : Prop :=
  q.family.IsLeft ∧ ∀ i, SSet.leftFibrations (q.obj i).hom

/-- Being left is stable under restriction. -/
theorem IsLeftSimplex.restrict {m n : SimplexCategory} (θ : m ⟶ n) (q : SystemSimplex S n)
    (hq : IsLeftSimplex n q) : IsLeftSimplex m (q.restrict θ) :=
  ⟨hq.1.pull _, fun _ => hq.2 _⟩

/-- Being left is stable under change of base. -/
theorem IsLeftSimplex.baseChange (f : T ⟶ S) (n : SimplexCategory) (q : SystemSimplex S n)
    (hq : IsLeftSimplex n q) : IsLeftSimplex n (q.baseChange f) :=
  ⟨hq.1.pull _, fun i => leftFibrations_pullbackOver f (hq.2 i)⟩

variable (S) in
/-- The simplicial set of left families over products with simplices, with left fibrations over
the base and systems of transports. -/
def leftSystems : SSet.{u + 1} :=
  systemCategory (IsLeftSimplex (S := S)) IsLeftSimplex.restrict

/-- A left family is left on simplices. -/
theorem IsLeftSimplex.onSimplices (n : SimplexCategory) (q : SystemSimplex S n)
    (hq : IsLeftSimplex n q) : Family.OnSimplices (fun _ e => e.IsLeft) q.family :=
  (Family.onSimplices_isLeft_iff _).2 hq.1

variable (S) in
/-- Forgetting objects and transports of left systems. -/
def leftSystemsToFamilies :
    leftSystems S ⟶ Family.familyCategory (fun _ e => e.IsLeft) S :=
  systemCategoryForget _ _ IsLeftSimplex.onSimplices

variable (S) in
/-- The functor into the universe of left families of a left system. -/
noncomputable def leftSystemsToFunctors :
    leftSystems S ⟶
      (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj Family.leftUniverse.{u} :=
  leftSystemsToFamilies S ≫ (Family.familyCategoryIso S).hom

/-- Change of base of left systems along a map. -/
def leftSystemsBaseChange (f : T ⟶ S) : leftSystems S ⟶ leftSystems T :=
  systemCategoryBaseChange _ _ _ _ f (IsLeftSimplex.baseChange f)

/-- Change of base commutes with forgetting. -/
theorem leftSystemsBaseChange_toFamilies (f : T ⟶ S) :
    leftSystemsBaseChange f ≫ leftSystemsToFamilies T =
      leftSystemsToFamilies S ≫ Family.familyCategoryPull f :=
  rfl

/-- Change of base of left systems is restriction of functors. -/
theorem leftSystemsBaseChange_toFunctors (f : T ⟶ S) :
    leftSystemsBaseChange f ≫ leftSystemsToFunctors T =
      leftSystemsToFunctors S ≫
        (pre (SSet.uliftFunctor.{u + 1, u}.map f)).app Family.leftUniverse.{u} := by
  rw [leftSystemsToFunctors, leftSystemsToFunctors]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (leftSystemsBaseChange_toFamilies f)).trans ((Category.assoc _ _ _).trans
      ((congrArg (leftSystemsToFamilies S ≫ ·)
        (Family.familyCategoryIso_hom_pre f).symm).trans (Category.assoc _ _ _).symm)))

end Left

end InfinityCat.LeftStraighten
