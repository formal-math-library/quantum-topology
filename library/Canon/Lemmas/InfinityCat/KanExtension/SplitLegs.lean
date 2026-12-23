import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.CommutativeModules.DiscreteCone
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.KanExtension.InitialUnder
import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveCone

/-!
# Right Kan extensions along legs that split the fibres

Let `P` be a class of objects of a category such that under every object outside `P` there are
finitely many arrows to `P`, the legs, through exactly one of which every arrow to `P` factors,
uniquely.  Let `p` be a coCartesian fibration whose fibre over an outside object is the product of
those over the targets of its legs.  Then maps over the base that send the legs to coCartesian edges
restrict by a trivial fibration to the maps on the chains in `P` (Lurie, *Higher topos theory*,
Proposition 4.3.2.15).

## Main definitions and results

* `InfinityCat.KanExtension.AreLegs`
* `InfinityCat.KanExtension.isStablyExtendable_of_legs`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite Limits MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Reflective

noncomputable section

namespace InfinityCat.KanExtension

/-- Every arrow from `b` to an object of the class `P` factors uniquely through exactly one of the
arrows `a i`, which end in `P`. -/
structure AreLegs {Q : Type u} [Category.{v} Q] {b : Q} {I : Type} {c : I → Q} (P : Q → Prop)
    (a : ∀ i, b ⟶ c i) : Prop where
  /-- The arrows end in the class. -/
  mem (i : I) : P (c i)
  /-- The factorisation. -/
  existsUnique {y : Q} (hy : P y) (f : b ⟶ y) : ∃! x : Σ i, (c i ⟶ y), a x.1 ≫ x.2 = f

variable {Q : Type u} [Category.{0} Q] {P : Q → Prop} {b : Q} {I : Type} {c : I → Q}

/-- The class `P` in the opposite category. -/
abbrev opClass (P : Q → Prop) : Qᵒᵖ → Prop :=
  fun b => P b.unop

/-- A family of arrows out of `b` with one more. -/
def addLeg {o : Q} (g : b ⟶ o) (a : ∀ i, b ⟶ c i) (i : Option I) : b ⟶ i.elim o c :=
  match i with
  | none => g
  | some i => a i

namespace AreLegs

variable {a : ∀ i, b ⟶ c i} (ha : AreLegs P a)

/-- A leg, as an object of the class over `b` in the opposite category. -/
def below (i : I) : Below (opClass P) (op b) :=
  CostructuredArrow.mk (Y := (⟨op (c i), ha.mem i⟩ : ObjectProperty.FullSubcategory _))
    (show (ObjectProperty.ι (opClass P)).obj ⟨op (c i), ha.mem i⟩ ⟶ op b from (a i).op)

/-- The legs among the objects of the class over `b`. -/
def IsBelow : ObjectProperty (Below (opClass P) (op b)) :=
  fun x => ∃ i, ha.below i = x

/-- Arrows to a leg out of an object of the class. -/
theorem unique_hom {x : Below (opClass P) (op b)} {i j : I} (f : x ⟶ ha.below i)
    (g : x ⟶ ha.below j) : ∃ h : i = j, f ≫ eqToHom (congrArg ha.below h) = g := by
  have hf : a i ≫ f.left.hom.unop = x.hom.unop := congrArg Quiver.Hom.unop (CostructuredArrow.w f)
  have hg : a j ≫ g.left.hom.unop = x.hom.unop := congrArg Quiver.Hom.unop (CostructuredArrow.w g)
  have h := (ha.existsUnique x.left.property x.hom.unop).unique (y₁ := ⟨i, f.left.hom.unop⟩)
    (y₂ := ⟨j, g.left.hom.unop⟩) hf hg
  obtain rfl : i = j := congrArg Sigma.fst h
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  exact CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (Quiver.Hom.unop_inj (eq_of_heq (Sigma.ext_iff.1 h).2)))

instance : IsDiscrete (IsBelow ha).FullSubcategory where
  subsingleton := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    refine ⟨fun f g => ObjectProperty.hom_ext _ ?_⟩
    obtain ⟨_, h⟩ := ha.unique_hom f.hom g.hom
    rw [← h, eqToHom_refl, Category.comp_id]
  eq_of_hom := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ f
    obtain ⟨rfl, -⟩ := ha.unique_hom (𝟙 _) f.hom
    rfl

/-- The legs are a reflective part of the objects of the class over `b`. -/
theorem hasReflections : HasReflections (IsBelow ha) := fun e _ => by
  obtain ⟨⟨i, g⟩, hg, -⟩ := ha.existsUnique e.left.property e.hom.unop
  refine ⟨ha.below i, CostructuredArrow.homMk (ObjectProperty.homMk g.op)
    (Quiver.Hom.unop_inj hg), ⟨i, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩ f
  obtain ⟨rfl, h⟩ := ha.unique_hom (CostructuredArrow.homMk (ObjectProperty.homMk g.op)
    (Quiver.Hom.unop_inj hg) : e ⟶ ha.below i) f
  refine ⟨𝟙 _, h, fun k _ => ?_⟩
  obtain ⟨_, hk⟩ := ha.unique_hom (𝟙 _) k
  exact hk.symm.trans (Category.comp_id _)

/-- The number of a leg. -/
def index (x : (IsBelow ha).FullSubcategory) : I := x.property.choose

theorem below_index (x : (IsBelow ha).FullSubcategory) : ha.below (ha.index x) = x.obj :=
  x.property.choose_spec

/-- The legs are numbered by `I`. -/
def equiv : (IsBelow ha).FullSubcategory ≃ I where
  toFun := ha.index
  invFun i := ⟨ha.below i, i, rfl⟩
  left_inv x := ObjectProperty.FullSubcategory.ext (ha.below_index x)
  right_inv i := by
    obtain ⟨h, -⟩ := ha.unique_hom (eqToHom (ha.below_index ⟨ha.below i, i, rfl⟩)) (𝟙 _)
    exact h.symm

end AreLegs

/-- A family of maps that is jointly an equivalence stays so when it is numbered otherwise. -/
theorem isEquivalence_pi_lift_equiv {I K : Type*} (e : K ≃ I) {U : SSet.{u}} {W : I → SSet.{u}}
    [HasProduct W] [HasProduct fun k => W (e k)] {F : ∀ i, U ⟶ W i}
    (hF : IsEquivalence (Pi.lift F)) : IsEquivalence (Pi.lift fun k => F (e k)) := by
  have : HasProduct (W ∘ e) := inferInstanceAs (HasProduct fun k => W (e k))
  let r := Pi.reindex e W
  have h : Pi.lift (fun k => F (e k)) ≫ r.hom = Pi.lift F := by
    refine Pi.hom_ext _ _ (e.surjective.forall.2 fun k => ?_)
    rw [Category.assoc, Pi.reindex_hom_π, Pi.lift_π]
    exact Pi.lift_π _ k
  exact (congrArg IsEquivalence ((Iso.eq_comp_inv r).2 h)).mpr
    (hF.iso_comp_iso (Iso.refl _) r.symm)

section Extension

variable {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} (hp : IsCoCartesianFibration p)
  {v : nerve Q ⟶ S} {a : ∀ i, b ⟶ c i} (ha : AreLegs P a)

variable (P v b) in
/-- The base of the cones on the objects of the class under `b`, read backwards. -/
abbrev coneBase : nerve (Join (Below (opClass P) (op b)) (Fin 1)) ⟶ S.op :=
  nerveMap (outsideCone (opClass P) (op b)) ≫ dual (𝟭 Qᵒᵖ) v

variable (p v a) in
/-- The legs split the fibre of `p` over the object of the base under `b`. -/
def SplitFibre : Prop :=
  ∃ F : ∀ i, (fibre p (v.app _ (nerveEquiv.symm b)) : SSet.{u}) ⟶
      fibre p (v.app _ (nerveEquiv.symm (c i))),
    (∀ i, IsAssociatedFunctor p ((nerve.edgeMk (a i)).map v) (F i)) ∧ IsEquivalence (Pi.lift F)

omit [Quasicategory S] in
/-- The base of a cone at a leg. -/
theorem AreLegs.base_edge (i : I) :
    opObjEquiv ((coneBase P b v).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Join.edge (ha.below i) (0 : Fin 1)))) =
        ((nerve.edgeMk (a i)).map v).edge :=
  congrArg opObjEquiv (app_outsideCone_edge v (op b) (ha.below i))

/-- The leg of a number in the cone of all objects of the class. -/
theorem AreLegs.inclFull_edge (x : (AreLegs.IsBelow ha).FullSubcategory) :
    (nerveMap (inclFull (AreLegs.IsBelow ha) 0)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Join.edge x (0 : Fin 1))) =
        ComposableArrows.mk₁ (Join.edge (ha.below (ha.index x)) (0 : Fin 1)) := by
  rw [ha.below_index]
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)

include hp in
/-- A cone on the legs is a limit cone if its edges are coCartesian. -/
theorem AreLegs.isColimitOver_index (hs : SplitFibre p v a)
    (F : nerve (Join (AreLegs.IsBelow ha).FullSubcategory (Fin 1)) ⟶ X.op)
    (hF : F ≫ opFunctor.map p =
      nerveMap (inclFull (AreLegs.IsBelow ha) 0) ≫ coneBase P b v)
    (hleg : ∀ x, IsCoCartesianEdge p
      (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge x (0 : Fin 1)))))) :
    NerveCone.IsColimitOver (opFunctor.map p) F := by
  obtain ⟨G, hG, hE⟩ := hs
  refine NerveCone.isColimitOver_opFunctor_map_of_isEquivalence_pi_lift hp _
    (fun x => (nerve.edgeMk (a (ha.index x))).map v) (fun x => G (ha.index x))
    (fun x => hG _) (isEquivalence_pi_lift_equiv (F := G) ha.equiv hE) ?_ (fun x => ?_) hleg
  · refine (congrArg (fun φ => opObjEquiv (φ.app (op ⦋0⦌)
      (nerveEquiv.symm (Join.right (0 : Fin 1))))) hF).trans ?_
    exact congrArg (v.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · refine (congrArg (fun φ => opObjEquiv (φ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Join.edge x (0 : Fin 1))))) hF).trans ?_
    refine Eq.trans ?_ (ha.base_edge (ha.index x))
    exact congrArg (fun y => opObjEquiv ((coneBase P b v).app
      (op ⦋1⦌) y)) (ha.inclFull_edge x)

include hp ha in
/-- A cone with coCartesian legs is a limit cone. -/
theorem AreLegs.isColimitOver (hs : SplitFibre p v a)
    (F : nerve (Join (Below (opClass P) (op b)) (Fin 1)) ⟶ X.op)
    (hF : F ≫ opFunctor.map p = coneBase P b v)
    (hleg : ∀ i, IsCoCartesianEdge p (opObjEquiv
      (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge (ha.below i) (0 : Fin 1)))))) :
    NerveCone.IsColimitOver (opFunctor.map p) F := by
  have := hp.1
  have := SSet.JoyalHorn.innerFibration_op (F := p)
  refine isColimitOver_of_restrict ha.hasReflections (ha.isColimitOver_index hp hs _
    (by rw [Category.assoc, hF]) fun x => ?_)
  exact (congrArg (fun y => IsCoCartesianEdge p (opObjEquiv (F.app (op ⦋1⦌) y)))
    (ha.inclFull_edge x)).mpr (hleg _)

include hp ha in
/-- A diagram on the objects of the class over `b` has a limit cone with coCartesian legs. -/
theorem AreLegs.exists_cone (hs : SplitFibre p v a)
    (D : nerve (Below (opClass P) (op b)) ⟶ X.op)
    (hD : D ≫ opFunctor.map p =
      nerveMap (Join.inclLeft _ (Fin 1)) ≫ coneBase P b v) :
    ∃ F : nerve (Join (Below (opClass P) (op b)) (Fin 1)) ⟶ X.op,
      nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = D ∧
        F ≫ opFunctor.map p = coneBase P b v ∧
        ∀ i, IsCoCartesianEdge p (opObjEquiv
          (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge (ha.below i) (0 : Fin 1))))) := by
  have := hp.1
  have := SSet.JoyalHorn.innerFibration_op (F := p)
  let K := (AreLegs.IsBelow ha).FullSubcategory
  obtain ⟨G, hG, hE⟩ := id hs
  let y : K → X _⦋0⦌ := fun x => opObjEquiv (D.app (op ⦋0⦌) (nerveEquiv.symm x.obj))
  have hy : ∀ x, p.app _ (y x) = v.app (op ⦋0⦌) (nerveEquiv.symm (c (ha.index x))) := fun x => by
    refine (congrArg (fun φ => opObjEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm x.obj))) hD).trans ?_
    refine congrArg (v.app (op ⦋0⦌)) (ComposableArrows.ext₀ ?_)
    exact congrArg (fun z : Below (opClass P) (op b) => z.left.obj.unop)
      (ha.below_index x).symm
  obtain ⟨x, hx, he⟩ := exists_coCartesian_edges_of_isEquivalence_pi_lift hp
    (fun x : K => (nerve.edgeMk (a (ha.index x))).map v) (fun x => G (ha.index x))
    (fun x => hG _) (isEquivalence_pi_lift_equiv (F := G) ha.equiv hE) y hy
  choose e hec heq using he
  obtain ⟨F₀, hF₀x, hF₀e⟩ := NerveCone.exists_of_edges fun x => opEdge (e x)
  have hF₀p : F₀ ≫ opFunctor.map p =
      nerveMap (inclFull (AreLegs.IsBelow ha) 0) ≫ coneBase P b v := by
    refine NerveCone.hom_ext_of_edges (opObjEquiv.injective ?_) fun k => opObjEquiv.injective ?_
    · refine ((congrArg (fun z => p.app (op ⦋0⦌) (opObjEquiv z)) hF₀x).trans hx).trans ?_
      exact congrArg (v.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    · refine ((congrArg (fun z => p.app (op ⦋1⦌) (opObjEquiv z)) (hF₀e k)).trans (heq k)).trans ?_
      refine (ha.base_edge (ha.index k)).symm.trans ?_
      exact congrArg (fun y => opObjEquiv ((coneBase P b v).app
        (op ⦋1⦌) y)) (ha.inclFull_edge k).symm
  have hF₀D : nerveMap (AreLegs.IsBelow ha).ι ≫ D =
      nerveMap (Join.inclLeft K (Fin 1)) ≫ F₀ := by
    refine NerveCone.hom_ext_of_isDiscrete fun k => Eq.symm ?_
    refine Eq.trans ?_ ((opEdge (e k)).src_eq.trans (opObjEquiv.symm_apply_apply _))
    refine Eq.trans ?_ (congrArg (X.op.δ 1) (hF₀e k))
    refine Eq.trans (congrArg (F₀.app (op ⦋0⦌)) ?_) (δ_naturality_apply F₀ 1 _)
    exact ComposableArrows.ext₀ rfl
  have hleg : ∀ k, IsCoCartesianEdge p (opObjEquiv
      (F₀.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge k (0 : Fin 1))))) := fun k =>
    (congrArg (fun z => IsCoCartesianEdge p (opObjEquiv z)) (hF₀e k)).mpr (hec k)
  obtain ⟨F, hFi, hFD, hFp, -⟩ := exists_isColimitOver_extension (p := opFunctor.map p)
    ha.hasReflections F₀ D (coneBase P b v) hF₀p hD hF₀D
    (ha.isColimitOver_index hp hs F₀ hF₀p hleg)
  refine ⟨F, hFD, hFp, fun i => ?_⟩
  have h := hleg ⟨ha.below i, i, rfl⟩
  rw [← hFi] at h
  refine (congrArg (fun y => IsCoCartesianEdge p (opObjEquiv (F.app (op ⦋1⦌) y))) ?_).mp h
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)

end Extension

/-- **Right Kan extensions along legs that split the fibres.**  Marked maps extend stably from the
chains in the class, the legs being marked. -/
theorem isStablyExtendable_of_legs {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) {v : nerve Q ⟶ S} {I : ∀ b, ¬ P b → Type}
    {c : ∀ b hb, I b hb → Q} {a : ∀ b hb i, b ⟶ c b hb i} (ha : ∀ b hb, AreLegs P (a b hb))
    (hs : ∀ b hb, SplitFibre p v (a b hb)) :
    IsStablyExtendable p (chainsIn (opClass P))
      {e | ∃ b hb i, e = ComposableArrows.mk₁ (a b hb i)} v := by
  intro T T' f hf hfM
  have := hp.1
  let C := chainsIn (opClass P)
  let Good : Set (nerve Q ⟶ X) :=
    {G | ∀ b hb i, IsCoCartesianEdge p (G.app (op ⦋1⦌) (ComposableArrows.mk₁ (a b hb i)))}
  have hlim : ∀ G ∈ Good, G ≫ p = v → ∀ b : Qᵒᵖ, ¬ opClass P b →
      NerveCone.IsColimitOver (opFunctor.map p)
        (nerveMap (outsideCone (opClass P) b) ≫ dual (𝟭 Qᵒᵖ) G) := fun G hG hGv b hb => by
    refine AreLegs.isColimitOver hp (ha b.unop hb) (hs _ hb) _ ?_ fun i => ?_
    · rw [Category.assoc, dual_comp_opFunctor_map, hGv]
    · exact (congrArg (fun z => IsCoCartesianEdge p (opObjEquiv z))
        (app_outsideCone_edge G b ((ha b.unop hb).below i))).mpr (hG b.unop hb i)
  have hex : ∀ g : (C : SSet.{u}) ⟶ X, g ≫ p = C.ι ≫ v → g ∈ Set.univ →
      ∃ G, C.ι ≫ G = g ∧ G ≫ p = v ∧ G ∈ Good := fun g hg _ => by
    have h := fun (b : Qᵒᵖ) (hb : ¬ opClass P b) =>
      AreLegs.exists_cone hp (ha b.unop hb) (hs _ hb) (belowGiven b g) (belowGiven_comp b hg)
    choose F hFD hFp hFl using h
    obtain ⟨G, hGg, hGv, hGF⟩ := exists_chainsIn_extension g v hg F hFp
      (fun b hb => AreLegs.isColimitOver hp (ha b.unop hb) (hs _ hb) _ (hFp b hb) (hFl b hb)) hFD
    refine ⟨G, hGg, hGv, fun b hb i => ?_⟩
    have h := hFl (op b) hb i
    rw [← hGF (op b) hb] at h
    exact (congrArg (fun z => IsCoCartesianEdge p (opObjEquiv z))
      (app_outsideCone_edge G (op b) ((ha b hb).below i))).mp h
  have hg : (Subcomplex.unionProd.ι₂ C T' ≫ f) ≫ p = fst _ _ ≫ C.ι ≫ v := by
    rw [Category.assoc, hf]
    rfl
  have hG₀ : C.ι ▷ _ ≫ Subcomplex.unionProd.ι₁ C T' ≫ f =
      (C : SSet.{u}) ◁ T'.ι ≫ Subcomplex.unionProd.ι₂ C T' ≫ f := rfl
  have hG₀q : (Subcomplex.unionProd.ι₁ C T' ≫ f) ≫ p = fst _ _ ≫ v := by
    rw [Category.assoc, hf]
    rfl
  have hG₀g : ∀ t : (T' : SSet.{u}) _⦋0⦌,
      lift (𝟙 _) (const t) ≫ Subcomplex.unionProd.ι₁ C T' ≫ f ∈ Good := fun t b hb i =>
    hfM _ (Or.inl ⟨⟨b, hb, i, rfl⟩, t.1,
      congrArg (fun h : ⦋1⦌ ⟶ ⦋0⦌ => T.map h.op t.1) (Subsingleton.elim _ _)⟩)
  obtain ⟨G, hGg, hGp, hGm, hGG⟩ := exists_family_extension_of_mono Set.univ hlim hex T'.ι
    (Subcomplex.unionProd.ι₂ C T' ≫ f) hg (fun _ => trivial)
    (Subcomplex.unionProd.ι₁ C T' ≫ f) hG₀ hG₀q hG₀g
  refine ⟨G, (Subcomplex.unionProd.isPushout C T').hom_ext hGG hGg, hGp, ?_⟩
  rintro ⟨e, t⟩ (⟨⟨b, hb, i, rfl⟩, t, rfl⟩ | ⟨h, -⟩)
  · exact (congrArg (fun h : ⦋1⦌ ⟶ ⦋0⦌ => IsCoCartesianEdge p (G.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (a b hb i), T.map h.op t))) (Subsingleton.elim _ _)).mp (hGm t b hb i)
  · exact absurd h (Set.notMem_empty _)

end InfinityCat.KanExtension
