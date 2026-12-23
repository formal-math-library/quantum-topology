import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionFalse
import Canon.Lemmas.InfinityCat.PrLTensor.TrivialAlgebra

/-!
# A module over the truth values whose category is a point

A semi-inert map out of a point marks the image of that point.  The families with a point at the
marked members and the truth values at the others, with the conjunctions as operations, are a
module over the algebra of truth values.  Its category is a point, so it is not the regular one.

## Main definitions and results

* `FurtherTheory.isStrictlyCoCartesian_inertProjection`: projections along inert maps.
* `FurtherTheory.pointModule`: the module.
-/

universe w u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace FurtherTheory

/-- An equality composed in front keeps preservation of small colimits. -/
theorem preservesSmallColimits_eqToHom_comp {A B Y : SSet.{u}} (h : A = B) {g : B ⟶ Y}
    (hg : SSet.PreservesSmallColimits.{w} g) :
    SSet.PreservesSmallColimits.{w} (eqToHom h ≫ g) := by
  subst h
  simpa using hg

/-- Insertion and reindexing along an injection onto members equal to given ones. -/
theorem piSSetInsert_comp_reindex_eqToHom {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {X : ι → SSet.{u}} {Y : κ → SSet.{u}} (σ : κ → ι) (hσ : Function.Injective σ)
    (e : ∀ q, X (σ q) = Y q) (q₀ : κ) (x : ∀ i', i' ≠ σ q₀ → (X i') _⦋0⦌) :
    piSSetInsert (σ q₀) x ≫ piSSetLift (fun q => piSSetProj (σ q) ≫ eqToHom (e q)) =
      eqToHom (e q₀) ≫ piSSetInsert (X := Y) q₀
        fun q hq => (eqToHom (e q)).app (op ⦋0⦌) (x (σ q) fun h => hq (hσ h)) := by
  obtain rfl : Y = fun q => X (σ q) := funext fun q => (e q).symm
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact piSSetInsert_comp_reindex σ hσ q₀ x

/-- The projections along a pointed map that gives each target one source preserve colimits
separately. -/
theorem preservesColimitsSeparately_proj {ι : Type} [DecidableEq ι] [Subsingleton ι]
    (X : ι → SSet.{u}) [∀ i, Quasicategory (X i)] (i₀ : ι) :
    PreservesColimitsSeparately.{w} (piSSetProj (X := X) i₀) := by
  intro i x
  obtain rfl := Subsingleton.elim i i₀
  rw [piSSetInsert_proj_self]
  exact PresentableObj.preservesSmallColimits_id _

section InertProjection

variable {m n : ℕ} (C : Fin m → PresentableObj.{w, u}) (f : Fin m → Option (Fin n))
  (hf : FinPtd.IsInert.{u + 1} (show FinPtd.of m ⟶ FinPtd.of n from f)) (s : Fin n → Fin m)
  (hs : ∀ j, f (s j) = some j)

include hf in
/-- An inert map gives each target one source. -/
theorem subsingleton_index (j : Fin n) : Subsingleton {i : Fin m // f i = some j} :=
  ⟨fun a b => Subtype.ext ((hf j).unique a.2 b.2)⟩

/-- The projections along an inert map, as a morphism of families. -/
def inertProjection :
    (show PresentableFamily.subcategory.{w, u}.Obj from ⟨m, C⟩) ⟶
      (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, C ∘ s⟩) :=
  PrLTensor.familyHom C (C ∘ s) f
    (fun j => piSSetProj (X := fun i : {i // f i = some j} => (C i.1).carrier) ⟨s j, hs j⟩)
    fun j =>
      haveI := subsingleton_index f hf j
      preservesColimitsSeparately_proj _ _

/-- The projections along an inert map are strictly coCartesian. -/
theorem isStrictlyCoCartesian_inertProjection :
    CoherentNerve.IsStrictlyCoCartesian Conjunction.index.{w, u}
      (inertProjection C f hf s hs) := by
  intro Z β d x hx
  obtain ⟨⟨γ, t₀⟩, ht₀⟩ := x
  obtain rfl : γ = CatFamily.compIndex f β := hx 0
  let X : CatFamily.{u} := PresentableFamily.toCatFamily
    (show PresentableFamily.subcategory.{w, u}.Obj from ⟨m, C⟩)
  let Y : CatFamily.{u} := PresentableFamily.toCatFamily
    (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, C ∘ s⟩)
  choose σ hσ using fun k => Conjunction.exists_index (f := f) (β := β) (k := k)
  have heq : ∀ k i, s (σ k i).1 = i.1 := fun k i => (hf (σ k i).1).unique (hs _) (hσ k i)
  let R : ∀ k, Y.inputs β k ⟶ X.inputs (CatFamily.compIndex f β) k := fun k =>
    piSSetLift fun i => piSSetProj
      (X := fun q : {j // β j = some k} => (C (s q.1)).carrier) (σ k i) ≫
        eqToHom (congrArg (fun a => (C a).carrier) (heq k i))
  have hcore : ∀ k, (CatFamily.precompSimplices (R k) _).app d (t₀ k).1 ∈ (core _).obj d :=
    fun k e => by
    refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_of_edge_eq
      (f' := Edge.mk' ((sHom (X.inputs
        (CatFamily.compIndex f β) k) ((PresentableFamily.toCatFamily Z).member k)).map e.op
          (t₀ k).1)) rfl ((t₀ k).2 e)).map (CatFamily.precompSimplices (R k) _))
    exact NatTrans.naturality_apply (CatFamily.precompSimplices (R k) _) e.op _
  let t : (CatFamily.mapObj Y (PresentableFamily.toCatFamily Z)).obj d :=
    ⟨β, fun k => ⟨_, hcore k⟩⟩
  have hmem : t ∈ (PresentableFamily.subcategory.{w, u}.hom
      (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, C ∘ s⟩) Z).obj d := by
    intro v k q y
    have hinj : Function.Injective (σ k) := fun i i' h => Subtype.ext
      ((hf (σ k i).1).unique (hσ k i) (h ▸ hσ k i'))
    obtain ⟨i', rfl⟩ : ∃ i', σ k i' = q := ⟨⟨s q.1, by
      exact (congrArg (fun o => Option.bind o β) (hs _)).trans q.2⟩,
      Subtype.ext (Option.some.inj ((hσ k _).symm.trans (hs _)))⟩
    have hop : CatFamily.operation ((homEquiv' Y
        (PresentableFamily.toCatFamily Z)).symm ((sHom _ _).map v.op t)) k =
        R k ≫ CatFamily.operation ((homEquiv' X
          (PresentableFamily.toCatFamily Z)).symm ((sHom _ _).map v.op
            ⟨CatFamily.compIndex f β, t₀⟩)) k := by
      rfl
    rw [hop]
    exact (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ CatFamily.operation ((homEquiv' X
        (PresentableFamily.toCatFamily Z)).symm ((sHom _ _).map v.op
          ⟨CatFamily.compIndex f β, t₀⟩)) k) (piSSetInsert_comp_reindex_eqToHom
            (X := fun q : {j // β j = some k} => (C (s q.1)).carrier) (σ k) hinj
              (fun i => congrArg (fun a => (C a).carrier) (heq k i)) i' y)).trans
        (Category.assoc _ _ _)))).mpr
      (preservesSmallColimits_eqToHom_comp _ (ht₀ v k i' _))
  refine ⟨⟨t, hmem⟩, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · refine Subtype.ext (CatFamily.mapObj_ext rfl fun k c g z => ?_)
    refine congrArg (CatFamily.evalSimplex (t₀ k).1 c g) (funext fun q => ?_)
    have key : ∀ (a b : {i // CatFamily.compIndex f β i = some k}) (h : a.1 = b.1),
        (eqToHom (congrArg (fun a => (C a).carrier) h)).app c (z a) = z b := by
      intro a b h
      obtain rfl := Subtype.ext h
      rfl
    exact key ⟨s (σ k q).1, _⟩ q (heq k q)
  · rintro ⟨⟨β', t'⟩, ht'⟩ ⟨hβ, ht⟩
    obtain rfl : β' = β := hβ 0
    refine Subtype.ext (CatFamily.mapObj_ext rfl fun k c g y => ?_)
    have h := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val ht)).2) k
    refine Eq.trans ?_ (congrArg (fun r => CatFamily.evalSimplex r.1 c g ((R k).app c y)) h)
    refine congrArg (CatFamily.evalSimplex (t' k).1 c g) (funext fun p => ?_)
    have key : ∀ (a b : {j // β' j = some k}) (h : s a.1 = s b.1),
        y b = (eqToHom (congrArg (fun a => (C a).carrier) h)).app c (y a) := by
      intro a b h
      obtain rfl : a = b := Subtype.ext (Option.some.inj
        ((hs a.1).symm.trans ((congrArg f h).trans (hs b.1))))
      rfl
    exact key (σ k ⟨s p.1, by
      exact (congrArg (fun o => Option.bind o β') (hs _)).trans p.2⟩) p (heq k _)

end InertProjection

/-! ### The module -/

open PrLTensor (familyHom)
open InfinityCat.SemiInertOver

/-- The category of a member: a point if marked, the truth values otherwise. -/
def markedMember (b : Bool) : PresentableObj.{w, u} :=
  match b with
  | true => TrivialAlgebra.point
  | false => Conjunction.truth

/-- A member, read in the truth values. -/
def markedVal (b : Bool) : (markedMember.{w, u} b).carrier ⟶ nerve Conjunction.Truth.{u} :=
  match b with
  | true => SSet.const (nerveEquiv.symm (ULift.up true))
  | false => 𝟙 _

/-- The truth values, sent to a member. -/
def markedRet (b : Bool) : nerve Conjunction.Truth.{u} ⟶ (markedMember.{w, u} b).carrier :=
  match b with
  | true => ZeroCategory.isTerminalPoint.from _
  | false => 𝟙 _

/-- Maps to a member agree if they agree in the truth values. -/
theorem hom_ext_markedVal {b : Bool} {A : SSet.{u}}
    {f g : A ⟶ (markedMember.{w, u} b).carrier}
    (h : b = false → ∀ x : A _⦋0⦌,
      (nerveEquiv ((markedVal b).app (op ⦋0⦌) (f.app (op ⦋0⦌) x))).down = true ↔
        (nerveEquiv ((markedVal b).app (op ⦋0⦌) (g.app (op ⦋0⦌) x))).down = true) :
    f = g := by
  cases b
  · exact Conjunction.nerve_hom_ext fun x =>
      ComposableArrows.ext₀ (ULift.ext _ _ (Bool.eq_iff_iff.2 (h rfl x)))
  · exact ZeroCategory.isTerminalPoint.hom_ext _ _

/-- An unmarked member is the truth values. -/
theorem markedRet_val {b : Bool} (h : b = false) :
    markedRet.{w, u} b ≫ markedVal b = 𝟙 _ := by
  subst h
  exact Category.comp_id _

/-- The operation: conjunction, collapsed at a marked member. -/
def markedOp {ι : Type} [Fintype ι] (β : ι → Bool) (b : Bool) :
    piSSet (fun i => (markedMember.{w, u} (β i)).carrier) ⟶ (markedMember.{w, u} b).carrier :=
  piSSetLift (fun i => piSSetProj i ≫ markedVal (β i)) ≫ Conjunction.all ≫ markedRet b

/-- The value at an unmarked member is the conjunction. -/
theorem markedOp_val {ι : Type} [Fintype ι] (β : ι → Bool) {b : Bool} (hb : b = false)
    (y : (piSSet fun i => (markedMember.{w, u} (β i)).carrier) _⦋0⦌) :
    (nerveEquiv ((markedVal b).app (op ⦋0⦌) ((markedOp β b).app (op ⦋0⦌) y))).down = true ↔
      ∀ i, (nerveEquiv ((markedVal (β i)).app (op ⦋0⦌) (y i))).down = true := by
  have e : markedOp.{w, u} β b ≫ markedVal b =
      piSSetLift (fun i => piSSetProj i ≫ markedVal (β i)) ≫ Conjunction.all := by
    rw [markedOp, Category.assoc, Category.assoc, markedRet_val hb, Category.comp_id]
  exact (congrArg (fun φ => (nerveEquiv (φ.app (op ⦋0⦌) y)).down = true) e).to_iff.trans
    (Conjunction.all_app_zero _)

/-- The operations preserve colimits separately. -/
theorem preservesColimitsSeparately_markedOp {ι : Type} [Fintype ι] [DecidableEq ι]
    (β : ι → Bool) (b : Bool) (h : b = false → ∀ i, β i = false) :
    PreservesColimitsSeparately.{w} (markedOp.{w, u} β b) := by
  cases b
  · obtain rfl : β = fun _ => false := funext (h rfl)
    have e : markedOp.{w, u} (fun _ : ι => false) false = Conjunction.all := by
      refine Eq.trans ?_ (Category.id_comp _)
      exact congrArg₂ (· ≫ ·)
        (piSSet_hom_ext fun i => (piSSetLift_proj _ i).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)) (Category.comp_id _)
    exact e ▸ Conjunction.preservesColimitsSeparately_all
  · exact fun _ _ => ZeroCategory.preservesSmallColimits _

/-- A target that gets a marked member is marked. -/
abbrev KeepsMarks {m n : ℕ} (β : Fin m → Bool) (γ : Fin n → Bool)
    (f : Fin m → Option (Fin n)) : Prop :=
  ∀ i j, f i = some j → γ j = false → β i = false

/-- The morphism of marked families. -/
def markedHom {m n : ℕ} (β : Fin m → Bool) (γ : Fin n → Bool) (f : Fin m → Option (Fin n))
    (h : KeepsMarks β γ f) :
    (show PresentableFamily.subcategory.{w, u}.Obj from ⟨m, fun i => markedMember (β i)⟩) ⟶
      (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, fun j => markedMember (γ j)⟩) :=
  familyHom _ _ f (fun j => markedOp (fun i : {i // f i = some j} => β i.1) (γ j))
    fun j => preservesColimitsSeparately_markedOp _ _ fun hj i => h i.1 j i.2 hj

/-- The operations of a marked morphism. -/
theorem operation_markedHom {m n : ℕ} (β : Fin m → Bool) (γ : Fin n → Bool)
    (f : Fin m → Option (Fin n)) (h : KeepsMarks β γ f) (j : Fin n) :
    CatFamily.operation (markedHom.{w, u} β γ f h).1 j =
      markedOp (fun i : {i // f i = some j} => β i.1) (γ j) :=
  CatFamily.operation_homMk
    (X := PresentableFamily.toCatFamily
      (show PresentableFamily.subcategory.{w, u}.Obj from ⟨m, fun i => markedMember (β i)⟩))
    (Y := PresentableFamily.toCatFamily
      (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, fun i => markedMember (γ i)⟩))
    f (fun j : Fin n => markedOp (fun i : {i // f i = some j} => β i.1) (γ j)) j

/-- Marked morphisms over the identity are identities. -/
theorem markedHom_id {n : ℕ} (β : Fin n → Bool) (h : KeepsMarks β β some) :
    markedHom.{w, u} β β some h = 𝟙 _ := by
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_)))
  apply (homEquiv' _ _).symm.injective
  refine ((homEquiv' _ _).symm_apply_apply _).trans
    (Eq.trans ?_ (CatFamily.operation_id (PresentableFamily.toCatFamily
      (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, fun i => markedMember (β i)⟩))
        j).symm)
  refine hom_ext_markedVal fun hj x => ?_
  refine (markedOp_val _ hj x).trans ⟨fun h => h ⟨j, rfl⟩, ?_⟩
  rintro h ⟨i, hi⟩
  obtain rfl : i = j := Option.some.inj hi
  exact h

/-- Marked morphisms compose. -/
theorem markedHom_comp {l m n : ℕ} (β : Fin l → Bool) (γ : Fin m → Bool) (δ : Fin n → Bool)
    (f : Fin l → Option (Fin m)) (g : Fin m → Option (Fin n)) (hf : KeepsMarks β γ f)
    (hg : KeepsMarks γ δ g) (hfg : KeepsMarks β δ (CatFamily.compIndex f g)) :
    markedHom.{w, u} β δ (CatFamily.compIndex f g) hfg =
      markedHom β γ f hf ≫ markedHom γ δ g hg := by
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun k => Subtype.ext ?_)))
  apply (homEquiv' _ _).symm.injective
  refine ((homEquiv' _ _).symm_apply_apply _).trans
    (Eq.trans ?_ (CatFamily.operation_comp (markedHom.{w, u} β γ f hf).1
      (markedHom.{w, u} γ δ g hg).1 k).symm)
  refine hom_ext_markedVal fun hk x => ?_
  change Fin n at k
  have hop' : CatFamily.operation (markedHom.{w, u} γ δ g hg).1 k =
      markedOp (fun i : {i // g i = some k} => γ i.1) (δ k) :=
    operation_markedHom γ δ g hg k
  refine (markedOp_val _ hk x).trans ?_
  rw [hop']
  refine Iff.trans ?_ (markedOp_val _ hk _).symm
  constructor
  · exact fun h p => (markedOp_val _ (hg p.1 k p.2 hk) _).2 fun q =>
      h ⟨q.1, Option.bind_eq_some_iff.2 ⟨p.1, q.2, p.2⟩⟩
  · intro h i
    obtain ⟨j, hj, hjk⟩ := Option.bind_eq_some_iff.1 i.2
    exact (markedOp_val _ (hg j k hjk hk) _).1 (h ⟨j, hjk⟩) ⟨i.1, hj⟩

/-- Unmarked morphisms are those of conjunctions. -/
theorem markedHom_heq {m n : ℕ} {β : Fin m → Bool} {γ : Fin n → Bool} (hβ : β = fun _ => false)
    (hγ : γ = fun _ => false) (f : Fin m → Option (Fin n)) (h : KeepsMarks β γ f) :
    HEq (markedHom.{w, u} β γ f h) (Conjunction.hom.{w, u} f) := by
  subst hβ hγ
  have e : (fun j : Fin n => markedOp.{w, u} (fun _ : {i // f i = some j} => false) false) =
      fun j => Conjunction.all := funext fun j => by
    refine Eq.trans ?_ (Category.id_comp _)
    exact congrArg₂ (· ≫ ·)
      (piSSet_hom_ext fun i => (piSSetLift_proj _ i).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)) (Category.comp_id _)
  refine heq_of_eq ?_
  unfold markedHom Conjunction.hom
  congr 1

/-- Over an inert map that keeps the marks a marked morphism is strictly coCartesian. -/
theorem isStrictlyCoCartesian_markedHom {m n : ℕ} (β : Fin m → Bool) (γ : Fin n → Bool)
    (f : Fin m → Option (Fin n))
    (hf : FinPtd.IsInert.{u + 1} (show FinPtd.of m ⟶ FinPtd.of n from f))
    (h : KeepsMarks β γ f) (hγ : ∀ i j, f i = some j → γ j = β i) :
    CoherentNerve.IsStrictlyCoCartesian Conjunction.index.{w, u} (markedHom β γ f h) := by
  choose s hs _ using fun j => hf j
  obtain rfl : γ = β ∘ s := funext fun j => hγ _ j (hs j)
  have e : markedHom.{w, u} β (β ∘ s) f h =
      inertProjection (fun i => markedMember (β i)) f hf s hs := by
    unfold markedHom inertProjection
    congr 1
    funext j
    refine hom_ext_markedVal fun hj x => (markedOp_val _ hj x).trans ⟨fun h => h ⟨s j, hs j⟩, ?_⟩
    rintro hx ⟨i, hi⟩
    obtain rfl : i = s j := (hf j).unique hi (hs j)
    exact hx
  exact e ▸ isStrictlyCoCartesian_inertProjection _ f hf s hs

/-- The chain of the single point. -/
abbrev onePoint : ComposableArrows FinPtd.{u + 1} 0 := ComposableArrows.mk₀ (FinPtd.of 1)

/-- The image of the point. -/
def mark (a : SemiInertOver onePoint.{u}) (j : Fin a.obj.right.card) : Bool :=
  decide (∃ i, a.obj.hom i = some j)

/-- A map of semi-inert maps out of the point commutes with them. -/
theorem hom_comp_right {a b : SemiInertOver onePoint.{u}} (g : a ⟶ b) (x : Fin 1) :
    b.obj.hom x = (a.obj.hom x).bind g.hom.right :=
  (show (onePoint.{u}.map g.hom.left x).bind b.obj.hom = (a.obj.hom x).bind g.hom.right from
    congrFun g.hom.w x)

/-- The marks are kept. -/
theorem keepsMarks_mark {a b : SemiInertOver onePoint.{u}} (g : a ⟶ b) :
    KeepsMarks (mark a) (mark b) g.hom.right := by
  intro i j hij hj
  refine Bool.eq_false_iff.2 fun hi => ?_
  obtain ⟨x, hx⟩ := of_decide_eq_true hi
  refine Bool.eq_false_iff.1 hj (decide_eq_true ⟨x, ?_⟩)
  rw [hom_comp_right g x, hx]
  exact hij

/-- The marked families, as a functor on semi-inert maps out of the point. -/
def markedFunctor : SemiInertOver onePoint.{u} ⥤ PresentableFamily.subcategory.{w, u}.Obj where
  obj a := ⟨a.obj.right.card, fun j => markedMember (mark a j)⟩
  map g := markedHom (mark _) (mark _) g.hom.right (keepsMarks_mark g)
  map_id a := markedHom_id (mark a) _
  map_comp g g' := markedHom_comp (mark _) (mark _) (mark _) g.hom.right g'.hom.right _ _ _

/-- Their map to the operad. -/
def markedTruthMap : nerve (SemiInertOver onePoint.{u}) ⟶ PrLTensor.{w, u} :=
  ({ app := fun d => ↾fun z =>
      (z : (nerve (SemiInertOver onePoint.{u})).obj d) ⋙ markedFunctor
     naturality := fun _ _ _ => rfl } :
    nerve (SemiInertOver onePoint.{u}) ⟶ nerve PresentableFamily.subcategory.{w, u}.Obj) ≫
      CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj

/-- On null maps it is the algebra of truth values. -/
theorem markedTruthMap_app_of_isNull {d : SimplexCategoryᵒᵖ}
    (z : (nerve (SemiInertOver onePoint.{u})).obj d)
    (h : ∀ t, IsNull ((z : ComposableArrows (SemiInertOver onePoint.{u}) d.unop.len).obj t)) :
    markedTruthMap.{w, u}.app d z =
      (algebraPart (SSet.const Conjunction.algebra.{w, u})).app d z := by
  change _ = ((target onePoint) ≫
    algebraSection PrLTensor.proj.{w, u} Conjunction.algebra.{w, u}).app d z
  rw [algebraSection, Conjunction.section_algebra]
  refine congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app d) ?_
  have hm : ∀ t, mark ((z : ComposableArrows (SemiInertOver onePoint.{u}) d.unop.len).obj t) =
      fun _ => false := fun t => funext fun j => decide_eq_false fun ⟨i, hi⟩ =>
    nomatch (h t i).symm.trans hi
  exact CategoryTheory.Functor.hext
    (fun t => congrArg (fun β : Fin _ → Bool =>
      (⟨_, fun j => markedMember (β j)⟩ : PresentableFamily.subcategory.{w, u}.Obj)) (hm t))
    fun k l f => markedHom_heq (hm k) (hm l) _ (keepsMarks_mark _)

/-- It preserves inert arrows. -/
theorem isInertPreserving_markedTruthMap :
    IsInertPreserving onePoint PrLTensor.proj markedTruthMap.{w, u} := by
  refine ⟨?_, fun a b g _ hg => ?_⟩
  · ext d z
    refine (Conjunction.proj_app d _).trans ?_
    exact
      (CoherentNerve.toNerveApp_ofOrderFunctor Conjunction.isConstantOnEdges_index _ _).trans rfl
  · have hγ : ∀ i j, g.hom.right i = some j → mark b j = mark a i := by
      intro i j hij
      cases hi : mark a i
      · refine Bool.eq_false_iff.2 fun hj => ?_
        obtain ⟨x, hx⟩ := of_decide_eq_true hj
        obtain ⟨i', hi', hij'⟩ := Option.bind_eq_some_iff.1 ((hom_comp_right g x).symm.trans hx)
        obtain rfl : i' = i := (hg j).unique hij' hij
        exact Bool.eq_false_iff.1 hi (decide_eq_true ⟨x, hi'⟩)
      · cases hj : mark b j
        · exact absurd (keepsMarks_mark g i j hij hj) (by simp [hi])
        · rfl
    have h := CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ Conjunction.index
      Conjunction.isConstantOnEdges_index PrLTensor.proj.{w, u} Conjunction.proj_app _
      (isStrictlyCoCartesian_markedHom (mark a) (mark b) g.hom.right hg (keepsMarks_mark g) hγ)
    have e' : markedTruthMap.{w, u}.app (op ⦋1⦌) (nerve.edgeMk g).edge =
        (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁
            (markedHom (mark a) (mark b) g.hom.right (keepsMarks_mark g))) :=
      congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact e'.symm ▸ h

/-- The module over the truth values whose category is a point. -/
def pointModule :
    (underlying (commutativeModulesOver.proj PrLTensor.proj.{w, u} Conjunction.algebra) :
      SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨CommutativeModuleSimplex.ofNerve (SSet.const Conjunction.algebra.{w, u}) markedTruthMap
      isInertPreserving_markedTruthMap fun _ z hz => markedTruthMap_app_of_isNull z hz,
      (vertex_mem_fibre_iff _ _ _).2 (yonedaEquiv_const _)⟩,
    (vertex_mem_fibre_iff _ _ _).2 (Equiv.apply_symm_apply _ _)⟩

end FurtherTheory
