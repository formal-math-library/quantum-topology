import Canon.Lemmas.InfinityCat.CommutativeModules.SinglePieces
import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveCone
import Canon.Lemmas.InfinityCat.KanExtension.Transitivity
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Cones on the pure maps under a labelled map

A map on the cone of the pure maps of a class under a labelled map is a colimit cone over an
inner fibration if its restrictions to discrete cones of inert arrows that partition the points
of their vertices are, and a diagram on these maps has a colimit cone if these have.  Indeed the
pieces are reflective among the pure maps, at a piece the single pieces give a colimit cone, and
among the single pieces the basic ones are reflective (compare Lurie, *Higher algebra*, proof of
Theorem 3.4.4.3).

## Main results

* `InfinityCat.LabelledSemiInert.isColimitOver_cone_of_partitions`
* `InfinityCat.LabelledSemiInert.exists_isColimitOver_cone_of_partitions`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat.KanExtension

namespace InfinityCat.LabelledSemiInert

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} n}

/-- A discrete cone in the opposite category whose arrows are inert and partition the points of
the vertex, each keeping a point. -/
structure IsPartitionCone {J : Type u} [Category.{0} J]
    (D : Join J (Fin 1) ⥤ (LabelledSemiInert σ)ᵒᵖ) : Prop where
  /-- The arrows are inert and keep the labels. -/
  isInertHom : ∀ j, IsInertHom (D.map (Join.edge j (0 : Fin 1))).unop
  /-- Each arrow keeps a point. -/
  exists_ne_none : ∀ j, ∃ z, (D.map (Join.edge j (0 : Fin 1))).unop.toHom.hom.right z ≠ none
  /-- Each point is kept by one arrow. -/
  existsUnique : ∀ z, ∃! j, (D.map (Join.edge j (0 : Fin 1))).unop.toHom.hom.right z ≠ none

/-- The pure maps of a class, in the opposite category. -/
def IsPureIn (I : LabelledSemiInert σ → Prop) (b : (LabelledSemiInert σ)ᵒᵖ) : Prop :=
  IsPure b.unop ∧ I b.unop

section Over

variable {I : LabelledSemiInert σ → Prop} {a p : LabelledSemiInert σ}

/-- An arrow under `a` as an object. -/
abbrev overMk (f : a ⟶ p) (hp : IsPure p) (hI : I p) : Below (IsPureIn I) (op a) :=
  CostructuredArrow.mk (S := ObjectProperty.ι (IsPureIn I))
    (Y := (⟨op p, hp, hI⟩ : ObjectProperty.FullSubcategory (IsPureIn I))) f.op

/-- The objects that are pieces. -/
def IsPieceOver (k : Below (IsPureIn I) (op a)) : Prop :=
  IsPiece k.hom.unop

/-- The objects that are single pieces. -/
def IsSingleOver (k : Below (IsPureIn I) (op a)) : Prop :=
  IsPieceOver k ∧ IsSingle k.left.obj.unop

/-- An arrow between objects is one of labelled maps under `a`. -/
theorem nonempty_hom_iff {k k' : Below (IsPureIn I) (op a)} :
    Nonempty (k ⟶ k') ↔
      ∃ t : k'.left.obj.unop ⟶ k.left.obj.unop, k'.hom.unop ≫ t = k.hom.unop :=
  ⟨fun ⟨φ⟩ ↦ ⟨φ.left.hom.unop, congrArg Quiver.Hom.unop (CostructuredArrow.w φ)⟩,
    fun ⟨t, ht⟩ ↦ ⟨CostructuredArrow.homMk (ObjectProperty.homMk t.op)
      (Quiver.Hom.unop_inj ht)⟩⟩

/-- There is at most one arrow to a piece. -/
theorem subsingleton_hom_pieceOver {k k' : Below (IsPureIn I) (op a)} (hk' : IsPieceOver k') :
    Subsingleton (k ⟶ k') :=
  ⟨fun φ ψ ↦ CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj
    (hk'.hom_ext (congrArg Quiver.Hom.unop
      ((CostructuredArrow.w φ).trans (CostructuredArrow.w ψ).symm)))))⟩

/-- Arrows to a class with at most one arrow from each object, the first of them last, reflect. -/
theorem isReflection_of_subsingleton {E : Type*} [Category E] {Z : E → Prop} {e z : E}
    (f : e ⟶ z) (hz : Z z) (hsub : ∀ {x z'}, Z z' → Subsingleton (x ⟶ z'))
    (hlast : ∀ z', Z z' → Nonempty (e ⟶ z') → Nonempty (z ⟶ z')) :
    Reflective.IsReflection Z f :=
  ⟨hz, fun {z'} hz' g ↦ by
    obtain ⟨m⟩ := hlast z' hz' ⟨g⟩
    exact ⟨m, (hsub hz').allEq _ _, fun _ _ ↦ (hsub hz').allEq _ _⟩⟩

variable (hlev : ∀ {p y : LabelledSemiInert σ}, SemiInertOver.lev p.base = SemiInertOver.lev y.base →
    (SemiInertOver.IsNull y.base → SemiInertOver.IsNull p.base) → I y → I p)
include hlev

/-- **The pieces are reflective.** -/
theorem hasReflections_isPieceOver :
    Reflective.HasReflections (IsPieceOver : Below (IsPureIn I) (op a) → Prop) := fun k _ ↦ by
  obtain ⟨p, f, t, hf, ht, hl, hN, hlast⟩ :=
    exists_piece_factor k.hom.unop k.left.property.1
  obtain ⟨φ⟩ : Nonempty (k ⟶ overMk f hf.isPure (hlev hl hN k.left.property.2)) :=
    nonempty_hom_iff.2 ⟨t, ht⟩
  refine ⟨_, φ, isReflection_of_subsingleton φ hf (fun h ↦ subsingleton_hom_pieceOver h)
    fun z' hz' hk ↦ ?_⟩
  obtain ⟨t', ht'⟩ := nonempty_hom_iff.1 hk
  exact nonempty_hom_iff.2 (hlast z'.hom.unop t' hz' ht')

variable (hnull : ∀ p : LabelledSemiInert σ, SemiInertOver.IsNull p.base → I p)
include hnull

/-- The basic pieces lie in the class. -/
theorem mem_basicObj (ha : I a) (c : BasicIndex a) : I (basicObj c) := by
  by_cases h : ∀ hN, c ≠ .image hN
  · exact hnull _ (isNull_basicObj h)
  obtain ⟨hN, hc⟩ := not_forall.1 h
  obtain rfl := not_not.1 hc
  exact hlev (y := a) rfl (fun h ↦ absurd h hN) ha

/-- The basic pieces as objects. -/
noncomputable def basicOver (ha : I a) (c : BasicIndex a) : Below (IsPureIn I) (op a) :=
  overMk (basicArrow c) (fun _ ↦ rfl) (mem_basicObj hlev hnull ha c)

omit hnull in
omit hlev in
/-- A surviving point survives in every piece through which the arrow factors. -/
theorem ne_none_of_comp {y : LabelledSemiInert σ} {f : a ⟶ p} {g : a ⟶ y} {t : p ⟶ y}
    (h : f ≫ t = g) {z : Fin a.base.obj.right.card} (hz : g.toHom.hom.right z ≠ none) :
    f.toHom.hom.right z ≠ none := fun hn ↦ hz (by
  rw [← h]
  change (f.toHom.hom.right z).bind t.toHom.hom.right = none
  rw [hn]
  rfl)

/-- There is an arrow between kept basic pieces only from each to itself. -/
theorem eq_of_hom_basicOver (ha : I a) {c c' : BasicIndex a} (hc : c.IsKept)
    (h : Nonempty (basicOver hlev hnull ha c ⟶ basicOver hlev hnull ha c')) : c = c' := by
  obtain ⟨t, ht⟩ := nonempty_hom_iff.1 h
  obtain ⟨z, hz⟩ := isKept_iff.1 hc
  exact (existsUnique_kept z).unique hz (ne_none_of_comp ht hz)

end Over

variable {I : LabelledSemiInert σ → Prop}
  (hlev : ∀ {p y : LabelledSemiInert σ}, SemiInertOver.lev p.base = SemiInertOver.lev y.base →
    (SemiInertOver.IsNull y.base → SemiInertOver.IsNull p.base) → I y → I p)
  (hnull : ∀ p : LabelledSemiInert σ, SemiInertOver.IsNull p.base → I p)

/-- The arrow of the cone at an object. -/
theorem cone_map_edge {Y : (LabelledSemiInert σ)ᵒᵖ → Prop} {b : (LabelledSemiInert σ)ᵒᵖ}
    (k : Below Y b) :
    (cone Y (ComposableArrows.mk₀ b)).map (Join.edge k (0 : Fin 1)) = k.hom :=
  Category.comp_id _

/-- The edges of a restricted cone. -/
theorem app_edge_of_mapPair {Z : SSet.{u}} {J J' : Type u} [Category.{0} J] [Category.{0} J']
    (e : J' ⥤ J) (F : nerve (Join J (Fin 1)) ⟶ Z) (F₀ : nerve (Join J' (Fin 1)) ⟶ Z)
    (h : nerveMap (Join.mapPair e (𝟭 (Fin 1))) ≫ F = F₀) (j : J') :
    F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge (e.obj j) (0 : Fin 1))) =
      F₀.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge j (0 : Fin 1))) := by
  rw [← h]
  exact congrArg (F.app _) (ComposableArrows.ext₁ rfl rfl rfl)

/-- The cone of a functor to the objects under `a`. -/
abbrev singlesCone {a : LabelledSemiInert σ} {J : Type u} [Category.{0} J]
    (E : J ⥤ Below (IsPureIn I) (op a)) : Join J (Fin 1) ⥤ (LabelledSemiInert σ)ᵒᵖ :=
  Join.mapPair E (𝟭 (Fin 1)) ⋙ cone (IsPureIn I) (ComposableArrows.mk₀ (op a))

include hlev hnull in
/-- The single pieces reduce to the basic ones, and those to the kept ones, which partition. -/
theorem exists_reduction_singles {a : LabelledSemiInert σ} (ha : I a) {J : Type u}
    [Category.{0} J] (E : J ⥤ Below (IsPureIn I) (op a)) [E.Full] [E.Faithful]
    (hinj : Function.Injective E.obj) (hmem : ∀ j, IsSingleOver (E.obj j))
    (hsurj : ∀ k, IsSingleOver k → ∃ j, E.obj j = k) :
    ∃ (P₁ : ObjectProperty J) (P₀ : P₁.FullSubcategory → Prop),
      Reflective.HasReflections P₁ ∧
      (∀ w, ¬ P₀ w → ∃ _ : IsDiscrete (Below P₀ ((ComposableArrows.mk₀ w).obj 0)),
        IsPartitionCone (cone P₀ (ComposableArrows.mk₀ w) ⋙ Join.inclLeft _ (Fin 1) ⋙
          Reflective.inclFull P₁ 0 ⋙ singlesCone E)) ∧
      (∀ c : BasicIndex a, c.IsKept →
        ∃ j : ObjectProperty.FullSubcategory P₀, E.obj j.obj.obj = basicOver hlev hnull ha c) ∧
      ∃ _ : IsDiscrete (ObjectProperty.FullSubcategory P₀),
        IsPartitionCone (JoinChains.part 0 P₀ ⋙ Reflective.inclFull P₁ 0 ⋙ singlesCone E) := by
  let B := basicOver hlev hnull ha
  let P₁ : ObjectProperty J := fun j ↦ ∃ c, E.obj j = B c
  have hsub : ∀ {x j : J}, P₁ j → Subsingleton (x ⟶ j) := fun {x j} _ ↦
    ⟨fun φ ψ ↦ E.map_injective ((subsingleton_hom_pieceOver (hmem j).1).allEq _ _)⟩
  have hsingle : ∀ c, IsSingleOver (B c) := fun c ↦
    ⟨isPiece_basicArrow c, isSingle_basicObj c⟩
  have hP₁ : Reflective.HasReflections P₁ := fun j _ ↦ by
    obtain ⟨c, hc, hlast⟩ := exists_last_basicArrow (hmem j).1 (hmem j).2
    obtain ⟨z, hz⟩ := hsurj _ (hsingle c)
    obtain ⟨φ⟩ : Nonempty (E.obj j ⟶ E.obj z) := hz ▸ nonempty_hom_iff.2 hc
    refine ⟨z, E.preimage φ, isReflection_of_subsingleton _ ⟨c, hz⟩ hsub fun z' hz' ⟨g⟩ ↦ ?_⟩
    obtain ⟨c', hc'⟩ := hz'
    obtain ⟨m⟩ : Nonempty (E.obj z ⟶ E.obj z') := by
      rw [hz, hc']
      exact nonempty_hom_iff.2 (hlast c' (nonempty_hom_iff.1 ⟨hc' ▸ E.map g⟩))
    exact ⟨E.preimage m⟩
  let P₀ : P₁.FullSubcategory → Prop := fun j ↦ ∃ c : BasicIndex a, c.IsKept ∧ E.obj j.obj = B c
  let Φ : Join P₁.FullSubcategory (Fin 1) ⥤ (LabelledSemiInert σ)ᵒᵖ :=
    Reflective.inclFull P₁ 0 ⋙ singlesCone E
  refine ⟨P₁, P₀, hP₁, fun w hw ↦ ?_, fun c hc ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := w.property
    obtain ⟨l, rfl⟩ : ∃ l, c = .zero l := by
      rcases c with z | h | l
      · exact absurd ⟨.point z, trivial, hc⟩ hw
      · exact absurd ⟨.image h, trivial, hc⟩ hw
      · exact ⟨l, rfl⟩
    have hempty : IsEmpty (Below P₀ ((ComposableArrows.mk₀ w).obj 0)) := ⟨fun k ↦ by
      obtain ⟨c', hc', e⟩ := k.left.property
      have h : Nonempty (B c' ⟶ B (.zero l)) := e ▸ hc ▸ ⟨E.map k.hom.hom⟩
      cases eq_of_hom_basicOver hlev hnull ha hc' h
      exact hc'⟩
    have : IsDiscrete (Below P₀ ((ComposableArrows.mk₀ w).obj 0)) :=
      { subsingleton := fun k ↦ isEmptyElim k
        eq_of_hom := fun {k} ↦ isEmptyElim k }
    refine ⟨this, fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j, fun z ↦ ?_⟩
    have key : ∀ k : Below (IsPureIn I) (op a), k = B (.zero l) →
        IsEmpty (Fin k.left.obj.unop.base.obj.right.card) := by
      rintro k rfl
      exact ⟨fun q ↦ by
        rcases (isPiece_basicArrow (.zero l)).exists_preimage q with ⟨i, hi⟩ | ⟨z, hz, hzq⟩
        · exact absurd (hi.symm.trans (isNull_basicObj (c := .zero l) (fun _ e ↦ by cases e) i))
            (by simp)
        · exact absurd (hzq.symm.trans ((basicArrow_eq_none_iff (.zero l) hz).2 id)) (by simp)⟩
    exact (key _ hc).elim z
  · obtain ⟨j, hj⟩ := hsurj _ (hsingle c)
    exact ⟨⟨⟨j, c, hj⟩, c, hc, hj⟩, hj⟩
  · let Ψ := JoinChains.part 0 P₀ ⋙ Φ
    have hedge : ∀ j, (Ψ.map (Join.edge j (0 : Fin 1))).unop = (E.obj j.obj.obj).hom.unop :=
      fun j ↦ congrArg Quiver.Hom.unop (cone_map_edge (E.obj j.obj.obj))
    have heq : ∀ {j j' : ObjectProperty.FullSubcategory P₀} {c c' : BasicIndex a},
        E.obj j.obj.obj = B c → E.obj j'.obj.obj = B c' → c = c' → j = j' :=
      fun e e' h ↦ ObjectProperty.FullSubcategory.ext
        (ObjectProperty.FullSubcategory.ext (hinj (e.trans ((congrArg B h).trans e'.symm))))
    have : IsDiscrete (ObjectProperty.FullSubcategory P₀) :=
      { subsingleton := fun j j' ↦ ⟨fun φ ψ ↦ ObjectProperty.hom_ext _
          (ObjectProperty.hom_ext _ ((hsub j'.obj.property).allEq _ _))⟩
        eq_of_hom := fun {j j'} φ ↦ by
          obtain ⟨c, hc, e⟩ := j.property
          obtain ⟨c', -, e'⟩ := j'.property
          have h : Nonempty (E.obj j.obj.obj ⟶ E.obj j'.obj.obj) := ⟨E.map φ.hom.hom⟩
          rw [e, e'] at h
          exact heq e e' (eq_of_hom_basicOver hlev hnull ha hc h) }
    have hedge' : ∀ (j : ObjectProperty.FullSubcategory P₀) (c : BasicIndex a),
        E.obj j.obj.obj = B c → IsInertHom (Ψ.map (Join.edge j (0 : Fin 1))).unop ∧
          ∀ z, (Ψ.map (Join.edge j (0 : Fin 1))).unop.toHom.hom.right z = none ↔
            (basicArrow c).toHom.hom.right z = none := fun j c e ↦ by
      refine (hedge j).symm ▸ ?_
      have key : ∀ k, k = B c → IsInertHom k.hom.unop ∧
          ∀ z, k.hom.unop.toHom.hom.right z = none ↔ (basicArrow c).toHom.hom.right z = none := by
        rintro k rfl
        exact ⟨isInertHom_basicArrow c, fun _ ↦ Iff.rfl⟩
      exact key _ e
    refine ⟨this, fun j ↦ ?_, fun j ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨c, -, e⟩ := j.property
      exact (hedge' j c e).1
    · obtain ⟨c, hc, e⟩ := j.property
      obtain ⟨z, hz⟩ := isKept_iff.1 hc
      exact ⟨z, fun h ↦ hz (((hedge' j c e).2 z).1 h)⟩
    · obtain ⟨c, hc, huniq⟩ := existsUnique_kept z
      obtain ⟨j, hj⟩ := hsurj _ (hsingle c)
      have hk : c.IsKept := isKept_iff.2 ⟨z, hc⟩
      refine ⟨⟨⟨j, c, hj⟩, c, hk, hj⟩, fun h ↦ hc (((hedge' _ c hj).2 z).1 h), fun j' hj' ↦ ?_⟩
      obtain ⟨c', -, e'⟩ := j'.property
      exact heq e' hj (huniq c' fun h ↦ hj' (((hedge' j' c' e').2 z).2 h))

variable {X S : SSet.{u}} {p : X ⟶ S} [InnerFibration p]

include hlev hnull in
/-- The cone on the single pieces is a colimit cone if the partition cones are. -/
theorem isColimitOver_singles {a : LabelledSemiInert σ} (ha : I a) {J : Type u}
    [Category.{0} J] (E : J ⥤ Below (IsPureIn I) (op a)) [E.Full] [E.Faithful]
    (hinj : Function.Injective E.obj) (hmem : ∀ j, IsSingleOver (E.obj j))
    (hsurj : ∀ k, IsSingleOver k → ∃ j, E.obj j = k) (F : nerve (Join J (Fin 1)) ⟶ X)
    (hF : ∀ {J' : Type u} [Category.{0} J'] [IsDiscrete J'] (e : Join J' (Fin 1) ⥤ Join J (Fin 1)),
      IsPartitionCone (e ⋙ singlesCone E) → NerveCone.IsColimitOver p (nerveMap e ≫ F)) :
    NerveCone.IsColimitOver p F := by
  obtain ⟨P₁, P₀, hP₁, hw, -, _, hkept⟩ := exists_reduction_singles hlev hnull ha E hinj hmem hsurj
  refine Reflective.isColimitOver_of_restrict hP₁ (isColimitOver_of_restriction (P := P₀) _
    (fun w h ↦ ?_) (hF (JoinChains.part 0 P₀ ⋙ Reflective.inclFull P₁ 0) hkept))
  obtain ⟨_, hD⟩ := hw w h
  exact hF (cone P₀ (ComposableArrows.mk₀ w) ⋙ Join.inclLeft _ (Fin 1) ⋙
    Reflective.inclFull P₁ 0) hD

include hlev hnull in
/-- A diagram on the single pieces has a colimit cone if the partitions have. -/
theorem exists_isColimitOver_singles {a : LabelledSemiInert σ} (ha : I a) {J : Type u}
    [Category.{0} J] (E : J ⥤ Below (IsPureIn I) (op a)) [E.Full] [E.Faithful]
    (hinj : Function.Injective E.obj) (hmem : ∀ j, IsSingleOver (E.obj j))
    (hsurj : ∀ k, IsSingleOver k → ∃ j, E.obj j = k) (D : nerve J ⟶ X)
    (w : nerve (Join J (Fin 1)) ⟶ S) (hD : D ≫ p = nerveMap (Join.inclLeft J (Fin 1)) ≫ w)
    (hleft : ∀ {J' : Type u} [Category.{0} J'] [IsDiscrete J'] (e : Join J' (Fin 1) ⥤ J),
      IsPartitionCone (e ⋙ Join.inclLeft J (Fin 1) ⋙ singlesCone E) →
        NerveCone.IsColimitOver p (nerveMap e ≫ D))
    (Good : X _⦋1⦌ → Prop)
    (hex : ∀ {J' : Type u} [Category.{0} J'] [IsDiscrete J'] (e : J' ⥤ J),
      IsPartitionCone (Join.mapPair e (𝟭 (Fin 1)) ⋙ singlesCone E) →
        ∃ F : nerve (Join J' (Fin 1)) ⟶ X,
          nerveMap (Join.inclLeft J' (Fin 1)) ≫ F = nerveMap e ≫ D ∧
            F ≫ p = nerveMap (Join.mapPair e (𝟭 (Fin 1))) ≫ w ∧ NerveCone.IsColimitOver p F ∧
            ∀ j, Good (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge j (0 : Fin 1))))) :
    ∃ F : nerve (Join J (Fin 1)) ⟶ X, nerveMap (Join.inclLeft J (Fin 1)) ≫ F = D ∧
      F ≫ p = w ∧ NerveCone.IsColimitOver p F ∧
      ∀ j (c : BasicIndex a), c.IsKept → E.obj j = basicOver hlev hnull ha c →
        Good (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge j (0 : Fin 1)))) := by
  obtain ⟨P₁, P₀, hP₁, hw, hbasic, _, hkept⟩ := exists_reduction_singles hlev hnull ha E hinj hmem hsurj
  let ι₀ : ObjectProperty.FullSubcategory P₀ ⥤ J := ObjectProperty.ι P₀ ⋙ P₁.ι
  have hmap : JoinChains.part 0 P₀ ⋙ Reflective.inclFull P₁ 0 =
      Join.mapPair ι₀ (𝟭 (Fin 1)) :=
    (JoinChains.mapPair_comp _ _ _ _).trans (congrArg (Join.mapPair ι₀) (Functor.id_comp _))
  obtain ⟨F₀, hF₀D, hF₀w, hF₀, hgood⟩ := hex ι₀ (by rwa [← hmap, Functor.assoc])
  rw [← hmap] at hF₀w
  have hleft₁ : Join.inclLeft P₁.FullSubcategory (Fin 1) ⋙ Reflective.inclFull P₁ 0 =
      P₁.ι ⋙ Join.inclLeft J (Fin 1) := JoinChains.inclLeft_comp_mapPair _ _
  obtain ⟨F₁, hF₁D, hF₁₀, hF₁w, hF₁⟩ := exists_cone_extension (P := P₀) (q := p)
    (nerveMap P₁.ι ≫ D) F₀ (nerveMap (Reflective.inclFull P₁ 0) ≫ w) hF₀D (by
      rw [Category.assoc, hD]
      exact congrArg (fun Φ ↦ nerveMap Φ ≫ w) hleft₁.symm) hF₀w fun b hb ↦ by
    obtain ⟨_, hp⟩ := hw b hb
    refine hleft (cone P₀ (ComposableArrows.mk₀ b) ⋙ P₁.ι) ?_
    rw [Functor.assoc, ← Functor.assoc P₁.ι, ← hleft₁]
    exact hp
  obtain ⟨F, hFF₁, hFD, hFw, hF⟩ := Reflective.exists_isColimitOver_extension hP₁ F₁ D w hF₁w hD
    hF₁D.symm (hF₁ hF₀)
  refine ⟨F, hFD, hFw, hF, fun j c hc hj ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := hbasic c hc
  obtain rfl := hinj (hj₀.trans hj.symm)
  have e := congrArg Good (app_edge_of_mapPair ι₀ F F₀ (by
    rw [← hmap, ← hF₁₀, ← hFF₁]
    rfl) j₀)
  exact e.mpr (hgood j₀)

/-- The single pieces under a piece, as pieces under it. -/
def underPiece {a : LabelledSemiInert σ}
    (w : ObjectProperty.FullSubcategory (IsPieceOver (I := I) (a := a))) :
    Below (fun k ↦ IsSingle k.obj.left.obj.unop) w ⥤ Below (IsPureIn I) w.obj.left.obj where
  obj s := CostructuredArrow.mk (Y := s.left.obj.obj.left) s.hom.hom.left.hom
  map φ := CostructuredArrow.homMk φ.left.hom.hom.left
    (congrArg (fun ψ ↦ ψ.hom.left.hom) (CostructuredArrow.w φ))

/-- The cone under a piece, inside the cone under `a`. -/
theorem singlesCone_underPiece {a : LabelledSemiInert σ}
    (w : ObjectProperty.FullSubcategory (IsPieceOver (I := I) (a := a))) :
    singlesCone (a := w.obj.left.obj.unop) (underPiece w) =
      cone (fun k ↦ IsSingle k.obj.left.obj.unop) (ComposableArrows.mk₀ w) ⋙
        ObjectProperty.ι _ ⋙ Join.inclLeft _ (Fin 1) ⋙
          cone (IsPureIn I) (ComposableArrows.mk₀ (op a)) := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y φ ↦ ?_
  · cases x <;> rfl
  · cases φ <;> rfl

include hlev hnull in
/-- At a piece the single pieces under it form a colimit cone if the partition cones do. -/
theorem isColimitOver_underPiece {a : LabelledSemiInert σ}
    (w : ObjectProperty.FullSubcategory (IsPieceOver (I := I) (a := a)))
    (D : nerve (Below (IsPureIn I) (op a)) ⟶ X)
    (hD : ∀ {J' : Type u} [Category.{0} J'] [IsDiscrete J']
        (e : Join J' (Fin 1) ⥤ Below (IsPureIn I) (op a)),
      IsPartitionCone (e ⋙ Join.inclLeft _ (Fin 1) ⋙
          cone (IsPureIn I) (ComposableArrows.mk₀ (op a))) →
        NerveCone.IsColimitOver p (nerveMap e ≫ D)) :
    NerveCone.IsColimitOver p
      (nerveMap (cone (fun k ↦ IsSingle k.obj.left.obj.unop) (ComposableArrows.mk₀ w)) ≫
        nerveMap (ObjectProperty.ι _) ≫ D) := by
  let K₁ := ObjectProperty.FullSubcategory (IsPieceOver (I := I) (a := a))
  let P₂ : K₁ → Prop := fun k ↦ IsSingle k.obj.left.obj.unop
  have hfull : (underPiece w).Full := ⟨fun {s s'} ψ ↦ by
    have hψ : ψ.left.hom ≫ s'.hom.hom.left.hom = s.hom.hom.left.hom := CostructuredArrow.w ψ
    have hs : ∀ r : Below P₂ w, r.hom.hom.left.hom ≫ w.obj.hom = r.left.obj.obj.hom :=
      fun r ↦ CostructuredArrow.w r.hom.hom
    refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk (ObjectProperty.homMk
      (CostructuredArrow.homMk ψ.left ?_))) ?_, CostructuredArrow.hom_ext _ _ rfl⟩
    · change ψ.left.hom ≫ s'.left.obj.obj.hom = s.left.obj.obj.hom
      exact ((congrArg (ψ.left.hom ≫ ·) (hs s')).symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ w.obj.hom) hψ).trans (hs s))))
    · exact ObjectProperty.hom_ext _ ((subsingleton_hom_pieceOver w.property).allEq _ _)⟩
  have hfaith : (underPiece w).Faithful := ⟨fun {s s' φ φ'} h ↦
    CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      (CostructuredArrow.hom_ext _ _ (congrArg (fun ψ ↦ ψ.left) h))))⟩
  refine isColimitOver_singles hlev hnull (a := w.obj.left.obj.unop) w.obj.left.property.2
    (underPiece w) (fun s s' h ↦ ?_) (fun s ↦ ?_) (fun k hk ↦ ?_) _ fun e he ↦
      hD (e ⋙ cone P₂ (ComposableArrows.mk₀ w) ⋙ ObjectProperty.ι _) ?_
  · obtain ⟨⟨⟨k, hk⟩, hks⟩, φ, rfl⟩ := s.mk_surjective
    obtain ⟨⟨⟨k', hk'⟩, hks'⟩, φ', rfl⟩ := s'.mk_surjective
    obtain ⟨y, g, rfl⟩ := k.mk_surjective
    obtain ⟨y', g', rfl⟩ := k'.mk_surjective
    obtain rfl : y = y' := congrArg (fun e ↦ e.left) h
    have e : φ.hom.left.hom = φ'.hom.left.hom :=
      eq_of_heq (congr_arg_heq (fun e ↦ e.hom) h)
    obtain rfl : g = g' := by
      rw [show g = _ from (CostructuredArrow.w φ.hom).symm,
        show g' = _ from (CostructuredArrow.w φ'.hom).symm]
      exact congrArg (· ≫ w.obj.hom) e
    obtain rfl : φ = φ' :=
      ObjectProperty.hom_ext _ ((subsingleton_hom_pieceOver w.property).allEq _ _)
    rfl
  · have hw := CostructuredArrow.w s.hom.hom
    refine ⟨(w.property.comp_iff s.hom.hom.left.hom.unop).1 ?_, s.left.property⟩
    have := s.left.obj.property
    change IsPiece s.left.obj.obj.hom.unop at this
    exact (congrArg (fun g ↦ IsPiece g.unop) hw).mpr this
  · obtain ⟨hk₁, hk₂⟩ := hk
    obtain ⟨y, g, rfl⟩ := k.mk_surjective
    let k' : K₁ := ⟨CostructuredArrow.mk (g ≫ w.obj.hom), (w.property.comp_iff g.unop).2 hk₁⟩
    exact ⟨CostructuredArrow.mk (Y := (⟨k', hk₂⟩ : ObjectProperty.FullSubcategory P₂))
      (ObjectProperty.homMk (CostructuredArrow.homMk (ObjectProperty.homMk g) rfl)), rfl⟩
  · rwa [singlesCone_underPiece w] at he

include hlev hnull in
/-- **The cone of the pure maps of the class under a labelled map is a colimit cone if the
partition cones are.** -/
theorem isColimitOver_cone_of_partitions {a : LabelledSemiInert σ} (ha : I a)
    (F : nerve (Join (Below (IsPureIn I) (op a)) (Fin 1)) ⟶ X)
    (hF : ∀ {J : Type u} [Category.{0} J] [IsDiscrete J]
        (e : Join J (Fin 1) ⥤ Join (Below (IsPureIn I) (op a)) (Fin 1)),
      IsPartitionCone (e ⋙ cone (IsPureIn I) (ComposableArrows.mk₀ (op a))) →
        NerveCone.IsColimitOver p (nerveMap e ≫ F)) :
    NerveCone.IsColimitOver p F := by
  refine Reflective.isColimitOver_of_restrict (hasReflections_isPieceOver hlev) ?_
  refine isColimitOver_of_restriction
    (P := fun k ↦ IsSingle k.obj.left.obj.unop) _ (fun w _ ↦ ?_) ?_
  · exact isColimitOver_underPiece hlev hnull w (nerveMap (Join.inclLeft _ (Fin 1)) ≫ F)
      fun e he ↦ hF (e ⋙ Join.inclLeft _ (Fin 1)) he
  · exact isColimitOver_singles hlev hnull ha (ObjectProperty.ι _ ⋙ ObjectProperty.ι _)
      (fun j j' h ↦ ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext h))
      (fun j ↦ ⟨j.obj.property, j.property⟩) (fun k hk ↦ ⟨⟨⟨k, hk.1⟩, hk.2⟩, rfl⟩) _
      fun e he ↦ hF (e ⋙ JoinChains.part 0 _ ⋙ Reflective.inclFull _ 0) (Eq.mp
        (congrArg (fun Φ ↦ IsPartitionCone
            (e ⋙ Φ ⋙ cone (IsPureIn I) (ComposableArrows.mk₀ (op a))))
          ((JoinChains.mapPair_comp _ _ _ _).trans
            (congrArg (Join.mapPair _) (Functor.id_comp _))).symm) he)

include hlev hnull in
/-- **A diagram on the pure maps of the class under a labelled map has a colimit cone if the
partitions have.** -/
theorem exists_isColimitOver_cone_of_partitions {a : LabelledSemiInert σ} (ha : I a)
    (D : nerve (Below (IsPureIn I) (op a)) ⟶ X)
    (w : nerve (Join (Below (IsPureIn I) (op a)) (Fin 1)) ⟶ S)
    (hD : D ≫ p = nerveMap (Join.inclLeft _ (Fin 1)) ≫ w)
    (hleft : ∀ {J : Type u} [Category.{0} J] [IsDiscrete J]
        (e : Join J (Fin 1) ⥤ Below (IsPureIn I) (op a)),
      IsPartitionCone (e ⋙ Join.inclLeft _ (Fin 1) ⋙
          cone (IsPureIn I) (ComposableArrows.mk₀ (op a))) →
        NerveCone.IsColimitOver p (nerveMap e ≫ D))
    (Good : X _⦋1⦌ → Prop)
    (hex : ∀ {J : Type u} [Category.{0} J] [IsDiscrete J] (e : J ⥤ Below (IsPureIn I) (op a)),
      IsPartitionCone (singlesCone e) →
        ∃ F : nerve (Join J (Fin 1)) ⟶ X,
          nerveMap (Join.inclLeft J (Fin 1)) ≫ F = nerveMap e ≫ D ∧
            F ≫ p = nerveMap (Join.mapPair e (𝟭 (Fin 1))) ≫ w ∧ NerveCone.IsColimitOver p F ∧
            ∀ j, Good (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge j (0 : Fin 1))))) :
    ∃ F : nerve (Join (Below (IsPureIn I) (op a)) (Fin 1)) ⟶ X,
      nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = D ∧ F ≫ p = w ∧ NerveCone.IsColimitOver p F ∧
      ∀ c : BasicIndex a, c.IsKept → Good (F.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Join.edge (basicOver hlev hnull ha c) (0 : Fin 1)))) := by
  let P : ObjectProperty (Below (IsPureIn I) (op a)) := IsPieceOver
  let P₂ : P.FullSubcategory → Prop := fun k ↦ IsSingle k.obj.left.obj.unop
  let ι₂ : ObjectProperty.FullSubcategory P₂ ⥤ Below (IsPureIn I) (op a) :=
    ObjectProperty.ι P₂ ⋙ P.ι
  have hmap : JoinChains.part 0 P₂ ⋙ Reflective.inclFull P 0 =
      Join.mapPair ι₂ (𝟭 (Fin 1)) :=
    (JoinChains.mapPair_comp _ _ _ _).trans (congrArg (Join.mapPair ι₂) (Functor.id_comp _))
  have hinc : Join.inclLeft _ (Fin 1) ⋙ Join.mapPair ι₂ (𝟭 (Fin 1)) =
      ι₂ ⋙ Join.inclLeft _ (Fin 1) := JoinChains.inclLeft_comp_mapPair _ _
  obtain ⟨F₂, hF₂D, hF₂w, hF₂, hgood⟩ := exists_isColimitOver_singles hlev hnull ha ι₂
    (fun j j' h ↦ ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext h))
    (fun j ↦ ⟨j.obj.property, j.property⟩) (fun k hk ↦ ⟨⟨⟨k, hk.1⟩, hk.2⟩, rfl⟩)
    (nerveMap ι₂ ≫ D) (nerveMap (Join.mapPair ι₂ (𝟭 (Fin 1))) ≫ w)
    (by rw [Category.assoc, hD]; exact congrArg (fun Φ ↦ nerveMap Φ ≫ w) hinc.symm)
    (fun e he ↦ hleft (e ⋙ ι₂) (Eq.mp (congrArg (fun Φ ↦ IsPartitionCone
      (e ⋙ Φ ⋙ cone (IsPureIn I) (ComposableArrows.mk₀ (op a)))) hinc) he))
    Good fun e he ↦ by
      have hc : Join.mapPair e (𝟭 (Fin 1)) ⋙ Join.mapPair ι₂ (𝟭 (Fin 1)) =
          Join.mapPair (e ⋙ ι₂) (𝟭 (Fin 1)) :=
        (JoinChains.mapPair_comp _ _ _ _).trans (congrArg (Join.mapPair _) (Functor.id_comp _))
      obtain ⟨F, hFD, hFw, hF, hFg⟩ := hex (e ⋙ ι₂) (Eq.mp (congrArg (fun Φ ↦ IsPartitionCone
        (Φ ⋙ cone (IsPureIn I) (ComposableArrows.mk₀ (op a)))) hc) he)
      exact ⟨F, hFD, hFw.trans (congrArg (fun Φ ↦ nerveMap Φ ≫ w) hc.symm), hF, hFg⟩
  rw [← hmap] at hF₂w
  obtain ⟨F₁, hF₁D, hF₁₂, hF₁w, hF₁⟩ := exists_cone_extension (P := P₂) (q := p)
    (nerveMap P.ι ≫ D) F₂ (nerveMap (Reflective.inclFull P 0) ≫ w) hF₂D (by
      rw [Category.assoc, hD]
      exact congrArg (fun Φ ↦ nerveMap Φ ≫ w)
        (JoinChains.inclLeft_comp_mapPair P.ι (𝟭 (Fin 1))).symm)
    hF₂w fun b _ ↦ isColimitOver_underPiece hlev hnull b D hleft
  obtain ⟨F, hFF₁, hFD, hFw, hF⟩ := Reflective.exists_isColimitOver_extension
    (hasReflections_isPieceOver hlev) F₁ D w hF₁w hD hF₁D.symm (hF₁ hF₂)
  refine ⟨F, hFD, hFw, hF, fun c hc ↦ ?_⟩
  let j : ObjectProperty.FullSubcategory P₂ :=
    ⟨⟨basicOver hlev hnull ha c, isPiece_basicArrow c⟩, isSingle_basicObj c⟩
  have e := congrArg Good (app_edge_of_mapPair ι₂ F F₂ (by
    rw [← hmap, ← hF₁₂, ← hFF₁]
    rfl) j)
  exact e.mpr (hgood j c hc rfl)

end InfinityCat.LabelledSemiInert
