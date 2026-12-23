/-
Groupoid objects in spaces are effective: values at finite sets that glue are the families of
elements of a completion with lifts of their points.
-/
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Gluing
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.ProductLifts

/-!
# Groupoid objects in spaces are effective

Let `A` be a functor from finite sets with all maps to simplicial sets whose values at sets with one
common element glue up to homotopy, `B` and `W` Kan complexes that stand for `A {0}` and the
realisation of `A`. Then `A S` stands for the maps from the families of elements of `S` to `W` with
lifts to `B` of the values at the constant families. This is proved by adding one element to `S`:
both sides become the homotopy fibre product with `B` over `W`.

## Main results

* `FurtherProofs.FiniteSets.isWeakEquivalence_toLifts`: the theorem.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismSingularities.Pullback FurtherProofs.SimplicialSpaces
open CobordismProgram.Bisimplicial (diag vertexToDiag)

namespace FurtherProofs.FiniteSets

/-! ### Families of elements -/

/-- A map of sets on the families. -/
def codiscreteMap {S T : FiniteSets} (f : S ⟶ T) : codiscrete.{u} S ⟶ codiscrete T where
  app _ := ↾fun t => ⟨t.down ≫ f⟩
  naturality _ _ _ := rfl

/-- Two maps to the families of elements have the same homotopy class. -/
theorem mk_eq_codiscrete {X : SSet.{u}} {S : FiniteSets} (f g : X ⟶ codiscrete.{u} S) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  refine HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk
    { app := fun m => ↾fun z => ⟨fun i => if SSet.stdSimplex.asOrderHom z.2 i = 0
        then (f.app m z.1).down i else (g.app m z.1).down i⟩
      naturality := fun m m' θ => by
        ext ⟨x, t⟩
        refine ULift.ext _ _ (funext fun i => ?_)
        have hf := congrArg ULift.down (NatTrans.naturality_apply f θ x)
        have hg := congrArg ULift.down (NatTrans.naturality_apply g θ x)
        change (if _ then (f.app m' (X.map θ x)).down i else (g.app m' (X.map θ x)).down i) = _
        rw [hf, hg]
        rfl } ?_ ?_)
  · ext m x
    exact ULift.ext _ _ (funext fun i => if_pos (t := (f.app m x).down i)
      (e := (g.app m x).down i)
      (show SSet.stdSimplex.asOrderHom ((SSet.ι₀.app m x).2) i = 0 from rfl))
  · ext m x
    exact ULift.ext _ _ (funext fun i => if_neg (t := (f.app m x).down i)
      (e := (g.app m x).down i)
      (show ¬SSet.stdSimplex.asOrderHom ((SSet.ι₁.app m x).2) i = 0 from
        show ¬(1 : Fin 2) = 0 by decide))

/-- All maps between families of elements are weak homotopy equivalences. -/
theorem isWeakEquivalence_codiscreteMap {S T : FiniteSets} (f : S ⟶ T) :
    IsWeakEquivalence (codiscreteMap.{u} f) :=
  isWeakEquivalence_of_homotopyInverse _ (codiscreteMap (toZero T ≫ point 0))
    (mk_eq_codiscrete _ _) (mk_eq_codiscrete _ _)

instance {S T : FiniteSets} : Mono (codiscreteMap.{u} (second S T)) := by
  have e : codiscreteMap.{u} (second S T) ≫ codiscreteMap (desc (toZero S ≫ point 0) (𝟙 T)) =
      𝟙 _ := by
    ext m t
    exact ULift.ext _ _ (funext fun i => desc_second _ _ (t.down i))
  exact mono_of_mono_fac e

instance (S : FiniteSets) : Mono (constants.{u} S) := by
  have : ∀ m, Mono ((constants.{u} S).app m) := fun m => (mono_iff_injective _).2 fun s t h =>
    ULift.ext _ _ (congrFun (congrArg ULift.down h) 0)
  exact NatTrans.mono_of_mono_app _

/-! ### Maps from a point -/

/-- A simplex as a map from the point. -/
noncomputable def toMap (X : SSet.{u}) : X ⟶ (ihom (points.{u} ⟨0⟩)).obj X :=
  MonoidalClosed.curry (snd (points ⟨0⟩) X)

/-- The map to the point. -/
def toPoint (X : SSet.{u}) : X ⟶ points.{u} ⟨0⟩ where
  app _ := ↾fun _ => ⟨0⟩
  naturality _ _ _ := rfl

/-- There is one map to the point. -/
theorem toPoint_hom_ext {X : SSet.{u}} (f g : X ⟶ points.{u} ⟨0⟩) : f = g := by
  ext m x
  exact ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)

/-- Simplices are maps from the point. -/
theorem isWeakEquivalence_toMap (X : SSet.{u}) : IsWeakEquivalence (toMap X) := by
  let l (Y : SSet.{u}) : Y ⟶ points.{u} ⟨0⟩ ⊗ Y := CartesianMonoidalCategory.lift (toPoint Y) (𝟙 Y)
  refine isWeakEquivalence_of_homotopyInverse _ (l _ ≫ (ihom.ev (points ⟨0⟩)).app X)
    (congrArg HomotopyClass.mk ?_) (congrArg HomotopyClass.mk ?_)
  · have h : toMap X ≫ l _ = l X ≫ points ⟨0⟩ ◁ toMap X := rfl
    rw [reassoc_of% h, toMap, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      CartesianMonoidalCategory.lift_snd]
  · refine MonoidalClosed.uncurry_injective ?_
    have h : snd (points.{u} ⟨0⟩) ((ihom (points.{u} ⟨0⟩)).obj X) ≫ l _ = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (toPoint_hom_ext _ _) rfl
    rw [MonoidalClosed.uncurry_natural_left, toMap, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
      reassoc_of% h, MonoidalClosed.uncurry_id_eq_ev]

/-! ### Families of elements of a point and a set -/

/-- A point of `m` and the elements of `S`. -/
def selectAt {m : FiniteSets} (S : FiniteSets) (i : Fin (m.last + 1)) :
    (⟨0⟩ : FiniteSets).join S ⟶ m.join S :=
  desc (S := ⟨0⟩) (point (first m S i)) (second m S)

/-- Selected elements move with the index. -/
theorem selectAt_comp_extend {m m' : FiniteSets} (S : FiniteSets) (θ : m ⟶ m')
    (i : Fin (m.last + 1)) : selectAt S i ≫ extend S θ = selectAt S (θ i) := by
  rw [selectAt, desc_comp, second_comp_extend]
  exact congrArg (fun f => desc f _) (funext fun _ => extend_first θ i)

/-- A family of elements of the disjoint union of a point and `S` selects elements of the disjoint
union of the index and `S`. -/
def select {S m : FiniteSets} (t : m ⟶ (⟨0⟩ : FiniteSets).join S) : m ⟶ m.join S :=
  fun i => selectAt S i (t i)

variable (A : FiniteSetsᵒᵖ ⥤ SSet.{u})

/-- The values of a simplex over a disjoint union at the selected elements. -/
def selectedValue (S : FiniteSets) : codiscrete.{u} ((⟨0⟩ : FiniteSets).join S) ⊗
    diag.obj ((joinFunctor S).op ⋙ A) ⟶ realisation A where
  app m := ↾fun x => (A.map (select (m := ofSimplex.obj m.unop) x.1.down).op).app m x.2
  naturality m m' θ := by
    ext ⟨⟨t⟩, x⟩
    refine (NatTrans.naturality_apply (A.map _) θ _).trans (congrArg ((A.obj _).map θ) ?_)
    refine (map_map_apply A _ (extend S (ofSimplex.map θ.unop)) m x).trans
      (.trans ?_ (map_map_apply A _ _ m x).symm)
    refine congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x) (funext fun i => ?_)
    exact congrFun (selectAt_comp_extend S (ofSimplex.map θ.unop) i) _

/-- The selected elements of `S` are those of `S`. -/
theorem codiscreteMap_comp_selectedValue (S : FiniteSets) :
    codiscreteMap (second ⟨0⟩ S) ▷ _ ≫ selectedValue A S =
      codiscrete.{u} S ◁ restrictSecond A S ≫ familyValue A S := by
  ext m ⟨⟨t⟩, x⟩
  refine .trans ?_ (map_map_apply A _ _ m x).symm
  exact congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x)
    (funext fun i => desc_second (S := ⟨0⟩) _ _ (t i))

/-! ### Effectivity -/

/-- The fibre product with a Kan fibration that is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isPullback {P X Y Z : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [Fibration g] (h : IsPullback a b f g) (hg : IsWeakEquivalence g) : IsWeakEquivalence a :=
  ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ hg).1
    ((isHomotopyPullback_flip_iff _ _ _ _).1
      (isHomotopyPullback_of_isPullback_of_fibration_left h.flip))).2

variable {A} {B W : SSet.{u}} {v : A.obj (op ⟨0⟩) ⟶ B} {j : realisation A ⟶ W} {Br : B ⟶ W}
  [SSet.KanComplex B] [SSet.KanComplex W]

/-- The theorem for `S` gives the theorem for `S` with one more element. -/
theorem isWeakEquivalence_toLifts_join (hA : GluesUpToHomotopy A) (hv : IsWeakEquivalence v)
    (hj : IsWeakEquivalence j) (h : v ≫ Br = ofPoint A ≫ j) (S : FiniteSets)
    (ih : IsWeakEquivalence (toLifts v j Br h S)) :
    IsWeakEquivalence (toLifts v j Br h ((⟨0⟩ : FiniteSets).join S)) := by
  let q₁ := (MonoidalClosed.pre (codiscreteMap.{u} (second ⟨0⟩ S))).app W
  have hq₁ : IsWeakEquivalence q₁ := (isWeakEquivalence_codiscreteMap _).pre_app W
  let g₂ := (MonoidalClosed.pre (constants.{u} S)).app W
  let g := (MonoidalClosed.pre (constants.{u} ((⟨0⟩ : FiniteSets).join S))).app W
  let hP := IsPullback.of_hasPullback ((ihom (points.{u} S)).map Br) g₂
  let hQ := IsPullback.of_hasPullback (pullback.snd ((ihom (points.{u} S)).map Br) g₂) q₁
  let hP' := IsPullback.of_hasPullback ((ihom (points.{u} ((⟨0⟩ : FiniteSets).join S))).map Br) g
  have hδ : (restrictSecond A S ≫ toLifts v j Br h S) ≫ pullback.snd _ _ =
      MonoidalClosed.curry (selectedValue A S ≫ j) ≫ q₁ := by
    rw [Category.assoc, toLifts, pullback.lift_snd, MonoidalClosed.curry_pre_app,
      ← MonoidalClosed.curry_natural_left, ← reassoc_of% codiscreteMap_comp_selectedValue A S]
    rfl
  let δ := hQ.lift _ _ hδ
  have : Fibration (pullback.fst ((ihom (points.{u} S)).map Br) g₂) :=
    fibration_of_isPullback hP.flip
  have : SSet.KanComplex (pullback ((ihom (points.{u} S)).map Br) g₂) :=
    isFibrant_of_fibration (pullback.fst ((ihom (points.{u} S)).map Br) g₂)
  have hδw : IsWeakEquivalence δ := by
    refine (isWeakEquivalence_of_isPullback hQ hq₁).of_comp_right ?_
    rw [hQ.lift_fst]
    exact (isWeakEquivalence_restrictSecond A S).comp ih
  have hg : q₁ ≫ g₂ = g ≫ (MonoidalClosed.pre (pointsMap.{u} (second ⟨0⟩ S))).app W := by
    change (MonoidalClosed.pre _ ≫ MonoidalClosed.pre _).app W =
      (MonoidalClosed.pre _ ≫ MonoidalClosed.pre _).app W
    rw [← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map]
    rfl
  have hQ' := hQ.paste_horiz hP
  rw [hg] at hQ'
  let X₂ := fun X : SSet.{u} => (MonoidalClosed.pre (pointsMap.{u} (second ⟨0⟩ S))).app X
  let X₃ := fun X : SSet.{u} => (MonoidalClosed.pre (pointsMap.{u} (first ⟨0⟩ S))).app X
  have hex : ∀ (X : SSet.{u}) {T : SSet.{u}} (a : T ⟶ (ihom (points.{u} S)).obj X)
      (b : T ⟶ (ihom (points.{u} ⟨0⟩)).obj X), ∃ c, c ≫ X₂ X = a ∧ c ≫ X₃ X = b := fun X _ a b =>
    (exists_ihom_points b a).imp fun _ h => h.symm
  have hext : ∀ (X : SSet.{u}) {T : SSet.{u}}
      {a b : T ⟶ (ihom (points.{u} ((⟨0⟩ : FiniteSets).join S))).obj X},
      a ≫ X₂ X = b ≫ X₂ X → a ≫ X₃ X = b ≫ X₃ X → a = b := fun X _ _ _ h₂ h₃ =>
    ihom_points_hom_ext h₃ h₂
  have hr : (pullback.fst ((ihom (points.{u} ((⟨0⟩ : FiniteSets).join S))).map Br) g ≫ X₂ B) ≫
      (ihom (points.{u} S)).map Br = pullback.snd _ _ ≫ g ≫ X₂ W := by
    rw [Category.assoc, ← (MonoidalClosed.pre (pointsMap.{u} (second ⟨0⟩ S))).naturality Br,
      pullback.condition_assoc]
  have : Fibration (pullback.fst (pullback.snd ((ihom (points.{u} S)).map Br) g₂) q₁) :=
    fibration_of_isPullback hQ.flip
  have : SSet.KanComplex (pullback (pullback.snd ((ihom (points.{u} S)).map Br) g₂) q₁) :=
    isFibrant_of_fibration (pullback.fst (pullback.snd ((ihom (points.{u} S)).map Br) g₂) q₁)
  have hfib := fibration_of_products (hex W) (hext W) hQ'
  have sq := isHomotopyPullback_of_isPullback_of_fibration_left
    (isPullback_of_products ((MonoidalClosed.pre (pointsMap.{u} (second ⟨0⟩ S))).naturality Br)
      ((MonoidalClosed.pre (pointsMap.{u} (first ⟨0⟩ S))).naturality Br) (hex B) (hext B) (hext W)
      hP' hQ' (hQ'.lift_fst _ _ hr) (hQ'.lift_snd _ _ hr))
  let w : A.obj (op ((⟨0⟩ : FiniteSets).join S)) ⟶ diag.obj ((joinFunctor S).op ⋙ A) :=
    vertexToDiag ((joinFunctor S).op ⋙ A)
  have top : IsHomotopyPullback w (A.map (first ⟨0⟩ S).op) (diag.map (restrictFirst A S))
    (ofPoint A) := hA.isHomotopyPullback_vertexToDiag S
  refine top.isWeakEquivalence_of_map sq hδw
    (hv.comp (isWeakEquivalence_toMap B)) (hj.comp (isWeakEquivalence_toMap W)) ?_ ?_ ?_ ?_
  · refine hQ'.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hQ'.lift_fst, hQ.lift_fst_assoc, toLifts, toLifts,
        Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, MonoidalClosed.curry_pre_app,
        ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
      refine congrArg MonoidalClosed.curry ?_
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ v) ?_
      ext m ⟨⟨s⟩, x⟩
      refine (congrArg _ (map_map_apply A _ _ m x)).trans ((map_map_apply A _ _ m x).trans ?_)
      refine congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x) (funext fun _ => ?_)
      exact extend_second _ s
    · rw [Category.assoc, Category.assoc, hQ'.lift_snd, hQ.lift_snd, toLifts, pullback.lift_snd,
        ← MonoidalClosed.curry_natural_left, ← Category.assoc]
      refine congrArg (fun f => MonoidalClosed.curry (f ≫ j)) ?_
      ext m ⟨⟨t⟩, x⟩
      refine (map_map_apply A _ _ m x).trans ?_
      refine congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x) (funext fun i => ?_)
      refine forall_join (p := fun k => extend S _ (selectAt S i k) = k) (fun k => ?_) (fun k => ?_)
        (t i)
      · refine (congrArg _ (desc_first (S := ⟨0⟩) _ _ k)).trans ((extend_first _ i).trans ?_)
        exact congrArg (first ⟨0⟩ S) (Subsingleton.elim (α := Fin 1) _ _)
      · exact (congrArg _ (desc_second (S := ⟨0⟩) _ _ k)).trans (extend_second _ k)
  · rw [toLifts, pullback.lift_fst_assoc, MonoidalClosed.curry_pre_app, toMap,
      ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd,
      whiskerLeft_snd_assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (fun f => MonoidalClosed.curry (f ≫ v)) ?_
    ext m ⟨⟨s⟩, x⟩
    exact congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x)
      (funext fun i => congrArg (first ⟨0⟩ S) (Subsingleton.elim (α := Fin 1) i s))
  · rw [hQ.lift_snd_assoc, MonoidalClosed.curry_pre_app_assoc, MonoidalClosed.curry_pre_app, toMap,
      ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd,
      whiskerLeft_snd_assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (fun f => MonoidalClosed.curry (f ≫ j)) ?_
    ext m ⟨⟨s⟩, x⟩
    exact congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x)
      (funext fun i => (desc_first (S := ⟨0⟩) (point (first _ S i)) (second _ S) s).symm)
  · rw [← reassoc_of% h, Category.assoc, toMap, toMap, ← MonoidalClosed.curry_natural_left,
      ← MonoidalClosed.curry_natural_right, whiskerLeft_snd]

/-- **Groupoid objects in spaces are effective**: values at finite sets that glue are the families
of elements in a completion with lifts of their points. -/
theorem isWeakEquivalence_toLifts (hA : GluesUpToHomotopy A) (hv : IsWeakEquivalence v)
    (hj : IsWeakEquivalence j) (h : v ≫ Br = ofPoint A ≫ j) (S : FiniteSets) :
    IsWeakEquivalence (toLifts v j Br h S) := by
  obtain ⟨n⟩ := S
  induction n with
  | zero =>
    have hc : IsWeakEquivalence (constants.{u} ⟨0⟩) :=
      isWeakEquivalence_of_homotopyInverse _ (toPoint _) (congrArg HomotopyClass.mk
        (toPoint_hom_ext _ _)) (mk_eq_codiscrete _ _)
    refine (isWeakEquivalence_of_isPullback (.of_hasPullback ((ihom (points.{u} ⟨0⟩)).map Br) _)
      (hc.pre_app W)).of_comp_right ?_
    have e : toLifts v j Br h ⟨0⟩ ≫ pullback.fst _ _ = v ≫ toMap B := by
      rw [toLifts, pullback.lift_fst, toMap, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]
      refine congrArg (fun f => MonoidalClosed.curry (f ≫ v)) ?_
      ext m ⟨⟨s⟩, x⟩
      refine .trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id _) m) x)
      exact congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x)
        (funext fun i => Subsingleton.elim (α := Fin 1) s i)
    rw [e]
    exact hv.comp (isWeakEquivalence_toMap B)
  | succ n ih =>
    rw [show (⟨n + 1⟩ : FiniteSets) = (⟨0⟩ : FiniteSets).join ⟨n⟩ from
      FiniteSets.ext (Nat.zero_add _).symm]
    exact isWeakEquivalence_toLifts_join hA hv hj h _ ih

end FurtherProofs.FiniteSets
