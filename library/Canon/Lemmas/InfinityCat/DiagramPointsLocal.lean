import Canon.Lemmas.InfinityCat.DiagramPoints
import Canon.Lemmas.InfinityCat.LocalAtlas
import Canon.Lemmas.InfinityCat.LocalComparison

/-!
# Locality of left fibrations with a local atlas

Let `ψ : L ⊗ B ⟶ S` be a family of diagrams with an apex `t`, `i : J ⟶ L` a simplicial subset,
`c` a vertex of `J` and `p : E ⟶ W` a left fibration over `S` whose image we think of as the
trivial points.  Suppose that atlas and relation are local along `i` in each diagram, that diagrams
of trivial points lift to the atlas, that a diagram trivial at `c` is trivial, and that every point
of `W` at `t` or at `c` becomes trivial on a descent cone of `B`.  Then `W` is local along `i` in
each diagram.  This is how a stack of torsors keeps the limits of algebras that its group keeps.

## Main definitions and results

* `InfinityCat.diagramPointsValue`: the value of a point over diagrams at a vertex.
* `InfinityCat.restricts_of_locally_mem`: the criterion for a local part.
* `InfinityCat.restricts_of_locally_atlas`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite

noncomputable section

namespace InfinityCat

open LeftLocalization

variable {S B J L : SSet.{u}}

/-- The value of a point over diagrams at a vertex. -/
abbrev diagramPointsValue (ψ : L ⊗ B ⟶ S) (W : Over S) (l : L _⦋0⦌) :
    (diagramPoints ψ W).left ⟶ W.left :=
  lift (SSet.const l) (𝟙 _) ≫ uncurry (pullback.fst _ _)

variable {ψ : L ⊗ B ⟶ S} {W : Over S} {i : J ⟶ L}

/-- The value lies over that of the diagram. -/
theorem diagramPointsValue_hom (l : L _⦋0⦌) : diagramPointsValue ψ W l ≫ W.hom =
    lift (SSet.const l) (diagramPoints ψ W).hom ≫ ψ := by
  rw [Category.assoc, ← uncurry_natural_right, pullback.condition, uncurry_natural_left,
    uncurry_curry]
  exact (lift_whiskerLeft_assoc _ _ _ _).trans (by simp)

/-- The value of a vertex lies over that of its diagram. -/
theorem diagramPointsValue_hom_app (l : L _⦋0⦌) (x : (diagramPoints ψ W).left _⦋0⦌) :
    W.hom.app _ ((diagramPointsValue ψ W l).app _ x) =
      ψ.app _ (l, (diagramPoints ψ W).hom.app _ x) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (diagramPointsValue_hom (ψ := ψ) (W := W) l) (op ⦋0⦌)) x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at h
  exact h.trans (congrArg (fun c => ψ.app (op ⦋0⦌) (c, _)) (SSet.const_app_vertex _ _))

variable {E : Over S}

/-- The diagrams of the family at a point of the parameters. -/
abbrev diagramAt (ψ : L ⊗ B ⟶ S) (i : J ⟶ L) (b : B _⦋0⦌) :
    Over.mk (i ≫ lift (𝟙 L) (SSet.const b) ≫ ψ) ⟶ Over.mk (lift (𝟙 L) (SSet.const b) ≫ ψ) :=
  Over.homMk i rfl

/-- A vertex of a map out of a product, as one of a section. -/
theorem lift_comp_app_vertex {X Z : SSet.{u}} (x : X _⦋0⦌) (z : Z _⦋0⦌) (U : X ⊗ Z ⟶ W.left) :
    (lift (𝟙 X) (SSet.const z) ≫ U).app _ x = U.app _ (x, z) ∧
      (lift (SSet.const x) (𝟙 Z) ≫ U).app _ z = U.app _ (x, z) :=
  ⟨congrArg (fun c => U.app (op ⦋0⦌) (x, c)) (SSet.const_app_vertex _ _),
    congrArg (fun c => U.app (op ⦋0⦌) (c, z)) (SSet.const_app_vertex _ _)⟩

/-- The image of an atlas is local along diagrams that atlas and relation are local along, when
diagrams in it lift. -/
theorem restricts_range_atlas [Mono i] (hW : SSet.leftFibrations W.hom) (p : E ⟶ W)
    (hp : SSet.leftFibrations p.left) (hE : SSet.leftFibrations E.hom) (t : L _⦋0⦌)
    (ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ L)) (b : B _⦋0⦌)
    (hTr : ∀ x y, SSet.Edge x y → x ∈ Set.range (p.left.app (op ⦋0⦌)) →
      y ∈ Set.range (p.left.app (op ⦋0⦌)))
    (hgE : Restricts (diagramAt ψ i b) E)
    (hgR : Restricts (diagramAt ψ i b) (Over.mk (pullback.snd p.left p.left ≫ E.hom)))
    (hlift : ∀ y : Over.mk (i ≫ lift (𝟙 L) (SSet.const b) ≫ ψ) ⟶ W,
      (∀ j, y.left.app _ j ∈ Set.range (p.left.app (op ⦋0⦌))) → ∃ e, e ≫ p = y) :
    Restricts (diagramAt ψ i b)
      (Over.mk ((fullSubcomplex W.left (Set.range (p.left.app (op ⦋0⦌)))).ι ≫ W.hom)) := by
  let Tr : Set (W.left _⦋0⦌) := Set.range (p.left.app (op ⦋0⦌))
  let M : Over S := Over.mk ((fullSubcomplex W.left Tr).ι ≫ W.hom)
  have hM : SSet.leftFibrations M.hom := MorphismProperty.comp_mem SSet.leftHornInclusions.rlp
    _ _ (leftFibrations_fullSubcomplex_ι Tr hTr) hW
  let pM : E ⟶ M := Over.homMk (SSet.Subcomplex.lift p.left (by
    rintro m _ ⟨e, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    exact ⟨_, rfl⟩)) (Over.w p)
  have hpM : SSet.leftFibrations pM.left := by
    intro X Y j hj
    refine ⟨fun {top bot} sq => ?_⟩
    have := hp j hj
    have sq' : CommSq top j p.left (bot ≫ (fullSubcomplex W.left Tr).ι) := ⟨by
      rw [← reassoc_of% sq.w]
      rfl⟩
    exact ⟨⟨⟨sq'.lift, sq'.fac_left,
      (cancel_mono (fullSubcomplex W.left Tr).ι).1 ((Category.assoc _ _ _).trans sq'.fac_right)⟩⟩⟩
  have hvert : ∀ x : M.left _⦋0⦌, ∃ e, pM.left.app _ e = x := fun x => by
    have hx := x.2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at hx
    obtain ⟨e, he⟩ := hx
    exact ⟨e, Subtype.ext he⟩
  refine restricts_of_atlas _ hM pM hpM (hgE) (fun x => ?_) fun y => ?_
  · obtain ⟨e, he⟩ := hvert (x.left.app _ t)
    have := ht _ hpM
    have sq : CommSq (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E.left) (SSet.const t) pM.left x.left :=
      ⟨by rw [SSet.const_comp, SSet.const_comp, he]⟩
    have hx : x = (Over.homMk sq.lift (by
        rw [← Over.w pM, ← Category.assoc, sq.fac_right, Over.w x]) :
          Over.mk (lift (𝟙 L) (SSet.const b) ≫ ψ) ⟶ E) ≫ pM :=
      Over.OverMorphism.ext sq.fac_right.symm
    rw [hx]
    -- maps over the trivial points are maps over all points
    let eE : Over.mk (lift (𝟙 L) (SSet.const b) ≫ ψ) ⟶ E := Over.homMk sq.lift (by
      rw [← Over.w pM, ← Category.assoc, sq.fac_right, Over.w x])
    have h := restricts_lift_of_relation (diagramAt ψ i b) hE p hp (hgE) (hgR) eE
    intro A C a ha
    refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
    let ιT : M.left ⟶ W.left := (fullSubcomplex W.left Tr).ι
    obtain ⟨w, hw, hwu, hwv⟩ := exists_extension (h a ha) u v
      ((congrArg (· ≫ ιT) hu).trans (Category.assoc _ _ _))
      ((congrArg (· ≫ ιT) hv).trans ((Category.assoc _ _ _).trans
        (congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _)))) huv
    exact ⟨w, (cancel_mono ιT).1 (hw.trans (Category.assoc _ _ _).symm), hwu, hwv⟩
  · obtain ⟨e, he⟩ := hlift (Over.homMk (y.left ≫ (fullSubcomplex W.left Tr).ι)
      ((Category.assoc _ _ _).trans (Over.w y))) fun j => by
        have hy := (y.left.app _ j).2 (𝟙 _)
        rw [op_id, Functor.map_id_apply] at hy
        exact hy
    exact ⟨Over.homMk e.left (Over.w e), Over.OverMorphism.ext
      ((cancel_mono (fullSubcomplex W.left Tr).ι).1
        ((Category.assoc _ _ _).trans (congrArg CommaMorphism.left he)))⟩

/-- Between diagrams of points in a set closed under targets restriction of points is a trivial
fibration when the set is local along each diagram. -/
theorem rlp_diagramPointsRestrict_mem [Mono i] (hW : SSet.leftFibrations W.hom) (t : L _⦋0⦌)
    (ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ L)) (Tr : Set (W.left _⦋0⦌))
    (hTr : ∀ x y, SSet.Edge x y → x ∈ Tr → y ∈ Tr)
    (hloc : ∀ b, Restricts (diagramAt ψ i b) (Over.mk ((fullSubcomplex W.left Tr).ι ≫ W.hom))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((fullSubcomplex (pullback (diagramPointsRestrict ψ W i).left
          (fullSubcomplex _ {y | ∀ j, (diagramPointsValue ((i ▷ B) ≫ ψ) W j).app _ y ∈ Tr}).ι)
        {x | (pullback.fst (diagramPointsRestrict ψ W i).left
            (fullSubcomplex _ {y | ∀ j, (diagramPointsValue ((i ▷ B) ≫ ψ) W j).app _ y ∈ Tr}).ι).app
              _ x ∈ {x | (diagramPointsValue ψ W t).app _ x ∈ Tr}}).ι ≫
        pullback.snd _ _) := by
  let P : Set ((diagramPoints ψ W).left _⦋0⦌) := {x | (diagramPointsValue ψ W t).app _ x ∈ Tr}
  let Q : Set ((diagramPoints ((i ▷ B) ≫ ψ) W).left _⦋0⦌) :=
    {y | ∀ j, (diagramPointsValue ((i ▷ B) ≫ ψ) W j).app _ y ∈ Tr}
  let r := diagramPointsRestrict ψ W i
  have hr : SSet.leftFibrations r.left := leftFibrations_diagramPointsRestrict hW
  let ιQ : (fullSubcomplex _ Q : SSet.{u}) ⟶ (diagramPoints ((i ▷ B) ≫ ψ) W).left :=
    (fullSubcomplex _ Q).ι
  let F := pullback r.left ιQ
  let PF : Set (F _⦋0⦌) := {x | (pullback.fst r.left ιQ).app _ x ∈ P}
  let k : (fullSubcomplex F PF : SSet.{u}) ⟶ F := (fullSubcomplex F PF).ι
  have hk : SSet.leftFibrations (k ≫ pullback.snd r.left ιQ) := by
    refine MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ ?_
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (IsPullback.of_hasPullback r.left ιQ) hr)
    exact leftFibrations_fullSubcomplex_ι PF
      fun x y d hx => hTr _ _ ((d.map _).map _) hx
  refine hk.rlp_monomorphisms_of_fibres fun z n u hu => ?_
  let b := (diagramPoints ((i ▷ B) ≫ ψ) W).hom.app _ (ιQ.app _ z)
  let M : Over S := Over.mk ((fullSubcomplex W.left Tr).ι ≫ W.hom)
  have hMloc : Restricts (diagramAt ψ i b) M := hloc b
  let ιT : M.left ⟶ W.left := (fullSubcomplex W.left Tr).ι
  let uD : (∂Δ[n] : SSet.{u}) ⟶ (diagramPoints ψ W).left := u ≫ k ≫ pullback.fst r.left ιQ
  let ζ := ιQ.app _ z
  have huD : uD ≫ r.left = SSet.const ζ := by
    simp only [uD, Category.assoc, pullback.condition]
    exact ((congrArg (· ≫ ιQ) hu).trans (SSet.const_comp _ _))
  have hbase : ∀ {Z : SSet.{u}} (x : Z ⟶ (diagramPoints ψ W).left), x ≫ r.left = SSet.const ζ →
      x ≫ (diagramPoints ψ W).hom = SSet.const b := fun x hx => by
    rw [← Over.w r, ← Category.assoc, hx, SSet.const_comp]
  let U : L ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left := uncurry (uD ≫ pullback.fst _ _)
  have hU : U ≫ W.hom = fst _ _ ≫ lift (𝟙 L) (SSet.const b) ≫ ψ := by
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
      show uD ≫ pullback.snd _ _ = SSet.const b from hbase uD huD, uncurry_natural_left,
      uncurry_curry, ← Category.assoc]
    exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have hUTr : ∀ v, U.app _ v ∈ Tr := by
    rintro ⟨l, a⟩
    let β : L ⟶ W.left := lift (𝟙 L) (SSet.const a) ≫ U
    have hβ : β.app _ t ∈ Tr := by
      have hP := (u.app _ a).2 (𝟙 _)
      rw [op_id, Functor.map_id_apply] at hP
      change (diagramPointsValue ψ W t).app _ (uD.app _ a) ∈ Tr at hP
      have e : lift (SSet.const t) (𝟙 _) ≫ U = uD ≫ diagramPointsValue ψ W t := by
        simp only [U, diagramPointsValue]
        rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      have e' : β.app _ t = (lift (SSet.const t) (𝟙 _) ≫ U).app _ a :=
        (lift_comp_app_vertex t a U).1.trans (lift_comp_app_vertex t a U).2.symm
      rw [e', e]
      exact hP
    have := ht _ (leftFibrations_fullSubcomplex_ι Tr hTr)
    let v₀ : (Δ[0] : SSet.{u}) ⟶ (fullSubcomplex W.left Tr : SSet.{u}) :=
      SSet.Subcomplex.lift (SSet.const (β.app _ t)) (by
        rintro m _ ⟨o, rfl⟩ v
        rw [← NatTrans.naturality_apply, SSet.const_app_vertex]
        exact hβ)
    have sq : CommSq v₀ (SSet.const t) (fullSubcomplex W.left Tr).ι β :=
      ⟨(SSet.Subcomplex.lift_ι _ _).trans (SSet.const_comp _ _).symm⟩
    have hl := (sq.lift.app _ l).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at hl
    have e : (sq.lift.app _ l).1 = U.app _ (l, a) := by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋0⦌)) l).trans ?_
      exact (lift_comp_app_vertex l a U).1
    exact e ▸ hl
  let V : J ⊗ (Δ[n] : SSet.{u}) ⟶ W.left :=
    uncurry ((SSet.const ζ : Δ[n] ⟶ (diagramPoints ((i ▷ B) ≫ ψ) W).left) ≫ pullback.fst _ _)
  have hV : V ≫ W.hom = fst _ _ ≫ i ≫ lift (𝟙 L) (SSet.const b) ≫ ψ := by
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
      SSet.const_comp, uncurry_natural_left, uncurry_curry]
    simp only [← Category.assoc]
    exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [b, ζ]))
  have hVTr : ∀ v, V.app _ v ∈ Tr := by
    rintro ⟨j, a⟩
    have hz := (z.2 (𝟙 _))
    rw [op_id, Functor.map_id_apply] at hz
    have e : lift (SSet.const j) (𝟙 _) ≫ V =
        SSet.const ζ ≫ diagramPointsValue ((i ▷ B) ≫ ψ) W j := by
      simp only [V, diagramPointsValue]
      rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    have e' : V.app _ (j, a) = (lift (SSet.const j) (𝟙 _) ≫ V).app _ a :=
      (lift_comp_app_vertex j a V).2.symm
    rw [e', e, SSet.const_comp, SSet.const_app_vertex]
    exact hz j
  let toM : ∀ {Z : SSet.{u}} (x : Z ⟶ W.left), (∀ v, x.app _ v ∈ Tr) → (Z ⟶ M.left) :=
    fun x hx => SSet.Subcomplex.lift x (by
      rintro m _ ⟨o, rfl⟩ v
      rw [← NatTrans.naturality_apply]
      exact hx _)
  obtain ⟨w, hw, hwu, hwv⟩ := exists_extension
    (hMloc (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (MorphismProperty.monomorphisms.infer_property _)) (toM U hUTr) (toM V hVTr) hU hV (by
      rw [← cancel_mono ιT, Category.assoc, Category.assoc]
      change (i ▷ _) ≫ U = (J ◁ _) ≫ V
      rw [← uncurry_pre_app, ← uncurry_natural_left]
      refine congrArg uncurry ?_
      rw [Category.assoc, ← Category.assoc _ (SSet.const ζ), SSet.comp_const]
      rw [← huD, Category.assoc]
      simp only [uD, Category.assoc]
      refine congrArg (fun z => u ≫ k ≫ pullback.fst r.left ιQ ≫ z) ?_
      exact (pullback.lift_fst _ _ _).symm)
  have hwW : (w ≫ ιT) ≫ W.hom = fst _ _ ≫ lift (𝟙 L) (SSet.const b) ≫ ψ :=
    (Category.assoc _ _ _).trans hw
  let wD : Δ[n] ⟶ (diagramPoints ψ W).left :=
    pullback.lift (curry (w ≫ ιT)) (SSet.const b) (by
      rw [← curry_natural_right, ← curry_natural_left, hwW]
      simp only [← Category.assoc]
      exact congrArg (fun y => curry (y ≫ ψ))
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)))
  have hwr : wD ≫ r.left = SSet.const ζ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [r, wD, diagramPointsRestrict, Over.homMk_left, pullback.map, Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst_assoc]
      rw [curry_pre_app]
      refine (congrArg curry ?_).trans (curry_uncurry _)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ιT) hwv)).trans ?_
      exact SSet.Subcomplex.lift_ι _ _
    · rw [Category.assoc]
      refine (congrArg (wD ≫ ·) (Over.w r)).trans ((pullback.lift_snd _ _ _).trans ?_)
      exact (SSet.const_comp _ _).symm
  let wF : Δ[n] ⟶ F := pullback.lift wD (SSet.const z) (by rw [hwr, SSet.const_comp])
  let wP : Δ[n] ⟶ (fullSubcomplex F PF : SSet.{u}) := SSet.Subcomplex.lift wF (by
    rintro m _ ⟨o, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    let o' := Δ[n].map v.op o
    change (diagramPointsValue ψ W t).app _ ((wF ≫ pullback.fst r.left ιQ).app _ o') ∈ Tr
    rw [pullback.lift_fst]
    have e : wD ≫ diagramPointsValue ψ W t = lift (SSet.const t) (𝟙 _) ≫ w ≫ ιT := by
      rw [show wD ≫ lift (SSet.const t) (𝟙 _) ≫ uncurry (pullback.fst _ _) =
        lift (SSet.const t) (𝟙 _) ≫ (L ◁ wD) ≫ uncurry (pullback.fst _ _) by
          simp only [← Category.assoc]
          exact congrArg (· ≫ _)
            (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)),
        ← uncurry_natural_left, pullback.lift_fst, uncurry_curry]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, e]
    have hm := ((lift (SSet.const t) (𝟙 _) ≫ w).app _ o').2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at hm
    exact hm)
  have hwP : wP ≫ k = wF := SSet.Subcomplex.lift_ι _ _
  refine ⟨wP, (cancel_mono k).1 (pullback.hom_ext ?_ ?_), ?_⟩
  · simp only [Category.assoc, reassoc_of% hwP]
    rw [pullback.lift_fst]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ← curry_natural_left]
      refine (congrArg curry ?_).trans (curry_uncurry _)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ιT) hwu)).trans ?_
      exact SSet.Subcomplex.lift_ι _ _
    · rw [Category.assoc, pullback.lift_snd, SSet.comp_const]
      exact (hbase uD huD).symm
  · simp only [Category.assoc, reassoc_of% hwP]
    rw [pullback.lift_snd, SSet.comp_const]
    exact hu.symm
  · rw [reassoc_of% hwP]
    exact pullback.lift_snd _ _ _

/-- **Locality from a local part that is everything locally.** -/
theorem restricts_of_locally_mem [Mono i] (hW : SSet.leftFibrations W.hom) (t : L _⦋0⦌)
    (ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ L)) (c : J _⦋0⦌)
    (Tr : Set (W.left _⦋0⦌)) (hTr : ∀ x y, SSet.Edge x y → x ∈ Tr → y ∈ Tr)
    (hloc : ∀ b, Restricts (diagramAt ψ i b) (Over.mk ((fullSubcomplex W.left Tr).ι ≫ W.hom)))
    (hc : ∀ b (y : Over.mk (i ≫ lift (𝟙 L) (SSet.const b) ≫ ψ) ⟶ W),
      y.left.app _ c ∈ Tr →
        ∀ j, y.left.app _ j ∈ Tr)
    (hdesc : ∀ (b : B _⦋0⦌) (l : L _⦋0⦌), l = t ∨ l = i.app _ c → ∀ x : W.left _⦋0⦌,
      W.hom.app _ x = ψ.app _ (l, b) → ∃ (K K' : Over B) (g : K ⟶ K') (_ : Mono g.left)
        (a : K'.left _⦋0⦌), SSet.leftAnodyne (SSet.const a : (Δ[0] : SSet.{u}) ⟶ K'.left) ∧
          K'.hom.app _ a = b ∧
          (∀ l', Restricts (Over.homMk g.left rfl :
            Over.mk (g.left ≫ lift (SSet.const l') K'.hom ≫ ψ) ⟶
              Over.mk (lift (SSet.const l') K'.hom ≫ ψ)) W) ∧
          ∀ β : K'.left ⟶ W.left, β ≫ W.hom = lift (SSet.const l) K'.hom ≫ ψ → β.app _ a = x →
            ∀ k, (g.left ≫ β).app _ k ∈ Tr)
    (b₀ : B _⦋0⦌) : Restricts (diagramAt ψ i b₀) W := by
  have hr : SSet.leftFibrations (diagramPointsRestrict ψ W i).left :=
    leftFibrations_diagramPointsRestrict hW
  have htriv := rlp_diagramPointsRestrict_mem (ψ := ψ) (i := i) hW t ht Tr hTr hloc
  refine restricts_of_rlp_diagramPointsRestrict
    (SSet.leftFibrations.rlp_monomorphisms_of_locally_mem (leftFibrations_diagramPoints hW)
      (leftFibrations_diagramPoints hW) (diagramPointsRestrict ψ W i) hr
      {x | (diagramPointsValue ψ W t).app _ x ∈ Tr}
      {y | ∀ j, (diagramPointsValue ((i ▷ B) ≫ ψ) W j).app _ y ∈ Tr}
      (fun x y d hx => hTr _ _ (d.map _) hx)
      (fun x y d hx j => hTr _ _ (d.map _) (hx j)) htriv (fun x => ?_) fun y => ?_) b₀
  · obtain ⟨K, K', g, _, a, ha, hab, hg, hK⟩ := hdesc ((diagramPoints ψ W).hom.app _ x) t
      (Or.inl rfl) ((diagramPointsValue ψ W t).app _ x)
      (diagramPointsValue_hom_app t x)
    refine ⟨K, K', g, inferInstance, a, restricts_diagramPoints hW g hg,
      restricts_diagramPoints hW g fun j => ?_, ha, hab, fun β hβ => ?_⟩
    · have e : lift (SSet.const j) K'.hom ≫ (i ▷ B) = lift (SSet.const (i.app _ j)) K'.hom :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [reassoc_of% e]
      exact hg _
    · intro k
      have hv : (β.left ≫ diagramPointsValue ψ W t) ≫ W.hom = lift (SSet.const t) K'.hom ≫ ψ := by
        rw [Category.assoc, diagramPointsValue_hom, ← Over.w β, ← Category.assoc]
        exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      exact hK _ hv (congrArg (fun v => (diagramPointsValue ψ W t).app _ v) hβ) k
  · have hv₀ := diagramPointsValue_hom_app (ψ := (i ▷ B) ≫ ψ) c y
    obtain ⟨K, K', g, _, a, ha, hab, hg, hK⟩ := hdesc
      ((diagramPoints ((i ▷ B) ≫ ψ) W).hom.app _ y) (i.app _ c) (Or.inr rfl)
      ((diagramPointsValue ((i ▷ B) ≫ ψ) W c).app _ y) hv₀
    refine ⟨K, K', g, inferInstance, a, restricts_diagramPoints hW g hg,
      restricts_diagramPoints hW g fun j => ?_, ha, hab, fun β hβ k j => ?_⟩
    · have e : lift (SSet.const j) K'.hom ≫ (i ▷ B) = lift (SSet.const (i.app _ j)) K'.hom :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [reassoc_of% e]
      exact hg _
    · have hv : (β.left ≫ diagramPointsValue ((i ▷ B) ≫ ψ) W c) ≫ W.hom =
          lift (SSet.const (i.app _ c)) K'.hom ≫ ψ := by
        rw [Category.assoc, diagramPointsValue_hom, ← Over.w β, ← Category.assoc,
          ← Category.assoc]
        exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      have hck := hK _ hv (congrArg
        (fun v => (diagramPointsValue ((i ▷ B) ≫ ψ) W c).app _ v) hβ) k
      -- the diagram of values at the point
      let d := (g.left ≫ β.left).app _ k
      let b' := (diagramPoints ((i ▷ B) ≫ ψ) W).hom.app _ d
      let yd : J ⟶ W.left := lift (𝟙 J) (SSet.const d) ≫ uncurry (pullback.fst _ _)
      have hyd : yd ≫ W.hom = i ≫ lift (𝟙 L) (SSet.const b') ≫ ψ := by
        rw [Category.assoc, ← uncurry_natural_right, pullback.condition, uncurry_natural_left,
          uncurry_curry]
        simp only [← Category.assoc]
        exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [b']))
      have hval : ∀ j', yd.app _ j' = (diagramPointsValue ((i ▷ B) ≫ ψ) W j').app _ d :=
        fun j' => (lift_comp_app_vertex j' d _).1.trans (lift_comp_app_vertex j' d _).2.symm
      have hj : yd.app _ j ∈ Tr := hc b' (Over.homMk yd hyd) ((hval c).symm ▸ hck) j
      exact hval j ▸ hj

/-- **Locality from a local atlas whose image is everything locally.** -/
theorem restricts_of_locally_atlas [Mono i] (hW : SSet.leftFibrations W.hom) (p : E ⟶ W)
    (hp : SSet.leftFibrations p.left) (hE : SSet.leftFibrations E.hom) (t : L _⦋0⦌)
    (ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ L)) (c : J _⦋0⦌)
    (hgE : ∀ b, Restricts (diagramAt ψ i b) E)
    (hgR : ∀ b, Restricts (diagramAt ψ i b) (Over.mk (pullback.snd p.left p.left ≫ E.hom)))
    (hlift : ∀ b (y : Over.mk (i ≫ lift (𝟙 L) (SSet.const b) ≫ ψ) ⟶ W),
      (∀ j, y.left.app _ j ∈ Set.range (p.left.app (op ⦋0⦌))) → ∃ e, e ≫ p = y)
    (hc : ∀ b (y : Over.mk (i ≫ lift (𝟙 L) (SSet.const b) ≫ ψ) ⟶ W),
      y.left.app _ c ∈ Set.range (p.left.app (op ⦋0⦌)) →
        ∀ j, y.left.app _ j ∈ Set.range (p.left.app (op ⦋0⦌)))
    (hdesc : ∀ (b : B _⦋0⦌) (l : L _⦋0⦌), l = t ∨ l = i.app _ c → ∀ x : W.left _⦋0⦌,
      W.hom.app _ x = ψ.app _ (l, b) → ∃ (K K' : Over B) (g : K ⟶ K') (_ : Mono g.left)
        (a : K'.left _⦋0⦌), SSet.leftAnodyne (SSet.const a : (Δ[0] : SSet.{u}) ⟶ K'.left) ∧
          K'.hom.app _ a = b ∧
          (∀ l', Restricts (Over.homMk g.left rfl :
            Over.mk (g.left ≫ lift (SSet.const l') K'.hom ≫ ψ) ⟶
              Over.mk (lift (SSet.const l') K'.hom ≫ ψ)) W) ∧
          ∀ β : K'.left ⟶ W.left, β ≫ W.hom = lift (SSet.const l) K'.hom ≫ ψ → β.app _ a = x →
            ∀ k, (g.left ≫ β).app _ k ∈ Set.range (p.left.app (op ⦋0⦌)))
    (b₀ : B _⦋0⦌) : Restricts (diagramAt ψ i b₀) W := by
  have hTr : ∀ x y, SSet.Edge x y → x ∈ Set.range (p.left.app (op ⦋0⦌)) →
      y ∈ Set.range (p.left.app (op ⦋0⦌)) := by
    rintro x y d ⟨e, rfl⟩
    obtain ⟨e', he₁, he'⟩ := hp.exists_lift_edge e d.edge d.src_eq
    refine ⟨E.left.δ 0 e', ?_⟩
    rw [SSet.δ_naturality_apply, he', d.tgt_eq]
  exact restricts_of_locally_mem hW t ht c _ hTr
    (fun b => restricts_range_atlas hW p hp hE t ht b hTr (hgE b) (hgR b) (hlift b)) hc hdesc b₀

end InfinityCat
