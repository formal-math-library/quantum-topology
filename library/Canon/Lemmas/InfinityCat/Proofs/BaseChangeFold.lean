import Canon.Bridge.Proofs.InfinityCat.NerveCone.PullbackCone
import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdge
import Canon.Lemmas.InfinityCat.Proofs.BaseChangeValues
import Canon.Lemmas.InfinityCat.Proofs.LabelledBarDiagram
import Canon.Lemmas.InfinityCat.Proofs.ModuleTensorFold
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit

/-!
# The fold of a pair over a change of algebras

Over the fold `⟨2⟩ ⟶ ⟨1⟩` a semi-inert map has images of the two points, and so becomes a
labelled map over the step that stays at `⟨1⟩`: the second point is the marked one and the first
has the label `1`.  An admissible extension of a transport thus gives an edge over the fold from
the pair `(B, M)`, with the colimit cone of the labelled bar construction.  A triangle of modules
over the fold and an identity with colimit cones on the bar construction at both ends has an
invertible last edge in `C` (Lurie, *Higher algebra*, proof of Theorem 4.5.3.1; *Higher topos
theory*, Proposition 2.4.3.2).

## Main definitions and results

* `InfinityCat.LabelledSemiInert.foldLabel`
* `InfinityCat.isInvertibleEdge_forget_of_isColimitOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.SemiInertOver InfinityCat.MarkedPointed InfinityCat.KanExtension

noncomputable section

namespace InfinityCat

namespace CommutativeModuleSimplex

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {n m : ℕ} {σ : ComposableArrows FinPtd.{u} n}
  {σ' : ComposableArrows FinPtd.{u} m}

/-- A value of a face or degeneracy is the value of the simplex at the same semi-inert maps at the
corresponding positions. -/
theorem toNerve_map_app (x : CommutativeModuleSimplex q ⦋n⦌)
    (h : x.chain = SSet.yonedaEquiv.symm σ) (τ : ⦋m⦌ ⟶ ⦋n⦌)
    (h' : CommutativeModuleSimplex.chain ((commutativeModules q).map τ.op x) =
      SSet.yonedaEquiv.symm σ')
    {d : ℕ} (z : ComposableArrows (SemiInertOver σ') d)
    (w : ComposableArrows (SemiInertOver σ) d)
    (hl : ∀ t, (w.obj t).obj.left = τ.toOrderHom (z.obj t).obj.left)
    (hw : w ⋙ toArrows σ = z ⋙ toArrows σ') :
    (CommutativeModuleSimplex.toNerve ((commutativeModules q).map τ.op x) h').app (op ⦋d⦌) z =
      (x.toNerve h).app (op ⦋d⦌) w := by
  refine congrArg (x.map.app _) (Subtype.ext (Prod.ext ?_ hw.symm))
  exact SSet.stdSimplex.ext _ _ fun t ↦ (hl t).symm

/-- The values of a face or degeneracy on a diagram are those of the simplex on any diagram of
the same semi-inert maps at the corresponding positions. -/
theorem nerveMap_comp_toNerve_map {L : Type u} [Category.{0} L]
    (x : CommutativeModuleSimplex q ⦋n⦌) (h : x.chain = SSet.yonedaEquiv.symm σ)
    (τ : ⦋m⦌ ⟶ ⦋n⦌)
    (h' : CommutativeModuleSimplex.chain ((commutativeModules q).map τ.op x) =
      SSet.yonedaEquiv.symm σ')
    (Ψ : L ⥤ SemiInertOver σ') (Φ : L ⥤ SemiInertOver σ)
    (hl : ∀ a, (Φ.obj a).obj.left = τ.toOrderHom (Ψ.obj a).obj.left)
    (hΦ : Φ ⋙ toArrows σ = Ψ ⋙ toArrows σ') :
    nerveMap Ψ ≫ CommutativeModuleSimplex.toNerve ((commutativeModules q).map τ.op x) h' =
      nerveMap Φ ≫ x.toNerve h := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  induction k using Opposite.rec with | op d =>
  induction d using SimplexCategory.rec with | _ r =>
  let z' : ComposableArrows L r := z
  exact toNerve_map_app x h τ h' (z' ⋙ Ψ) (z' ⋙ Φ) (fun t ↦ hl _)
    (congrArg (z' ⋙ ·) hΦ)

end CommutativeModuleSimplex

namespace SemiInertOver

/-- The image of a point of `⟨2⟩` under a semi-inert map over the fold. -/
def foldPoint (a : SemiInertOver foldChain.{u}) (i : Fin 2) : Option (Fin a.obj.right.card) :=
  ((foldChain.{u}.map (X := (0 : Fin (1 + 1))) (homOfLE (Fin.zero_le a.obj.left))) ≫ a.obj.hom :
    FinPtd.of.{u} 2 ⟶ a.obj.right) i

/-- The images of the two points are natural. -/
theorem foldPoint_map {a b : SemiInertOver foldChain.{u}} (g : a ⟶ b) (i : Fin 2) :
    foldPoint b i = (foldPoint a i).bind g.hom.right := by
  have e : foldChain.map (homOfLE (Fin.zero_le _) : (0 : Fin (1 + 1)) ⟶ b.obj.left) ≫ b.obj.hom =
      (foldChain.map (homOfLE (Fin.zero_le _) : (0 : Fin (1 + 1)) ⟶ a.obj.left) ≫ a.obj.hom) ≫
        g.hom.right := by
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) g.hom.w).trans (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ b.obj.hom)
      ((congrArg foldChain.map (Subsingleton.elim _ _)).trans (foldChain.map_comp _ g.hom.left))
  exact congrFun e i

/-- The two points are sent apart at the position `0`. -/
theorem foldPoint_zero_ne_one {a : SemiInertOver foldChain.{u}} (h : a.obj.left = 0)
    {p : Fin a.obj.right.card} (h₁ : foldPoint a 1 = some p) : foldPoint a 0 ≠ some p := by
  obtain ⟨⟨l, T, m⟩, hm⟩ := a
  change l = 0 at h
  subst h
  intro h₀
  change m (0 : Fin 2) = some p at h₀
  change m (1 : Fin 2) = some p at h₁
  exact absurd (hm (0 : Fin 2) (1 : Fin 2) (h₀.trans h₁.symm)
      fun h' ↦ Option.some_ne_none p (h₀.symm.trans h')) (show (0 : Fin 2) ≠ 1 by decide)

/-- Null maps forget both points. -/
theorem foldPoint_of_isNull {a : SemiInertOver foldChain.{u}} (ha : IsNull a) (i : Fin 2) :
    foldPoint a i = none := by
  exact Option.bind_eq_none_iff.2 fun x _ ↦ ha x

/-- The semi-inert maps out of `⟨2⟩` at the start of the fold. -/
def atFoldStart :
    SemiInertOver LabelledSemiInert.pairChain.{u} ⥤ SemiInertOver foldChain.{u} where
  obj a := ⟨{ left := 0, right := a.obj.right, hom := a.obj.hom }, a.property⟩
  map {a b} g := ObjectProperty.homMk
    { left := 𝟙 _
      right := g.hom.right
      w := (congrArg (· ≫ b.obj.hom) (foldChain.{u}.map_id 0)).trans g.hom.w }

/-- They are the same semi-inert maps. -/
theorem atFoldStart_toArrows :
    atFoldStart.{u} ⋙ toArrows foldChain = toArrows LabelledSemiInert.pairChain :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq
    (ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (foldChain.{u}.map_id 0) rfl))

/-- The fold is constant at the position `1`. -/
theorem foldChain_map_one (g : (1 : Fin (1 + 1)) ⟶ 1) :
    foldChain.{u}.map g = 𝟙 (FinPtd.of.{u} 1) := by
  rw [Subsingleton.elim g (𝟙 _), foldChain.{u}.map_id]
  rfl

/-- The positions of the fold followed by an identity, in the fold. -/
def foldStepPos : Fin (2 + 1) →o Fin (1 + 1) :=
  ⟨Fin.cases 0 fun _ ↦ 1, fun a b h ↦ by revert a b; decide⟩

/-- The fold followed by an identity, as a chain. -/
abbrev foldStep : ComposableArrows FinPtd.{u} 2 :=
  foldStepPos.monotone.functor ⋙ foldChain

/-- The identities of `⟨1⟩` at the positions after the fold. -/
def foldStepTops : Fin (1 + 1) ⥤ SemiInertOver foldStep.{u} where
  obj j := ⟨{ left := j.succ, right := FinPtd.of 1, hom := 𝟙 (FinPtd.of.{u} 1) },
    FinPtd.isSemiInert_id _⟩
  map g := ObjectProperty.homMk
    { left := homOfLE (Fin.succ_le_succ_iff.2 (leOfHom g))
      right := 𝟙 _
      w := congrArg (· ≫ 𝟙 (FinPtd.of.{u} 1)) (foldChain_map_one (homOfLE le_rfl)) }
  map_id _ := ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (Category.comp_id _).symm)

/-- The bar construction at the start of the fold followed by an identity. -/
def foldStepBar : (DeltaN.{u} 1)ᵒᵖ ⥤ SemiInertOver foldStep.{u} where
  obj X := ⟨{ left := 0, right := (foldBarObj X).obj.right, hom := (foldBarObj X).obj.hom },
    (foldBarObj X).property⟩
  map g := ObjectProperty.homMk
    { left := 𝟙 _, right := (foldBarMap g).hom.right, w := (foldBarMap g).hom.w }
  map_id X := ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (congrArg (fun φ ↦ φ.hom.right) (foldBarMaps.map_id X)))
  map_comp f g := ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (congrArg (fun φ ↦ φ.hom.right) (foldBarMaps.map_comp f g)))

/-- The two cones on the bar construction over the fold followed by an identity. -/
def foldStepCones : Join (DeltaN.{u} 1)ᵒᵖ (Fin (1 + 1)) ⥤ SemiInertOver foldStep.{u} :=
  Join.mkFunctor foldStepBar foldStepTops
    { app := fun x ↦ ObjectProperty.homMk
        { left := homOfLE (Fin.zero_le _)
          right := (foldBarToTop x.1).hom.right
          w := (foldBarToTop x.1).hom.w }
      naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (CommaMorphism.ext
        (Subsingleton.elim _ _)
        ((congrArg (fun φ ↦ φ.hom.right) (CostructuredArrow.w (foldBar.map f.1))).trans
          (Category.comp_id _).symm)) }

/-- The cone of the bar construction below the fold. -/
abbrev foldBarCone : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ SemiInertOver foldChain.{u} :=
  Join.mapPair foldBar (𝟭 (Fin 1)) ⋙ KanExtension.cone IsStartPart (ComposableArrows.mk₀ foldTop)

/-- Each of the two cones has the semi-inert maps of the cone below the fold. -/
theorem foldStepCones_toArrows (V : Fin 1 ⥤ Fin (1 + 1)) :
    (Join.mapPair (𝟭 _) V ⋙ foldStepCones.{u}) ⋙ toArrows foldStep =
      foldBarCone ⋙ toArrows foldChain := by
  refine CategoryTheory.Functor.hext (fun z ↦ ?_) fun z z' g ↦ ?_
  · rcases z with X | j <;> rfl
  · cases g with
    | left X Y g => exact heq_of_eq (ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ rfl rfl))
    | right i j g =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq (ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ rfl rfl))
    | edge X j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq (ObjectProperty.hom_ext _
        (Arrow.hom_ext _ _ rfl (Category.comp_id _).symm))

/-- The identities of `⟨1⟩` at the two positions of the chain that stays there. -/
def pointTops : Fin (1 + 1) ⥤ SemiInertOver (pointChain.{u} 1) where
  obj j := ⟨{ left := j, right := FinPtd.of 1, hom := 𝟙 _ }, FinPtd.isSemiInert_id _⟩
  map g := ObjectProperty.homMk { left := g, right := 𝟙 _, w := rfl }

/-- The vertices of the two cones are these identities. -/
theorem foldStepTops_toArrows :
    foldStepTops.{u} ⋙ toArrows foldStep = pointTops ⋙ toArrows (pointChain 1) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq
    (ObjectProperty.hom_ext _ (Arrow.hom_ext _ _
      (foldChain_map_one (homOfLE le_rfl)) rfl))

end SemiInertOver

namespace LabelledSemiInert

/-- At the position `1` every label is `1`. -/
theorem markLabel_one {X : FinPtd.{u}} (x : Option (Fin X.card)) (p : Fin X.card) :
    markLabel x 1 p = 1 := by
  unfold markLabel
  split_ifs <;> rfl

/-- **A semi-inert map over the fold as a labelled map out of `⟨1⟩`.** -/
def foldLabel : SemiInertOver foldChain.{u} ⥤ LabelledSemiInert (pointChain.{u} 1) where
  obj a :=
    { base := ⟨{ left := a.obj.left, right := a.obj.right, hom := fun _ ↦ foldPoint a 1 },
        fun i j _ _ ↦ Subsingleton.elim (α := Fin 1) i j⟩
      label := markLabel (foldPoint a 0) a.obj.left
      lev_le_label := fun _ ↦ le_markLabel
      label_eq_of_mem_image := fun _ p hp ↦ by
        rcases Fin.eq_zero_or_eq_succ a.obj.left with h | ⟨j, h⟩
        · exact markLabel_of_ne (foldPoint_zero_ne_one h hp)
        · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
          change markLabel (foldPoint a 0) a.obj.left p = a.obj.left
          rw [h]
          exact markLabel_one _ _ }
  map {a b} g :=
    ⟨ObjectProperty.homMk
      { left := g.hom.left
        right := g.hom.right
        w := (Category.id_comp _).trans (funext fun _ ↦ foldPoint_map g 1) },
      fun _ _ hp ↦ markLabel_le (foldPoint_map g 0) hp (leOfHom g.hom.left)⟩
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- An inert arrow at one position gives one that keeps the labels. -/
theorem isInertHom_foldLabel {a b : SemiInertOver foldChain.{u}} (g : a ⟶ b)
    (hl : a.obj.left = b.obj.left) (hg : FinPtd.IsInert g.hom.right) :
    IsInertHom (foldLabel.map g) :=
  ⟨hg, fun _ p' hp ↦ markLabel_eq (foldPoint_map g 0)
    (fun _ hq ↦ (hg p').unique hq hp) hp (Or.inl hl), Or.inl hl⟩

/-- Null maps get constant labels. -/
theorem isPure_foldLabel {a : SemiInertOver foldChain.{u}} (ha : SemiInertOver.IsNull a) :
    IsPure (foldLabel.obj a) := fun p ↦
  markLabel_of_ne fun h ↦ Option.some_ne_none p (h.symm.trans (foldPoint_of_isNull ha 0))

/-- Null maps stay null. -/
theorem isNull_foldLabel {a : SemiInertOver foldChain.{u}} (ha : SemiInertOver.IsNull a) :
    SemiInertOver.IsNull (foldLabel.obj a).base :=
  fun _ ↦ foldPoint_of_isNull ha 1

/-- At the start of the fold it is the label of a pair. -/
theorem atFoldStart_foldLabel : atFoldStart.{u} ⋙ foldLabel = pairLabel := by
  refine functor_ext (fun a ↦ obj_ext rfl rfl ?_ ?_) fun _ ↦ HEq.rfl
  · exact heq_of_eq (funext fun _ : Fin 1 ↦ rfl)
  · exact heq_of_eq (funext fun _ ↦ rfl)

/-- At the end of the fold it is the constant label. -/
theorem atStepEnd_foldLabel :
    atStepEnd (FinPtd.fold.{u} 2) ⋙ foldLabel = atPosition 1 ⋙ ofSemiInert _ := by
  refine functor_ext (fun a ↦ obj_ext rfl rfl ?_ ?_) fun _ ↦ HEq.rfl
  · refine heq_of_eq (funext fun i : Fin 1 ↦ ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · exact heq_of_eq (funext fun p ↦ markLabel_one _ p)

/-- The cone of the labelled bar construction. -/
abbrev labelBarCone : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ LabelledSemiInert (pointChain.{u} 1) :=
  Join.mapPair labelBar (𝟭 (Fin 1)) ⋙ KanExtension.cone IsInitialPart (ComposableArrows.mk₀ top)

/-- The bar construction below the fold gets the labelled bar construction. -/
theorem foldBarCone_foldLabel : foldBarCone.{u} ⋙ foldLabel = labelBarCone := by
  refine functor_ext (fun z ↦ ?_) fun {z z'} g ↦ ?_
  · rcases z with X | j
    · exact obj_ext rfl rfl (heq_of_eq (funext fun _ : Fin 1 ↦ rfl)) HEq.rfl
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact obj_ext rfl rfl (heq_of_eq (funext fun i : Fin 1 ↦ by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl)) (heq_of_eq (funext fun p ↦ markLabel_one _ p))
  · cases g with
    | left X Y g => exact HEq.rfl
    | right i j g =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact HEq.rfl
    | edge X j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact HEq.rfl

end LabelledSemiInert

/-- Restriction along a cofinal map keeps colimit cylinders. -/
theorem isColimitCylinder_whiskerRight_of_isCofinal {S T : SSet.{u}} {p : S ⟶ T}
    (hp : IsCofinal p) {Y : SSet.{u}} [Quasicategory Y] {k : T ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (hk : IsColimitCylinder k z) : IsColimitCylinder (p ▷ Δ[1] ≫ k) z :=
  (((Export.isCofinal_iff_o p).1 hp).isColimitCylinder_precomp_iff
    (isColimitCocone_iff_isColimitCylinder.2 hk).choose).2 hk

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- A transport along the fold over constant algebras has a colimit cone on the bar
construction. -/
theorem isColimitOver_foldBarCone_of_isTransport [IsSymmetricMonoidal q]
    {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} (e : (commutativeModules q) _⦋1⦌)
    (hech : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm foldChain.{u})
    (halg : CommutativeModuleSimplex.algebra e = SSet.const A)
    (ht : LabelledSemiInert.IsTransport q (commutativeModules.edgeFamily q e)) :
    NerveCone.IsColimitOver q
      (nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve e hech) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have hG := CommutativeModuleSimplex.isInertPreserving_toNerve e hech
  have hcol := LabelledSemiInert.isColimitOver_cone_of_isTransport exists_foldChain_map hG A
    (fun m z hz ↦ (CommutativeModuleSimplex.toNerve_of_isNull e hech z hz).trans (by rw [halg]))
    ((commutativeModules.isTransport_toNerve_iff e hech).2 ht) foldTop not_isStartPart_foldTop
  exact hcol.mapPair IsSymmetricMonoidal.isCoCartesianFibration
    (fun Y _ k z hk ↦ isColimitCylinder_whiskerRight_of_isCofinal isCofinal_nerveMap_foldBar hk)
    (γ := KanExtension.cone IsStartPart (ComposableArrows.mk₀ foldTop) ⋙ ObjectProperty.ι _ ⋙
      Comma.snd foldChain (𝟭 FinPtd.{u}))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hG.1).trans rfl))

/-- **A triangle over the fold gives two cones on the bar construction with an edge between
their apices**: the values of its first two faces and the edge under the third in `C`. -/
theorem exists_foldStepPrism [IsSymmetricMonoidal q]
    (t : (commutativeModules q) _⦋2⦌)
    (ht : CommutativeModuleSimplex.chain t = SSet.yonedaEquiv.symm foldStep.{u})
    (h₂ : CommutativeModuleSimplex.chain ((commutativeModules q).δ 2 t) =
      SSet.yonedaEquiv.symm foldChain.{u})
    (h₁ : CommutativeModuleSimplex.chain ((commutativeModules q).δ 1 t) =
      SSet.yonedaEquiv.symm foldChain.{u})
    (h₀ : CommutativeModuleSimplex.chain ((commutativeModules q).δ 0 t) =
      SSet.yonedaEquiv.symm (pointChain.{u} 1)) :
    ∃ P : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin (1 + 1))) ⟶ C,
      P ≫ q = nerveMap foldStepCones ≫ target foldStep ∧
      nerveMap (NerveCone.inclZero (DeltaN.{u} 1)ᵒᵖ 1) ≫ P =
        nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve _ h₂ ∧
      nerveMap (NerveCone.mapVertices (DeltaN.{u} 1)ᵒᵖ (NerveCone.succVertices 0)) ≫ P =
        nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve _ h₁ ∧
      SSet.yonedaEquiv (NerveCone.rightSimplex (DeltaN.{u} 1)ᵒᵖ 1 ≫ P) =
        (commutativeModules.forget q).app _ ((commutativeModules q).δ 0 t) := by
  let P : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin (1 + 1))) ⟶ C :=
    nerveMap foldStepCones ≫ CommutativeModuleSimplex.toNerve t ht
  have e₂ : nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve _ h₂ =
      nerveMap (NerveCone.inclZero (DeltaN.{u} 1)ᵒᵖ 1) ≫ P :=
    (CommutativeModuleSimplex.nerveMap_comp_toNerve_map t ht (SimplexCategory.δ 2) h₂
      foldBarCone (NerveCone.inclZero _ 1 ⋙ foldStepCones) (fun z ↦ by
        rcases z with X | j
        · rfl
        · rfl) (foldStepCones_toArrows _)).trans rfl
  have e₁ : nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve _ h₁ =
      nerveMap (NerveCone.mapVertices (DeltaN.{u} 1)ᵒᵖ (NerveCone.succVertices 0)) ≫ P :=
    (CommutativeModuleSimplex.nerveMap_comp_toNerve_map t ht (SimplexCategory.δ 1) h₁
      foldBarCone (NerveCone.mapVertices _ (NerveCone.succVertices 0) ⋙ foldStepCones) (fun z ↦ by
        rcases z with X | j
        · rfl
        · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
          rfl) (foldStepCones_toArrows _)).trans rfl
  have hv : (commutativeModules.forget q).app _ ((commutativeModules q).δ 0 t) =
      (CommutativeModuleSimplex.toNerve _ h₀).app (op ⦋1⦌) pointTops.{u} := by
    refine congrArg ((CommutativeModuleSimplex.map ((commutativeModules q).δ 0 t)).app _)
      (Subtype.ext (Prod.ext ?_ ?_))
    · refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
      fin_cases i <;> rfl
    · refine (congrArg (semiInertArrows.diagonal.app _)
        ((congrArg SSet.yonedaEquiv h₀).trans (Equiv.apply_symm_apply _ _))).trans ?_
      exact ComposableArrows.ext₁ rfl rfl rfl
  have hedge : (commutativeModules.forget q).app _ ((commutativeModules q).δ 0 t) =
      SSet.yonedaEquiv (NerveCone.rightSimplex (DeltaN.{u} 1)ᵒᵖ 1 ≫ P) := by
    refine hv.trans ((CommutativeModuleSimplex.toNerve_map_app (q := q) t ht (SimplexCategory.δ 0)
      h₀ pointTops foldStepTops (fun _ ↦ rfl) foldStepTops_toArrows).trans ?_)
    rw [SSet.yonedaEquiv_comp]
    refine congrArg ((CommutativeModuleSimplex.toNerve (q := q) t ht).app _) ?_
    refine Eq.trans ?_ (congrArg ((nerveMap foldStepCones).app _)
      (Equiv.apply_symm_apply _ _)).symm
    exact ComposableArrows.ext₁ rfl rfl rfl
  exact ⟨P, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (CommutativeModuleSimplex.isInertPreserving_toNerve t ht).1), e₂.symm, e₁.symm, hedge.symm⟩

/-- **Between two colimit cones on the bar construction over the fold and an identity the edge of
the apices is invertible.** -/
theorem isInvertibleEdge_rightSimplex_of_isColimitOver [IsSymmetricMonoidal q]
    (P : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin (1 + 1))) ⟶ C)
    (hP : P ≫ q = nerveMap foldStepCones ≫ target foldStep)
    (hc₀ : NerveCone.IsColimitOver q (nerveMap (NerveCone.inclZero (DeltaN.{u} 1)ᵒᵖ 1) ≫ P))
    (hc₁ : NerveCone.IsColimitOver q
      (nerveMap (NerveCone.mapVertices (DeltaN.{u} 1)ᵒᵖ (NerveCone.succVertices 0)) ≫ P)) :
    IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (NerveCone.rightSimplex (DeltaN.{u} 1)ᵒᵖ 1 ≫ P))) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨I⟩ := (NerveCone.IsColimitOver.isCoCartesianEdge P hc₀ hc₁).invStruct_of_degenerate
    (s := NFin.pt 1) (by
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc, hP, SSet.yonedaEquiv_comp]
      exact ComposableArrows.ext₁ rfl rfl rfl)
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- **A triangle over the fold between colimit cones ends with an equivalence in `C`.** -/
theorem isInvertibleEdge_forget_of_isColimitOver [IsSymmetricMonoidal q]
    (t : (commutativeModules q) _⦋2⦌)
    (ht : CommutativeModuleSimplex.chain t = SSet.yonedaEquiv.symm foldStep.{u})
    (h₂ : CommutativeModuleSimplex.chain ((commutativeModules q).δ 2 t) =
      SSet.yonedaEquiv.symm foldChain.{u})
    (h₁ : CommutativeModuleSimplex.chain ((commutativeModules q).δ 1 t) =
      SSet.yonedaEquiv.symm foldChain.{u})
    (h₀ : CommutativeModuleSimplex.chain ((commutativeModules q).δ 0 t) =
      SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (hc₂ : NerveCone.IsColimitOver q
      (nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve _ h₂))
    (hc₁ : NerveCone.IsColimitOver q
      (nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve _ h₁)) :
    IsInvertibleEdge
      (Edge.mk' ((commutativeModules.forget q).app _ ((commutativeModules q).δ 0 t))) := by
  obtain ⟨P, hP, e₂, e₁, hedge⟩ := exists_foldStepPrism t ht h₂ h₁ h₀
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) hedge
    (isInvertibleEdge_rightSimplex_of_isColimitOver P hP (e₂.symm ▸ hc₂) (e₁.symm ▸ hc₁))

end InfinityCat
