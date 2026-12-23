import Canon.Lemmas.InfinityCat.MarkedDescent.SectionsAlong
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleComponents
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Sections on constant tuples, read in the families over the pointed sets

Sections on a tuple of `n` equal entries `P` give, along a diagram of pointed maps out of the
positions, coCartesian sections along `P` over the targets, with coCartesian edges and strictly
natural in `P`.  At one entry this is an equivalence with the sections over `{*, 1}`.

## Main definitions and results

* `InfinityCat.PointedTuple.spreadFamily q P Φ`, with `InfinityCat.PointedTuple.spreadAt q P c`.
* `InfinityCat.PointedTuple.evalOne q P`.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits

noncomputable section

namespace InfinityCat.PointedTuple

variable {B : SSet.{w}} {n : ℕ} {P P' : Over B} {K K' : SSet.{w}}

/-- The target of a pointed map out of the positions. -/
def patternTarget (n : ℕ) : nerve (Pattern.{w} n) ⟶ NFin.{w} :=
  nerveMap (Under.forget (FinPtd.of.{w} n))

/-- The point of a constant tuple at every position, along a diagram of pointed maps. -/
def spread (P : Over B) (Φ : K ⟶ nerve (Pattern.{w} n)) :
    P.left ⊗ K ⟶ ((constant n).obj (op P)).points :=
  livePoints.lift (fst _ _ ≫ aliveEnd P) (snd _ _ ≫ Φ) (fun _ => some 0)
    (fun _ _ _ => 𝟙 P) fun _ _ _ _ => ⟨0, rfl, rfl⟩

/-- The spread point at a position. -/
theorem spread_point (P : Over B) (Φ : K ⟶ nerve (Pattern.{w} n)) {d m : SimplexCategoryᵒᵖ}
    (z : (P.left ⊗ K : SSet.{w}).obj d) (i : Fin n) (θ : d ⟶ m) (h) :
    (livePoints.toPoint ((spread P Φ).app d z)).point i θ h = P.left.map θ z.1 := by
  have hl : ∀ k, levelLive.{w} (0 : Fin 1)
      ((livePoints.toPoint ((aliveEnd P).app d z.1)).chain.obj (θ.unop.toOrderHom k)) :=
    fun _ => rfl
  exact (livePoints.liftValue_point (fst _ _ ≫ aliveEnd P) (snd _ _ ≫ Φ) (fun _ => some 0)
    (fun _ _ _ => 𝟙 P) (fun _ _ _ _ => ⟨0, rfl, rfl⟩) z (i' := i) (rfl : some (0 : Fin 1) = some 0)
    θ h hl).trans (aliveEnd_point P z.1 0 θ hl)

/-- The base of the spread points. -/
theorem spread_base (P : Over B) (Φ : K ⟶ nerve (Pattern.{w} n)) :
    spread P Φ ≫ ((constant n).obj (op P)).pointsBase =
      P.left ◁ (Φ ≫ patternTarget n) ≫ P.hom ▷ NFin.{w} := by
  refine SSet.hom_ext fun d => ?_
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  rfl

/-- Spreading is natural in the diagram. -/
theorem whiskerLeft_spread (P : Over B) (j : K' ⟶ K) (Φ : K ⟶ nerve (Pattern.{w} n)) :
    P.left ◁ j ≫ spread P Φ = spread P (j ≫ Φ) := by
  refine livePoints.hom_ext ?_ ?_ fun {d m} z i θ h h' => ?_
  · refine SSet.hom_ext fun d => ?_
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    rfl
  · refine SSet.hom_ext fun d => ?_
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    rfl
  · exact (spread_point P Φ ((P.left ◁ j).app d z) i θ h).trans
      (spread_point P (j ≫ Φ) z i θ h').symm

/-- Spreading is natural in the entry. -/
theorem spread_pointsMap (Φ : K ⟶ nerve (Pattern.{w} n)) (f : P' ⟶ P) :
    spread P' Φ ≫ pointsMap ((constant n).map f.op) = f.left ▷ K ≫ spread P Φ := by
  refine livePoints.hom_ext ?_ ?_ fun {d m} z i θ h h' => ?_
  · refine SSet.hom_ext fun d => ?_
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact (congrArg (fun G => (show ComposableArrows _ _ from Φ.app d z.2) ⋙ G)
      (show precomp ((constant n).map f.op) = 𝟭 _ from Under.mapId_eq _)).trans
      (Functor.comp_id _)
  · refine SSet.hom_ext fun d => ?_
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) d) z.1).symm
  · have hl : ∀ k, liveAt i ((livePoints.toPoint ((spread P' Φ).app d z)).chain.obj
        (θ.unop.toOrderHom k)) := fun k => by
      obtain ⟨l, hl, hlive⟩ := exists_live_of_precomp ((constant n).map f.op) (h k)
      obtain rfl : i = l := Option.some.inj hl
      exact hlive
    refine (pointsMap_point ((constant n).map f.op) ((spread P' Φ).app d z) (i := i) (j := i) rfl
      θ h hl).trans ?_
    refine (congrArg (f.left.app m) (spread_point P' Φ z i θ hl)).trans (Eq.trans ?_
      (spread_point P Φ ((f.left ▷ K).app d z) i θ h').symm)
    exact NatTrans.naturality_apply f.left θ z.1

variable {E : SSet.{w}} (q : E ⟶ B ⊗ NFin.{w})

/-- **The sections on a constant tuple along a diagram of pointed maps.** -/
def spreadFamily (P : Over B) (Φ : K ⟶ nerve (Pattern.{w} n)) :
    MarkedPair.sectionsOver q ((constant n).obj (op P)).pointsBase ⊗ K ⟶
      (coCartesianSections q (P.hom ▷ NFin.{w}) : SSet.{w}) :=
  MarkedPair.sectionsAlong q (spread P Φ) (spread_base P Φ)

/-- The sections along spread points lie over the targets of the pointed maps. -/
theorem spreadFamily_proj (P : Over B) (Φ : K ⟶ nerve (Pattern.{w} n)) :
    spreadFamily q P Φ ≫ coCartesianSectionsProj q (P.hom ▷ NFin.{w}) =
      snd _ _ ≫ Φ ≫ patternTarget n :=
  MarkedPair.sectionsAlong_proj _ _

/-- Edges along spread points are coCartesian. -/
theorem isCoCartesianEdge_spreadFamily [Quasicategory B] (hq : IsCoCartesianFibration q)
    (P : Over B) (Φ : K ⟶ nerve (Pattern.{w} n)) (e : K _⦋1⦌)
    (y : (MarkedPair.sectionsOver q ((constant n).obj (op P)).pointsBase) _⦋0⦌) :
    IsCoCartesianEdge (coCartesianSectionsProj q (P.hom ▷ NFin.{w}))
      ((spreadFamily q P Φ).app _
        ((MarkedPair.sectionsOver q ((constant n).obj (op P)).pointsBase).σ 0 y, e)) := by
  have := quasicategory_tensor_NFin B
  exact MarkedPair.isCoCartesianEdge_sectionsAlong hq _ _ e y

/-- The sections along spread points are natural in the entry. -/
theorem whiskerRight_spreadFamily (Φ : K ⟶ nerve (Pattern.{w} n)) (f : P' ⟶ P)
    (R : (coCartesianSections q (P.hom ▷ NFin.{w}) : SSet.{w}) ⟶
      (coCartesianSections q (P'.hom ▷ NFin.{w}) : SSet.{w}))
    (hR : R ≫ coCartesianSectionsProj q (P'.hom ▷ NFin.{w}) =
      coCartesianSectionsProj q (P.hom ▷ NFin.{w}))
    (hRf : R ≫ (coCartesianSections q (P'.hom ▷ NFin.{w})).ι ≫ fst _ _ =
      ((coCartesianSections q (P.hom ▷ NFin.{w})).ι ≫ fst _ _) ≫
        (MonoidalClosed.pre f.left).app E) :
    (tupleSections q).map ((constant n).map f.op) ▷ K ≫ spreadFamily q P' Φ =
      spreadFamily q P Φ ≫ R :=
  MarkedPair.restriction_sectionsAlong (pointsMap_base _) f.left _ _ _ _
    (spread_pointsMap Φ f) R hR hRf

/-- The sections on a constant tuple at one pointed map. -/
def spreadAt (P : Over B) (c : Pattern.{w} n) :
    MarkedPair.sectionsOver q ((constant n).obj (op P)).pointsBase ⟶
      (coCartesianSections q (P.hom ▷ NFin.{w}) : SSet.{w}) :=
  lift (𝟙 _) (SSet.const MarkedPair.pointParameter) ≫
    spreadFamily q P (SSet.const (nerveEquiv.symm c) : Δ[0] ⟶ nerve (Pattern.{w} n))

/-- The sections along spread points at a vertex of the diagram. -/
theorem lift_const_spreadFamily (P : Over B) (Φ : K ⟶ nerve (Pattern.{w} n)) (v : K _⦋0⦌)
    {c : Pattern.{w} n} (hc : Φ.app _ v = nerveEquiv.symm c) :
    lift (𝟙 _) (SSet.const v) ≫ spreadFamily q P Φ = spreadAt q P c := by
  have e : (SSet.const v : (Δ[0] : SSet.{w}) ⟶ K) ≫ Φ = SSet.const (nerveEquiv.symm c) := by
    rw [const_comp, hc]
  have h := MarkedPair.whiskerLeft_sectionsAlong (q := q)
    (SSet.const v : (Δ[0] : SSet.{w}) ⟶ K) (spread P Φ) (spread_base P Φ)
  refine Eq.trans ?_ (congrArg (lift (𝟙 _) (SSet.const MarkedPair.pointParameter) ≫ ·) (h.trans
    (MarkedPair.sectionsAlong_congr ((whiskerLeft_spread P _ Φ).trans (congrArg (spread P) e))
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ patternTarget n) e)) _ (spread_base P _))))
  rw [← Category.assoc, lift_whiskerLeft, comp_const]
  rfl

/-- The sections on one entry, over `{*, 1}`. -/
theorem exists_evalOne (P : Over B) :
    ∃ F : MarkedPair.sectionsOver q ((constant 1).obj (op P)).pointsBase ⟶
        (MarkedPair.sectionsAt q (P.hom ▷ NFin.{w}) (NFin.pt 1) : SSet.{w}),
      P.left ◁ F ≫ MarkedPair.sectionFamily q (P.hom ▷ NFin.{w}) (NFin.pt 1) =
        entryPoints ((constant 1).obj (op P)) (0 : Fin 1) ▷ _ ≫
          MarkedPair.sectionFamily q (fst _ _ ≫ ((constant 1).obj (op P)).pointsBase)
            MarkedPair.pointParameter :=
  MarkedPair.exists_restrict (q := q) _ (by
    rw [MarkedPair.baseAt_fst]
    refine (entryPoints_base ((constant 1).obj (op P)) (0 : Fin 1)).trans ?_
    rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp]
    rfl)

/-- **The sections on one entry, as sections over `{*, 1}`.** -/
def evalOne (P : Over B) :
    MarkedPair.sectionsOver q ((constant 1).obj (op P)).pointsBase ⟶
      (MarkedPair.sectionsAt q (P.hom ▷ NFin.{w}) (NFin.pt 1) : SSet.{w}) :=
  (exists_evalOne q P).choose

/-- The family of the sections on one entry. -/
theorem evalOne_family (P : Over B) :
    P.left ◁ evalOne q P ≫ MarkedPair.sectionFamily q (P.hom ▷ NFin.{w}) (NFin.pt 1) =
      entryPoints ((constant 1).obj (op P)) (0 : Fin 1) ▷ _ ≫
        MarkedPair.sectionFamily q (fst _ _ ≫ ((constant 1).obj (op P)).pointsBase)
          MarkedPair.pointParameter :=
  (exists_evalOne q P).choose_spec

/-- Entries are natural. -/
theorem entryPoints_pointsMap (f : P' ⟶ P) :
    entryPoints ((constant 1).obj (op P')) (0 : Fin 1) ≫ pointsMap ((constant 1).map f.op) =
      f.left ≫ entryPoints ((constant 1).obj (op P)) (0 : Fin 1) := by
  refine livePoints.hom_ext ?_ ?_ fun {d m} z i θ h h' => ?_
  · refine SSet.hom_ext fun d => ?_
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact (congrArg (fun G => (livePoints.toPoint
        ((entryPoints ((constant 1).obj (op P')) (0 : Fin 1)).app d z)).chain ⋙ G)
      (show precomp ((constant 1).map f.op) = 𝟭 _ from Under.mapId_eq _)).trans
      (Functor.comp_id _)
  · refine SSet.hom_ext fun d => ?_
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) d) z).symm
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hl : ∀ k, liveAt (0 : Fin 1) ((livePoints.toPoint
        ((entryPoints ((constant 1).obj (op P')) (0 : Fin 1)).app d z)).chain.obj
          (θ.unop.toOrderHom k)) := fun _ =>
      (liveAt_atLevel_iff (0 : Fin 1) 0 _).2 ⟨rfl, rfl⟩
    refine (pointsMap_point ((constant 1).map f.op) _ (i := (0 : Fin 1)) (j := (0 : Fin 1)) rfl θ h
      hl).trans ?_
    refine (congrArg (f.left.app m) (entryPoints_point ((constant 1).obj (op P')) (0 : Fin 1) z θ hl)).trans (Eq.trans ?_
      (entryPoints_point ((constant 1).obj (op P)) (0 : Fin 1) (f.left.app d z) θ h').symm)
    exact NatTrans.naturality_apply f.left θ z

/-- The sections on one entry are natural. -/
theorem evalOne_natural (f : P' ⟶ P)
    (R : (coCartesianSections q (P.hom ▷ NFin.{w}) : SSet.{w}) ⟶
      (coCartesianSections q (P'.hom ▷ NFin.{w}) : SSet.{w}))
    (hR : R ≫ coCartesianSectionsProj q (P'.hom ▷ NFin.{w}) =
      coCartesianSectionsProj q (P.hom ▷ NFin.{w}))
    (hRf : R ≫ (coCartesianSections q (P'.hom ▷ NFin.{w})).ι ≫ fst _ _ =
      ((coCartesianSections q (P.hom ▷ NFin.{w})).ι ≫ fst _ _) ≫
        (MonoidalClosed.pre f.left).app E) :
    (tupleSections q).map ((constant 1).map f.op) ≫ evalOne q P' =
      evalOne q P ≫ underlyingMap R hR :=
  MarkedPair.restriction_comp_restrict (pointsMap_base _) f.left (entryPoints_pointsMap f)
    (evalOne_family q P) (evalOne_family q P') R hRf (underlyingMap_ι R hR)

/-- **The sections on one entry are those over `{*, 1}`.** -/
theorem isEquivalence_evalOne [Quasicategory B] (hq : IsCoCartesianFamily q) (P : Over B) :
    IsEquivalence (evalOne q P) := by
  have := quasicategory_tensor_NFin B
  refine (MarkedPair.Descends.iff_isEquivalence hq.1.1 (MarkedPair.baseAt_fst _) ?_
    (evalOne_family q P)).2 (hq.descends_entryPoints_single P)
  refine Eq.trans ?_ (entryPoints_base ((constant 1).obj (op P)) (0 : Fin 1)).symm
  rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp]
  rfl

/-- The spread points at the pointed map of a map to one entry are that entry, moved along it. -/
theorem spread_const (P : Over B) (a : (constant n).obj (op P) ⟶ (constant 1).obj (op P))
    (ha : ∀ i j (h : a.index i = some j), a.map i j h = 𝟙 P) :
    spread P (SSet.const (nerveEquiv.symm
        ((precomp a).obj ((atLevel.{w} (0 : Fin 1)).obj ⟨0⟩).obj)) :
          (Δ[0] : SSet.{w}) ⟶ nerve (Pattern.{w} n)) =
      fst _ _ ≫ entryPoints ((constant 1).obj (op P)) (0 : Fin 1) ≫ pointsMap a := by
  refine livePoints.hom_ext ?_ ?_ fun {d m} z i θ h h' => ?_
  · refine SSet.hom_ext fun d => ?_
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun k l g => heq_of_eq ?_
    exact (((congrArg (precomp a).map (congrArg (ObjectProperty.ι _).map
      ((atLevel.{w} (0 : Fin 1)).map_id _))).trans (congrArg (precomp a).map
        ((ObjectProperty.ι _).map_id _))).trans ((precomp a).map_id _)).symm
  · refine SSet.hom_ext fun d => ?_
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    rfl
  · obtain ⟨j, hj, -⟩ := exists_live_of_precomp a (h' 0)
    have hl : ∀ k, liveAt j ((livePoints.toPoint
        ((entryPoints ((constant 1).obj (op P)) (0 : Fin 1)).app d z.1)).chain.obj
          (θ.unop.toOrderHom k)) := fun k => by
      obtain ⟨j', hj', hlive⟩ := exists_live_of_precomp a (h' k)
      obtain rfl : j = j' := Option.some.inj (hj.symm.trans hj')
      exact hlive
    refine (spread_point P _ z i θ h).trans (Eq.symm ?_)
    refine (pointsMap_point a _ hj θ h' hl).trans ?_
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [ha i _ hj]
    exact entryPoints_point ((constant 1).obj (op P)) (0 : Fin 1) z.1 θ hl

/-- **The sections of a constant tuple at the pointed map of a map to one entry.** -/
theorem spreadAt_eq (P : Over B) (a : (constant n).obj (op P) ⟶ (constant 1).obj (op P))
    (ha : ∀ i j (h : a.index i = some j), a.map i j h = 𝟙 P) {c : Pattern.{w} n}
    (hc : c = (precomp a).obj ((atLevel.{w} (0 : Fin 1)).obj ⟨0⟩).obj) :
    spreadAt q P c = ((tupleSections q).map a ≫ evalOne q P) ≫
      (MarkedPair.sectionsAt q (P.hom ▷ NFin.{w}) (NFin.pt 1)).ι := by
  subst hc
  have hv : (SSet.const (nerveEquiv.symm
      ((precomp a).obj ((atLevel.{w} (0 : Fin 1)).obj ⟨0⟩).obj)) :
        (Δ[0] : SSet.{w}) ⟶ nerve (Pattern.{w} n)) ≫ patternTarget n =
      SSet.const (NFin.pt 1) := by
    refine (const_comp _ (patternTarget n)).trans ?_
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have hbase : (fst P.left Δ[0] ≫ entryPoints ((constant 1).obj (op P)) (0 : Fin 1) ≫
      pointsMap a) ≫ ((constant n).obj (op P)).pointsBase =
        P.left ◁ SSet.const (NFin.pt 1) ≫ P.hom ▷ NFin.{w} := by
    refine (congrArg (· ≫ _) (spread_const P a ha).symm).trans ((spread_base P _).trans ?_)
    exact congrArg (fun c => P.left ◁ c ≫ P.hom ▷ NFin.{w}) hv
  refine (congrArg (lift (𝟙 _) (SSet.const MarkedPair.pointParameter) ≫ ·)
    (MarkedPair.sectionsAlong_congr (q := q) (spread_const P a ha) hv (spread_base P _) hbase)).trans
      ?_
  exact MarkedPair.lift_const_sectionsAlong
    (MarkedPair.whiskerLeft_comp_sectionFamily
      (MarkedPair.restriction_family (pointsMap a) (pointsMap_base a)) (evalOne_family q P)) hbase

/-- The identity of the positions, to a pointed map out of them. -/
def patternEdge {m : FinPtd.{w}} (φ : FinPtd.of.{w} n ⟶ m) :
    (Δ[1] : SSet.{w}) ⟶ nerve (Pattern.{w} n) :=
  SSet.yonedaEquiv.symm (show (nerve (Pattern.{w} n)) _⦋1⦌ from ComposableArrows.mk₁
    (Under.homMk φ (Category.id_comp φ) : Under.mk (𝟙 (FinPtd.of.{w} n)) ⟶ Under.mk φ))

/-- The edge of the identity of the positions to a pointed map lies over this map. -/
theorem patternEdge_target {m : ℕ} (φ : FinPtd.of.{w} n ⟶ FinPtd.of m) :
    patternEdge φ ≫ patternTarget n = SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge := by
  rw [patternEdge, yonedaEquiv_symm_comp]
  exact congrArg _ (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The sections along an edge of pointed maps start at the identity of the positions. -/
theorem ι₀_spreadFamily_patternEdge (P : Over B) {m : FinPtd.{w}} (φ : FinPtd.of.{w} n ⟶ m) :
    ι₀ ≫ spreadFamily q P (patternEdge φ) = spreadAt q P (Under.mk (𝟙 _)) :=
  lift_const_spreadFamily q P _ _
    ((yonedaEquiv_symm_app_zero _).trans (ComposableArrows.ext₀ rfl))

/-- The sections along an edge of pointed maps end at the pointed map. -/
theorem ι₁_spreadFamily_patternEdge (P : Over B) {m : FinPtd.{w}} (φ : FinPtd.of.{w} n ⟶ m) :
    ι₁ ≫ spreadFamily q P (patternEdge φ) = spreadAt q P (Under.mk φ) :=
  lift_const_spreadFamily q P _ _
    ((yonedaEquiv_symm_app_one _).trans (ComposableArrows.ext₀ rfl))

end InfinityCat.PointedTuple
