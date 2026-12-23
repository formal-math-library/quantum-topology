import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor
import Canon.Lemmas.InfinityCat.Operators.Pointwise

/-!
# Restriction and constants for pointwise structures

Constant diagrams and restriction along maps are maps of categories of operators between
pointwise structures, so they give strong monoidal functors of homotopy categories; a homotopy of
maps of shapes gives a monoidal transformation of the restrictions.

## Main definitions

* `InfinityCat.Operators.ofMap`: the map of categories of operators of a map over pointed finite
  sets that keeps enough coCartesian lifts.
* `InfinityCat.Operators.pointwiseConst`, `InfinityCat.Operators.pointwisePre`: constants and
  restriction.
* `InfinityCat.Operators.preTrans`: the transformation of restrictions given by a homotopy.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed (curry uncurry)

namespace Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}}

/-- The total space, as a quasicategory. -/
noncomputable abbrev totalQCat (C : SymmetricMonoidalInfinityCategory.{u}) : SSet.QCat.{u} :=
  ⟨C.total, quasicategory_total C⟩

/-- Edges of the nerve with the same simplex give morphisms that differ by `eqToHom`. -/
theorem homEquiv_eq_of_edge {a b a' b' : (nerve FinPtd.{u}) _⦋0⦌} (e : Edge a b)
    (e' : Edge a' b') (h : e.edge = e'.edge) :
    nerve.homEquiv e = eqToHom (congrArg nerveEquiv (e.src_eq.symm.trans
      ((congrArg _ h).trans e'.src_eq))) ≫ nerve.homEquiv e' ≫
        eqToHom (congrArg nerveEquiv (e.tgt_eq.symm.trans
          ((congrArg _ h).trans e'.tgt_eq))).symm := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  rw [Edge.ext h]
  simp

/-- A map over pointed finite sets lies over them on homotopy categories. -/
theorem homotopyIndex_comp (F : C.total ⟶ D.total) (hF : F ≫ D.proj = C.proj) :
    Truncated.mapHomotopyCategory ((truncation 2).map F) ⋙ homotopyIndex D.proj =
      homotopyIndex C.proj := by
  refine Truncated.HomotopyCategory.functor_ext
    (fun x => congrArg nerveEquiv (congrArg (fun φ => φ.app _ x) hF)) fun x y e => ?_
  refine (homotopyIndex_map_edgeClass D ((Edge.ofTruncated e).map F)).trans ?_
  refine (homEquiv_eq_of_edge _ ((Edge.ofTruncated e).map (projNerve C))
    (congrArg (fun φ => φ.app _ e.edge) hF)).trans ?_
  exact congrArg (_ ≫ ·) (congrArg (· ≫ _) (homotopyIndex_map_edgeClass C
    (Edge.ofTruncated e)).symm)

/-- The map of categories of operators of a map over pointed finite sets that sends some
coCartesian lift of every edge to a coCartesian edge. -/
noncomputable def ofMap (F : C.total ⟶ D.total) (hF : F ≫ D.proj = C.proj)
    (h : ∀ (x : C.total _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.{u}.δ 1 f = C.proj.app _ x →
      ∃ e : C.total _⦋1⦌, C.total.δ 1 e = x ∧ C.proj.app _ e = f ∧
        IsCoCartesianEdge C.proj e ∧ IsCoCartesianEdge D.proj (F.app _ e)) :
    OperatorMap (homotopyIndex C.proj) (homotopyIndex D.proj) where
  functor := Truncated.mapHomotopyCategory ((truncation 2).map F)
  over_eq := homotopyIndex_comp F hF
  preservesUniversal := by
    refine preservesUniversal_of_exists_lift _ fun a _ φ => ?_
    obtain ⟨a, rfl⟩ : ∃ v, Truncated.HomotopyCategory.mk v = a :=
      Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨f, hf, hlift⟩ := exists_baseEdge C a φ
    obtain ⟨e, hsrc, hpe, he, he'⟩ := h a f hf
    let e₁ : Edge a (C.total.δ 0 e) := Edge.mk e hsrc rfl
    exact ⟨_, edgeClass C e₁, hlift _ e₁ hpe, isUniversalArrow_edgeClass C (e := e₁) he,
      isUniversalArrow_edgeClass D (e := e₁.map F) he'⟩

/-- The component edge of a homotopy of maps of total spaces. -/
noncomputable def homotopyEdge {F G : C.total ⟶ D.total} (Φ : C.total ⊗ Δ[1] ⟶ D.total)
    (h₀ : ι₀ ≫ Φ = F) (h₁ : ι₁ ≫ Φ = G) (k : C.total _⦋0⦌) :
    Edge (F.app _ k) (G.app _ k) :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ Φ))
    ((δ_one_component _ _).trans (by rw [h₀])) ((δ_zero_component _ _).trans (by rw [h₁]))

/-- A component of a homotopy over pointed finite sets is vertical. -/
theorem map_component {F G : C.total ⟶ D.total} (Φ : C.total ⊗ Δ[1] ⟶ D.total)
    (h₀ : ι₀ ≫ Φ = F) (h₁ : ι₁ ≫ Φ = G) (hΦ : Φ ≫ D.proj = fst _ _ ≫ C.proj)
    (k : C.total _⦋0⦌)
    (e : (homotopyIndex D.proj).obj (Truncated.HomotopyCategory.mk (F.app _ k)) =
      (homotopyIndex D.proj).obj (Truncated.HomotopyCategory.mk (G.app _ k))) :
    (homotopyIndex D.proj).map (edgeClass D (homotopyEdge Φ h₀ h₁ k)) = eqToHom e := by
  refine (homotopyIndex_map_edgeClass D (homotopyEdge Φ h₀ h₁ k)).trans ?_
  refine (homEquiv_eq_of_edge _ (Edge.id ((projNerve C).app _ k)) ?_).trans ?_
  · exact (component_comp _ D.proj k).symm.trans
      ((congrArg (fun φ => SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ φ)) hΦ).trans
        (component_fst_comp C.proj k))
  · exact ((congrArg (eqToHom _ ≫ ·) ((congrArg (· ≫ eqToHom _) (nerve.homEquiv_id _)).trans
      (Category.id_comp _))).trans (eqToHom_trans _ _))

/-- The transformation given by a homotopy over pointed finite sets. -/
noncomputable def transOfHomotopy {F G : C.total ⟶ D.total} (Φ : C.total ⊗ Δ[1] ⟶ D.total)
    (h₀ : ι₀ ≫ Φ = F) (h₁ : ι₁ ≫ Φ = G) :
    Truncated.mapHomotopyCategory ((truncation 2).map F) ⟶
      Truncated.mapHomotopyCategory ((truncation 2).map G) :=
  Truncated.HomotopyCategory.mkNatTrans
    (fun k => edgeClass D (homotopyEdge Φ h₀ h₁ k))
    (fun _ _ e => HoCat.component_natural (C := totalQCat C) (D := totalQCat D) (f := ⟨F⟩)
      (g := ⟨G⟩) Φ h₀ h₁ (SSet.Edge.ofTruncated e))

/-- The transformation given by a homotopy over pointed finite sets is vertical. -/
theorem map_transOfHomotopy {F G : C.total ⟶ D.total} (Φ : C.total ⊗ Δ[1] ⟶ D.total)
    (h₀ : ι₀ ≫ Φ = F) (h₁ : ι₁ ≫ Φ = G) (hΦ : Φ ≫ D.proj = fst _ _ ≫ C.proj)
    (a : ((truncation 2).obj C.total).HomotopyCategory)
    (e : (homotopyIndex D.proj).obj ((Truncated.mapHomotopyCategory ((truncation 2).map F)).obj a) =
      (homotopyIndex D.proj).obj ((Truncated.mapHomotopyCategory ((truncation 2).map G)).obj a)) :
    (homotopyIndex D.proj).map ((transOfHomotopy Φ h₀ h₁).app a) = eqToHom e := by
  obtain ⟨k, rfl⟩ : ∃ v, Truncated.HomotopyCategory.mk v = a :=
    Truncated.HomotopyCategory.mk_surjective a
  exact map_component Φ h₀ h₁ hΦ k e

variable (C) (K L : SSet.{u})

/-- The constant diagrams. -/
noncomputable def pointwiseConstMap : C.total ⟶ (pointwise C K).total :=
  pullback.lift (curry (snd K C.total)) C.proj (by
    rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_snd])

theorem pointwiseConstMap_fst :
    pointwiseConstMap C K ≫ pointwiseFun C K = curry (snd K C.total) :=
  pullback.lift_fst _ _ _

theorem pointwiseConstMap_proj : pointwiseConstMap C K ≫ (pointwise C K).proj = C.proj :=
  pullback.lift_snd _ _ _

/-- Constant diagrams, as a map of categories of operators. -/
noncomputable def pointwiseConst :
    OperatorMap (homotopyIndex C.proj) (homotopyIndex (pointwise C K).proj) :=
  ofMap (pointwiseConstMap C K) (pointwiseConstMap_proj C K) fun x f hf => by
    obtain ⟨e, he₁, he₂, he₃⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.2 x f hf
    refine ⟨e, he₁, he₂, he₃, isCoCartesianEdge_pointwise C K _ fun k => ?_⟩
    refine cast (congrArg (IsCoCartesianEdge C.proj) ?_) he₃
    have h₁ : (pointwiseFun C K).app _ ((pointwiseConstMap C K).app _ e) =
        (curry (snd K C.total)).app _ e :=
      congrArg (fun φ => φ.app _ e) (pointwiseConstMap_fst C K)
    rw [h₁]
    exact (congrArg (fun φ => φ.app _ ((K.σ 0 k, e) : (K ⊗ C.total : SSet.{u}) _⦋1⦌))
      (MonoidalClosed.whiskerLeft_curry_ihom_ev_app (g := snd K C.total))).symm

/-- The square of the pointwise structure. -/
@[reassoc]
theorem pointwiseFun_comp :
    pointwiseFun C K ≫ (ihom K).map C.proj = (pointwise C K).proj ≫ curry (snd K NFin.{u}) :=
  pullback.condition

variable {K L}

/-- Restriction of diagrams. -/
noncomputable def pointwisePreMap (a : L ⟶ K) : (pointwise C K).total ⟶ (pointwise C L).total :=
  pullback.lift (pointwiseFun C K ≫ (MonoidalClosed.pre a).app C.total) (pointwise C K).proj (by
    rw [Category.assoc, ← (MonoidalClosed.pre a).naturality, pointwiseFun_comp_assoc,
      MonoidalClosed.curry_pre_app, whiskerRight_snd])

theorem pointwisePreMap_fst (a : L ⟶ K) :
    pointwisePreMap C a ≫ pointwiseFun C L = pointwiseFun C K ≫ (MonoidalClosed.pre a).app _ :=
  pullback.lift_fst _ _ _

theorem pointwisePreMap_proj (a : L ⟶ K) :
    pointwisePreMap C a ≫ (pointwise C L).proj = (pointwise C K).proj :=
  pullback.lift_snd _ _ _

/-- Restriction, as a map of categories of operators. -/
noncomputable def pointwisePre (a : L ⟶ K) :
    OperatorMap (homotopyIndex (pointwise C K).proj) (homotopyIndex (pointwise C L).proj) :=
  ofMap (pointwisePreMap C a) (pointwisePreMap_proj C a) fun x f hf => by
    obtain ⟨e, he₁, he₂, he₃⟩ := exists_pointwise_lift C K x f hf
    refine ⟨e, he₁, he₂, isCoCartesianEdge_pointwise C K e he₃,
      isCoCartesianEdge_pointwise C L _ fun l => ?_⟩
    refine cast (congrArg (IsCoCartesianEdge C.proj) ?_) (he₃ (a.app _ l))
    have h₁ : (pointwiseFun C L).app _ ((pointwisePreMap C a).app _ e) =
        ((MonoidalClosed.pre a).app C.total).app _ ((pointwiseFun C K).app _ e) :=
      congrArg (fun φ => φ.app _ e) (pointwisePreMap_fst C a)
    rw [h₁]
    refine Eq.trans ?_ (congrArg (fun φ => φ.app _ ((L.σ 0 l, (pointwiseFun C K).app _ e) :
      (L ⊗ (ihom K).obj C.total : SSet.{u}) _⦋1⦌))
      (MonoidalClosed.id_tensor_pre_app_comp_ev a C.total)).symm
    exact congrArg (fun z => ((ihom.ev K).app C.total).app _ (z, (pointwiseFun C K).app _ e))
      (σ_naturality_apply a 0 l).symm

section Homotopy

variable {s t : L ⟶ K} (H : L ⊗ Δ[1] ⟶ K) (h₀ : ι₀ ≫ H = s) (h₁ : ι₁ ≫ H = t)

/-- The homotopy of restrictions given by a homotopy of shapes. -/
noncomputable def pointwisePreHomotopy :
    (pointwise C K).total ⊗ Δ[1] ⟶ (pointwise C L).total :=
  pullback.lift
    (curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _ ≫ pointwiseFun C K) ≫
      (ihom.ev K).app C.total))
    (fst _ _ ≫ (pointwise C K).proj) (by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc,
      ← ihom.ev_naturality, lift_whiskerLeft_assoc, whiskerLeft_snd]
    simp only [Category.assoc]
    rw [pointwiseFun_comp, ← Category.assoc (fst _ _), ← Category.assoc (snd _ _),
      ← lift_whiskerLeft_assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app, lift_snd])

include h₀ in
theorem ι₀_pointwisePreHomotopy : ι₀ ≫ pointwisePreHomotopy C H = pointwisePreMap C s := by
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (ι₀ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, whisker_exchange_assoc]
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [← h₀]
      simp only [Category.assoc, lift_fst, whiskerLeft_fst, whiskerRight_fst]
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp
      · simp
    · simp
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
    simp

include h₁ in
theorem ι₁_pointwisePreHomotopy : ι₁ ≫ pointwisePreHomotopy C H = pointwisePreMap C t := by
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (ι₁ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, whisker_exchange_assoc]
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [← h₁]
      simp only [Category.assoc, lift_fst, whiskerLeft_fst, whiskerRight_fst]
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp
      · simp
    · simp
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
    simp

theorem pointwisePreHomotopy_proj :
    pointwisePreHomotopy C H ≫ (pointwise C L).proj = fst _ _ ≫ (pointwise C K).proj :=
  pullback.lift_snd _ _ _

/-- The transformation of restrictions given by a homotopy of shapes. -/
noncomputable def preTrans : (pointwisePre C s).functor ⟶ (pointwisePre C t).functor :=
  transOfHomotopy (pointwisePreHomotopy C H) (ι₀_pointwisePreHomotopy C H h₀)
    (ι₁_pointwisePreHomotopy C H h₁)

/-- The transformation is vertical. -/
theorem map_preTrans (a : ((truncation 2).obj (pointwise C K).total).HomotopyCategory) :
    (homotopyIndex (pointwise C L).proj).map ((preTrans C H h₀ h₁).app a) =
      eqToHom (((pointwisePre C s).obj_eq a).trans ((pointwisePre C t).obj_eq a).symm) :=
  map_transOfHomotopy _ _ _ (pointwisePreHomotopy_proj C H) a _

end Homotopy

end Operators

end InfinityCat
