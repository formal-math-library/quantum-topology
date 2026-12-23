import Canon.Lemmas.InfinityCat.LeftStraighten.FamilyCategoryMaps
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# The universal left fibration

The universe of left families carries a tautological family, one universe up, whose members over
a simplex are the members of the family at the tautological simplex.  Its restriction along a map
out of a small simplicial set is the family of that map, so that lifts to its total object are
lifts to the total object of that family; in particular its projection is a left fibration.

## Main definitions and results

* `FoundationalLemmas.SigmaInfinity.universalFamily`: the tautological family of a universe.
* `FoundationalLemmas.SigmaInfinity.toUniversal`, `exists_lift_classified`: its restrictions.
* `FoundationalLemmas.SigmaInfinity.familyToUniversal`: the map of a family.
* `FoundationalLemmas.SigmaInfinity.leftFibrations_universalFamily`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat.LeftStraighten Family

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

variable {P : ∀ n : SimplexCategory, Family (SSet.stdSimplex.{u}.obj n) → Prop}
  {hP : ∀ {m n : SimplexCategory} (f : m ⟶ n) (e : Family (SSet.stdSimplex.{u}.obj n)),
    P n e → P m (e.pull (SSet.stdSimplex.map f))}

/-- The members of a simplex of a universe agree with those of its faces. -/
theorem universe_fibre_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    {σ : (universeOf P hP).obj d} {σ' : (universeOf P hP).obj d'}
    (h : (universeOf P hP).map θ σ = σ') :
    σ.1.Fibre ((SSet.stdSimplex.{u}.obj d.unop).map θ (tautSimplex d)) =
      σ'.1.Fibre (tautSimplex d') := by
  subst h
  rw [map_tautSimplex]
  rfl

variable (hP) in
/-- The tautological family of a universe of families. -/
def universalFamily : Family.{u + 1} (universeOf P hP) where
  Fibre {d} σ := ULift.{u + 1} (σ.1.Fibre (tautSimplex d))
  act {d d' σ σ'} θ h v := ⟨cast (universe_fibre_map θ h) (σ.1.act θ rfl v.down)⟩
  act_id {d σ} h v := ULift.ext _ _ <| by
    change cast (universe_fibre_map (𝟙 d) h) (σ.1.act (𝟙 d) rfl v.down) = v.down
    refine eq_of_heq ((cast_heq _ _).trans ?_)
    have hid : (SSet.stdSimplex.{u}.obj d.unop).map (𝟙 d) (tautSimplex d) = tautSimplex d :=
      Functor.map_id_apply _ d _
    exact (act_heq rfl rfl (h₁ := hid) rfl hid HEq.rfl).trans (heq_of_eq (σ.1.act_id hid v.down))
  act_act {d d' d'' σ σ' σ''} θ h θ' h' v := ULift.ext _ _ <| by
    change cast (universe_fibre_map θ' h')
      (σ'.1.act θ' rfl (cast (universe_fibre_map θ h) (σ.1.act θ rfl v.down))) =
        cast (universe_fibre_map (θ ≫ θ') (by rw [Functor.map_comp_apply, h, h']))
          (σ.1.act (θ ≫ θ') rfl v.down)
    refine eq_of_heq ((cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm))
    refine HEq.trans ?_ (heq_of_eq (σ.1.act_act θ rfl θ'
      (Functor.map_comp_apply (SSet.stdSimplex.{u}.obj d.unop) θ θ' (tautSimplex d)).symm v.down))
    subst h
    change HEq ((σ.1.pull (SSet.stdSimplex.map θ.unop)).act θ' rfl
      (cast (congrArg σ.1.Fibre (map_tautSimplex θ)) (σ.1.act θ rfl v.down))) _
    refine (act_heq rfl rfl (e' := σ.1.pull _)
      (v₁ := cast (congrArg σ.1.Fibre (map_tautSimplex θ)) (σ.1.act θ rfl v.down))
      rfl rfl ((cast_heq _ _).trans (cast_heq _ _).symm) (h₁ := rfl)).trans ?_
    refine act_heq rfl rfl (map_tautSimplex θ).symm ?_ (cast_heq _ _)
    rw [Functor.map_comp_apply]
    rfl

/-- Two members of the tautological family are equal when their simplices and members are. -/
theorem universalFamily_total_eq_iff {d : SimplexCategoryᵒᵖ}
    {t t' : (universalFamily hP).total.obj d} :
    t = t' ↔ t.1 = t'.1 ∧ HEq t.2.down t'.2.down := by
  refine ⟨by rintro rfl; exact ⟨rfl, HEq.rfl⟩, fun ⟨h, h'⟩ => ?_⟩
  obtain ⟨σ, v⟩ := t
  obtain ⟨σ', v'⟩ := t'
  change σ = σ' at h
  subst h
  exact congrArg _ (ULift.ext _ _ (eq_of_heq h'))

/-- The operations of the family of a map into a universe are those of the tautological
family. -/
theorem classified_act_heq_universalFamily {K : SSet.{u}}
    (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP) {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') {k : K.obj d} {k' : K.obj d'} (h : K.map θ k = k')
    {σ : (universeOf P hP).obj d'}
    (h' : (universeOf P hP).map θ (F.app d ⟨k⟩) = σ) (v : (classified F).Fibre k) :
    HEq ((classified F).act θ h v)
      ((universalFamily hP).act (b := F.app d ⟨k⟩) θ h' ⟨v⟩).down :=
  (classified_act_heq F θ h v).trans (cast_heq _ _).symm

variable {K : SSet.{u}} (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP)

/-- The map to the tautological family from the family of a map into the universe. -/
def toUniversal :
    SSet.uliftFunctor.{u + 1, u}.obj (classified F).total ⟶ (universalFamily hP).total where
  app d := ↾fun t => ⟨F.app d ⟨t.down.1⟩, ⟨t.down.2⟩⟩
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun t => by
    obtain ⟨⟨k, v⟩⟩ := t
    have hnat : F.app d' ⟨K.map θ k⟩ = (universeOf P hP).map θ (F.app d ⟨k⟩) :=
      NatTrans.naturality_apply F θ (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d)
    change (⟨F.app d' ⟨K.map θ k⟩, ⟨(classified F).act θ rfl v⟩⟩ :
        (universalFamily hP).total.obj d') =
      ⟨(universeOf P hP).map θ (F.app d ⟨k⟩), (universalFamily hP).act θ rfl ⟨v⟩⟩
    exact universalFamily_total_eq_iff.2
      ⟨hnat, classified_act_heq_universalFamily F θ rfl rfl v⟩

@[reassoc (attr := simp)]
theorem toUniversal_proj :
    toUniversal F ≫ (universalFamily hP).proj =
      SSet.uliftFunctor.{u + 1, u}.map (classified F).proj ≫ F :=
  rfl

variable {F}

/-- A lift to the tautological family over a map into the universe is one to the family of
that map. -/
theorem exists_lift_classified {Y : SSet.{u}} (h : Y ⟶ K)
    (l : SSet.uliftFunctor.{u + 1, u}.obj Y ⟶ (universalFamily hP).total)
    (w : l ≫ (universalFamily hP).proj = SSet.uliftFunctor.{u + 1, u}.map h ≫ F) :
    ∃ l' : Y ⟶ (classified F).total, l' ≫ (classified F).proj = h ∧
      SSet.uliftFunctor.{u + 1, u}.map l' ≫ toUniversal F = l := by
  let upY : ∀ {d : SimplexCategoryᵒᵖ}, Y.obj d →
      (SSet.uliftFunctor.{u + 1, u}.obj Y).obj d :=
    fun y => ⟨y⟩
  have hw : ∀ {d : SimplexCategoryᵒᵖ} (y : Y.obj d),
      (l.app d (upY y)).1 = F.app d ⟨h.app d y⟩ := fun {d} y =>
    congrArg (fun φ : SSet.uliftFunctor.{u + 1, u}.obj Y ⟶ universeOf P hP => φ.app d (upY y)) w
  let val : ∀ {d : SimplexCategoryᵒᵖ} (y : Y.obj d), (classified F).Fibre (h.app d y) :=
    fun {d} y => ((universalFamily hP).ofTotal (l.app d (upY y)) (hw y)).down
  have hval : ∀ {d : SimplexCategoryᵒᵖ} (y : Y.obj d),
      (⟨F.app d ⟨h.app d y⟩, ⟨val y⟩⟩ : (universalFamily hP).total.obj d) =
        l.app d (upY y) :=
    fun {d} y => (universalFamily hP).mk_transport (hw y) _
  refine ⟨{ app := fun d => ↾fun y => ⟨h.app d y, val y⟩
            naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun y => ?_ }, rfl, ?_⟩
  · change (⟨h.app d' (Y.map θ y), val (Y.map θ y)⟩ : (classified F).total.obj d') =
      ⟨K.map θ (h.app d y), (classified F).act θ rfl (val y)⟩
    refine Sigma.ext (NatTrans.naturality_apply h θ y) ?_
    have hl : (⟨F.app d' ⟨h.app d' (Y.map θ y)⟩, ⟨val (Y.map θ y)⟩⟩ :
        (universalFamily hP).total.obj d') = (universalFamily hP).total.map θ
          (⟨F.app d ⟨h.app d y⟩, ⟨val y⟩⟩ : (universalFamily hP).total.obj d) := by
      rw [hval, hval]
      exact NatTrans.naturality_apply l θ (upY y)
    exact (universalFamily_total_eq_iff.1 hl).2.trans
      (classified_act_heq_universalFamily F θ rfl rfl (val y)).symm
  · exact NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun y => hval y.down

/-- Transported members are the members. -/
theorem transport_heq {B : SSet.{u}} (e : Family B) {d : SimplexCategoryᵒᵖ} {b b' : B.obj d}
    (h : b = b') (v : e.Fibre b) : HEq (e.transport h v) v := by
  subst h
  rw [transport_self]

/-- Equal families have the same simplices and members. -/
theorem eqToHom_total_app {B : SSet.{u}} {e e' : Family B} (h : e = e') {d : SimplexCategoryᵒᵖ}
    (t : e.total.obj d) :
    ((eqToHom (congrArg Family.total h)).app d t).1 = t.1 ∧
      HEq ((eqToHom (congrArg Family.total h)).app d t).2 t.2 := by
  subst h
  exact ⟨rfl, HEq.rfl⟩

/-- A map into the universe classifies its family. -/
theorem classify_eq {E : Family K} (hE : OnSimplices P E)
    {F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP} (h : E = classified F) :
    classify hP E hE = F := by
  subst h
  exact universeEquiv.symm_apply_apply F

variable (hP) in
/-- The map to the tautological family from a family with the property on every simplex. -/
def familyToUniversal (E : Family K) (hE : OnSimplices P E) :
    SSet.uliftFunctor.{u + 1, u}.obj E.total ⟶ (universalFamily hP).total :=
  SSet.uliftFunctor.{u + 1, u}.map
      (eqToHom (congrArg Family.total (classified_classify (hP := hP) E hE).symm)) ≫
    toUniversal (classify hP E hE)

/-- The map of a family lies over its classifying map, and keeps the members. -/
theorem familyToUniversal_app (E : Family K) (hE : OnSimplices P E) {d : SimplexCategoryᵒᵖ}
    (t : E.total.obj d) :
    ((familyToUniversal hP E hE).app d ⟨t⟩).1 = (classify hP E hE).app d ⟨t.1⟩ ∧
      HEq ((familyToUniversal hP E hE).app d ⟨t⟩).2.down t.2 := by
  obtain ⟨h₁, h₂⟩ := eqToHom_total_app (classified_classify (hP := hP) E hE).symm t
  exact ⟨congrArg (fun k => (classify hP E hE).app d ⟨k⟩) h₁, h₂⟩

/-- Over each simplex the members of a family are those of the tautological family. -/
theorem existsUnique_familyToUniversal (E : Family K) (hE : OnSimplices P E)
    {d : SimplexCategoryᵒᵖ} (k : K.obj d) (v : (universalFamily hP).total.obj d)
    (hv : v.1 = (classify hP E hE).app d ⟨k⟩) :
    ∃! t : E.Fibre k, (familyToUniversal hP E hE).app d ⟨⟨k, t⟩⟩ = v := by
  obtain ⟨σ, ⟨v⟩⟩ := v
  change σ = _ at hv
  subst hv
  have hk : E.Fibre ((SSet.yonedaEquiv.symm k).app d (tautSimplex d)) = E.Fibre k :=
    congrArg E.Fibre (Functor.map_id_apply K d k)
  refine ⟨cast hk v, ?_, fun t ht => ?_⟩
  · obtain ⟨h₁, h₂⟩ := familyToUniversal_app (hP := hP) E hE ⟨k, cast hk v⟩
    exact universalFamily_total_eq_iff.2 ⟨h₁, h₂.trans (cast_heq _ _)⟩
  · exact eq_of_heq (((familyToUniversal_app (hP := hP) E hE ⟨k, t⟩).2.symm.trans
      (universalFamily_total_eq_iff.1 ht).2).trans (cast_heq _ _).symm)

/-- The horn of a simplex, lifted to the next universe, is the horn there. -/
def uliftHornIso (n : ℕ) (i : Fin (n + 1)) :
    SSet.uliftFunctor.{u + 1, u}.obj ((Λ[n, i] : SSet.{u})) ≅ (Λ[n, i] : SSet.{u + 1}) where
  hom := { app := fun m => ↾fun z =>
             ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.down.1), z.down.2⟩
           naturality := fun _ _ _ => rfl }
  inv := { app := fun m => ↾fun z =>
             ⟨⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1), z.2⟩⟩
           naturality := fun _ _ _ => rfl }

/-- The tautological family over the universe of left families is left. -/
theorem leftFibrations_universalFamily :
    SSet.leftFibrations (universalFamily.{u} IsLeft.property).proj := by
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {a t} sq => ?_⟩
  rename_i n
  let F : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n + 1] : SSet.{u}) ⟶ leftUniverse.{u} :=
    (uliftStdSimplexIso ⦋n + 1⦌).hom ≫ t
  obtain ⟨l', hl', hlT⟩ := exists_lift_classified (F := F) Λ[n + 1, i].ι
    ((uliftHornIso (n + 1) i).hom ≫ a) (by
      rw [Category.assoc, sq.w]
      rfl)
  have hF : (classified F).IsLeft :=
    (isLeft_iff_forall_simplex _).2 (classified_property F)
  have := hF _ (SSet.leftHornInclusions.intro i hi)
  have sq' : CommSq l' Λ[n + 1, i].ι (classified F).proj (𝟙 _) :=
    ⟨by rw [hl', Category.comp_id]⟩
  refine ⟨⟨⟨(uliftStdSimplexIso ⦋n + 1⦌).inv ≫
    SSet.uliftFunctor.{u + 1, u}.map sq'.lift ≫ toUniversal F, ?_, ?_⟩⟩⟩
  · rw [← cancel_epi (uliftHornIso (n + 1) i).hom, ← hlT]
    refine Eq.trans ?_ (congrArg
      (fun φ => SSet.uliftFunctor.{u + 1, u}.map φ ≫ toUniversal F) sq'.fac_left)
    rw [Functor.map_comp_assoc]
    rfl
  · rw [Category.assoc, Category.assoc]
    refine (congrArg (fun φ => (uliftStdSimplexIso ⦋n + 1⦌).inv ≫
      SSet.uliftFunctor.{u + 1, u}.map sq'.lift ≫ φ) (toUniversal_proj F)).trans ?_
    have e : SSet.uliftFunctor.{u + 1, u}.map sq'.lift ≫
        SSet.uliftFunctor.{u + 1, u}.map (classified F).proj = 𝟙 _ :=
      (CategoryTheory.Functor.map_comp _ _ _).symm.trans
        ((congrArg _ sq'.fac_right).trans (CategoryTheory.Functor.map_id _ _))
    exact (congrArg ((uliftStdSimplexIso ⦋n + 1⦌).inv ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ F) e).trans (Category.id_comp F)))).trans (Iso.inv_hom_id_assoc _ _)

end FoundationalLemmas.SigmaInfinity
