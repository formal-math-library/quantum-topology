import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.UniverseInitial

/-!
# Classifying large left families with small members

A left family over a large simplicial set whose members are labelled by small types is the
restriction of the tautological family along a map into the universe of left families, which
depends on the labels only through the family they give.

## Main definitions and results

* `FoundationalLemmas.SigmaInfinity.labelled`: the small family over a small simplicial set.
* `FoundationalLemmas.SigmaInfinity.classifyLabelled`: the classifying map, with
  `comp_classifyLabelled`, `classifyLabelled_congr` and `classifyLabelled_universalFamily`.
* `FoundationalLemmas.SigmaInfinity.exists_lift_classifyLabelled`: members of the family.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
open InfinityCat InfinityCat.LeftStraighten Family

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

/-- Small labels for the members of a large family. -/
abbrev SmallLabelling {T : SSet.{u + 1}} (e : Family.{u + 1} T) : Type (u + 1) :=
  ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d), Σ L : Type u, L ≃ e.Fibre t

variable {T T' : SSet.{u + 1}} (e : Family.{u + 1} T) (P : SmallLabelling e) {K L : SSet.{u}}

/-- The small family of labels of a large family along a map. -/
@[reducible]
def labelled (φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ T) : Family.{u} K where
  Fibre {d} k := (P d (φ.app d ⟨k⟩)).1
  act {d d' k k'} θ h v := (P d' (φ.app d' ⟨k'⟩)).2.symm
    (e.act θ ((NatTrans.naturality_apply φ θ
      (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d)).symm.trans
        (congrArg (fun k => φ.app d' (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d')) h))
      ((P d (φ.app d ⟨k⟩)).2 v))
  act_id h v := by simp [e.act_id]
  act_act θ h θ' h' v := by simp [e.act_act]

/-- The map to a large family of its family of labels. -/
def labelledMap (φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ T) :
    SSet.uliftFunctor.{u + 1, u}.obj (labelled e P φ).total ⟶ e.total where
  app d := ↾fun z => ⟨φ.app d ⟨z.down.1⟩, (P d (φ.app d ⟨z.down.1⟩)).2 z.down.2⟩
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun z => by
    obtain ⟨⟨k, v⟩⟩ := z
    have hnat : φ.app d' ⟨K.map θ k⟩ = T.map θ (φ.app d ⟨k⟩) :=
      NatTrans.naturality_apply φ θ (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d)
    refine e.total_ext hnat ?_
    change e.transport hnat ((P _ _).2 ((P _ _).2.symm (e.act θ _ ((P _ _).2 v)))) = _
    rw [Equiv.apply_symm_apply]
    exact e.transport_act θ _ _ _

/-- A lift to a large family over a map is one to its family of labels. -/
theorem exists_lift_labelled {φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ T} (h : L ⟶ K)
    (l : SSet.uliftFunctor.{u + 1, u}.obj L ⟶ e.total)
    (w : l ≫ e.proj = SSet.uliftFunctor.{u + 1, u}.map h ≫ φ) :
    ∃ l' : L ⟶ (labelled e P φ).total, l' ≫ (labelled e P φ).proj = h ∧
      SSet.uliftFunctor.{u + 1, u}.map l' ≫ labelledMap e P φ = l := by
  let upY : ∀ {d : SimplexCategoryᵒᵖ}, L.obj d → (SSet.uliftFunctor.{u + 1, u}.obj L).obj d :=
    fun y => ⟨y⟩
  have hw : ∀ {d : SimplexCategoryᵒᵖ} (y : L.obj d),
      (l.app d (upY y)).1 = φ.app d ⟨h.app d y⟩ := fun {d} y =>
    congrArg (fun ψ : SSet.uliftFunctor.{u + 1, u}.obj L ⟶ T => ψ.app d (upY y)) w
  refine ⟨{ app := fun d => ↾fun y =>
              ⟨h.app d y, (P _ _).2.symm (e.ofTotal (l.app d (upY y)) (hw y))⟩
            naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun y => ?_ }, rfl, ?_⟩
  · have hh : h.app d' (L.map θ y) = K.map θ (h.app d y) := NatTrans.naturality_apply h θ y
    change (⟨h.app d' (L.map θ y), _⟩ : (labelled e P φ).total.obj d') =
      ⟨K.map θ (h.app d y), (labelled e P φ).act θ rfl _⟩
    refine (labelled e P φ).total_ext hh ?_
    refine (P _ _).2.injective ?_
    have hl : l.app d' (upY (L.map θ y)) = e.total.map θ (l.app d (upY y)) :=
      NatTrans.naturality_apply l θ (upY y)
    have key : ∀ (t : e.total.obj d') (_ : t = e.total.map θ (l.app d (upY y))) (c : T.obj d')
        (h₁ : t.1 = c) (h₂ : T.map θ (l.app d (upY y)).1 = c),
        e.transport h₁ t.2 = e.act θ h₂ (l.app d (upY y)).2 := by
      rintro _ rfl c h₁ h₂
      exact e.transport_act θ rfl h₁ _
    change (P _ _).2 ((P _ _).2.symm (e.transport (congrArg (fun k => φ.app d'
      (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d')) hh) ((P _ _).2 ((P _ _).2.symm
        (e.ofTotal (l.app d' (upY (L.map θ y))) _))))) =
      (P _ _).2 ((P _ _).2.symm (e.act θ _ ((P _ _).2 ((P _ _).2.symm
        (e.ofTotal (l.app d (upY y)) (hw y))))))
    simp only [Equiv.apply_symm_apply, ofTotal, transport_transport, act_transport]
    exact key _ hl _ (((hw _).trans (congrArg (fun k => φ.app d'
      (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d')) hh))) _
  · refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    refine Eq.trans ?_ (e.mk_transport (hw y.down) (l.app d (upY y.down)).2)
    exact congrArg (fun v => (⟨φ.app d ⟨h.app d y.down⟩, v⟩ : e.total.obj d))
      ((P d (φ.app d ⟨h.app d y.down⟩)).2.apply_symm_apply _)

variable {e}

/-- The labels of a left family form a left family. -/
theorem isLeft_labelled (he : e.IsLeft) (φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ T) :
    (labelled e P φ).IsLeft := by
  rintro _ _ _ ⟨i, hi⟩
  rename_i n
  refine ⟨fun {a t} sq => ?_⟩
  have := he _ (SSet.leftHornInclusions.intro i hi)
  have sq' : CommSq ((uliftHornIso (n + 1) i).inv ≫ SSet.uliftFunctor.{u + 1, u}.map a ≫
      labelledMap e P φ) Λ[n + 1, i].ι e.proj
        ((uliftStdSimplexIso ⦋n + 1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map t ≫ φ) := ⟨by
    refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact congrArg (fun ψ : (Λ[n + 1, i] : SSet.{u}) ⟶ K => φ.app d
      ⟨ψ.app d ((uliftHornIso (n + 1) i).inv.app d z).down⟩) sq.w⟩
  obtain ⟨l', hl', hlT⟩ := exists_lift_labelled e P t ((uliftStdSimplexIso ⦋n + 1⦌).hom ≫ sq'.lift)
    (by rw [Category.assoc, sq'.fac_right, Iso.hom_inv_id_assoc])
  refine ⟨⟨⟨l', ?_, hl'⟩⟩⟩
  have hh : ∀ {d} (z : (Λ[n + 1, i] : SSet.{u}).obj d),
      (labelledMap e P φ).app d ⟨l'.app d z.1⟩ = (labelledMap e P φ).app d ⟨a.app d z⟩ :=
    fun {d} z => (congrArg (fun ψ : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n + 1] : SSet.{u}) ⟶
        e.total => ψ.app d ⟨z.1⟩) hlT).trans
      (congrArg (fun ψ : (Λ[n + 1, i] : SSet.{u + 1}) ⟶ e.total =>
        ψ.app d ((uliftHornIso (n + 1) i).hom.app d ⟨z⟩)) sq'.fac_left)
  refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  have h₁ : (l'.app d z.1).1 = (a.app d z).1 :=
    (congrArg (fun ψ : (Δ[n + 1] : SSet.{u}) ⟶ K => ψ.app d z.1) hl').trans
      (congrArg (fun ψ : (Λ[n + 1, i] : SSet.{u}) ⟶ K => ψ.app d z) sq.w).symm
  have h₂ := hh z
  change l'.app d z.1 = a.app d z
  revert h₁ h₂
  generalize l'.app d z.1 = p
  generalize a.app d z = p'
  obtain ⟨k, v⟩ := p
  obtain ⟨k', v'⟩ := p'
  rintro (rfl : k = k') h₂
  exact congrArg (Sigma.mk k) ((P _ _).2.injective (eq_of_heq (Sigma.mk.inj_iff.1 h₂).2))

variable (e)

/-- The map into the universe of a left family with small labels. -/
def classifyLabelled (he : e.IsLeft) : T ⟶ leftUniverse.{u} where
  app d := ↾fun t => ⟨labelled e P ((uliftStdSimplexIso d.unop).hom ≫ SSet.yonedaEquiv.symm t),
    isLeft_labelled P he _⟩
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun t => Subtype.ext <| by
    change labelled e P ((uliftStdSimplexIso d'.unop).hom ≫ SSet.yonedaEquiv.symm (T.map θ t)) =
      (labelled e P ((uliftStdSimplexIso d.unop).hom ≫ SSet.yonedaEquiv.symm t)).pull
        (SSet.stdSimplex.map θ.unop)
    refine Eq.trans (congrArg (labelled e P) ?_) (rfl :
      labelled e P (SSet.uliftFunctor.{u + 1, u}.map (SSet.stdSimplex.map θ.unop) ≫
        (uliftStdSimplexIso d.unop).hom ≫ SSet.yonedaEquiv.symm t) = _)
    exact congrArg (fun ψ => (uliftStdSimplexIso d'.unop).hom ≫ ψ)
      (SSet.yonedaEquiv_symm_naturality_left θ.unop t).symm

/-- The family of labels along a map is the family of the classifying map. -/
theorem classify_labelled (he : e.IsLeft) (φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ T) :
    classify IsLeft.property (labelled e P φ)
        ((onSimplices_isLeft_iff _).2 (isLeft_labelled P he φ)) =
      φ ≫ classifyLabelled e P he := by
  refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun k => Subtype.ext ?_
  refine Eq.trans (rfl : _ = labelled e P (SSet.uliftFunctor.{u + 1, u}.map
    (SSet.yonedaEquiv.symm k.down) ≫ φ)) (congrArg (labelled e P) ?_)
  refine NatTrans.ext <| funext fun d' => ConcreteCategory.hom_ext _ _ fun y => ?_
  exact (NatTrans.naturality_apply φ (stdSimplex.objEquiv y.down).op k)

/-- Classifying maps are natural in the base. -/
theorem comp_classifyLabelled (he : e.IsLeft) (g : T' ⟶ T) :
    g ≫ classifyLabelled e P he =
      classifyLabelled (e.pull g) (fun d t => P d (g.app d t)) (he.pull g) := by
  refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
  refine (congrArg (labelled e P) ?_).trans (rfl : labelled e P
    (((uliftStdSimplexIso d.unop).hom ≫ SSet.yonedaEquiv.symm t) ≫ g) = _)
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
  rfl

/-- Isomorphic families with corresponding labels have the same classifying map. -/
theorem classifyLabelled_congr {e' : Family.{u + 1} T} (ψ : Family.Iso e' e)
    (P' : SmallLabelling e')
    (hP : ∀ d t, P d t = ⟨(P' d t).1, (P' d t).2.trans (ψ.equiv t)⟩)
    (he : e.IsLeft) (he' : e'.IsLeft) :
    classifyLabelled e P he = classifyLabelled e' P' he' := by
  obtain rfl : P = fun d t => ⟨(P' d t).1, (P' d t).2.trans (ψ.equiv t)⟩ :=
    funext fun d => funext fun t => hP d t
  refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
  refine ext_heq (fun _ => rfl) fun {d' d''} θ {b b'} h v v' hv => heq_of_eq ?_
  obtain rfl := eq_of_heq hv
  change (P' _ _).2.symm ((ψ.equiv _).symm (e.act θ _ (ψ.equiv _ ((P' _ _).2 v)))) = _
  refine congrArg (P' _ _).2.symm ?_
  rw [Equiv.symm_apply_eq, ψ.equiv_act]

/-- The members of the tautological family are its labels. -/
abbrev universalLabelling : SmallLabelling spaceFamily.{u} := fun _ σ =>
  ⟨σ.1.Fibre (tautSimplex _), Equiv.ulift.symm⟩

/-- The labels of the tautological family along a map give the family of the map. -/
theorem labelled_universalFamily (φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ leftUniverse.{u}) :
    labelled spaceFamily universalLabelling φ = classified φ := by
  refine ext_heq (fun _ => rfl) fun {d d'} θ {k k'} h v v' hv => ?_
  obtain rfl := eq_of_heq hv
  exact (classified_act_heq_universalFamily φ θ h ((NatTrans.naturality_apply φ θ
    (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d)).symm.trans (congrArg (fun k => φ.app d'
      (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d')) h)) v).symm

/-- The tautological family with its members as labels classifies the identity. -/
theorem classifyLabelled_universalFamily :
    classifyLabelled spaceFamily.{u} universalLabelling leftFibrations_universalFamily =
      𝟙 leftUniverse.{u} := by
  refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
  let φ : SSet.uliftFunctor.{u + 1, u}.obj (SSet.stdSimplex.obj d.unop) ⟶ leftUniverse.{u} :=
    (uliftStdSimplexIso d.unop).hom ≫ SSet.yonedaEquiv.symm σ
  refine (labelled_universalFamily φ).trans ?_
  have h := classified_pull φ (tautSimplex d)
  rw [SSet.yonedaEquiv_symm_stdSimplex_id, pull_id] at h
  refine h.trans (congrArg Subtype.val ?_)
  exact SSet.yonedaEquiv.apply_symm_apply σ

/-- Members of a labelled family give members of the tautological family. -/
theorem exists_lift_classifyLabelled (he : e.IsLeft)
    (φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ T)
    (l : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ e.total) (w : l ≫ e.proj = φ) :
    ∃ l' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ spaceFamily.{u}.total,
      l' ≫ spaceFamily.proj = φ ≫ classifyLabelled e P he ∧
      ∀ {d : SimplexCategoryᵒᵖ} (k : K.obj d) (v : (P d (φ.app d ⟨k⟩)).1),
        l.app d ⟨k⟩ = ⟨φ.app d ⟨k⟩, (P _ _).2 v⟩ → HEq (l'.app d ⟨k⟩).2.down v := by
  obtain ⟨s, hs, hsl⟩ := exists_lift_labelled e P (φ := φ) (𝟙 K) l (by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, w])
  have hon : OnSimplices (fun _ e => e.IsLeft) (labelled e P φ) :=
    (onSimplices_isLeft_iff _).2 (isLeft_labelled P he φ)
  refine ⟨SSet.uliftFunctor.{u + 1, u}.map s ≫
    familyToUniversal IsLeft.property (labelled e P φ) hon, ?_, fun {d} k v hv => ?_⟩
  · rw [← classify_labelled e P he φ]
    refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun k => ?_
    refine (familyToUniversal_app (labelled e P φ) hon _).1.trans
      (congrArg (fun k' => (classify IsLeft.property (labelled e P φ) hon).app d ⟨k'⟩) ?_)
    exact congrArg (fun ψ : K ⟶ K => ψ.app d k.down) hs
  · refine (familyToUniversal_app (labelled e P φ) hon _).2.trans ?_
    have h₁ : (s.app d k).1 = k := congrArg (fun ψ : K ⟶ K => ψ.app d k) hs
    have h₂ : (labelledMap e P φ).app d ⟨s.app d k⟩ = ⟨φ.app d ⟨k⟩, (P _ _).2 v⟩ :=
      (congrArg (fun ψ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ e.total => ψ.app d ⟨k⟩) hsl).trans hv
    revert h₁ h₂
    generalize s.app d k = p
    obtain ⟨k', v'⟩ := p
    rintro (rfl : k' = k) h₂
    exact heq_of_eq ((P _ _).2.injective (eq_of_heq (Sigma.mk.inj_iff.1 h₂).2))

end FoundationalLemmas.SigmaInfinity
