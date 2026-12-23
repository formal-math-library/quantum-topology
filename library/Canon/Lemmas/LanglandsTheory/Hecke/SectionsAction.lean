import Canon.Lemmas.InfinityCat.MonoidAction
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsPullback

/-!
# A monoid acting on a space over the base acts on sections along it

Let the nerve of a monoid act on a space `K` by maps over the base.  Moving the points moves
coCartesian sections along `K`, with all tuples, so every element gives a natural endomorphism of
the identity of the homotopy category of these sections.  It lies over identities of pointed sets,
pullback along an equivariant map intertwines it, and at a point its value is the value of the
section on the loop of the element.

## Main definitions and results

* `LanglandsTheory.Hecke.sectionsAction`: the action on sections.
* `LanglandsTheory.Hecke.sectionsCentre`: the endomorphism of the identity of an element.
* `LanglandsTheory.Hecke.sectionsFunctor_map_centre`: **pullback intertwines the endomorphisms**.
* `LanglandsTheory.Hecke.eval_actEdge`: the value at a point.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Hecke

variable {M : Type w} [Monoid M] {B E K : SSet.{w}} (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B)
  (G : K ⊗ nerve (SingleObj M) ⟶ K)
  (hG : CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (MonoidAction.basePoint M)) ≫ G = 𝟙 K)
  (hGa : G ≫ a = fst _ _ ≫ a)

/-- A point and an element moved to the point at which a section is read. -/
def movePoint : K ⊗ ((sectionsOn p a) ⊗ nerve (SingleObj M)) ⟶ K ⊗ sectionsOn p a :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ G) (snd _ _ ≫ fst _ _)

/-- The families of the moved sections. -/
def sectionsActionFamily : sectionsOn p a ⊗ nerve (SingleObj M) ⟶ (ihom K).obj E :=
  MonoidalClosed.curry (movePoint p a G ≫
    MonoidalClosed.uncurry ((coCartesianSections p (a ▷ NFin.{w})).ι ≫ fst _ _))

omit [Monoid M] in
/-- The nerve of a monoid has one vertex. -/
theorem eq_basePoint [Monoid M] (v : (nerve (SingleObj M)) _⦋0⦌) :
    v = MonoidAction.basePoint M :=
  ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _)

include hG in
/-- The unit does not move families. -/
theorem lift_basePoint_sectionsActionFamily :
    CartesianMonoidalCategory.lift (𝟙 (sectionsOn p a))
        (SSet.const (MonoidAction.basePoint M)) ≫ sectionsActionFamily p a G =
      (coCartesianSections p (a ▷ NFin.{w})).ι ≫ fst _ _ := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, sectionsActionFamily, MonoidalClosed.uncurry_curry,
    ← Category.assoc]
  have e : K ◁ CartesianMonoidalCategory.lift (𝟙 (sectionsOn p a))
      (SSet.const (MonoidAction.basePoint M)) ≫ movePoint p a G = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, movePoint, lift_fst, Category.id_comp, ← Category.assoc]
      have h : K ◁ CartesianMonoidalCategory.lift (𝟙 (sectionsOn p a))
          (SSet.const (MonoidAction.basePoint M)) ≫
            CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _) =
          fst _ _ ≫ CartesianMonoidalCategory.lift (𝟙 K)
            (SSet.const (MonoidAction.basePoint M)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.comp_const]
      rw [h, Category.assoc, hG, Category.comp_id]
    · simp [movePoint]
  rw [e, Category.id_comp]

include hG in
/-- At a vertex the moved family is the family. -/
theorem sectionsActionFamily_vertex (u : (sectionsOn p a ⊗ nerve (SingleObj M)) _⦋0⦌) :
    (sectionsActionFamily p a G).app _ u = u.1.1.1 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (lift_basePoint_sectionsActionFamily p a G hG) (op ⦋0⦌)) u.1
  refine Eq.trans ?_ h
  exact congrArg ((sectionsActionFamily p a G).app _) (Prod.ext rfl
    ((eq_basePoint u.2).trans (eq_basePoint _).symm))

include hG in
/-- Moved families send edges to coCartesian edges. -/
theorem range_sectionsActionFamily_le :
    SSet.Subcomplex.range (sectionsActionFamily p a G) ≤ InfinityCat.fullSubcomplex ((ihom K).obj E)
      {w | ∀ e : K _⦋1⦌, IsCoCartesianEdge p (((homVertexEquiv K E).symm w).app _ e)} := by
  refine InfinityCat.range_le_fullSubcomplex _ fun u => ?_
  rw [sectionsActionFamily_vertex p a G hG u]
  exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 u.1.2.2

include hG hGa in
/-- Moved sections are sections. -/
theorem range_sectionsAction_le :
    SSet.Subcomplex.range (CartesianMonoidalCategory.lift (sectionsActionFamily p a G)
      (fst _ (nerve (SingleObj M)) ≫ coCartesianSectionsProj p (a ▷ NFin.{w}))) ≤
      coCartesianSections p (a ▷ NFin.{w}) := by
  intro d y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨?_, fun v => ?_⟩
  · have h : sectionsActionFamily p a G ≫ (ihom K).map p =
        (fst _ (nerve (SingleObj M)) ≫ coCartesianSectionsProj p (a ▷ NFin.{w})) ≫
          MonoidalClosed.curry (a ▷ NFin.{w}) := by
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
        sectionsActionFamily, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
        Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc,
        coCartesianSectionsFamily_comp, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc, movePoint,
          lift_fst_assoc, hGa]
      · simp only [Category.assoc, whiskerRight_snd, whiskerLeft_snd, movePoint, lift_snd_assoc]
    have h' : CartesianMonoidalCategory.lift (sectionsActionFamily p a G)
          (fst _ (nerve (SingleObj M)) ≫ coCartesianSectionsProj p (a ▷ NFin.{w})) ≫
            fst _ _ ≫ (ihom K).map p =
        CartesianMonoidalCategory.lift (sectionsActionFamily p a G)
          (fst _ (nerve (SingleObj M)) ≫ coCartesianSectionsProj p (a ▷ NFin.{w})) ≫
            snd _ _ ≫ MonoidalClosed.curry (a ▷ NFin.{w}) := by
      rw [lift_fst_assoc, lift_snd_assoc, h]
    have hh := ConcreteCategory.congr_hom (NatTrans.congr_app h' d) x
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at hh
    exact hh
  · exact range_sectionsActionFamily_le p a G hG _ ⟨x, rfl⟩ v

/-- The action on sections. -/
def sectionsAction : sectionsOn p a ⊗ nerve (SingleObj M) ⟶ sectionsOn p a :=
  SSet.Subcomplex.lift _ (range_sectionsAction_le p a G hG hGa)

/-- The unit acts by the identity. -/
theorem lift_basePoint_sectionsAction :
    CartesianMonoidalCategory.lift (𝟙 (sectionsOn p a))
        (SSet.const (MonoidAction.basePoint M)) ≫ sectionsAction p a G hG hGa = 𝟙 _ := by
  rw [← cancel_mono (coCartesianSections p (a ▷ NFin.{w})).ι, Category.assoc, sectionsAction,
    SSet.Subcomplex.lift_ι, Category.id_comp, comp_lift,
    lift_basePoint_sectionsActionFamily p a G hG, lift_fst_assoc, Category.id_comp]
  exact (lift_comp_fst_snd _).symm

/-- **The endomorphism of the identity of the sections given by an element.** -/
def sectionsCentre : M →* CatCenter (SectionsHo p a) :=
  MonoidAction.toCatCenter (sectionsAction p a G hG hGa) (lift_basePoint_sectionsAction p a G hG hGa)

/-- The edge of an element at a section. -/
abbrev sectionsActEdge (m : M) (s : (sectionsOn p a) _⦋0⦌) : Edge s s :=
  MonoidAction.actEdge (sectionsAction p a G hG hGa) (lift_basePoint_sectionsAction p a G hG hGa) m s

/-- The endomorphisms lie over identities of pointed sets. -/
theorem sectionsIndex_map_centre (m : M) (s : SectionsHo p a) :
    (sectionsIndex p a).map ((sectionsCentre p a G hG hGa m).app s) = 𝟙 _ := by
  obtain ⟨(s : (sectionsOn p a) _⦋0⦌), rfl⟩ := HomotopyCategory.mk_surjective s
  have h : sectionsAction p a G hG hGa ≫ coCartesianSectionsProj p (a ▷ NFin.{w}) =
      fst _ _ ≫ coCartesianSectionsProj p (a ▷ NFin.{w}) := by
    conv_lhs => rw [coCartesianSectionsProj, sectionsAction, SSet.Subcomplex.lift_ι_assoc]
    exact lift_snd _ _
  have key : ∀ {X : SSet.{w}} (q : X ⟶ nerve FinPtd.{w}) (s : X _⦋0⦌) (e : Edge s s),
      q.app _ e.edge = q.app _ (Edge.id s).edge → arrowBelow q e = 𝟙 _ := fun q s e h => by
    rw [← arrowBelow_id (p := q) s]
    exact congrArg nerve.homEquiv (Edge.ext h)
  exact (indexFunctor_map _ _).trans (key (coCartesianSectionsProj p (a ▷ NFin.{w})) s _
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
      (((sectionsOn p a).σ 0 s, (MonoidAction.elementEdge m).edge) :
        (sectionsOn p a ⊗ nerve (SingleObj M)) _⦋1⦌)))

omit [Monoid M] in
/-- The value of a family of maps at a degenerate parameter is the value of its vertex. -/
theorem uncurry_app_degenerate {S : SSet.{w}} (F : S ⟶ (ihom K).obj E) (s : S _⦋0⦌)
    (z : K _⦋1⦌) :
    (MonoidalClosed.uncurry F).app (op ⦋1⦌) (z, S.σ 0 s) =
      ((homVertexEquiv K E).symm (F.app _ s)).app _ z := by
  have h := congrArg (fun w : ((ihom K).obj E) _⦋1⦌ => w.app (op ⦋1⦌) (𝟙 _) z)
    (SSet.σ_naturality_apply F 0 s)
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · exact congrArg (fun f => (F.app _ s).app (op ⦋1⦌) f z)
      (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))

/-- The value at a point of the endomorphism of an element is the value on its loop. -/
theorem eval_actEdge (m : M) (s : (sectionsOn p a) _⦋0⦌) (v : K _⦋0⦌) :
    (coCartesianSectionsEval p (a ▷ NFin.{w}) v).app _ (sectionsActEdge p a G hG hGa m s).edge =
      ((homVertexEquiv K E).symm s.1.1).app _
        (G.app _ (K.σ 0 v, (MonoidAction.elementEdge m).edge)) := by
  have h : sectionsAction p a G hG hGa ≫ coCartesianSectionsEval p (a ▷ NFin.{w}) v =
      CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ movePoint p a G ≫
        MonoidalClosed.uncurry ((coCartesianSections p (a ▷ NFin.{w})).ι ≫ fst _ _) := by
    rw [coCartesianSectionsEval, comp_lift_assoc, SSet.comp_const, Category.comp_id,
      show CartesianMonoidalCategory.lift (SSet.const v) (sectionsAction p a G hG hGa) =
        CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ K ◁ sectionsAction p a G hG hGa by
          simp, Category.assoc, ← MonoidalClosed.uncurry_natural_left, sectionsAction,
      SSet.Subcomplex.lift_ι_assoc, lift_fst, sectionsActionFamily, MonoidalClosed.uncurry_curry]
  have hh := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
    (((sectionsOn p a).σ 0 s, (MonoidAction.elementEdge m).edge) :
      (sectionsOn p a ⊗ nerve (SingleObj M)) _⦋1⦌)
  simp only [NatTrans.comp_app] at hh
  rw [sectionsActEdge, MonoidAction.actEdge, MonoidAction.pushEdge_edge, SSet.Edge.id_edge]
  refine hh.trans ?_
  refine Eq.trans ?_ (uncurry_app_degenerate
    ((coCartesianSections p (a ▷ NFin.{w})).ι ≫ fst _ _) s
    (G.app _ (K.σ 0 v, (MonoidAction.elementEdge m).edge)))
  refine congrArg ((MonoidalClosed.uncurry
    ((coCartesianSections p (a ▷ NFin.{w})).ι ≫ fst _ _)).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
  exact congrArg (fun z => G.app (op ⦋1⦌) (z, (MonoidAction.elementEdge m).edge))
    (InfinityCat.const_app_one (A := sectionsOn p a ⊗ nerve (SingleObj M)) v (((sectionsOn p a).σ 0 s, (MonoidAction.elementEdge m).edge) :
      (sectionsOn p a ⊗ nerve (SingleObj M)) _⦋1⦌))

section Restrict

variable {K' : SSet.{w}} {a' : K' ⟶ B} (G' : K' ⊗ nerve (SingleObj M) ⟶ K')
  (hG' : CartesianMonoidalCategory.lift (𝟙 K') (SSet.const (MonoidAction.basePoint M)) ≫ G' = 𝟙 K')
  (hGa' : G' ≫ a' = fst _ _ ≫ a') (f : K' ⟶ K) (hf : f ≫ a = a')
  (hfG : f ▷ nerve (SingleObj M) ≫ G = G' ≫ f)

include hfG in
/-- Pullback along an equivariant map commutes with the actions. -/
theorem sectionsAction_sectionsPullback :
    sectionsAction p a G hG hGa ≫ sectionsPullback p f hf =
      sectionsPullback p f hf ▷ _ ≫ sectionsAction p a' G' hG' hGa' := by
  rw [← cancel_mono (coCartesianSections p (a' ▷ NFin.{w})).ι, Category.assoc,
    sectionsPullback_ι, sectionsAction, sectionsAction, SSet.Subcomplex.lift_ι_assoc,
    Category.assoc, SSet.Subcomplex.lift_ι, comp_lift, lift_whiskerRight]
  refine congrArg₂ CartesianMonoidalCategory.lift ?_ ?_
  · refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left, sectionsActionFamily,
      sectionsActionFamily, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    have e : (sectionsPullback p f hf ≫ (coCartesianSections p (a' ▷ NFin.{w})).ι ≫ fst _ _) =
        ((coCartesianSections p (a ▷ NFin.{w})).ι ≫ fst _ _) ≫ (MonoidalClosed.pre f).app E := by
      rw [reassoc_of% (sectionsPullback_ι p f hf), whiskerRight_fst, Category.assoc]
    have hm : f ▷ _ ≫ movePoint p a G =
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ G' ≫ f)
          (snd _ _ ≫ fst _ _)) := by
      rw [movePoint, comp_lift, whiskerRight_snd_assoc, ← hfG]
      refine congrArg₂ CartesianMonoidalCategory.lift ?_ rfl
      simp only [← Category.assoc]
      refine congrArg (· ≫ G) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hm' : K' ◁ (sectionsPullback p f hf ▷ nerve (SingleObj M)) ≫ movePoint p a' G' =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ G')
          (snd _ _ ≫ fst _ _ ≫ sectionsPullback p f hf) := by
      rw [movePoint, comp_lift]
      refine congrArg₂ CartesianMonoidalCategory.lift ?_ ?_
      · rw [← Category.assoc]
        refine congrArg (· ≫ G') ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    rw [← Category.assoc, ← Category.assoc, hm, hm']
    have hev : MonoidalClosed.uncurry
          (sectionsPullback p f hf ≫ (coCartesianSections p (a' ▷ NFin.{w})).ι ≫ fst _ _) =
        f ▷ _ ≫ MonoidalClosed.uncurry ((coCartesianSections p (a ▷ NFin.{w})).ι ≫ fst _ _) := by
      rw [e, MonoidalClosed.uncurry_pre_app]
    have hsplit : (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (fst K' (sectionsOn p a ⊗ nerve (SingleObj M)))
            (snd _ _ ≫ snd _ _) ≫ G')
          (snd _ _ ≫ fst _ _ ≫ sectionsPullback p f hf)) =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (fst K' (sectionsOn p a ⊗ nerve (SingleObj M)))
            (snd _ _ ≫ snd _ _) ≫ G') (snd _ _ ≫ fst _ _) ≫ K' ◁ sectionsPullback p f hf := by
      simp
    rw [hsplit, Category.assoc, ← MonoidalClosed.uncurry_natural_left, hev, ← Category.assoc,
      ← Category.assoc, lift_whiskerRight]
  · rw [← Category.assoc, whiskerRight_fst_assoc, Category.assoc, sectionsPullback_proj]

include hfG in
/-- **Pullback intertwines the endomorphisms** of an element. -/
theorem sectionsFunctor_map_centre (m : M) (s : SectionsHo p a) :
    (sectionsFunctor p f hf).map ((sectionsCentre p a G hG hGa m).app s) =
      (sectionsCentre p a' G' hG' hGa' m).app ((sectionsFunctor p f hf).obj s) := by
  obtain ⟨(s : (sectionsOn p a) _⦋0⦌), rfl⟩ := HomotopyCategory.mk_surjective s
  refine eq_of_heq (heq_of_eq ?_)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (sectionsAction_sectionsPullback p a G hG hGa G' hG' hGa' f hf hfG) (op ⦋1⦌))
    (((sectionsOn p a).σ 0 s, (MonoidAction.elementEdge m).edge) :
      (sectionsOn p a ⊗ nerve (SingleObj M)) _⦋1⦌)
  refine congrArg HomotopyCategory.homMk (Truncated.Edge.ext ?_)
  refine h.trans ?_
  exact congrArg (fun z => (sectionsAction p a' G' hG' hGa').app _
    (z, (MonoidAction.elementEdge m).edge)) (SSet.σ_naturality_apply (sectionsPullback p f hf) 0 s)

end Restrict

end LanglandsTheory.Hecke
