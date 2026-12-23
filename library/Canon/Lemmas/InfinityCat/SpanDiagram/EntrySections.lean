import Canon.Lemmas.InfinityCat.EquivalenceFactors
import Canon.Lemmas.InfinityCat.SpanDiagram.PositionStar

/-!
# Sections on a tuple are those on the entries

For a family `q` of symmetric monoidal infinity-categories the coCartesian sections on the points
of a tuple are the product of the coCartesian sections on its entries.

## Main results

* `InfinityCat.IsCoCartesianFamily.isEquivalence_pi_restriction_entryPoints`
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits

noncomputable section

namespace InfinityCat

/-- Maps of sections are naturally equivalent along a homotopy of their families that is
coCartesian over the constant one. -/
theorem MarkedPair.areNaturallyEquivalent_of_family {X S K Y : SSet.{w}} [Quasicategory S]
    {q : X ⟶ S} (hq : InnerFibration q) {v : K ⟶ S} {F G : Y ⟶ MarkedPair.sectionsOver q v}
    (c : (K ⊗ Y) ⊗ Δ[1] ⟶ X)
    (c₀ : ι₀ ≫ c =
      K ◁ F ≫ MarkedPair.sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0))
    (c₁ : ι₁ ≫ c =
      K ◁ G ≫ MarkedPair.sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0))
    (cq : c ≫ q = fst _ _ ≫ fst _ _ ≫ v)
    (hc : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ c))) :
    AreNaturallyEquivalent F G := by
  have := hq
  have : Quasicategory (Δ[0] : SSet.{w}) := HomInitial.quasicategory_point.{w}
  have := MarkedPair.isIso_sectionsOver_ι q v
  let ι' := (MarkedPair.sectionsAt q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).ι
  have hfam : ∀ H : Y ⟶ MarkedPair.sectionsOver q v, familyOf (H ≫ ι') =
      K ◁ H ≫ MarkedPair.sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) :=
    fun H => by rw [familyOf, Category.assoc, MonoidalClosed.uncurry_natural_left]
  have key : AreNaturallyEquivalent (F ≫ ι') (G ≫ ι') := by
    refine areNaturallyEquivalent_coCartesianSections (stdSimplex.isTerminalObj₀.hom_ext _ _) c
      (c₀.trans (hfam F).symm) (c₁.trans (hfam G).symm) (by rw [cq, whiskerLeft_fst_assoc])
      fun x => ?_
    have hcq : (lift (SSet.const x) (𝟙 Δ[1]) ≫ c) ≫ q = SSet.const (v.app _ x.1) := by
      rw [Category.assoc, cq, lift_fst_assoc]
      ext Δ z
      exact NatTrans.naturality_apply v _ x.1
    obtain ⟨J⟩ := (hc x).invStruct_of_degenerate (s := v.app _ x.1)
      ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg (fun f => SSet.yonedaEquiv f) hcq).trans
        (const_app_one (A := (Δ[1] : SSet.{w})) _ (stdSimplex.objEquiv.symm (𝟙 _)))))
    exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩
  have h := key.comp_right (inv ι')
  rwa [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.comp_id] at h

namespace PointedTuple

variable {B : SSet.{w}} (X : PointedTuple (Over B)) (i : Fin X.index.card)

/-- The live end lies over one point. -/
theorem aliveEnd_levelBase (P : Over B) :
    aliveEnd P ≫ levelBase P = CartesianMonoidalCategory.lift P.hom (SSet.const (NFin.pt 1)) := by
  refine SSet.hom_ext fun d => ?_
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Prod.ext rfl ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq <|
    (levelPositions.map_id _).trans rfl

/-- The level of the live pointed map at a position. -/
theorem level_atLevel_zero {n : ℕ} (i : Fin n) :
    levelCard ((level i).obj ((atLevel.{w} i).obj ⟨0⟩)) = 1 :=
  levelCard_of_eq ((level_obj_eq_zero_iff i _).2 ((liveAt_atLevel_iff i i _).2 ⟨rfl, rfl⟩))

/-- Along a ray the live entry stays over one point. -/
theorem entry_ray_starBase :
    CartesianMonoidalCategory.lift (fst _ _ ≫ entryInert X i)
        (snd (X.obj i).left Δ[1] ≫ Star.ray i) ≫ starBase X =
      fst _ _ ≫ CartesianMonoidalCategory.lift (X.obj i).hom (SSet.const (NFin.pt 1)) := by
  refine SSet.hom_ext fun d => ?_
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Prod.ext rfl ?_
  let c : InertPattern.{w} X.index.card := (atLevel i).obj ⟨0⟩
  let P := (positionSpan.{w} X.index.card).flip.obj c
  have hobj : ∀ u : WidePushoutShape (ULift.{w} (Fin X.index.card)),
      (u = none ∨ u = some ⟨i⟩) → P.obj u = FinPtd.of 1 := by
    rintro u (rfl | rfl)
    · rfl
    · exact congrArg FinPtd.of (level_atLevel_zero i)
  have htot : ∀ (u u' : WidePushoutShape (ULift.{w} (Fin X.index.card))) (φ : u ⟶ u'),
      (u' = none ∨ u' = some ⟨i⟩) → ∀ l, P.map φ l ≠ none := by
    intro u u' φ hu' l
    change WidePushoutShape.Hom u u' at φ
    cases φ with
    | id u =>
      rw [show WidePushoutShape.Hom.id u = 𝟙 u from rfl, CategoryTheory.Functor.map_id]
      exact Option.some_ne_none l
    | init j =>
      obtain hj | hj := hu'
      · exact absurd hj (Option.some_ne_none j)
      obtain rfl : j = ⟨i⟩ := Option.some.inj hj
      intro h
      have hl : c.obj.hom i = some l :=
        (if_pos rfl).trans ((levelPoint?_of_eq rfl).trans
          (congrArg some (levelPoint_eq (a := (⟨0⟩ : Level.{w})) rfl l)))
      exact absurd ((dif_pos hl).symm.trans h) nofun
  have hone : ∀ {a b : FinPtd.{w}}, a = FinPtd.of 1 → b = FinPtd.of 1 → ∀ f : a ⟶ b,
      (∀ l, f l ≠ none) → HEq f (𝟙 (FinPtd.of.{w} 1)) := by
    rintro a b rfl rfl f hf
    refine heq_of_eq (funext fun l => ?_)
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hf l)
    exact hx.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  have hray : ∀ k, Star.vertexAt ((Star.ray i).app d z.2) k = none ∨
      Star.vertexAt ((Star.ray i).app d z.2) k = some ⟨i⟩ := fun _ => ite_eq_or_eq _ _ _
  refine CategoryTheory.Functor.hext (fun k => hobj _ (hray k)) fun k k' φ => ?_
  have e : ∀ (u u' : WidePushoutShape (ULift.{w} (Fin X.index.card))) (ψ : u ⟶ u')
      (g : c ⟶ c), g = 𝟙 _ → (u = none ∨ u = some ⟨i⟩) → (u' = none ∨ u' = some ⟨i⟩) →
      HEq (((positionSpan.{w} X.index.card).flip.map g).app u ≫ P.map ψ)
        (𝟙 (FinPtd.of.{w} 1)) := fun u u' ψ g hg hu hu' => by
    rw [hg, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    exact hone (hobj u hu) (hobj u' hu') _ (htot u u' ψ hu')
  exact e _ _ _ _ ((atLevel i).map_id _) (hray k) (hray k')

variable [Quasicategory B] {E : SSet.{w}} {q : E ⟶ B ⊗ NFin.{w}}

/-- **Sections on a tuple are the product of those on the entries.** -/
theorem _root_.InfinityCat.IsCoCartesianFamily.isEquivalence_pi_restriction_entryPoints
    (hq : IsCoCartesianFamily q) :
    IsEquivalence (Pi.lift fun i =>
      MarkedPair.restriction q (entryPoints X i) (entryPoints_base X i)) := by
  have := quasicategory_tensor_NFin B
  let g := starBase X
  let w₁ := 𝟙 (Star.{w} X.index.card)
  let p := coCartesianSectionsProj q g
  have hp : IsCoCartesianFibration p := hq.1.isCoCartesianFibration_familiesProj
  let t₀ : (Δ[0] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let u (j : Fin X.index.card) :=
    CartesianMonoidalCategory.lift (X.obj j).hom (SSet.const (NFin.pt.{w} 1))
  -- restriction to the inert points and to the entries
  obtain ⟨Φ, hΦ⟩ := MarkedPair.exists_restrict (q := q) (g := fst _ _ ≫ X.pointsBase) (t := t₀)
    (g' := g) (t' := Star.centre _) X.inertInclusion
    (by rw [MarkedPair.baseAt_fst, baseAt_starBase_centre])
  have hΦe : IsEquivalence Φ :=
    (MarkedPair.Descends.iff_isEquivalence hq.1.1 (MarkedPair.baseAt_fst _)
      (baseAt_starBase_centre X) hΦ).2 (descends_inertInclusion hq.1 X)
  choose R₀ hR₀ using fun j => MarkedPair.exists_restrict (q := q) (g := g) (t := Star.centre _)
    (g' := fst _ _ ≫ u j) (t' := t₀) (entryInert X j) (by
      rw [MarkedPair.baseAt_fst, baseAt_starBase_centre, ← Category.assoc]
      exact entryPoints_base X j)
  choose R₁ hR₁ using fun j => MarkedPair.exists_restrict (q := q) (g := g) (t := Star.leaf j)
    (g' := fst _ _ ≫ u j) (t' := t₀) (entryInert X j) (by
      rw [MarkedPair.baseAt_fst, baseAt_starBase_leaf, entryInert_entryBase, aliveEnd_levelBase])
  have hR₁e : ∀ j, IsEquivalence (R₁ j) := fun j =>
    (MarkedPair.Descends.iff_isEquivalence hq.1.1 (baseAt_starBase_leaf X j)
      ((MarkedPair.baseAt_fst _).trans (by rw [entryInert_entryBase, aliveEnd_levelBase]))
      (hR₁ j)).2 (hq.descends_entryInert X j)
  -- the transport to the leaves
  have hl := Star.trivialFibrations_evalLeaves_of_isStablyExtendable hp.1
    (hq.isStablyExtendable_starBase X)
  have hc := Star.trivialFibrations_evalVertex_centre (w := w₁) hp
  have := hp.1
  let s := trivialFibrationSection hc
  have hs : s ≫ Star.evalVertex p w₁ (Star.centre _) = 𝟙 _ := trivialFibrationSection_comp hc
  let F₀ (j : Fin X.index.card) := s ≫ Star.evalVertex p w₁ (Star.leaf j)
  have hF₀ : IsEquivalence (Pi.lift F₀) := by
    have h : s ≫ Star.evalLeaves p w₁ = Pi.lift F₀ :=
      Pi.hom_ext _ _ fun j => by rw [Star.evalLeaves, Category.assoc, Pi.lift_π, Pi.lift_π]
    have : Quasicategory (fibre p (w₁.app _ (Star.centre _)) : SSet.{w}) :=
      MarkedPair.quasicategory_sectionsAt hq.1.1
    exact h ▸ isEquivalence_spanMap hc hl
  have hsame : ∀ j, AreNaturallyEquivalent (R₀ j) (F₀ j ≫ R₁ j) := fun j => by
    let Y : SSet.{w} := fibre p (w₁.app _ (Star.centre X.index.card))
    let h : Y ⊗ Δ[1] ⟶ (coCartesianSections q g : SSet.{w}) := Star.alongRay (Star.family s) j
    let c : ((X.obj j).left ⊗ Y) ⊗ Δ[1] ⟶ E :=
      CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _ ≫ entryInert X j)
        (CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ h) ≫ familiesMap q g
    have hfam : ∀ (x : (Star.{w} X.index.card) _⦋0⦌)
        (F : Y ⟶ (MarkedPair.sectionsAt q g x : SSet.{w}))
        (R : (MarkedPair.sectionsAt q g x : SSet.{w}) ⟶ MarkedPair.sectionsOver q (u j)),
        (X.obj j).left ◁ R ≫ MarkedPair.sectionFamily q (fst _ _ ≫ u j) t₀ =
          entryInert X j ▷ _ ≫ MarkedPair.sectionFamily q g x →
        (X.obj j).left ◁ (F ≫ R) ≫ MarkedPair.sectionFamily q (fst _ _ ≫ u j) t₀ =
          CartesianMonoidalCategory.lift (fst _ _ ≫ entryInert X j)
            (snd _ _ ≫ F ≫ (MarkedPair.sectionsAt q g x).ι) ≫ familiesMap q g := by
      intro x F R hR
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hR, MarkedPair.sectionFamily,
        MonoidalClosed.uncurry_natural_left]
      ext d z
      rfl
    have h₀ : ι₀ ≫ h = (MarkedPair.sectionsAt q g (Star.centre _)).ι := by
      rw [Star.ι₀_alongRay, ← Star.comp_evalVertex_ι, reassoc_of% hs]
      rfl
    have h₁ : ι₁ ≫ h = F₀ j ≫ (MarkedPair.sectionsAt q g (Star.leaf j)).ι := by
      rw [Star.ι₁_alongRay, ← Star.comp_evalVertex_ι]
      exact (Category.assoc _ _ _).symm
    refine MarkedPair.areNaturallyEquivalent_of_family hq.1.1 c ?_ ?_ ?_ fun x => ?_
    · have he₀ : ι₀ ≫ c = CartesianMonoidalCategory.lift (fst _ _ ≫ entryInert X j)
          (snd _ _ ≫ ι₀ ≫ h) ≫ familiesMap q g := by
        ext d z
        rfl
      refine he₀.trans (Eq.trans ?_ ((congrArg (fun F => (X.obj j).left ◁ F ≫ _)
        (Category.id_comp (R₀ j))).symm.trans (hfam _ (𝟙 _) _ (hR₀ j))).symm)
      exact congrArg (fun f => CartesianMonoidalCategory.lift (fst _ _ ≫ entryInert X j)
        (snd _ _ ≫ f) ≫ familiesMap q g) (h₀.trans (Category.id_comp _).symm)
    · have he₁ : ι₁ ≫ c = CartesianMonoidalCategory.lift (fst _ _ ≫ entryInert X j)
          (snd _ _ ≫ ι₁ ≫ h) ≫ familiesMap q g := by
        ext d z
        rfl
      refine he₁.trans (Eq.trans ?_ (hfam _ _ _ (hR₁ j)).symm)
      exact congrArg (fun f => CartesianMonoidalCategory.lift (fst _ _ ≫ entryInert X j)
        (snd _ _ ≫ f) ≫ familiesMap q g) h₁
    · have hh : h ≫ coCartesianSectionsProj q g = snd Y Δ[1] ≫ Star.ray j := by
        rw [Category.assoc, Star.family_comp, lift_fst_assoc, Category.assoc]
        exact congrArg (snd Y Δ[1] ≫ ·) (Category.comp_id _)
      have e₁ : c ≫ q = CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _ ≫ entryInert X j)
          (CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _) (snd _ _) ≫
            h ≫ coCartesianSectionsProj q g) ≫ g := by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) familiesMap_comp).trans ?_)
        refine SSet.hom_ext fun d => ?_
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        rfl
      have e₂ : CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _ ≫ entryInert X j)
          (CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _) (snd _ _) ≫
            snd Y Δ[1] ≫ Star.ray j) ≫ g = fst ((X.obj j).left ⊗ Y) Δ[1] ≫ fst _ _ ≫ u j := by
        refine SSet.hom_ext fun d => ?_
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨a, y⟩, t⟩ => ?_
        exact congrArg (fun φ : (X.obj j).left ⊗ Δ[1] ⟶ B ⊗ NFin.{w} => φ.app d (a, t))
          (entry_ray_starBase X j)
      exact e₁.trans ((congrArg (fun f => CartesianMonoidalCategory.lift
        (fst _ _ ≫ fst _ _ ≫ entryInert X j)
          (CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ f) ≫ g) hh).trans e₂)
    · have he : IsCoCartesianEdge p
          (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const x.2) (𝟙 Δ[1]) ≫ h)) :=
        Star.isCoCartesianEdge_component_family s j x.2
      refine cast (congrArg (IsCoCartesianEdge q) ?_)
        ((hq.1.isCoCartesianEdge_familiesProj_iff _).1 he ((entryInert X j).app _ x.1))
      refine congrArg ((familiesMap q g).app _) (Prod.ext ?_ rfl)
      rw [← σ_naturality_apply]
      exact congrArg ((entryInert X j).app _)
        (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (X.obj j).left.map r.op x.1) (Subsingleton.elim _ _))
  have hR : IsEquivalence (Pi.lift R₀) := by
    have e : Pi.lift F₀ ≫ Limits.Pi.map R₁ = Pi.lift fun j => F₀ j ≫ R₁ j :=
      Pi.hom_ext _ _ fun j => (Category.assoc _ _ _).trans
        ((congrArg (Pi.lift F₀ ≫ ·) (Limits.Pi.map_π R₁ j)).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ R₁ j) (Pi.lift_π F₀ j))).trans
            (Pi.lift_π (fun j => F₀ j ≫ R₁ j) j).symm))
    have := (isEquivalence_piMap R₁ hR₁e).2.1
    exact (hF₀.comp (isEquivalence_piMap R₁ hR₁e)).of_areNaturallyEquivalent
      (e ▸ (AreNaturallyEquivalent.pi_lift hsame).symm)
  have e : (Pi.lift fun j => MarkedPair.restriction q (entryPoints X j) (entryPoints_base X j)) =
      Φ ≫ Pi.lift R₀ := by
    refine Pi.hom_ext _ _ fun j => ?_
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    refine MarkedPair.sectionsAt_hom_ext ?_
    rw [MarkedPair.whiskerLeft_comp_sectionFamily hΦ (hR₀ j), MarkedPair.restriction_family]
    rfl
  rw [e]
  exact hΦe.comp hR

end PointedTuple

end InfinityCat
