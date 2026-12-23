import Canon.Lemmas.InfinityCat.CartesianSquareReplace
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianSections
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.SectionsAdjunction
import Canon.Lemmas.InfinityCat.MixedSections.Exchange
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.ComparisonDescent

/-!
# Cartesian sections as sections of the opposite family

The sections of the opposite of a family `q : X ⟶ S` over the opposite of `v : K ⟶ S` are the
opposite of any simplicial set with a universal family of Cartesian sections over `v`, such as a
fibre, or the Cartesian sections of a base change.  So sections of the opposite family descend to
the base of a cone as soon as a family of Cartesian sections over the cone restricts to equivalences
with the fibre at the tip and with the Cartesian sections over the base.

## Main results

* `InfinityCat.descends_op_conePoint`: sections over a cone descend to the tip.
* `InfinityCat.descends_op_coneBase_of_family`: the criterion for the base of the cone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.MarkedPair (Descends baseAt sectionsOver restriction sectionFamily)

noncomputable section

namespace InfinityCat

variable {X S K A E J R : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S}

/-- A constant map factors through the point. -/
theorem const_eq_from_comp {Y Z : SSet.{u}} (f : Δ[0] ⟶ Z) (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (SSet.const (f.app _ v) : Y ⟶ Z) = stdSimplex.isTerminalObj₀.from Y ≫ f := by
  rw [← const_comp]
  exact congrArg (· ≫ f) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A family of Cartesian sections over `v` is *universal* if every such family comes from it by a
unique map of the parameters. -/
structure IsUniversalCartesianFamily (q : X ⟶ S) (v : K ⟶ S) (f : K ⊗ A ⟶ X) : Prop where
  comp : f ≫ q = fst _ _ ≫ v
  cartesian : IsCartesianAlong q f
  exists_eq : ∀ {M : SSet.{u}} (f' : K ⊗ M ⟶ X), f' ≫ q = fst _ _ ≫ v → IsCartesianAlong q f' →
    ∃ k : M ⟶ A, K ◁ k ≫ f = f'
  eq_of_eq : ∀ {M : SSet.{u}} (k k' : M ⟶ A), K ◁ k ≫ f = K ◁ k' ≫ f → k = k'

/-- The family of the sections of the opposite family. -/
abbrev opSectionFamily (q : X ⟶ S) (v : K ⟶ S) :
    K.op ⊗ (sectionsOver (opFunctor.map q) (opFunctor.map v) : SSet.{u}) ⟶ X.op :=
  sectionFamily (opFunctor.map q) (fst K.op Δ[0] ≫ opFunctor.map v) (stdSimplex.obj₀Equiv.symm 0)

/-- The opposite of a family, over the base. -/
theorem opFamily_comp_map {Y Z : SSet.{u}} (f : K ⊗ A ⟶ Y) (p : Y ⟶ Z) :
    opFamily f ≫ opFunctor.map p = opFamily (f ≫ p) := by
  rw [opFamily, opFamily, Functor.map_comp, Category.assoc]

/-- The opposite of a family that is constant in the parameters. -/
theorem opFamily_fst_comp (A : SSet.{u}) (v : K ⟶ S) :
    opFamily (fst K A ≫ v) = fst K.op A.op ≫ opFunctor.map v := by
  rw [opFamily, Functor.map_comp, ← Category.assoc, opTensor_fst]

/-- A family of Cartesian sections gives a map to the sections of the opposite family. -/
theorem exists_opSections (f : K ⊗ A ⟶ X) (hf : f ≫ q = fst _ _ ≫ v)
    (he : IsCartesianAlong q f) :
    ∃ θ : A.op ⟶ sectionsOver (opFunctor.map q) (opFunctor.map v),
      K.op ◁ θ ≫ opSectionFamily q v = opFamily f :=
  MarkedPair.exists_hom_sectionsAt (opFamily f)
    (by rw [opFamily_comp_map, hf, opFamily_fst_comp, MarkedPair.baseAt_fst])
    (isCoCartesianAlong_opFamily_iff.2 he)

/-- **The sections of the opposite family are the opposite of a universal family of Cartesian
sections.** -/
theorem IsUniversalCartesianFamily.isIso {f : K ⊗ A ⟶ X} (h : IsUniversalCartesianFamily q v f)
    {θ : A.op ⟶ sectionsOver (opFunctor.map q) (opFunctor.map v)}
    (hθ : K.op ◁ θ ≫ opSectionFamily q v = opFamily f) : IsIso θ := by
  have : opFunctor.{u}.Full := opEquivalence.full_functor
  have : opFunctor.{u}.Faithful := opEquivalence.faithful_functor
  have hmono : Mono θ := ⟨fun {L} a b hab => by
    let e : L.op.op ⟶ L := opFunctorCompOpFunctorIso.hom.app L
    obtain ⟨a', ha'⟩ := opFunctor.map_surjective (e ≫ a)
    obtain ⟨b', hb'⟩ := opFunctor.map_surjective (e ≫ b)
    have hab' : a' = b' := h.eq_of_eq _ _ (opFamily_injective (by
      rw [opFamily_restrict, opFamily_restrict, ha', hb', ← hθ,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        Category.assoc, Category.assoc, hab]))
    rw [hab', hb'] at ha'
    exact ((cancel_epi e).1 ha').symm⟩
  let Y' : SSet.{u} := sectionsOver (opFunctor.map q) (opFunctor.map v)
  let e : Y'.op.op ⟶ Y' := opFunctorCompOpFunctorIso.hom.app Y'
  obtain ⟨f', hf'⟩ := exists_opFamily_eq (C := K) (K := Y'.op) (D := X)
    (K.op ◁ e ≫ opSectionFamily q v)
  obtain ⟨k, hk⟩ := h.exists_eq f'
    (opFamily_injective (by
      rw [← opFamily_comp_map, hf', Category.assoc, MarkedPair.sectionFamily_comp,
        MarkedPair.baseAt_fst, whiskerLeft_fst_assoc, opFamily_fst_comp]))
    (isCoCartesianAlong_opFamily_iff.1 (by
      rw [hf']
      exact IsCoCartesianAlong.whiskerLeft_comp
        (fun a y => MarkedPair.isCoCartesianEdge_sectionFamily a y) e))
  have hkθ : opFunctor.map k ≫ θ = e := MarkedPair.sectionsAt_hom_ext (by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hθ, ← opFamily_restrict, hk, hf'])
  have : IsSplitEpi θ := ⟨⟨⟨inv e ≫ opFunctor.map k, by
    rw [Category.assoc, hkθ, IsIso.inv_hom_id]⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi θ

/-- A fibre is a universal family of Cartesian sections over a point. -/
theorem isUniversalCartesianFamily_fibre [Quasicategory S] (hq : InnerFibration q) (s : S _⦋0⦌) :
    IsUniversalCartesianFamily q (SSet.const s : Δ[0] ⟶ S) (snd Δ[0] _ ≫ (fibre q s).ι) where
  comp := by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]
  cartesian _ w := isCartesianEdge_app_σ hq (fibre q s).ι w
  exists_eq {M} f' hf' _ := by
    let a : M ⟶ Δ[0] ⊗ M := lift (stdSimplex.isTerminalObj₀.from M) (𝟙 M)
    have ha : snd Δ[0] M ≫ a = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by rw [Category.assoc, lift_snd]; simp)
    refine ⟨Subcomplex.lift (a ≫ f') (range_le_fibre q s _ (by
      rw [Category.assoc, hf', comp_const, comp_const])), ?_⟩
    rw [whiskerLeft_snd_assoc, Subcomplex.lift_ι, ← Category.assoc, ha, Category.id_comp]
  eq_of_eq {M} k k' h := by
    rw [whiskerLeft_snd_assoc, whiskerLeft_snd_assoc] at h
    have := congrArg (lift (stdSimplex.isTerminalObj₀.from M) (𝟙 M) ≫ ·) h
    simp only [lift_snd_assoc, Category.id_comp] at this
    exact (cancel_mono _).1 this

/-- The evaluation of Cartesian sections. -/
abbrev cartesianFamily (p : R ⟶ J) : J ⊗ (cartesianSections p : SSet.{u}) ⟶ R :=
  MonoidalClosed.uncurry ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 J) fun _ => True).ι)

/-- The evaluation of Cartesian sections lies over the base. -/
theorem cartesianFamily_comp (p : R ⟶ J) : cartesianFamily p ≫ p = fst _ _ := by
  have h : cartesianFamily p ≫ p = fst J _ ≫ 𝟙 J :=
    uncurry_sections_comp ((cartesianSections p).ι ≫ Subcomplex.homOfLE
      (inf_le_left : (sectionsWith p (𝟙 J) fun _ => True) ≤ sections p (𝟙 J)))
  rw [h, Category.comp_id]

/-- Being a Cartesian edge is tested in a base change of a Cartesian fibration. -/
theorem isCartesianEdge_app_iff_of_isPullback (hq : IsCoCartesianFibration (opFunctor.map q))
    {w : J ⟶ S} {p : R ⟶ J} {t : R ⟶ X} (sq : IsPullback t p q w) (e : R _⦋1⦌) :
    SSet.IsCartesianEdge q (t.app _ e) ↔ SSet.IsCartesianEdge p e := by
  have : PreservesLimitsOfSize.{0, 0} opFunctor.{u} :=
    inferInstanceAs (PreservesLimitsOfSize.{0, 0} opEquivalence.functor)
  rw [isCartesianEdge_iff_isCoCartesianEdge_op, isCartesianEdge_iff_isCoCartesianEdge_op]
  exact Straightening.isCoCartesianEdge_app_iff_of_isPullback hq (sq.map opFunctor)
    (opObjEquiv.symm e)

/-- The Cartesian sections of a base change are a universal family of Cartesian sections. -/
theorem isUniversalCartesianFamily_cartesianSections
    (hq : IsCoCartesianFibration (opFunctor.map q)) {w : J ⟶ S} {p : R ⟶ J} {t : R ⟶ X}
    (sq : IsPullback t p q w) :
    IsUniversalCartesianFamily q w (cartesianFamily p ≫ t) where
  comp := by rw [Category.assoc, sq.w, reassoc_of% cartesianFamily_comp p]
  cartesian e x := by
    refine (isCartesianEdge_app_iff_of_isPullback hq sq _).2 ?_
    have h := (vertex_mem_fullSubcomplex_iff _).1 x.2 e
    have e' := homVertexEquiv_symm_app_eq_lift_comp_uncurry
      ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 J) fun _ => True).ι) x
    refine (congrArg (SSet.IsCartesianEdge p) ?_).mpr h
    refine Eq.trans ?_ (congrArg (fun φ : J ⟶ R => φ.app _ e) e').symm
    exact congrArg ((cartesianFamily p).app _) (lift_id_const_app_one x e).symm
  exists_eq {M} f' hf' he := by
    let r : J ⊗ M ⟶ R := sq.lift f' (fst _ _) hf'
    have hr : MonoidalClosed.uncurry (MonoidalClosed.curry r) ≫ p = fst J M := by
      rw [MonoidalClosed.uncurry_curry, sq.lift_snd]
    let k₁ : M ⟶ (sectionsWith p (𝟙 J) fun _ => True : SSet.{u}) :=
      Subcomplex.lift (MonoidalClosed.curry r) (range_le_allSections hr)
    let k : M ⟶ (cartesianSections p : SSet.{u}) :=
      Subcomplex.lift k₁ (range_le_fullSubcomplex _ fun m e => by
        change SSet.IsCartesianEdge p (((homVertexEquiv J R).symm
          ((MonoidalClosed.curry r).app _ m)).app _ e)
        rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
          NatTrans.comp_app_apply, lift_id_const_app_one,
          ← isCartesianEdge_app_iff_of_isPullback hq sq]
        refine (congrArg (SSet.IsCartesianEdge q) ?_).mpr (he e m)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst f' (fst _ _) hf') _)
          ((e, M.σ 0 m) : (J ⊗ M : SSet.{u}) _⦋1⦌))
    refine ⟨k, ?_⟩
    rw [← Category.assoc, ← MonoidalClosed.uncurry_natural_left, Subcomplex.lift_ι_assoc,
      Subcomplex.lift_ι, MonoidalClosed.uncurry_curry, sq.lift_fst]
  eq_of_eq {M} k k' h := by
    have h' : J ◁ k ≫ cartesianFamily p = J ◁ k' ≫ cartesianFamily p := sq.hom_ext
      (by rw [Category.assoc, Category.assoc, h])
      (by rw [Category.assoc, Category.assoc, cartesianFamily_comp, whiskerLeft_fst,
        whiskerLeft_fst])
    rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left] at h'
    have := MonoidalClosed.uncurry_injective h'
    exact (cancel_mono (cartesianSections p).ι).1
      ((cancel_mono (sectionsWith p (𝟙 J) fun _ => True).ι).1
        (by rw [Category.assoc, Category.assoc, this]))

/-- **Sections of the opposite family over a cone descend to the tip.** -/
theorem descends_op_conePoint [Quasicategory S] (hq : IsCoCartesianFibration (opFunctor.map q))
    (v : cone J ⟶ S) :
    Descends (opFunctor.map q) (opFunctor.map v) (opFunctor.map (conePoint J)) := by
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have : Mono (conePoint J) := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono (opFunctor.map (conePoint J)) := inferInstanceAs (Mono (opEquivalence.functor.map _))
  exact MarkedPair.descends_of_leftAnodyne hq (leftAnodyne_op_conePoint J) _

/-- **Sections of the opposite family over a cone descend to the base** if a family of Cartesian
sections over the cone restricts to equivalences with the fibre at the tip and with the Cartesian
sections over the base. -/
theorem descends_op_coneBase_of_family [Quasicategory S] (hq : InnerFibration q)
    (hq' : IsCoCartesianFibration (opFunctor.map q)) {v : cone J ⟶ S} {p : R ⟶ J} {t : R ⟶ X}
    (sq : IsPullback t p q (coneBase J ≫ v)) (F : cone J ⊗ E ⟶ X) (hF : F ≫ q = fst _ _ ≫ v)
    (hc : IsCartesianAlong q F) {s : S _⦋0⦌}
    (hs : conePoint J ≫ v = SSet.const s) {g : E ⟶ (fibre q s : SSet.{u})}
    (hg : IsEquivalence g) (hgF : g ≫ (fibre q s).ι = lift (SSet.const
      ((conePoint J).app _ (stdSimplex.obj₀Equiv.symm 0))) (𝟙 E) ≫ F)
    {G : E ⟶ (cartesianSections p : SSet.{u})} (hG : IsEquivalence G)
    (hGF : J ◁ G ≫ cartesianFamily p ≫ t = coneBase J ▷ E ≫ F) :
    Descends (opFunctor.map q) (opFunctor.map v) (opFunctor.map (coneBase J)) := by
  obtain ⟨θ, hθ⟩ := exists_opSections F hF hc
  -- the restriction of the family along a map to the cone
  have key {B A : SSet.{u}} (b : B ⟶ cone J) {f : B ⊗ A ⟶ X}
      (hf : IsUniversalCartesianFamily q (b ≫ v) f) {k : E ⟶ A} (hk : IsEquivalence k)
      (hkf : B ◁ k ≫ f = b ▷ E ≫ F) :
      IsEquivalence (θ ≫ restriction (opFunctor.map q) (opFunctor.map b)
        ((opFunctor.map_comp b v).symm)) := by
    obtain ⟨ψ, hψ⟩ := exists_opSections f hf.comp hf.cartesian
    have := hf.isIso hψ
    have e : θ ≫ restriction (opFunctor.map q) (opFunctor.map b) ((opFunctor.map_comp b v).symm) =
        opFunctor.map k ≫ ψ := MarkedPair.sectionsAt_hom_ext (by
      rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Category.assoc, hψ, MarkedPair.restriction_family, whisker_exchange_assoc, hθ,
        ← opFamily_restrict, hkf]
      rfl)
    rw [e]
    have := hk.op.2.1
    exact hk.op.comp (isEquivalence_of_isIso ψ)
  have hbase := key (coneBase J) (isUniversalCartesianFamily_cartesianSections hq' sq) hG hGF
  have htip := key (conePoint J) (f := snd Δ[0] _ ≫ (fibre q s).ι)
    (by rw [hs]; exact isUniversalCartesianFamily_fibre hq s) hg (by
      rw [whiskerLeft_snd_assoc, hgF, ← Category.assoc]
      refine congrArg (· ≫ F) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, lift_fst, comp_const, whiskerRight_fst]
        exact (const_eq_from_comp (conePoint J) _).trans
          (congrArg (· ≫ conePoint J) (stdSimplex.isTerminalObj₀.hom_ext _ _))
      · rw [Category.assoc, lift_snd, Category.comp_id, whiskerRight_snd])
  have hpt := (MarkedPair.descends_iff_isEquivalence ((opFunctor.map_comp (conePoint J) v).symm)).1
    (descends_op_conePoint hq' v)
  exact (MarkedPair.descends_iff_isEquivalence ((opFunctor.map_comp (coneBase J) v).symm)).2
    ((hpt.of_comp_right htip).of_comp_left hbase)

end InfinityCat

end
