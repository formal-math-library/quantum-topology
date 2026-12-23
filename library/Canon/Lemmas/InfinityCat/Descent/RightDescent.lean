import Canon.Lemmas.InfinityCat.Descent.LastCoface
import Canon.Lemmas.InfinityCat.Descent.RightFibre
import Canon.Lemmas.InfinityCat.Descent.RightLimit
import Canon.Lemmas.InfinityCat.Descent.RightOverObjects
import Canon.Lemmas.InfinityCat.Descent.RightSplit
import Canon.Lemmas.InfinityCat.Descent.SectionFamilies
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Descent along right adjoints over the simplex category

For a coCartesian fibration over the nerve of the augmented simplex category, let `d` be a
coCartesian section over the simplex category.  If the arrows into its values from those of the
sections over the augmented category have final vertices, which stay final when pushed along the
last cofaces, and the diagrams of sections that become split on restriction along the last coface
have preserved totalisations, then `d` has a terminal object over it whose arrow is invertible
(Lurie, *Higher algebra*, Corollary 4.7.5.3, in the form of right adjoints).

## Main definitions and results

* `InfinityCat.augmentedEval p`, `InfinityCat.lastShiftSections p`,
  `InfinityCat.toLastShiftSections p`, `InfinityCat.lastShiftEval p`: the families.
* `InfinityCat.exists_isTerminalPairing_lastCoface`: the terminal object.
* `InfinityCat.exists_isStronglyFinal_restrictToTotalization`: it as an object over a vertex of the
  totalisation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open LastCoface (add forget homotopy)

variable {X : SSet.{u}} (p : X ⟶ nerve AugDelta.{u})

/-- The family of the coCartesian sections over the augmented simplex category, restricted to
the simplex category. -/
noncomputable def augmentedEval :
    (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}) ⊗
        nerve (AsSmall.{u} SimplexCategory) ⟶ X :=
  _ ◁ AugDelta.inclusion ≫ sectionsEval p (fst _ _)

/-- The coCartesian sections over the orders with a marked greatest element. -/
noncomputable abbrev lastShiftSections :
    ((ihom (nerve (AsSmall.{u} TopDelta.{u}))).obj X ⊗ Δ[0]).Subcomplex :=
  coCartesianSections p ((forget ≫ AugDelta.inclusion) ▷ Δ[0] ≫ fst _ _)

/-- Restriction of coCartesian sections to the orders with a marked greatest element. -/
noncomputable def toLastShiftSections :
    (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}) ⟶
      (lastShiftSections p : SSet.{u}) :=
  coCartesianSectionsRestrict p (fst _ _) (forget ≫ AugDelta.inclusion)

/-- The family of the coCartesian sections over the orders with a marked greatest element. -/
noncomputable def lastShiftEval :
    (lastShiftSections p : SSet.{u}) ⊗ nerve (AsSmall.{u} TopDelta.{u}) ⟶ X :=
  sectionsEval p _

variable {p}

theorem augmentedEval_comp :
    augmentedEval p ≫ p =
      snd (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}) _ ≫
        AugDelta.inclusion := by
  rw [augmentedEval, Category.assoc, sectionsEval_comp (F := 𝟙 _) (Category.comp_id _).symm,
    whiskerLeft_snd_assoc, Category.comp_id]

theorem lastShiftEval_comp :
    lastShiftEval p ≫ p = snd _ _ ≫ forget ≫ AugDelta.inclusion :=
  sectionsEval_comp (whiskerRight_fst _ _)

/-- Restriction restricts the families. -/
theorem toLastShiftSections_eval :
    toLastShiftSections p ▷ _ ≫ lastShiftEval p = _ ◁ forget ≫ augmentedEval p := by
  rw [augmentedEval, ← whiskerLeft_comp_assoc]
  exact coCartesianSectionsRestrict_sectionsEval _

/-- The projection of a product with a quasicategory is an inner fibration. -/
theorem innerFibration_snd (A I : SSet.{u}) [Quasicategory A] : InnerFibration (snd A I) :=
  have := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from A)
    stdSimplex.isTerminalObj₀).1 inferInstance
  ⟨innerFibrations.of_isPullback
    (IsPullback.of_is_product (tensorProductIsBinaryProduct A I) stdSimplex.isTerminalObj₀)
    this.mem⟩

/-- The edge of a cylinder at a vertex is invertible if it is at a vertex of which the first is
a retract. -/
theorem isInvertibleEdge_cylinderEdge_of_retract {K E : SSet.{u}} [Quasicategory E]
    (F : Δ[1] ⊗ K ⟶ E) {b b' : K _⦋0⦌} (r : Edge b b') (s : Edge b' b)
    (c : Edge.CompStruct r s (Edge.id b)) (h : E.IsInvertibleEdge (cylinderEdge F b')) :
    E.IsInvertibleEdge (cylinderEdge F b) :=
  have e : ∀ k : K _⦋0⦌, cylinderEdge F k = F.app _
      ((Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).edge, K.σ 0 k) := fun k =>
    congrArg (F.app _) (lift_id_const_app_one k (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
  (e b).symm ▸ isInvertibleEdge_of_retract F (Edge.mk' (SSet.yonedaEquiv (𝟙 _))) r s c (e b' ▸ h)

variable [InnerFibration p] (hp : IsCoCartesianFibration p)
include hp

/-- **Descent along right adjoints**, for the sections over the simplex category. -/
theorem exists_isTerminalPairing_lastCoface
    {d : nerve (AsSmall.{u} SimplexCategory) ⟶ X} (hd : d ≫ p = AugDelta.inclusion)
    (hdc : ∀ f, IsCoCartesianEdge p (d.app _ f))
    (hfinal : ∀ i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌,
      ∃ w : (vertArrows p (lift (𝟙 _) (SSet.const i) ≫ augmentedEval p)
        (SSet.const (d.app _ i) : Δ[0] ⟶ X)) _⦋0⦌, IsStronglyFinal w)
    (hpush : ∀ (i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌)
      (w : (Δ[0] : SSet.{u}) ⟶ vertArrows p (lift (𝟙 _) (SSet.const i) ≫ augmentedEval p)
        (SSet.const (d.app _ i) : Δ[0] ⟶ X)) (L : Δ[1] ⊗ (Δ[1] ⊗ Δ[0]) ⟶ X),
      IsStronglyFinal (w.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      IsPushSquare p AugDelta.inclusion (augmentedEval p) d homotopy
        (w ≫ vertArrows.π₀ _ _ _) (SSet.const i) (vertArrows.arrow w) L →
      ∀ w' : (Δ[0] : SSet.{u}) ⟶ vertArrows p
          (lift (𝟙 _) (SSet.const (add.app _ i)) ≫ lastShiftEval p)
          (SSet.const ((forget ≫ d).app _ (add.app _ i)) : Δ[0] ⟶ X),
        w' ≫ vertArrows.π₀ _ _ _ = (w ≫ vertArrows.π₀ _ _ _) ≫ toLastShiftSections p →
        vertArrows.arrow w' = endIncl 1 _ ≫ L →
          IsStronglyFinal (w'.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hlim : ∀ V : CosimplicialObjectIn
        (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}),
      IsFSplit (toLastShiftSections p) V → HasPreservedTotalization (toLastShiftSections p) V) :
    ∃ (e : (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}) _⦋0⦌)
      (F : Δ[1] ⊗ nerve (AsSmall.{u} SimplexCategory) ⟶ X),
      IsTerminalPairing p AugDelta.inclusion (augmentedEval p) d e F ∧
        ∀ i, X.IsInvertibleEdge (cylinderEdge F i) := by
  let A : SSet.{u} := coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0])
  let A' : SSet.{u} := lastShiftSections p
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory A := quasicategory_coCartesianSections_point p _
  have : Quasicategory A' := quasicategory_coCartesianSections_point p _
  have hev : augmentedEval p ≫ p = snd A _ ≫ AugDelta.inclusion := augmentedEval_comp
  have hev' : lastShiftEval p ≫ p = snd A' _ ≫ forget ≫ AugDelta.inclusion := lastShiftEval_comp
  have hevc : ∀ (a : A _⦋0⦌) (f : (nerve (AsSmall.{u} SimplexCategory)) _⦋1⦌),
      IsCoCartesianEdge p ((augmentedEval p).app _ (A.σ 0 a, f)) := fun a f =>
    isCoCartesianEdge_sectionsEval a (AugDelta.inclusion.app _ f)
  have hevc' : ∀ (a : A' _⦋0⦌) (f : (nerve (AsSmall.{u} TopDelta.{u})) _⦋1⦌),
      IsCoCartesianEdge p ((lastShiftEval p).app _ (A'.σ 0 a, f)) :=
    isCoCartesianEdge_sectionsEval
  have hd' : (forget ≫ d) ≫ p = forget ≫ AugDelta.inclusion := by rw [Category.assoc, hd]
  have : InnerFibration (augmentedEval p ≫ p) := by
    rw [hev]
    have : InnerFibration (AugDelta.inclusion.{u}) := innerFibration_nerveMap _
    exact ⟨innerFibrations.comp_mem _ _ (innerFibration_snd A _).mem this.mem⟩
  have : InnerFibration (lastShiftEval p ≫ p) := by
    rw [hev']
    have : InnerFibration (forget.{u} ≫ AugDelta.inclusion) := innerFibration_nerveMap
      (LastCoface.forgetFunctor ⋙ AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up)
    exact ⟨innerFibrations.comp_mem _ _ (innerFibration_snd A' _).mem this.mem⟩
  -- the section over the marked orders
  obtain ⟨a, ha⟩ := exists_lift_sectionsEval (p := p)
    (g := (forget ≫ AugDelta.inclusion) ▷ Δ[0] ≫ fst _ _) (whiskerRight_fst _ _)
    (snd (Δ[0] : SSet.{u}) _ ≫ forget ≫ d)
    (by rw [Category.assoc, hd'])
    (fun _ f => hdc (forget.app _ f))
  let a' : A' _⦋0⦌ := a.app _ (stdSimplex.obj₀Equiv.symm 0)
  have haa : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : nerve (AsSmall.{u} TopDelta.{u}) ⟶ _) ≫
      a = (SSet.const a' : _ ⟶ A') :=
    const_comp _ _
  have ha' : lift (SSet.const a') (𝟙 _) ≫ lastShiftEval p = forget ≫ d := by
    rw [← haa, ← lift_whiskerRight_assoc, lastShiftEval, ha, lift_snd_assoc, Category.id_comp]
  refine (exists_isTerminalPairing_invertible hp (ι := AugDelta.inclusion.{u}) (β := homotopy)
    (add := add) (γ := forget) hev hevc hd hdc LastCoface.endIncl_zero_homotopy
    LastCoface.endIncl_one_homotopy (ev' := lastShiftEval p) hev'
    (res := toLastShiftSections p) toLastShiftSections_eval ?_ ?_ ?_ ?_ a' ha' ?_ ?_).imp
      fun e ⟨F, hF, hinv⟩ => ⟨F, hF, fun i => ?_⟩
  · intro i
    obtain ⟨w, hw⟩ := hfinal i
    obtain ⟨m, hm₀, hm₁, hma, hm, hfac⟩ := vertArrows.exists_fibreMap hev hd i
    refine ⟨m.app _ w, ?_, vertArrows.isFinalOver_of_fibrewise hp hev hevc hd hdc
      (vertArrows.isFibrewiseFinalOver_of_isStronglyFinal hm₁ hfac hw)⟩
    rw [← NatTrans.comp_app_apply, hm₁]
    exact const_app_vertex i w
  · intro a₀ t z L hz₀ hz₁ hzf hL z' hz'₀ hz'₁ hz'a
    obtain ⟨i, rfl⟩ : ∃ i, t = SSet.const i :=
      ⟨t.app _ (stdSimplex.obj₀Equiv.symm 0), SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_const]
        exact congrArg (t.app _)
            (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))⟩
    obtain ⟨m, hm₀, hm₁, hma, hm, hfac⟩ := vertArrows.exists_fibreMap hev hd i
    obtain ⟨w, rfl⟩ := hfac z hz₁
    rw [Category.assoc, hm₀, comp_lift, comp_const] at hz₀
    have ha₀ : a₀ = w ≫ vertArrows.π₀ _ _ _ := by
      simpa only [lift_fst] using (congrArg (· ≫ fst _ _) hz₀).symm
    obtain ⟨m', hm'₀, hm'₁, hm'a, hm', hfac'⟩ :=
      vertArrows.exists_fibreMap hev' hd' (add.app _ i)
    obtain ⟨w', rfl⟩ := hfac' z' (by rw [hz'₁, const_comp])
    refine vertArrows.isFinalOver_of_fibrewise hp hev' hevc' hd'
      (fun f => hdc (forget.app _ f))
      (vertArrows.isFibrewiseFinalOver_of_isStronglyFinal hm'₁ hfac'
        (hpush i w L (vertArrows.isStronglyFinal_of_isFinalOver hm₁ hfac hzf) ?_ w' ?_ ?_))
    · rwa [← ha₀, ← show vertArrows.arrow (w ≫ m) = vertArrows.arrow w by
        rw [vertArrows.arrow_comp, hma, ← vertArrows.arrow_comp, Category.comp_id]]
    · rw [Category.assoc, hm'₀, comp_lift, comp_const] at hz'₀
      rw [← ha₀]
      simpa only [lift_fst] using congrArg (· ≫ fst _ _) hz'₀
    · rw [← hz'a, vertArrows.arrow_comp, hm'a, ← vertArrows.arrow_comp, Category.comp_id]
  · intro k
    refine (LastCoface.exists_add_or_base k).symm.imp_right fun hk => ?_
    subst hk
    obtain ⟨z, -, hz₁, hza⟩ := vertArrows.exists_lift (q := p) (f₀ := lastShiftEval p)
      (f₁ := forget ≫ d) (T := (Δ[0] : SSet.{u}))
      (lift (SSet.const a') (SSet.const LastCoface.base)) (SSet.const LastCoface.base)
      (SSet.const ((forget ≫ d).app _ LastCoface.base))
      (by
        rw [show lift (SSet.const a') (SSet.const LastCoface.base) =
            (SSet.const LastCoface.base : (Δ[0] : SSet.{u}) ⟶ _) ≫ lift (SSet.const a') (𝟙 _) by
          rw [comp_lift, comp_const, Category.comp_id],
          Category.assoc, ha', const_comp, comp_const])
      (by rw [const_comp, comp_const])
      (by
        rw [hev', const_comp, lift_snd_assoc, const_comp, comp_const, ← NatTrans.comp_app_apply,
          hd'])
    refine ⟨z.app _ (stdSimplex.obj₀Equiv.symm 0), ?_, vertArrows.isFinalOver_of_identity hp hev'
      hevc' hd' (fun f => hdc (forget.app _ f)) LastCoface.base ?_ z hz₁ hza⟩
    · rw [← NatTrans.comp_app_apply, hz₁, const_app_vertex]
    · intro n σ w hw hwp
      exact exists_section_extension_of_contraction hp (whiskerRight_fst _ _)
        LastCoface.ι₀_contraction LastCoface.ι₁_contraction LastCoface.contraction_base σ w hw hwp
  · intro V hV
    obtain ⟨W, hW⟩ := hV
    refine exists_isFinalCone_of_hasPreservedTotalization LastCoface.reverse V
      (hlim _ ?_)
    rw [IsFSplit, Category.assoc]
    exact LastCoface.isSplit_reverse W hW
  · exact exists_edge_sectionsEval (whiskerRight_fst _ _)
  · intro x y f hf
    have : Quasicategory (Δ[0] : SSet.{u}) := ⟨fun _ _ _ _ _ =>
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    refine isInvertibleEdge_coCartesianFamilies_of_forall f
      (z := stdSimplex.obj₀Equiv.symm 0) (SSet.stdSimplex.objEquiv.injective
        (Subsingleton.elim _ _)) fun k => ?_
    have key : X.IsInvertibleEdge ((lastShiftEval p).app _
        (f.edge, (nerve (AsSmall.{u} TopDelta.{u})).σ 0 k)) := by
      rcases LastCoface.exists_add_or_base k with rfl | ⟨i, rfl⟩
      · obtain ⟨i, r, s, ⟨c⟩⟩ := LastCoface.exists_retract_base.{u}
        exact isInvertibleEdge_of_retract (lastShiftEval p) f r s c (hf i)
      · exact hf i
    refine (congrArg X.IsInvertibleEdge ?_).mp key
    rw [← const_app_one k f.edge]
    rfl
  · obtain ⟨r, s, ⟨c⟩⟩ := LastCoface.exists_retract i
    refine isInvertibleEdge_cylinderEdge_of_retract F r s c ?_
    rw [NatTrans.comp_app_apply]
    exact hinv _

/-- **Descent along right adjoints**: over every vertex of the totalisation whose values have
final arrows, stable under pushing, there is a strongly final object of the coCartesian sections
over the augmented category, and its arrow is invertible. -/
theorem exists_isStronglyFinal_restrictToTotalization
    (dv : (coCartesianSections p (AugDelta.inclusion ▷ Δ[0] ≫ fst (nerve AugDelta.{u}) Δ[0]) :
      SSet.{u}) _⦋0⦌)
    {d : nerve (AsSmall.{u} SimplexCategory) ⟶ X}
    (hdv : lift (SSet.const dv) (𝟙 _) ≫ sectionsEval p (AugDelta.inclusion ▷ Δ[0] ≫ fst _ _) = d)
    (hfinal : ∀ i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌,
      ∃ w : (vertArrows p (lift (𝟙 _) (SSet.const i) ≫ augmentedEval p)
        (SSet.const (d.app _ i) : Δ[0] ⟶ X)) _⦋0⦌, IsStronglyFinal w)
    (hpush : ∀ (i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌)
      (w : (Δ[0] : SSet.{u}) ⟶ vertArrows p (lift (𝟙 _) (SSet.const i) ≫ augmentedEval p)
        (SSet.const (d.app _ i) : Δ[0] ⟶ X)) (L : Δ[1] ⊗ (Δ[1] ⊗ Δ[0]) ⟶ X),
      IsStronglyFinal (w.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      IsPushSquare p AugDelta.inclusion (augmentedEval p) d homotopy
        (w ≫ vertArrows.π₀ _ _ _) (SSet.const i) (vertArrows.arrow w) L →
      ∀ w' : (Δ[0] : SSet.{u}) ⟶ vertArrows p
          (lift (𝟙 _) (SSet.const (add.app _ i)) ≫ lastShiftEval p)
          (SSet.const ((forget ≫ d).app _ (add.app _ i)) : Δ[0] ⟶ X),
        w' ≫ vertArrows.π₀ _ _ _ = (w ≫ vertArrows.π₀ _ _ _) ≫ toLastShiftSections p →
        vertArrows.arrow w' = endIncl 1 _ ≫ L →
          IsStronglyFinal (w'.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hlim : ∀ V : CosimplicialObjectIn
        (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}),
      IsFSplit (toLastShiftSections p) V → HasPreservedTotalization (toLastShiftSections p) V) :
    ∃ (u : (Δ[0] : SSet.{u}) ⟶ overObjects (restrictToTotalization p).hom dv)
      (φ : Δ[1] ⟶ (totalization p).obj),
      IsStronglyFinal (SSet.yonedaEquiv u) ∧ overObjects.homotopy u = snd _ _ ≫ φ ∧
        (totalization p).obj.IsInvertibleEdge (SSet.yonedaEquiv φ) := by
  obtain ⟨hd, hdc⟩ := lift_const_sectionsEval (F := AugDelta.inclusion.{u})
      (whiskerRight_fst _ _) dv
  rw [hdv] at hd hdc
  obtain ⟨e, F, hF, hinv⟩ := exists_isTerminalPairing_lastCoface hp hd hdc hfinal hpush hlim
  obtain ⟨u, φ, hu, -, hφu, hφ⟩ := exists_isStronglyFinal_of_isTerminalPairing
    (whiskerRight_fst AugDelta.inclusion.{u} (Δ[0] : SSet.{u})) (restrictToTotalization p).hom
    (coCartesianSectionsRestrict_sectionsEval _) dv hdv hF
  refine ⟨u, φ, hu, hφu, ?_⟩
  have : Quasicategory (Δ[0] : SSet.{u}) := ⟨fun _ _ _ _ _ =>
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  refine isInvertibleEdge_coCartesianFamilies_of_forall (Edge.mk' (SSet.yonedaEquiv φ))
    (z := stdSimplex.obj₀Equiv.symm 0) (SSet.stdSimplex.objEquiv.injective
      (Subsingleton.elim _ _)) fun i => (congrArg X.IsInvertibleEdge ?_).mp (hinv i)
  rw [← hφ]
  rfl

end InfinityCat
