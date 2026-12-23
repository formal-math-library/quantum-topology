import Canon.Lemmas.InfinityCat.Descent.AdjointFromInitial
import Canon.Lemmas.InfinityCat.Descent.LeftColimit
import Canon.Lemmas.InfinityCat.Descent.LeftFibre
import Canon.Lemmas.InfinityCat.Descent.LeftSplit
import Canon.Lemmas.InfinityCat.Descent.PairingUnderObjects
import Canon.Lemmas.InfinityCat.Descent.RightDescent

/-!
# Descent along left adjoints over the simplex category

For a coCartesian fibration over the nerve of the augmented simplex category, let `d` be a
coCartesian section over the simplex category.  If the arrows out of its values into those of the
sections over the augmented category have initial vertices, which stay initial when pushed along
the last cofaces, and the simplicial objects of sections that become split on restriction along
the last coface have preserved realisations, then `d` has an initial object under it whose arrow
is invertible (Lurie, *Higher algebra*, Corollary 4.7.5.3).

## Main results

* `InfinityCat.exists_isInitialPairing_lastCoface`: the initial pairing.
* `InfinityCat.exists_isStronglyInitial_restrictToTotalization`: it as an object under a vertex
  of the totalisation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open LastCoface (add forget homotopy)

variable {X : SSet.{u}} {p : X ⟶ nerve AugDelta.{u}} [InnerFibration p]

/-- **Descent along left adjoints**, for the sections over the simplex category. -/
theorem exists_isInitialPairing_lastCoface (hp : IsCoCartesianFibration p)
    {d : nerve (AsSmall.{u} SimplexCategory) ⟶ X} (hd : d ≫ p = AugDelta.inclusion)
    (hdc : ∀ f, IsCoCartesianEdge p (d.app _ f))
    (hinitial : ∀ i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌,
      ∃ w : (vertArrows p (SSet.const (d.app _ i) : Δ[0] ⟶ X)
        (lift (𝟙 _) (SSet.const i) ≫ augmentedEval p)) _⦋0⦌, IsStronglyInitial w)
    (hpush : ∀ (i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌)
      (w : (Δ[0] : SSet.{u}) ⟶ vertArrows p (SSet.const (d.app _ i) : Δ[0] ⟶ X)
        (lift (𝟙 _) (SSet.const i) ≫ augmentedEval p)) (L : Δ[1] ⊗ (Δ[1] ⊗ Δ[0]) ⟶ X),
      IsStronglyInitial (w.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      endIncl 0 _ ≫ L = pushTarget d homotopy (SSet.const i : Δ[0] ⟶ _) →
      endIncl 1 _ ≫ L = pushSource (augmentedEval p) homotopy (w ≫ vertArrows.π₁ _ _ _)
        (SSet.const i) →
      (Δ[1] : SSet.{u}) ◁ endIncl 0 _ ≫ L = vertArrows.arrow w →
      L ≫ p = snd _ _ ≫ (Δ[1] : SSet.{u}) ◁ (SSet.const i : Δ[0] ⟶ _) ≫ homotopy ≫
        AugDelta.inclusion →
      ∀ w' : (Δ[0] : SSet.{u}) ⟶ vertArrows p
          (SSet.const ((forget ≫ d).app _ (add.app _ i)) : Δ[0] ⟶ X)
          (lift (𝟙 _) (SSet.const (add.app _ i)) ≫ lastShiftEval p),
        w' ≫ vertArrows.π₁ _ _ _ = (w ≫ vertArrows.π₁ _ _ _) ≫ toLastShiftSections p →
        vertArrows.arrow w' = (Δ[1] : SSet.{u}) ◁ endIncl 1 _ ≫ L →
          IsStronglyInitial (w'.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hreal : ∀ V : SimplicialObjectIn
        (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}),
      IsGSplit (toLastShiftSections p) V → HasPreservedRealization (toLastShiftSections p) V) :
    ∃ (e : (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}) _⦋0⦌)
      (s₀ : nerve (AsSmall.{u} SimplexCategory) ⟶ vertArrows p d (augmentedEval p)),
      IsInitialPairing (vertArrows.π₁ p d (augmentedEval p)) e s₀ ∧
        ∀ i, X.IsInvertibleEdge (cylinderEdge (vertArrows.arrow s₀) i) := by
  let A : SSet.{u} := coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0])
  let A' : SSet.{u} := lastShiftSections p
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory A' := quasicategory_coCartesianSections_point p _
  have hev : augmentedEval p ≫ p = snd A _ ≫ AugDelta.inclusion := augmentedEval_comp
  have hev' : lastShiftEval p ≫ p = snd A' _ ≫ forget ≫ AugDelta.inclusion := lastShiftEval_comp
  have hd' : (forget ≫ d) ≫ p = forget ≫ AugDelta.inclusion := by rw [Category.assoc, hd]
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
  refine (exists_isInitialPairing_invertible (ι := AugDelta.inclusion.{u}) (β := homotopy)
    (add := add) (γ := forget) hev hd hdc LastCoface.endIncl_zero_homotopy
    LastCoface.endIncl_one_homotopy (ev' := lastShiftEval p) hev'
    (res := toLastShiftSections p) toLastShiftSections_eval ?_ ?_ ?_ ?_ a' ha' ?_ ?_).imp
      fun e ⟨s₀, hs₀, hinv⟩ => ⟨s₀, hs₀, fun i => ?_⟩
  · intro i
    obtain ⟨w, hw⟩ := hinitial i
    obtain ⟨m, hm₁, -, hm, hfac⟩ := vertArrows.exists_outFibreMap hev hd i
    have hms : m ≫ vertArrows.π₁ p d (augmentedEval p) ≫ snd A _ = SSet.const i := by
      rw [reassoc_of% hm₁, lift_snd]
    refine ⟨m.app _ w, ?_, vertArrows.isFibrewiseInitialOver_of_isStronglyInitial hms hfac hw⟩
    rw [← NatTrans.comp_app_apply, hms]
    exact const_app_vertex i w
  · intro a₀ t z l hz hzi hlq hl₀ z' hz' hz'a
    obtain ⟨i, rfl⟩ : ∃ i, t = SSet.const i :=
      ⟨t.app _ (stdSimplex.obj₀Equiv.symm 0), SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_const]
        exact congrArg (t.app _) (stdSimplex.obj₀Equiv.injective
          (Subsingleton.elim (α := Fin 1) _ _)))⟩
    obtain ⟨m, hm₁, hma, hm, hfac⟩ := vertArrows.exists_outFibreMap hev hd i
    have hms : m ≫ vertArrows.π₁ p d (augmentedEval p) ≫ snd A _ = SSet.const i := by
      rw [reassoc_of% hm₁, lift_snd]
    obtain ⟨w, rfl⟩ := hfac z (by rw [reassoc_of% hz, lift_snd])
    rw [Category.assoc, hm₁, comp_lift, comp_const] at hz
    have ha₀ : w ≫ vertArrows.π₁ _ _ _ = a₀ := by
      simpa only [lift_fst] using congrArg (· ≫ fst _ _) hz
    obtain ⟨m', hm'₁, hm'a, hm', hfac'⟩ :=
      vertArrows.exists_outFibreMap hev' hd' (add.app _ i)
    have hms' : m' ≫ vertArrows.π₁ p (forget ≫ d) (lastShiftEval p) ≫ snd A' _ =
        SSet.const (add.app _ i) := by
      rw [reassoc_of% hm'₁, lift_snd]
    obtain ⟨w', rfl⟩ := hfac' z' (by rw [reassoc_of% hz', lift_snd, const_comp])
    have hwa : vertArrows.arrow (w ≫ m) = vertArrows.arrow w := by
      rw [vertArrows.arrow_comp, hma, ← vertArrows.arrow_comp, Category.comp_id]
    refine vertArrows.isFibrewiseInitialOver_of_isStronglyInitial hms' hfac'
      (hpush i w (vertArrows.arrow l)
        (vertArrows.isStronglyInitial_of_isFibrewiseInitialOver hms hfac hzi) ?_ ?_ ?_ ?_ w' ?_ ?_)
    · rw [vertArrows.endIncl_zero_arrow, reassoc_of% (vertArrows.π₀_eq_comp_snd hev hd l),
        reassoc_of% hlq, lift_snd_assoc, Category.assoc]
    · rw [vertArrows.endIncl_one_arrow, reassoc_of% hlq, ha₀]
    · rw [← vertArrows.arrow_comp, hl₀, hwa]
    · rw [vertArrows.arrow_comp_proj, hd, reassoc_of% (vertArrows.π₀_eq_comp_snd hev hd l),
        reassoc_of% hlq, lift_snd_assoc, Category.assoc]
    · rw [Category.assoc, hm'₁, comp_lift, comp_const] at hz'
      rw [ha₀]
      simpa only [lift_fst] using congrArg (· ≫ fst _ _) hz'
    · rw [← vertArrows.arrow_comp, ← hz'a, vertArrows.arrow_comp, hm'a, ← vertArrows.arrow_comp,
        Category.comp_id]
  · intro k
    refine (LastCoface.exists_add_or_base k).symm.imp_right fun hk => ?_
    subst hk
    obtain ⟨z, -, hz₁, hza⟩ := vertArrows.exists_lift (q := p) (f₀ := forget ≫ d)
      (f₁ := lastShiftEval p) (T := (Δ[0] : SSet.{u}))
      (SSet.const LastCoface.base) (lift (SSet.const a') (SSet.const LastCoface.base))
      (SSet.const ((forget ≫ d).app _ LastCoface.base))
      (by rw [const_comp, comp_const])
      (by
        rw [show lift (SSet.const a') (SSet.const LastCoface.base) =
            (SSet.const LastCoface.base : (Δ[0] : SSet.{u}) ⟶ _) ≫ lift (SSet.const a') (𝟙 _) by
          rw [comp_lift, comp_const, Category.comp_id],
          Category.assoc, ha', const_comp, comp_const])
      (by rw [const_comp, const_comp, comp_const, ← NatTrans.comp_app_apply, hd'])
    have hzs : z ≫ vertArrows.π₁ p (forget ≫ d) (lastShiftEval p) ≫ snd A' _ =
        SSet.const LastCoface.base := by rw [reassoc_of% hz₁, lift_snd]
    refine ⟨z.app _ (stdSimplex.obj₀Equiv.symm 0), ?_,
      vertArrows.isFibrewiseInitialOver_of_identity hev' hd' LastCoface.base ?_ z hzs hza⟩
    · rw [← NatTrans.comp_app_apply, hzs, const_app_vertex]
    · intro n σ w hw hwp
      exact exists_section_extension_of_contraction hp (whiskerRight_fst _ _)
        LastCoface.ι₀_contraction LastCoface.ι₁_contraction LastCoface.contraction_base σ w hw hwp
  · intro U hU
    obtain ⟨W, hW⟩ := hU
    exact exists_isColimitCocone_of_extends (toLastShiftSections p) hreal U W hW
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
    refine isInvertibleEdge_cylinderEdge_of_retract _ r s c ?_
    rw [NatTrans.comp_app_apply]
    exact hinv _

/-- **Descent along left adjoints**: over every vertex of the totalisation whose values have
initial arrows, stable under pushing, there is a strongly initial object of the coCartesian
sections over the augmented category under it, and its arrow is invertible. -/
theorem exists_isStronglyInitial_restrictToTotalization (hp : IsCoCartesianFibration p)
    (dv : (totalization p).obj _⦋0⦌) {d : nerve (AsSmall.{u} SimplexCategory) ⟶ X}
    (hdv : lift (SSet.const dv) (𝟙 _) ≫ sectionsEval p (AugDelta.inclusion ▷ Δ[0] ≫ fst _ _) = d)
    (hinitial : ∀ i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌,
      ∃ w : (vertArrows p (SSet.const (d.app _ i) : Δ[0] ⟶ X)
        (lift (𝟙 _) (SSet.const i) ≫ augmentedEval p)) _⦋0⦌, IsStronglyInitial w)
    (hpush : ∀ (i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌)
      (w : (Δ[0] : SSet.{u}) ⟶ vertArrows p (SSet.const (d.app _ i) : Δ[0] ⟶ X)
        (lift (𝟙 _) (SSet.const i) ≫ augmentedEval p)) (L : Δ[1] ⊗ (Δ[1] ⊗ Δ[0]) ⟶ X),
      IsStronglyInitial (w.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      endIncl 0 _ ≫ L = pushTarget d homotopy (SSet.const i : Δ[0] ⟶ _) →
      endIncl 1 _ ≫ L = pushSource (augmentedEval p) homotopy (w ≫ vertArrows.π₁ _ _ _)
        (SSet.const i) →
      (Δ[1] : SSet.{u}) ◁ endIncl 0 _ ≫ L = vertArrows.arrow w →
      L ≫ p = snd _ _ ≫ (Δ[1] : SSet.{u}) ◁ (SSet.const i : Δ[0] ⟶ _) ≫ homotopy ≫
        AugDelta.inclusion →
      ∀ w' : (Δ[0] : SSet.{u}) ⟶ vertArrows p
          (SSet.const ((forget ≫ d).app _ (add.app _ i)) : Δ[0] ⟶ X)
          (lift (𝟙 _) (SSet.const (add.app _ i)) ≫ lastShiftEval p),
        w' ≫ vertArrows.π₁ _ _ _ = (w ≫ vertArrows.π₁ _ _ _) ≫ toLastShiftSections p →
        vertArrows.arrow w' = (Δ[1] : SSet.{u}) ◁ endIncl 1 _ ≫ L →
          IsStronglyInitial (w'.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hreal : ∀ V : SimplicialObjectIn
        (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}),
      IsGSplit (toLastShiftSections p) V → HasPreservedRealization (toLastShiftSections p) V) :
    ∃ (e : (augmentedSections p).obj _⦋0⦌)
      (φ : Edge dv ((restrictToTotalization p).hom.app _ e)),
      IsStronglyInitial (underObjects.ofEdge φ) ∧ IsInvertibleEdge φ := by
  obtain ⟨hd, hdc⟩ :=
    lift_const_sectionsEval (F := AugDelta.inclusion.{u}) (whiskerRight_fst _ _) dv
  erw [hdv] at hd hdc
  obtain ⟨e, s, hs, hinv⟩ := exists_isInitialPairing_lastCoface hp hd hdc hinitial hpush hreal
  obtain ⟨φ, hφ, hφs⟩ := exists_isStronglyInitial_of_isInitialPairing
    (whiskerRight_fst AugDelta.inclusion.{u} (Δ[0] : SSet.{u})) (restrictToTotalization p).hom
    (coCartesianSectionsRestrict_sectionsEval _) dv hdv hs
  have : Quasicategory (coCartesianSections p
      (AugDelta.inclusion.{u} ▷ Δ[0] ≫ fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}) :=
    quasicategory_coCartesianSections_point p _
  refine ⟨e, φ, hφ, ?_⟩
  have h : (totalization p).obj.IsInvertibleEdge φ.edge := by
    have : Quasicategory X := quasicategory_of_innerFibration p
    have : Quasicategory (Δ[0] : SSet.{u}) := ⟨fun _ _ _ _ _ =>
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    refine isInvertibleEdge_coCartesianFamilies_of_forall φ
      (z := stdSimplex.obj₀Equiv.symm 0) (SSet.stdSimplex.objEquiv.injective
        (Subsingleton.elim _ _)) fun i => (congrArg X.IsInvertibleEdge ?_).mp (hinv i)
    refine (congrArg (fun f => cylinderEdge f i) hφs).symm.trans ?_
    rw [← SSet.yonedaEquiv.apply_symm_apply φ.edge]
    rfl
  exact (isInvertibleEdge_iff_isIso_class φ).2 ((isInvertibleEdge_iff_isIso_homMk φ).1 h)

end InfinityCat
