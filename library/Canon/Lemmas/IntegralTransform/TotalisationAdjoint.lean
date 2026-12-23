import Canon.Lemmas.InfinityCat.CoCartesianSectionsColimit
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.SectionsShift
import Canon.Lemmas.InfinityCat.ShiftRightAdjoint
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# The adjoint of the projection of a totalisation to its zeroth term

Let `p` be a coCartesian and Cartesian fibration over the simplex category satisfying
Beck–Chevalley along the bottom cofaces.  The projection of the coCartesian sections to the fibre
over `[0]` has a right adjoint, if the sections have and it preserves colimits of boundaries:
the value at `x` is, at `[0]`, the pullback along `d⁰` of the pushforward of `x` along `d¹`.
Restriction of sections to the shifted simplices is that projection up to equivalences, as
sections over the augmented simplex category are determined at the augmentation and as the
shifted augmented and plain simplices have the same sections.  Over the fibrewise opposite this
is the left adjoint `τ^*` of `τ_*` in the proof of Theorem 4.7 of Ben-Zvi, Francis and Nadler,
with monad the pullback along one coface of the pushforward along the other.

## Main results

* `InfinityCat.exists_arrow_totalisationEval`: the universal arrow and its value at `[0]`.
* `InfinityCat.exists_adjunction_totalisationEval`: the adjoint.
* `InfinityCat.exists_adjunction_totalisationEval_of_colimits`: the adjoint when the transports
  keep colimits of boundaries in the fibres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

/-- If arrows into `U T` from the values of `R ≫ U` are weakly universal, so are arrows into
`V T` from the values of `R ≫ V`, for fully faithful `U` and `V`. -/
theorem exists_weaklyUniversal_of_fullyFaithful {A B C D : Type*} [Category A] [Category B]
    [Category C] [Category D] (R : A ⥤ B) (U : B ⥤ C) (V : B ⥤ D) [U.Full] [U.Faithful]
    [V.Full] [V.Faithful] {T : B} {a : A} (ε : U.obj (R.obj a) ⟶ U.obj T)
    (hsurj : ∀ x (δ : U.obj (R.obj x) ⟶ U.obj T), ∃ f, U.map (R.map f) ≫ ε = δ)
    (hend : ∀ f : a ⟶ a, U.map (R.map f) ≫ ε = ε → IsIso f) :
    ∃ ε' : V.obj (R.obj a) ⟶ V.obj T,
      (∀ x (δ : V.obj (R.obj x) ⟶ V.obj T), ∃ f, V.map (R.map f) ≫ ε' = δ) ∧
        ∀ f : a ⟶ a, V.map (R.map f) ≫ ε' = ε' → IsIso f := by
  refine ⟨V.map (U.preimage ε), fun x δ => ?_, fun f hf => hend f ?_⟩
  · obtain ⟨f, hf⟩ := hsurj x (U.map (V.preimage δ))
    refine ⟨f, ?_⟩
    rw [← V.map_comp, show R.map f ≫ U.preimage ε = V.preimage δ from
      U.map_injective (by rw [U.map_comp, U.map_preimage, hf]), V.map_preimage]
  · rw [← V.map_comp] at hf
    conv_rhs => rw [← U.map_preimage ε, ← V.map_injective hf, U.map_comp, U.map_preimage]

/-- The map of an object of coCartesian sections at a vertex is the evaluation of the object. -/
theorem sectionMap_app_zero {P X S : SSet.{u}} {q : X ⟶ S} {g : P ⊗ Δ[0] ⟶ S}
    (T : (coCartesianSections q g : SSet.{u}) _⦋0⦌) (v : P _⦋0⦌) :
    (sectionMap T).app _ v = (coCartesianSectionsEval q g v).app _ T := by
  rw [sectionMap, sectionPrism, familyOf, MonoidalClosed.uncurry_natural_left]
  refine congrArg ((MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)).app _)
    (Prod.ext (InitialVertex.const_app_zero v T).symm ?_)
  change (SSet.yonedaEquiv.symm T).app _ _ = T
  rw [SSet.yonedaEquiv_symm_zero]
  exact InitialVertex.const_app_zero T _

variable {X : SSet.{u}} {p : X ⟶ nerve (AsSmall.{u} SimplexCategory)}

/-- Evaluation at `[0]` of coCartesian sections over the simplex category. -/
noncomputable def totalisationEval (p : X ⟶ nerve (AsSmall.{u} SimplexCategory)) :
    (coCartesianSections p (fst (nerve (AsSmall.{u} SimplexCategory)) Δ[0]) : SSet.{u}) ⟶
      fibre p (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)) :=
  Subcomplex.lift (coCartesianSectionsEval p (fst _ _) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)))
    (range_le_fibre p _ _ ((coCartesianSectionsEval_comp p _ _).trans (lift_fst _ _)))

/-- **The universal arrow of the projection of a totalisation**, and its value at `[0]`. -/
theorem exists_arrow_totalisationEval (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration (opFunctor.map p))
    (hBC : ∀ (e : (nerve (AsSmall.{u} SimplexCategory)) _⦋1⦌) (σ : Δ[1] ⊗ Δ[1] ⟶ X),
      σ ≫ p = SSet.yonedaEquiv.symm e ▷ Δ[1] ≫ nerveHomotopy AugDelta.coface →
      (∀ k : (Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (opFunctor.map p)
        (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ σ)))) →
      IsCoCartesianEdge p (SSet.yonedaEquiv (ι₁ ≫ σ)) →
      IsCoCartesianEdge p (SSet.yonedaEquiv (ι₀ ≫ σ)))
    (x : (fibre p (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)) : SSet.{u}) _⦋0⦌) :
    ∃ (a : (coCartesianSections p (fst (nerve (AsSmall.{u} SimplexCategory)) Δ[0]) :
        SSet.{u}) _⦋0⦌) (ε : Edge ((totalisationEval p).app _ a) x),
      (∃ u v : X _⦋1⦌, IsCoCartesianEdge p u ∧
        p.app _ u = ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.δ (1 : Fin 2))) ∧
        IsCoCartesianEdge (opFunctor.map p) (opObjEquiv.symm v) ∧
        p.app _ v = ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.δ (0 : Fin 2))) ∧
        X.δ 1 u = x.1 ∧ X.δ 1 v = ((totalisationEval p).app _ a).1 ∧ X.δ 0 u = X.δ 0 v) ∧
      (∀ y (δ : Edge ((totalisationEval p).app _ y) x), ∃ f : Edge y a,
        HomotopyCategory.homMk (f.map (totalisationEval p)).toTruncated ≫
          HomotopyCategory.homMk ε.toTruncated = HomotopyCategory.homMk δ.toTruncated) ∧
      ∀ f : Edge a a,
        HomotopyCategory.homMk (f.map (totalisationEval p)).toTruncated ≫
          HomotopyCategory.homMk ε.toTruncated = HomotopyCategory.homMk ε.toTruncated →
        IsIso (HomotopyCategory.homMk f.toTruncated) := by
  have := hp.1
  let j : nerve (AsSmall.{u} SimplexCategory) ⟶ nerve AugDelta.{u} :=
    nerveMap AugDelta.ofSimplex
  let jp : nerve AugDelta.{u} ⟶ nerve (AsSmall.{u} SimplexCategory) :=
    nerveMap AugDelta.toSimplex
  let gA : nerve AugDelta.{u} ⊗ Δ[0] ⟶ nerve (AsSmall.{u} SimplexCategory) :=
    jp ▷ Δ[0] ≫ fst _ _
  -- sections over the augmented simplices, shifted
  let R₁ := coCartesianSectionsRestrict p (fst (nerve (AsSmall.{u} SimplexCategory)) Δ[0]) jp
  let R₂ := coCartesianSectionsRestrict p gA j
  have hR₂ : IsEquivalence R₂ := by
    have h := isEquivalence_restrict_shift hp
    rwa [← whiskerRight_fst] at h
  have : Quasicategory (coCartesianSections p gA : SSet.{u}) :=
    quasicategory_coCartesianSections_point p _
  have : Quasicategory (coCartesianSections p (fst (nerve (AsSmall.{u} SimplexCategory)) Δ[0]) :
      SSet.{u}) :=
    quasicategory_coCartesianSections_point p _
  have : Quasicategory (coCartesianSections p (j ▷ Δ[0] ≫ gA) : SSet.{u}) :=
    quasicategory_coCartesianSections_point p _
  -- evaluation at the augmentation
  let τ : (Functor.const AugDelta.{u}).obj AugDelta.point ⟶ 𝟭 _ :=
    { app := fun y => AsSmall.up.map (WithInitial.starInitial.to (AsSmall.down.obj y))
      naturality := fun y z f => AsSmall.equiv.inverse.map_injective
        (WithInitial.starInitial.hom_ext _ _) }
  let v₀ : (nerve AugDelta.{u}) _⦋0⦌ := nerveEquiv.symm AugDelta.point
  have hc₀ : ι₀ ≫ nerveHomotopy τ = SSet.const v₀ := by
    refine (ι₀_nerveHomotopy τ).trans
      (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact ComposableArrows.ext (fun _ => rfl) fun i hi =>
      AsSmall.equiv.inverse.map_injective (WithInitial.starInitial.hom_ext _ _)
  have hc₁ : ι₁ ≫ nerveHomotopy τ = 𝟙 (nerve AugDelta.{u}) := ι₁_nerveHomotopy τ
  have hcv : lift (SSet.const v₀) (𝟙 Δ[1]) ≫ nerveHomotopy τ = SSet.const v₀ := by
    refine SSet.yonedaEquiv.injective ((component_nerveHomotopy τ AugDelta.point).trans ?_)
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact AsSmall.equiv.inverse.map_injective (WithInitial.starInitial.hom_ext _ _)
  let x₀ : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)
  have sq : IsPullback (fibre p x₀).ι (stdSimplex.isTerminalObj₀.from (fibre p x₀ : SSet.{u})) p
      (lift (SSet.const v₀) (𝟙 (Δ[0] : SSet.{u})) ≫ gA) := by
    have e : lift (SSet.const v₀) (𝟙 (Δ[0] : SSet.{u})) ≫ gA = SSet.const x₀ := by
      change lift (SSet.const v₀) (𝟙 _) ≫ jp ▷ Δ[0] ≫ fst _ _ = _
      rw [whiskerRight_fst, lift_fst_assoc, const_comp]
      rfl
    rw [e]
    exact ⟨⟨by rw [fibre_ι_comp, comp_const]⟩, ⟨Limits.PullbackCone.IsLimit.mk _
      (fun c => Subcomplex.lift c.fst (range_le_fibre p _ _ (by rw [c.condition, comp_const])))
      (fun c => Subcomplex.lift_ι _ _) (fun c => stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun c m h₁ _ => by rw [← cancel_mono (fibre p x₀).ι, Subcomplex.lift_ι]; exact h₁)⟩⟩
  obtain ⟨E, -, hEι, hE⟩ := hp.exists_evaluation_trivialFibration_of_contraction hc₀ hc₁ hcv sq
  have hEb : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι E :=
    fun n => hE _ (inferInstanceAs (Mono _))
  have hEe : IsEquivalence E := isEquivalence_of_trivialFibration E hEb
  have hev : R₁ ≫ E = totalisationEval p := by
    rw [← cancel_mono (fibre p x₀).ι, Category.assoc, hEι, totalisationEval, Subcomplex.lift_ι,
      comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left]
    ext d s
    rfl
  obtain ⟨s, -, hs, -⟩ := exists_section_homotopy_over E hEb
  let T : (coCartesianSections p gA : SSet.{u}) _⦋0⦌ := s.app _ x
  have hT : E.app _ T = x := ConcreteCategory.congr_hom (NatTrans.congr_app hs _) x
  -- the universal arrow
  have : Quasicategory (coCartesianSections p
      ((j ≫ jp) ▷ Δ[0] ≫ fst (nerve (AsSmall.{u} SimplexCategory)) Δ[0]) : SSet.{u}) :=
    quasicategory_coCartesianSections_point p _
  obtain ⟨a, ε, ⟨b, hbq, hb₀, hb₁, hbe⟩, hsurj, hend⟩ :=
    exists_arrow_coCartesianSectionsRestrict (nerveHomotopy AugDelta.coface)
      (ι₀_nerveHomotopy AugDelta.coface) (w := j ≫ jp) (ι₁_nerveHomotopy AugDelta.coface)
      (𝟙 _) hp hp' (g := fst _ Δ[0]) (Category.comp_id _).symm
      (by simpa only [Category.comp_id] using hBC) (R₂.app _ T)
  let FR := mapHomotopyCategory ((truncation 2).map R₁)
  let FU := mapHomotopyCategory ((truncation 2).map R₂)
  let FV := mapHomotopyCategory ((truncation 2).map E)
  have : FU.IsEquivalence := isEquivalence_hoFunctor_map hR₂
  have : FV.IsEquivalence := isEquivalence_hoFunctor_map hEe
  obtain ⟨η, hηsurj, hηend⟩ := exists_weaklyUniversal_of_fullyFaithful FR FU FV
    (T := HomotopyCategory.mk T) (a := HomotopyCategory.mk a)
    (HomotopyCategory.homMk ε.toTruncated)
    (fun y δ => by
      obtain ⟨δ', rfl⟩ := TwoCells.exists_homMk_eq (E := (coCartesianSections p _ : SSet.{u}))
        (x := R₂.app _ (R₁.app _ y.as.as)) (y := R₂.app _ T) δ
      obtain ⟨f, hf⟩ := hsurj _ δ'
      exact ⟨HomotopyCategory.homMk f.toTruncated, (TwoCells.nonempty_compStruct_iff _ _ _).1 hf⟩)
    (fun f hf => by
      obtain ⟨f', rfl⟩ := TwoCells.exists_homMk_eq f
      exact (isInvertibleEdge_iff_isIso_homMk f').1
        (hend f' ((TwoCells.nonempty_compStruct_iff _ _ _).2 hf)))
  obtain ⟨η', hη'⟩ := TwoCells.exists_homMk_eq η
  rw [← hev]
  clear_value T
  subst hT
  refine ⟨a, η', ?_, ?_⟩
  · refine ⟨(sectionMap T).app _
        (ComposableArrows.mk₁ (τ.app (AugDelta.ofSimplex.obj (AsSmall.up.obj ⦋0⦌)))),
      SSet.yonedaEquiv (lift (SSet.const x₀) (𝟙 Δ[1]) ≫ b),
      isCoCartesianEdge_sectionMap T _, ?_, hbe x₀, ?_, ?_, ?_, ?_⟩
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (sectionMap_comp (M := jp) (whiskerRight_fst _ _) T) (op ⦋1⦌)) _).trans ?_
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine AsSmall.equiv.inverse.map_injective ?_
      apply SimplexCategory.Hom.ext
      ext i
      fin_cases i
      rfl
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hbq, Category.comp_id,
        component_nerveHomotopy]
      refine congrArg ComposableArrows.mk₁ (AsSmall.equiv.inverse.map_injective ?_)
      apply SimplexCategory.Hom.ext
      ext i
      fin_cases i
      rfl
    · refine (δ_naturality_apply (sectionMap T) (1 : Fin 2) _).symm.trans ?_
      refine (sectionMap_app_zero T _).trans ?_
      refine Eq.trans ?_
        (ConcreteCategory.congr_hom (NatTrans.congr_app hEι (op ⦋0⦌)) T).symm
      exact congrArg (fun v => (coCartesianSectionsEval p gA v).app _ T)
        (ComposableArrows.ext₀ rfl)
    · rw [δ_yonedaEquiv_eq_app, hev, show ((totalisationEval p).app _ a).1 =
        (coCartesianSectionsEval p (fst _ Δ[0]) x₀).app _ a from rfl, ← sectionMap_app_zero, ← hb₀]
      refine congrArg (b.app _) (Prod.ext ?_ ?_)
      · exact InitialVertex.const_app_zero x₀
          (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
      · exact SSet.stdSimplex.ext _ _ fun _ => rfl
    · rw [δ_yonedaEquiv_eq_app]
      refine (δ_naturality_apply (sectionMap T) (0 : Fin 2) _).symm.trans ?_
      refine Eq.trans ?_ ((congrArg (fun φ : nerve (AsSmall.{u} SimplexCategory) ⟶ X =>
        φ.app _ x₀) (hb₁.trans (sectionMap_restrict j T))).symm.trans ?_)
      · exact congrArg ((sectionMap T).app _) (ComposableArrows.ext₀ rfl)
      · refine congrArg (b.app _) (Prod.ext ?_ ?_)
        · exact (InitialVertex.const_app_zero x₀
            (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)).symm
        · exact SSet.stdSimplex.ext _ _ fun _ => rfl
  · refine ⟨fun y δ => ?_, fun f hf => ?_⟩
    · obtain ⟨f, hf⟩ := hηsurj (HomotopyCategory.mk y) (HomotopyCategory.homMk δ.toTruncated)
      obtain ⟨f', rfl⟩ := TwoCells.exists_homMk_eq f
      exact ⟨f', (congrArg (_ ≫ ·) hη').trans hf⟩
    · exact hηend _ ((congrArg (_ ≫ ·) hη'.symm).trans (hf.trans hη'))

/-- The totalisation, as a quasicategory. -/
noncomputable abbrev totalisationQCat (p : X ⟶ nerve (AsSmall.{u} SimplexCategory))
    [InnerFibration p] : SSet.QCat.{u} :=
  ⟨_, quasicategory_coCartesianSections_point p
    (fst (nerve (AsSmall.{u} SimplexCategory)) Δ[0])⟩

/-- **The projection of a totalisation to its zeroth term has a right adjoint** under
Beck–Chevalley, if the totalisation has and the projection preserves colimits of boundaries. -/
theorem exists_adjunction_totalisationEval [InnerFibration p] (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration (opFunctor.map p))
    (hBC : ∀ (e : (nerve (AsSmall.{u} SimplexCategory)) _⦋1⦌) (σ : Δ[1] ⊗ Δ[1] ⟶ X),
      σ ≫ p = SSet.yonedaEquiv.symm e ▷ Δ[1] ≫ nerveHomotopy AugDelta.coface →
      (∀ k : (Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (opFunctor.map p)
        (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ σ)))) →
      IsCoCartesianEdge p (SSet.yonedaEquiv (ι₁ ≫ σ)) →
      IsCoCartesianEdge p (SSet.yonedaEquiv (ι₀ ≫ σ)))
    (hC : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) (totalisationQCat p).obj)
    (hF : ∀ n : ℕ, PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{u}) (totalisationEval p)) :
    ∃ R : fibreQCat p (AsSmall.up.obj ⦋0⦌) ⟶ totalisationQCat p, Nonempty (Adjunction
      (C := totalisationQCat p) (ObjectProperty.homMk (totalisationEval p)) R) := by
  have : Quasicategory (totalisationQCat p).obj := (totalisationQCat p).property
  have : Quasicategory (fibreQCat p (AsSmall.up.obj ⦋0⦌)).obj :=
    (fibreQCat p (AsSmall.up.obj ⦋0⦌)).property
  refine exists_adjunction_of_homMk (C := totalisationQCat p)
    (D := fibreQCat p (AsSmall.up.obj ⦋0⦌)) (ObjectProperty.homMk (totalisationEval p)) hC hF fun x => ?_
  obtain ⟨a, ε, -, hsurj, hend⟩ := exists_arrow_totalisationEval hp hp' hBC x
  exact ⟨a, ε, hsurj, hend⟩

open relativeCones in
/-- **The projection of a totalisation to its zeroth term has a right adjoint** under
Beck–Chevalley, if the fibres have colimits of boundaries and the transports keep them: the
totalisation then has them and the projection preserves them. -/
theorem exists_adjunction_totalisationEval_of_colimits [InnerFibration p]
    (hp : IsCoCartesianFibration p) (hp' : IsCoCartesianFibration (opFunctor.map p))
    (hBC : ∀ (e : (nerve (AsSmall.{u} SimplexCategory)) _⦋1⦌) (σ : Δ[1] ⊗ Δ[1] ⟶ X),
      σ ≫ p = SSet.yonedaEquiv.symm e ▷ Δ[1] ≫ nerveHomotopy AugDelta.coface →
      (∀ k : (Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (opFunctor.map p)
        (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ σ)))) →
      IsCoCartesianEdge p (SSet.yonedaEquiv (ι₁ ≫ σ)) →
      IsCoCartesianEdge p (SSet.yonedaEquiv (ι₀ ≫ σ)))
    (hT : ∀ (n : ℕ) (c : Δ[1] ⟶ relativeCones p (∂Δ[n + 1] : SSet.{u})), IsCoCartesianPath c →
      IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hw : ∀ (n : ℕ) (w : (relativeDiagrams p (∂Δ[n + 1] : SSet.{u})) _⦋0⦌),
      ∃ z, (toDiagrams p _).app _ z = w ∧ IsColimitInFibre z) :
    ∃ R : fibreQCat p (AsSmall.up.obj ⦋0⦌) ⟶ totalisationQCat p, Nonempty (Adjunction
      (C := totalisationQCat p) (ObjectProperty.homMk (totalisationEval p)) R) :=
  have h := fun n => coCartesianSections_colimits (M := 𝟙 _) (g := fst _ Δ[0]) hp
    (Category.comp_id _).symm (hT n) (hw n)
  exists_adjunction_totalisationEval hp hp' hBC (fun n => (h n).1)
    fun n => (h n).2 (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)) (totalisationEval p)
      (Subcomplex.lift_ι _ _)

end InfinityCat
