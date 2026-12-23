import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Finish
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.LeftModuleFamily.StepArrows
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations

/-!
# The ends of the edges that forget a set form a trivial fibration

For a module `(s, r)` over a symmetric monoidal infinity-category the pairs of edges of
`InfinityCat.StepArrows` go to their two ends by an isofibration over `N(Δᵒᵖ)` between
coCartesian fibrations, which preserves coCartesian edges and is, on every fibre, the splitting of
a fibre of the module.  So it is a trivial fibration: in particular coCartesian edges of pairs are
detected at the ends.

## Main results

* `InfinityCat.StepArrows.isIsofibration_toPair`
* `InfinityCat.StepArrows.isEquivalence_fibreMap`
* `InfinityCat.StepArrows.rlp_toPair`
* `InfinityCat.StepArrows.isCoCartesianEdge_of_toPair`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A trivial fibration restricts to one of the fibres. -/
theorem rlp_fibreMap_of_rlp {X Y S : SSet.{u}} {φ : X ⟶ Y} {qY : Y ⟶ S} {qX : X ⟶ S}
    (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ) (h : φ ≫ qY = qX) (v : S _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (fibreMap φ h v) := by
  intro A B i hi
  have := hφ i hi
  refine ⟨fun {a b} sq => ?_⟩
  have hw : (a ≫ (fibre qX v).ι) ≫ φ = i ≫ b ≫ (fibre qY v).ι := by
    rw [← sq.w_assoc, fibreMap, Category.assoc, Subcomplex.lift_ι]
  have sq' : CommSq (a ≫ (fibre qX v).ι) i φ (b ≫ (fibre qY v).ι) := ⟨hw⟩
  have hl : sq'.lift ≫ qX = SSet.const v :=
    (congrArg (sq'.lift ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ qY) sq'.fac_right).trans ((Category.assoc _ _ _).trans
        ((congrArg (b ≫ ·) (fibre_ι_comp qY v)).trans (comp_const _ _)))))
  refine ⟨⟨⟨Subcomplex.lift sq'.lift (range_le_fibre qX v _ hl), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fibre qX v).ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
  · rw [← cancel_mono (fibre qY v).ι, Category.assoc, fibreMap, Subcomplex.lift_ι,
      ← Category.assoc, Subcomplex.lift_ι, sq'.fac_right]

/-- An isofibration that is an equivalence is a trivial fibration. -/
theorem rlp_monomorphisms_of_isIsofibration {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsIsofibration F)
    (h : IsEquivalence F) : (MorphismProperty.monomorphisms SSet.{u}).rlp F := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a τ} sq => ?_⟩
  have := hF.2.2.1
  obtain ⟨σ, hσ, hστ⟩ := h.exists_lift_boundary (fun x e he ⟨I⟩ => by
    obtain ⟨x', e', -, he'⟩ := hF.2.2.2 x _ (Edge.mk e he rfl) ⟨I.ofEq rfl⟩
    exact ⟨e'.edge, e'.src_eq, he'⟩) a τ sq.w
  exact ⟨⟨⟨σ, hσ, hστ⟩⟩⟩

/-- Maps into a product are naturally equivalent if their components are. -/
theorem AreNaturallyEquivalent.of_fst_snd {K X Y : SSet.{u}} {f g : K ⟶ X ⊗ Y}
    (h₁ : AreNaturallyEquivalent (f ≫ fst _ _) (g ≫ fst _ _))
    (h₂ : AreNaturallyEquivalent (f ≫ snd _ _) (g ≫ snd _ _)) : AreNaturallyEquivalent f g := by
  have h := h₁.prod_lift h₂
  rwa [lift_comp_fst_snd, lift_comp_fst_snd] at h

namespace StepArrows

variable {V M : SSet.{u}} {q : V ⟶ nerve FinPtd.{u}} {s : M ⟶ nerve (MarkedFin.{u} Unit)}
  {r : M ⟶ V} (hcomp : r ≫ q = s ≫ nerveMap MarkedFin.collapse) (n : ℕ)

/-- The sides that the edge of `q` is to have: the image of the start of the edge of the module
and an object over `{1, …, n}`. -/
noncomputable def keepSides :
    (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}) ⊗
        TransformationArrows s (MarkedFin.forgetSet.{u} n) ⟶ arrowBoundary q :=
  pullback.lift
    (lift (snd _ _ ≫ forgetSetStart hcomp n ≫ pullback.fst _ _) (fst _ _ ≫ Subcomplex.ι _))
    (snd _ _ ≫ TransformationArrows.toBase s _ ≫ transformationArrow (MarkedFin.keepSet n))
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, tensorHom_fst, lift_fst, lift_fst_assoc, pullback.condition,
          transformationArrow_arrowEnd_zero]
        congr 1
        rw [← Category.assoc, forgetSetStart, pullback.lift_snd]
      · simp only [Category.assoc, tensorHom_snd, lift_snd, lift_snd_assoc,
          transformationArrow_arrowEnd_one]
        refine ((congrArg (fst _ _ ≫ ·) (fibre_ι_comp q _)).trans (comp_const _ _)).trans ?_
        exact ((congrArg (fun g => snd _ _ ≫ TransformationArrows.toBase s
          (MarkedFin.forgetSet.{u} n) ≫ g) (MarkedFin.nerveMap_withSteps_collapse n)).trans
            ((congrArg _ (comp_const _ _)).trans (comp_const _ _))).symm)

/-- The pairs of edges are a pullback of the coCartesian arrows of `q` over their sides. -/
theorem isPullback_keepSides :
    IsPullback (keepArrow hcomp n ≫ pullback.fst _ _)
      (lift (coefficient hcomp n) (forgetArrow hcomp n))
      ((coCartesianArrows q).ι ≫ arrowSides q) (keepSides hcomp n) := by
  let F := nerveMap (MarkedFin.stepsOver.{u} n ⋙ MarkedFin.collapse)
  -- the three components of the sides of an arrow, of the prescribed sides and of a pair
  have hS₀ : arrowSides q ≫ pullback.fst _ _ ≫ fst V V = arrowEnd V 0 := by
    rw [arrowSides, pullback.lift_fst_assoc, lift_fst]
  have hS₁ : arrowSides q ≫ pullback.fst _ _ ≫ snd V V = arrowEnd V 1 := by
    rw [arrowSides, pullback.lift_fst_assoc, lift_snd]
  have hS₂ : arrowSides q ≫ pullback.snd _ _ = (ihom (Δ[1] : SSet.{u})).map q := by
    rw [arrowSides, pullback.lift_snd]
  have hK₀ : keepSides hcomp n ≫ pullback.fst _ _ ≫ fst V V =
      snd _ _ ≫ forgetSetStart hcomp n ≫ pullback.fst q F := by
    rw [keepSides, pullback.lift_fst_assoc, lift_fst]
  have hK₁ : keepSides hcomp n ≫ pullback.fst _ _ ≫ snd V V = fst _ _ ≫ Subcomplex.ι _ := by
    rw [keepSides, pullback.lift_fst_assoc, lift_snd]
  have hK₂ : keepSides hcomp n ≫ pullback.snd _ _ = snd _ _ ≫
      TransformationArrows.toBase s _ ≫ transformationArrow (MarkedFin.keepSet n) := by
    rw [keepSides, pullback.lift_snd]
  have hW₂ : keepArrow hcomp n ≫ TransformationArrows.arrow q _ ≫
      (ihom (Δ[1] : SSet.{u})).map q = forgetArrow hcomp n ≫
        TransformationArrows.toBase s _ ≫ transformationArrow (MarkedFin.keepSet n) := by
    rw [TransformationArrows.arrow_comp, reassoc_of% keepArrow_toBase, toBase, Category.assoc]
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c => pullback.lift (c.snd ≫ snd _ _)
      (pullback.lift c.fst (c.snd ≫ snd _ _ ≫ TransformationArrows.toBase s _) ?_) ?_)
    (fun c => ?_) (fun c => ?_) fun c m h₁ h₂ => ?_⟩⟩
  · have hA : (keepArrow hcomp n ≫ pullback.fst _ _) ≫ (coCartesianArrows q).ι ≫ arrowSides q =
        (keepArrow hcomp n ≫ TransformationArrows.arrow q _) ≫ arrowSides q := by
      simp only [TransformationArrows.arrow, Category.assoc]
    rw [hA]
    refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
    · simp only [Category.assoc]
      rw [hS₀, hK₀,
        lift_snd_assoc, keepArrow_start, forgetSetStart, pullback.lift_fst]
    · simp only [Category.assoc]
      rw [hS₁, hK₁,
        lift_fst_assoc, coefficient_ι]
    · simp only [Category.assoc]
      rw [hS₂, hK₂, lift_snd_assoc]
      exact hW₂
  · have h := c.condition =≫ pullback.snd _ _
    simp only [Category.assoc, hS₂, hK₂] at h
    simpa using h
  · refine pullback.hom_ext ?_ ?_
    · have h := (c.condition =≫ pullback.fst _ _) =≫ fst _ _
      simp only [Category.assoc, hS₀, hK₀] at h
      simp only [TransformationArrows.start, TransformationArrows.arrow, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc]
      exact h.symm
    · simp only [forgetSetStart, TransformationArrows.start, TransformationArrows.toBase,
        Category.assoc, pullback.lift_snd]
  · rw [keepArrow, pullback.lift_snd_assoc, pullback.lift_fst]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [← cancel_mono (fibre q (nerveEquiv.symm (FinPtd.of.{u} n))).ι]
      have h := (c.condition =≫ pullback.fst _ _) =≫ snd _ _
      simp only [Category.assoc, hS₁, hK₁] at h
      simp only [Category.assoc, lift_fst_assoc, coefficient_ι, keepArrow,
        TransformationArrows.arrow, pullback.lift_snd_assoc, pullback.lift_fst_assoc]
      exact h
    · rw [Category.assoc, lift_snd, forgetArrow, pullback.lift_fst]
  · have e₁ := h₂ =≫ snd _ _
    simp only [Category.assoc, lift_snd] at e₁
    refine pullback.hom_ext ?_ (pullback.hom_ext ?_ ?_)
    · rw [pullback.lift_fst]
      exact e₁
    · rw [pullback.lift_snd, pullback.lift_fst]
      exact (Category.assoc _ _ _).trans h₁
    · rw [pullback.lift_snd, pullback.lift_snd, Category.assoc, ← reassoc_of% e₁]
      exact congrArg (m ≫ ·) (keepArrow_toBase hcomp n)

/-- The two ends are inner fibred. -/
theorem innerFibration_toPair (hq : IsCoCartesianFibration q) (hs : IsCoCartesianFibration s) :
    InnerFibration (toPair hcomp n) := by
  have := hq.1
  have := innerFibration_coCartesianSides q
  have := TransformationArrows.innerFibration_finish (α := MarkedFin.forgetSet.{u} n) hs
  have h := innerFibration_tensorHom
    (𝟙 (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}))
    (TransformationArrows.finish s (MarkedFin.forgetSet.{u} n))
  rw [show toPair hcomp n = lift (coefficient hcomp n) (forgetArrow hcomp n) ≫
      (𝟙 _ ⊗ₘ TransformationArrows.finish s (MarkedFin.forgetSet.{u} n)) by
    rw [toPair, lift_map, Category.comp_id]]
  exact ⟨innerFibrations.comp_mem _ _
    (MorphismProperty.of_isPullback (isPullback_keepSides hcomp n)
      (innerFibration_coCartesianSides q).mem) h.mem⟩

/-- **The ends form an isofibration.** -/
theorem isIsofibration_toPair (hq : IsCoCartesianFibration q) (hs : IsCoCartesianFibration s) :
    IsIsofibration (toPair hcomp n) := by
  have := hq.1
  have := hs.1
  have hW := isCoCartesianFibration_toBase hcomp n hq hs
  have := hW.1
  have hQ : Quasicategory (StepArrows hcomp n) :=
    quasicategory_of_innerFibration (toBase hcomp n)
  have hP := isCoCartesianFibration_pairBase (q := q) n hs
  have := hP.1
  refine ⟨hQ, quasicategory_of_innerFibration (pairBase q s n), innerFibration_toPair hcomp n hq hs,
    fun w y f ⟨I⟩ => ?_⟩
  let fV := f.map (fst _ _)
  let fT := f.map (snd _ _)
  have hF : IsIsofibration (TransformationArrows.finish s (MarkedFin.forgetSet.{u} n)) :=
    coCartesianArrowsOver.isIsofibration_of_isPullback
      (g := transformationArrow (MarkedFin.forgetSet.{u} n)) hs
      ((transformationArrow_arrowEnd_one (MarkedFin.forgetSet.{u} n)).symm ▸
        IsPullback.of_hasPullback s (nerveMap (MarkedFin.stepsOver.{u} 0)))
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  obtain ⟨x', ε, ⟨J⟩, hε⟩ := hF.2.2.2 ((forgetArrow hcomp n).app _ w) _ fT ⟨I.map _⟩
  let β := (keepSides hcomp n).app _ ((fV.edge, ε.edge) :
    ((fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}) ⊗
      TransformationArrows s (MarkedFin.forgetSet.{u} n) : SSet.{u}) _⦋1⦌)
  let a₀ := (keepArrow hcomp n ≫ pullback.fst _ _).app _ w
  have sq := isPullback_keepSides hcomp n
  have hw : (arrowBoundary q).δ 1 β = ((coCartesianArrows q).ι ≫ arrowSides q).app _ a₀ := by
    refine (δ_naturality_apply (keepSides hcomp n) 1 _).symm.trans
      (Eq.trans ?_ (congrArg (fun φ : StepArrows hcomp n ⟶ _ => φ.app _ w) sq.w).symm)
    exact congrArg ((keepSides hcomp n).app _) (Prod.ext fV.src_eq ε.src_eq)
  obtain ⟨l, hl₀, hl⟩ := exists_lift_coCartesianSides q (SSet.const a₀ : Δ[0] ⟶ _)
    (fst Δ[1] Δ[0] ≫ SSet.yonedaEquiv.symm β) (by
      rw [lift_fst_assoc, SSet.const_comp, SSet.const_comp, yonedaEquiv_symm_app_zero, hw])
    (fun k => by
      have hb : ∀ {Z : SSet.{u}} (g : arrowBoundary q ⟶ Z), SSet.yonedaEquiv
          (lift (𝟙 Δ[1]) (SSet.const k) ≫ (fst Δ[1] Δ[0] ≫ SSet.yonedaEquiv.symm β) ≫ g) =
            g.app _ β := fun g => by
        rw [Category.assoc, lift_fst_assoc, Category.id_comp, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
      rw [hb, hb]
      refine ⟨?_, ?_⟩
      · have e : (pullback.fst (q ⊗ₘ q) (lift (arrowEnd _ 0) (arrowEnd _ 1)) ≫ fst V V).app _ β =
            (forgetSetStart hcomp n ≫ pullback.fst _ _).app _ ε.edge :=
          congrArg (fun φ : (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}) ⊗
            TransformationArrows s (MarkedFin.forgetSet.{u} n) ⟶ V =>
              φ.app _ (fV.edge, ε.edge))
            (show keepSides hcomp n ≫ pullback.fst _ _ ≫ fst _ _ =
              snd _ _ ≫ forgetSetStart hcomp n ≫ pullback.fst _ _ by
              rw [keepSides, pullback.lift_fst_assoc, lift_fst])
        rw [e]
        exact isCoCartesianEdge_of_isInvertibleEdge hq.1
          (ε.map (forgetSetStart hcomp n ≫ pullback.fst _ _)) ⟨(J.map _).ofEq rfl⟩
      · have e : (pullback.fst (q ⊗ₘ q) (lift (arrowEnd _ 0) (arrowEnd _ 1)) ≫ snd V V).app _ β =
            fV.edge.1 :=
          congrArg (fun φ : (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}) ⊗
            TransformationArrows s (MarkedFin.forgetSet.{u} n) ⟶ V =>
              φ.app _ (fV.edge, ε.edge))
            (show keepSides hcomp n ≫ pullback.fst _ _ ≫ snd _ _ = fst _ _ ≫ Subcomplex.ι _ by
              rw [keepSides, pullback.lift_fst_assoc, lift_snd])
        rw [e]
        exact isCoCartesianEdge_of_isInvertibleEdge hq.1 (fV.map (Subcomplex.ι _))
          ⟨((I.map _).map _).ofEq rfl⟩)
  let a := SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ l)
  obtain ⟨e, he₁, he₂⟩ := exists_app_of_isPullback sq a (fV.edge, ε.edge) (by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hl, lift_fst_assoc, Category.id_comp,
      Equiv.apply_symm_apply])
  have hsrc : (StepArrows hcomp n).δ 1 e = w := by
    refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, he₁]
      refine Eq.trans ?_ (const_app_zero a₀ (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
      rw [← hl₀, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      change SSet.yonedaEquiv _ = _
      rw [SSet.yonedaEquiv_comp]
      refine congrArg (l.app _) (Prod.ext ?_ ?_)
      all_goals (ext i; fin_cases i; rfl)
    · rw [δ_naturality_apply, he₂]
      exact Prod.ext fV.src_eq ε.src_eq
  have hfA : (forgetArrow hcomp n).app _ e = ε.edge := congrArg Prod.snd he₂
  let E : Edge w ((StepArrows hcomp n).δ 0 e) := Edge.mk e hsrc rfl
  have hcoC : IsCoCartesianEdge (toBase hcomp n) E.edge := by
    rw [isCoCartesianEdge_toBase_iff hcomp n hq hs]
    refine (congrArg (IsCoCartesianEdge s) ?_).mpr (isCoCartesianEdge_of_isInvertibleEdge hs.1
      (ε.map (TransformationArrows.arrow s _ ≫ arrowEnd M 0)) ⟨(J.map _).ofEq rfl⟩)
    exact congrArg ((TransformationArrows.arrow s _ ≫ arrowEnd M 0).app _) hfA
  obtain ⟨K⟩ : (StepArrows hcomp n).IsInvertibleEdge E.edge :=
    hcoC.isInvertibleEdge_of_base hW.1 E ⟨(J.map (TransformationArrows.toBase s _)).ofEq
      (congrArg ((TransformationArrows.toBase s _).app _) hfA).symm⟩
  refine ⟨_, E, ⟨K.ofEq rfl⟩, Prod.ext ?_ ?_⟩
  · exact (congrArg Prod.fst he₂ :)
  · exact (congrArg ((TransformationArrows.finish s _).app _) hfA).trans hε

/-- A fibre of a product with a base change is the product with the fibre of the map. -/
theorem exists_iso_fibre_pair {M A B : SSet.{u}} (F : SSet.{u}) (s : M ⟶ A) (g : B ⟶ A)
    (c : B _⦋0⦌) (d : A _⦋0⦌) (hd : g.app _ c = d) :
    ∃ J : (fibre (snd F (pullback s g) ≫ pullback.snd s g) c : SSet.{u}) ⟶
        F ⊗ (fibre s d : SSet.{u}),
      IsIso J ∧ J ≫ fst _ _ = Subcomplex.ι _ ≫ fst _ _ ∧
        J ≫ snd _ _ ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ snd _ _ ≫ pullback.fst _ _ := by
  let b := snd F (pullback s g) ≫ pullback.snd s g
  have h₁ : ((fibre b c).ι ≫ snd _ _ ≫ pullback.fst s g) ≫ s = SSet.const d := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (snd _ _),
      ← Category.assoc (Subcomplex.ι _), fibre_ι_comp, const_comp, hd]
  have h₂ : (snd F (fibre s d : SSet.{u}) ≫ (fibre s d).ι) ≫ s = SSet.const c ≫ g := by
    rw [Category.assoc, fibre_ι_comp, comp_const, const_comp, hd]
  have h₃ : lift (fst _ _) (pullback.lift _ (SSet.const c) h₂) ≫ b = SSet.const c := by
    rw [lift_snd_assoc, pullback.lift_snd]
  refine ⟨lift (Subcomplex.ι _ ≫ fst _ _) (Subcomplex.lift _ (range_le_fibre s d _ h₁)),
    ⟨Subcomplex.lift _ (range_le_fibre b c _ h₃), ?_, ?_⟩, lift_fst _ _, ?_⟩
  · rw [← cancel_mono (fibre b c).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, lift_fst, lift_fst]
    · simp only [Category.assoc, lift_snd_assoc, pullback.lift_fst, Subcomplex.lift_ι]
    · simp only [Category.assoc, lift_snd_assoc, pullback.lift_snd]
      exact (comp_const _ _).trans (fibre_ι_comp b c).symm
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← Category.assoc, Subcomplex.lift_ι, lift_fst,
        Category.id_comp]
    · rw [← cancel_mono (fibre s d).ι, Category.assoc, Category.assoc, lift_snd_assoc,
        Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, lift_snd_assoc, pullback.lift_fst,
        Category.id_comp]
  · rw [lift_snd_assoc, Subcomplex.lift_ι]

/-- **On a fibre, the two ends split off the steps.** -/
theorem isEquivalence_fibreMap (hmod : IsCommutativeModule q s r) (X : (DeltaN.{u} 1)ᵒᵖ) :
    IsEquivalence
      (fibreMap (toPair hcomp n) (toPair_comp hcomp n) (nerveEquiv.symm X)) := by
  have hc : IsCoCartesianFibration q := hmod.isSymmetricMonoidal.isCoCartesianFibration
  have hs : IsCoCartesianFibration s := hmod.isCoCartesianFibration
  have : InnerFibration q := hc.1
  have : InnerFibration s := hs.1
  let k := (MarkedFin.cut.obj X).card
  let c : (nerve (DeltaN.{u} 1)ᵒᵖ) _⦋0⦌ := nerveEquiv.symm X
  let d : (nerve (MarkedFin.{u} Unit)) _⦋0⦌ := nerveEquiv.symm (MarkedFin.of (n + k))
  let d₁ : (nerve (MarkedFin.{u} Unit)) _⦋0⦌ := nerveEquiv.symm (MarkedFin.of (0 + k))
  have hd : (nerveMap (MarkedFin.stepsOver.{u} n)).app _ c = d :=
    ComposableArrows.ext₀ rfl
  have hd₀ : (nerveMap (MarkedFin.stepsOver.{u} 0)).app _ c = d₁ := ComposableArrows.ext₀ rfl
  obtain ⟨P, hP⟩ := hc.exists_isAssociatedFunctor
    (nerve.edgeMk (MarkedPos.fstPart n k : FinPtd.of.{u} (n + k) ⟶ FinPtd.of n))
  obtain ⟨T, hT⟩ := hs.exists_isAssociatedFunctor
    (nerve.edgeMk (MarkedFin.forgetFirst.{u} n k))
  have hW := (isCoCartesianFibration_toBase hcomp n hc hs).1
  have hP' := (isCoCartesianFibration_pairBase (q := q) n hs).1
  have hTA := (TransformationArrows.isCoCartesianFibration_toBase
    (α := MarkedFin.forgetSet.{u} n) hs).1
  have := quasicategory_fibre (toBase hcomp n) c
  have := quasicategory_fibre (pairBase q s n) c
  have := quasicategory_fibre (TransformationArrows.toBase s (MarkedFin.forgetSet.{u} n)) c
  have := quasicategory_fibre s d
  have := quasicategory_fibre q (nerveEquiv.symm (FinPtd.of.{u} n))
  have := quasicategory_fibre q (nerveEquiv.symm (FinPtd.of.{u} (n + k)))
  have := quasicategory_fibre s d₁
  have : Quasicategory ((fibre (S := NFin.{u}) q (NFin.pt n) : SSet.{u}) ⊗
      (fibre (S := NMarked.{u} Unit) s (NMarked.pt (0 + k)) : SSet.{u})) :=
    quasicategory_tensorObj (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u})
      (fibre s d₁ : SSet.{u})
  have : Quasicategory ((fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}) ⊗
      (fibre s d₁ : SSet.{u})) := quasicategory_tensorObj _ _
  let S := fibreMap (forgetArrow hcomp n) (q := TransformationArrows.toBase s _)
      (p := toBase hcomp n) rfl c ≫ TransformationArrows.fibreStart c d hd
  have hS : IsEquivalence S :=
    (isEquivalence_of_trivialFibration _ fun _ => rlp_fibreMap_of_rlp (qX := toBase hcomp n)
      (rlp_forgetArrow hcomp n hc) rfl c _ (MorphismProperty.monomorphisms.infer_property _)).comp
      (isEquivalence_of_trivialFibration _ fun _ => TransformationArrows.rlp_fibreStart hs c d hd _
        (MorphismProperty.monomorphisms.infer_property _))
  have hSι : S ≫ (fibre s d).ι = (fibre (toBase hcomp n) c).ι ≫ forgetArrow hcomp n ≫
      TransformationArrows.arrow s _ ≫ arrowEnd M 0 := by
    simp [S, fibreMap]
  obtain ⟨J, hJ, hJ₁, hJ₂⟩ := exists_iso_fibre_pair
    (fibre q (nerveEquiv.symm (FinPtd.of.{u} n)) : SSet.{u}) s _ c d₁ hd₀
  refine (isEquivalence_of_isIso J).of_comp_right ?_
  refine (hS.comp (hmod.isEquivalence_steps n k hP hT)).of_areNaturallyEquivalent
    (AreNaturallyEquivalent.of_fst_snd ?_ ?_)
  · have key := FurtherNotions.areNaturallyEquivalent_of_transformation hc hP
      (h := ((fibre (toBase hcomp n) c).ι ≫ keepArrow hcomp n) ▷ Δ[1] ≫
        TransformationArrows.homotopy q (MarkedFin.keepSet n))
      (a := S ≫ fibreMapOver NMarked.collapse r hmod.comp_eq (NMarked.pt (n + k)))
      (b := (fibre (toBase hcomp n) c).ι ≫ coefficient hcomp n) ⟨?_, fun x => ?_⟩ ?_ ?_
    · have e : (fibreMap (toPair hcomp n) (toPair_comp hcomp n) c ≫ J) ≫ fst _ _ =
          (fibre (toBase hcomp n) c).ι ≫ coefficient hcomp n := by
        rw [Category.assoc, hJ₁, fibreMap, Subcomplex.lift_ι_assoc, Category.assoc, toPair,
          lift_fst]
      exact (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).trans
        ((congrArg (S ≫ ·) (lift_fst _ _)).trans (Category.assoc _ _ _).symm)) e).mpr key.symm
    · rw [Category.assoc, TransformationArrows.homotopy_comp, ← comp_whiskerRight_assoc,
        Category.assoc, keepArrow_toBase, fibre_ι_comp, const_whiskerRight_nerveHomotopy]
      rfl
    · rw [lift_whiskerRight_assoc, const_comp]
      exact TransformationArrows.isCoCartesianEdge_homotopy q _ _
    · rw [ι₀_comp_assoc, TransformationArrows.ι₀_homotopy, Category.assoc, keepArrow_start]
      have e : fibreMapOver NMarked.collapse r hmod.comp_eq (NMarked.pt (n + k)) ≫
          (fibre (S := NFin.{u}) q _).ι = (fibre s d).ι ≫ r := Subcomplex.lift_ι _ _
      refine Eq.trans ?_ ((Category.assoc S _ _).trans (congrArg (S ≫ ·) e)).symm
      exact ((congrArg (· ≫ r) hSι).trans (by simp only [Category.assoc])).symm.trans
        (Category.assoc _ _ _)
    · rw [ι₁_comp_assoc, TransformationArrows.ι₁_homotopy, Category.assoc, Category.assoc,
        coefficient_ι]
  · let F₁ : (fibre (toBase hcomp n) c : SSet.{u}) ⟶ (fibre s d₁ : SSet.{u}) :=
      Subcomplex.lift ((fibre (toBase hcomp n) c).ι ≫ forgetArrow hcomp n ≫
        TransformationArrows.finish s _ ≫ pullback.fst _ _) (range_le_fibre _ _ _ (by
          rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition,
            TransformationArrows.finish_snd_assoc, ← Category.assoc (forgetArrow hcomp n),
            ← toBase, ← Category.assoc, fibre_ι_comp, const_comp, hd₀]))
    have key := FurtherNotions.areNaturallyEquivalent_of_transformation hs hT
      (h := ((fibre (toBase hcomp n) c).ι ≫ forgetArrow hcomp n) ▷ Δ[1] ≫
        TransformationArrows.homotopy s (MarkedFin.forgetSet n))
      (a := S) (b := F₁) ⟨?_, fun x => ?_⟩ ?_ ?_
    · have e : (fibreMap (toPair hcomp n) (toPair_comp hcomp n) c ≫ J) ≫ snd _ _ = F₁ := by
        rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, hJ₂]
        simp [F₁, fibreMap, toPair]
      exact (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).trans
        (congrArg (S ≫ ·) (lift_snd _ _))) e).mpr key.symm
    · rw [Category.assoc, TransformationArrows.homotopy_comp, ← comp_whiskerRight_assoc,
        Category.assoc, ← toBase, fibre_ι_comp, const_whiskerRight_nerveHomotopy,
        MarkedFin.forgetSet_app]
      rfl
    · rw [lift_whiskerRight_assoc, const_comp]
      exact TransformationArrows.isCoCartesianEdge_homotopy s _ _
    · rw [ι₀_comp_assoc, TransformationArrows.ι₀_homotopy, hSι, Category.assoc]
    · rw [ι₁_comp_assoc, TransformationArrows.ι₁_homotopy, Subcomplex.lift_ι,
        TransformationArrows.finish_fst, Category.assoc]

/-- **The two ends form a trivial fibration.** -/
theorem rlp_toPair (hmod : IsCommutativeModule q s r) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toPair hcomp n) := by
  have hc : IsCoCartesianFibration q := hmod.isSymmetricMonoidal.isCoCartesianFibration
  have hs : IsCoCartesianFibration s := hmod.isCoCartesianFibration
  have : InnerFibration q := hc.1
  have hI := isIsofibration_toPair hcomp n hc hs
  have := hI.1
  have := hI.2.1
  have : Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ) := inferInstance
  have key : ∀ b (hb : toPair hcomp n ≫ pairBase q s n = b), b = toBase hcomp n →
      ∀ c, IsEquivalence (fibreMap (toPair hcomp n) hb c) := by
    intro b hb hb' c
    subst hb'
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective c
    have := (isCoCartesianFibration_toBase hcomp n hc hs).1
    have := (isCoCartesianFibration_pairBase (q := q) n hs).1
    have := quasicategory_fibre (toBase hcomp n) (nerveEquiv.symm X)
    have := quasicategory_fibre (pairBase q s n) (nerveEquiv.symm X)
    exact isEquivalence_fibreMap hcomp n hmod X
  refine rlp_monomorphisms_of_isIsofibration hI ?_
  refine isEquivalence_of_fibrewise (isCoCartesianFibration_pairBase (q := q) n hs) ?_
    (fun e he => isCoCartesianEdge_toPair hcomp n hc hs hmod.isCoCartesianEdge_map e ?_)
    (key _ rfl (toPair_comp hcomp n))
  · rw [toPair_comp]
    exact isCoCartesianFibration_toBase hcomp n hc hs
  · rwa [toPair_comp] at he

/-- An edge of pairs is coCartesian if its ends are. -/
theorem isCoCartesianEdge_of_toPair (hmod : IsCommutativeModule q s r)
    {e : (StepArrows hcomp n) _⦋1⦌}
    (he : IsCoCartesianEdge (pairBase q s n) ((toPair hcomp n).app _ e)) :
    IsCoCartesianEdge (toBase hcomp n) e := by
  rw [← toPair_comp, isCoCartesianEdge_comp_iff_of_rlp (rlp_toPair hcomp n hmod)]
  exact he

end StepArrows

end InfinityCat
