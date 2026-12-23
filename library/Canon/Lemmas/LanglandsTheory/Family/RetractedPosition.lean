import Canon.Lemmas.LanglandsTheory.Family.LiftableArrow
import Canon.Lemmas.LanglandsTheory.Family.PositionRegions
import Canon.Lemmas.LanglandsTheory.Family.Retraction

/-!
# The position onto which the end of an operator retracts

Let an operator have one position at its end and retract the points over its parts onto those
over its start.  If the two arrows from the lowered part at the end, to the end and to the start,
have backward lifts, then the retraction at the end is, up to homotopy over the base, an
equivalence onto the points over the start at one position, so sections descend along it.

See more: Lurie, *Higher topos theory*, 2.1.2.

## Main results

* `LanglandsTheory.nonempty_retractedPositionData`: the maps and homotopies.
* `LanglandsTheory.descends_retractedPosition`: descent.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (constantChain vertexBase operationPoints lowerPart lowerHom)
open LanglandsTheory.Sections (positionPart positionPoints toParts toParts_bijective
  const_positionPart_toOperation)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}

section Positions

variable {σ₀ : ComposableArrows O 0} {r : Fin (π.obj (σ₀.obj 0)).card} {K : SSet.{w}}

/-- The points at one position lie among those over the tuple. -/
instance mono_toParts (r : Fin (π.obj (σ₀.obj 0)).card) : Mono (toParts ω σ₀ r) :=
  ⟨fun f g h => pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by
    have e := congrArg (· ≫ pullback.snd _ _) h
    simp only [Category.assoc] at e
    rwa [show toParts ω σ₀ r ≫ pullback.snd _ _ = pullback.snd _ _ from
      pullback.lift_snd _ _ _] at e)⟩

/-- They have the base of their operation. -/
theorem toParts_snd_base (r : Fin (π.obj (σ₀.obj 0)).card) :
    toParts ω σ₀ r ≫ pullback.snd _ ω ≫ β = operationPoints.base ω β _ :=
  pullback.lift_snd_assoc _ _ _ _

/-- Points over a tuple in the parts at one position are points at that position. -/
theorem exists_toParts_lift {q : K ⟶ partPoints ω (constantChain σ₀ 0)}
    (hq : q ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm (positionPart σ₀ r))) :
    ∃ q' : K ⟶ positionPoints ω σ₀ r, q' ≫ toParts ω σ₀ r = q := by
  refine ⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (q ≫ pullback.snd _ _) ?_, ?_⟩
  · refine (SSet.comp_const _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ ((_ ≫= pullback.condition).symm.trans rfl).symm
    rw [← Category.assoc, hq]
    exact (const_positionPart_toOperation σ₀ r).symm
  · refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans ((_ ≫= pullback.lift_fst _ _ _).trans ?_)).trans hq.symm
      exact (Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)
    · refine (Category.assoc _ _ _).trans ((_ ≫= pullback.lift_snd _ _ _).trans ?_)
      exact pullback.lift_snd _ _ _

end Positions

variable {p : E ⟶ B ⊗ NFin.{w}} {σ : ComposableArrows O 1}

/-- The points over one part among those over all. -/
def partInclusion (x : SubOperation π σ) :
    operationPoints ω ((SubOperation.toOperation σ).obj x) ⟶ partPoints ω σ :=
  pullback.lift (pullback.fst _ _ ≫ SSet.const (nerveEquiv.symm x)) (pullback.snd _ _) (by
    rw [Category.assoc]
    refine (pullback.fst _ _ ≫= (SSet.const_comp _ _).trans (congrArg SSet.const ?_)).trans
      pullback.condition
    exact ComposableArrows.ext₀ rfl)

/-- The part at a level with a given output. -/
abbrev levelPart (i : Fin 2) (r : Fin (π.obj ((levelTuple σ i).obj 0)).card) : SubOperation π σ :=
  ⟨i, i, i, le_rfl, le_rfl, r⟩

/-- The points at a position of a level are those over the part there. -/
theorem toParts_levelPoints (i : Fin 2) (r : Fin (π.obj ((levelTuple σ i).obj 0)).card) :
    toParts ω (levelTuple σ i) r ≫ levelPoints ω σ i = partInclusion (levelPart i r) := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((_ ≫= pullback.lift_fst _ _ _).trans ?_)
    refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine pullback.fst _ _ ≫= ?_
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  · exact (Category.assoc _ _ _).trans ((_ ≫= pullback.lift_snd _ _ _).trans
      ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))

variable {x y : SubOperation π σ} (h : x ⟶ y)
  {P : operationPoints ω ((SubOperation.toOperation σ).obj x) ⊗ Δ[1] ⟶ W}
  (hP : P ≫ ω = snd _ _ ≫ arrowInterval ((SubOperation.toOperation σ).map h))

/-- A point over a part moved along a map of parts. -/
def partPath : operationPoints ω ((SubOperation.toOperation σ).obj x) ⊗ Δ[1] ⟶ partPoints ω σ :=
  pullback.lift (snd _ _ ≫ arrowInterval h) P (by
    rw [hP, Category.assoc]
    refine snd _ _ ≫= SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans
      (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- A path starts at the point. -/
theorem ι₀_partPath (hP₀ : ι₀ ≫ P = pullback.snd _ _) :
    ι₀ ≫ partPath h hP = partInclusion x := by
  refine pullback.hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans (_ ≫= pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    rw [ι₀_snd_assoc]
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.comp_const _ _).symm)
    refine congrArg SSet.const
      ((yonedaEquiv_symm_app_zero (X := nerve (SubOperation π σ))
        (ComposableArrows.mk₁ h)).trans ?_)
    exact ComposableArrows.ext₀ rfl
  · exact ((Category.assoc _ _ _).trans (_ ≫= pullback.lift_snd _ _ _)).trans
      (hP₀.trans (pullback.lift_snd _ _ _).symm)

/-- It ends at the image. -/
theorem ι₁_partPath {T : operationPoints ω ((SubOperation.toOperation σ).obj x) ⟶
      operationPoints ω ((SubOperation.toOperation σ).obj y)}
    (hP₁ : ι₁ ≫ P = T ≫ pullback.snd _ _) :
    ι₁ ≫ partPath h hP = T ≫ partInclusion y := by
  refine pullback.hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans (_ ≫= pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans (_ ≫= pullback.lift_fst _ _ _)).symm)
    rw [ι₁_snd_assoc, ← Category.assoc]
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.comp_const _ _).symm)
    refine congrArg SSet.const
      ((yonedaEquiv_symm_app_one (X := nerve (SubOperation π σ)) (ComposableArrows.mk₁ h)).trans ?_)
    exact ComposableArrows.ext₀ rfl
  · exact ((Category.assoc _ _ _).trans (_ ≫= pullback.lift_snd _ _ _)).trans
      (hP₁.trans ((Category.assoc _ _ _).trans (_ ≫= pullback.lift_snd _ _ _)).symm)

variable {hleaf : ∀ x : SubOperation π σ, x.leaves.card = 1}
  {ret : partPoints ω σ ⟶ partPoints ω (constantChain (levelTuple σ 0) 0)}
  (hret : ret ≫ vertexBase ω β (levelTuple σ 0) = partPoints.base ω β σ)
  (hfst : ret ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (startFunctor hleaf))

include hret in
/-- The retraction keeps the base. -/
theorem retraction_snd_base : ret ≫ pullback.snd _ ω ≫ β = pullback.snd _ ω ≫ β := by
  have e := hret =≫ fst B NFin.{w}
  simp only [vertexBase, partPoints.base, Category.assoc, lift_fst] at e
  exact e

variable {r₀ : Fin (π.obj ((levelTuple σ 0).obj 0)).card}

include hret hfst in
/-- A path of parts over one position of the start, retracted, is a path at that position. -/
theorem exists_retractedPath (hx : startRoot hleaf x = r₀)
    (hPβ : P ≫ β = fst _ _ ≫ operationPoints.base ω β _) :
    ∃ Q : operationPoints ω ((SubOperation.toOperation σ).obj x) ⊗ Δ[1] ⟶
        positionPoints ω (levelTuple σ 0) r₀,
      Q ≫ toParts ω (levelTuple σ 0) r₀ = partPath h hP ≫ ret ∧
        Q ≫ operationPoints.base ω β _ = fst _ _ ≫ operationPoints.base ω β _ := by
  obtain ⟨Q, hQ⟩ := exists_toParts_lift (σ₀ := levelTuple σ 0) (r := r₀)
    (q := partPath h hP ≫ ret) (by
    refine (Category.assoc _ _ _).trans ((_ ≫= hfst).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)))
    refine (snd _ _ ≫= ?_).trans (SSet.comp_const _ _)
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    exact CategoryTheory.Functor.ext (fun i => by
      fin_cases i
      · exact congrArg (positionPart (levelTuple σ 0)) hx
      · exact congrArg (positionPart (levelTuple σ 0))
          ((startRoot_eq_of_map hleaf h).trans hx))
      fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
  refine ⟨Q, hQ, ?_⟩
  rw [← toParts_snd_base r₀, reassoc_of% hQ, retraction_snd_base hret, ← hPβ]
  exact pullback.lift_snd_assoc _ _ _ _

variable {r₁ : Fin (π.obj ((levelTuple σ 1).obj 0)).card}

variable (ret) in
/-- The data by which the retraction at the end is an equivalence over the base: pushforwards from
the lowered part to the end and to the start, the retraction at the position, and homotopies that
join the one pushforward to the composite of the other two maps. -/
structure RetractedPositionData where
  /-- The retraction at the position. -/
  atPosition : positionPoints ω (levelTuple σ 1) r₁ ⟶
    positionPoints ω (levelTuple σ 0) (startRoot hleaf (levelPart 1 r₁))
  atPosition_toParts : atPosition ≫ toParts ω (levelTuple σ 0) _ =
    toParts ω (levelTuple σ 1) r₁ ≫ levelPoints ω σ 1 ≫ ret
  atPosition_base : atPosition ≫ operationPoints.base ω β _ = operationPoints.base ω β _
  /-- The pushforward from the lowered part to the start. -/
  toStart : operationPoints ω ((SubOperation.toOperation σ).obj
      (lowerPart const_zero_le (levelPart 1 r₁))) ⟶
    positionPoints ω (levelTuple σ 0) (startRoot hleaf (levelPart 1 r₁))
  exists_path_toStart : ∃ P : operationPoints ω ((SubOperation.toOperation σ).obj
      (lowerPart const_zero_le (levelPart 1 r₁))) ⊗ Δ[1] ⟶ W,
    P ≫ ω = snd _ _ ≫ arrowInterval
      ((SubOperation.toOperation σ).map ((toCollapsedPart hleaf).app (levelPart 1 r₁))) ∧
      P ≫ β = fst _ _ ≫ operationPoints.base ω β _ ∧
      ι₀ ≫ P = pullback.snd _ _ ∧ ι₁ ≫ P = toStart ≫ pullback.snd _ _
  isEquivalenceOver_toStart :
    IsEquivalenceOver (operationPoints.base ω β _) (operationPoints.base ω β _) toStart
  /-- The pushforward from the lowered part to the end. -/
  toEnd : operationPoints ω ((SubOperation.toOperation σ).obj
      (lowerPart const_zero_le (levelPart 1 r₁))) ⟶ positionPoints ω (levelTuple σ 1) r₁
  exists_path_toEnd : ∃ P : operationPoints ω ((SubOperation.toOperation σ).obj
      (lowerPart const_zero_le (levelPart 1 r₁))) ⊗ Δ[1] ⟶ W,
    P ≫ ω = snd _ _ ≫ arrowInterval
      ((SubOperation.toOperation σ).map (lowerHom const_zero_le (levelPart 1 r₁))) ∧
      P ≫ β = fst _ _ ≫ operationPoints.base ω β _ ∧
      ι₀ ≫ P = pullback.snd _ _ ∧ ι₁ ≫ P = toEnd ≫ pullback.snd _ _
  isEquivalenceOver_toEnd :
    IsEquivalenceOver (operationPoints.base ω β _) (operationPoints.base ω β _) toEnd
  /-- The homotopy to the pushforward to the start. -/
  homotopyToStart : operationPoints ω ((SubOperation.toOperation σ).obj
      (lowerPart const_zero_le (levelPart 1 r₁))) ⊗ Δ[1] ⟶
    positionPoints ω (levelTuple σ 0) (startRoot hleaf (levelPart 1 r₁))
  homotopyToStart_base : homotopyToStart ≫ operationPoints.base ω β _ =
    fst _ _ ≫ operationPoints.base ω β _
  ι₁_homotopyToStart : ι₁ ≫ homotopyToStart = toStart
  /-- The homotopy to the pushforward to the end followed by the retraction. -/
  homotopyToEnd : operationPoints ω ((SubOperation.toOperation σ).obj
      (lowerPart const_zero_le (levelPart 1 r₁))) ⊗ Δ[1] ⟶
    positionPoints ω (levelTuple σ 0) (startRoot hleaf (levelPart 1 r₁))
  homotopyToEnd_base : homotopyToEnd ≫ operationPoints.base ω β _ =
    fst _ _ ≫ operationPoints.base ω β _
  ι₁_homotopyToEnd : ι₁ ≫ homotopyToEnd = toEnd ≫ atPosition
  ι₀_homotopies : ι₀ ≫ homotopyToStart = ι₀ ≫ homotopyToEnd

include hret hfst in
/-- **The retraction at the end is an equivalence over the base up to homotopy.** -/
theorem nonempty_retractedPositionData [Quasicategory B] (hW : leftFibrations (lift ω β))
    (hsect : levelPoints ω σ 0 ≫ ret = 𝟙 _)
    (h₀ : HasBackwardLifts ω β
      ((SubOperation.toOperation σ).map ((toCollapsedPart hleaf).app (levelPart 1 r₁))))
    (h₁ : HasBackwardLifts ω β
      ((SubOperation.toOperation σ).map (lowerHom const_zero_le (levelPart 1 r₁)))) :
    Nonempty (RetractedPositionData (β := β) ret (r₁ := r₁) (hleaf := hleaf)) := by
  obtain ⟨T₀, P₀, hP₀, hP₀β, hP₀₀, hP₀₁⟩ := exists_arrowPushforward
    ((SubOperation.toOperation σ).map ((toCollapsedPart hleaf).app (levelPart 1 r₁))) hW
  obtain ⟨T₁, P₁, hP₁, hP₁β, hP₁₀, hP₁₁⟩ := exists_arrowPushforward
    ((SubOperation.toOperation σ).map (lowerHom const_zero_le (levelPart 1 r₁))) hW
  have hT₀ := isEquivalenceOver_pushforward hW h₀ hP₀ hP₀β hP₀₀ hP₀₁
  have hT₁ := isEquivalenceOver_pushforward hW h₁ hP₁ hP₁β hP₁₀ hP₁₁
  let rs : Fin (π.obj ((levelTuple σ 0).obj 0)).card := startRoot hleaf (levelPart 1 r₁)
  have hL : startRoot hleaf (lowerPart const_zero_le (levelPart 1 r₁)) = rs :=
    (startRoot_eq_of_map hleaf (lowerHom const_zero_le (levelPart 1 r₁))).symm
  obtain ⟨Q₀, hQ₀, hQ₀β⟩ := exists_retractedPath (r₀ := rs)
    ((toCollapsedPart hleaf).app (levelPart 1 r₁)) hP₀ hret hfst hL hP₀β
  obtain ⟨Q₁, hQ₁, hQ₁β⟩ := exists_retractedPath (r₀ := rs)
    (lowerHom const_zero_le (levelPart 1 r₁)) hP₁ hret hfst hL hP₁β
  obtain ⟨g₁, hg₁⟩ := exists_toParts_lift (σ₀ := levelTuple σ 0) (r := rs)
    (q := toParts ω (levelTuple σ 1) r₁ ≫ levelPoints ω σ 1 ≫ ret) (by
      refine (congrArg (· ≫ pullback.fst _ _) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ ret) (toParts_levelPoints (ω := ω) 1 r₁)))).trans ?_
      refine (Category.assoc _ _ _).trans ((_ ≫= hfst).trans ?_)
      refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      refine (pullback.fst _ _ ≫= ?_).trans (SSet.comp_const _ _)
      exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))
  have hg₁β : g₁ ≫ operationPoints.base ω β _ = operationPoints.base ω β _ := by
    rw [← toParts_snd_base rs, reassoc_of% hg₁, retraction_snd_base hret,
      reassoc_of% (toParts_levelPoints (ω := ω) 1 r₁)]
    exact pullback.lift_snd_assoc _ _ _ _
  -- the two paths start at one map and end at the two pushforwards
  have hend₁ : ι₁ ≫ Q₁ = T₁ ≫ g₁ := by
    refine (cancel_mono (toParts ω (levelTuple σ 0) rs)).1 ?_
    refine (Category.assoc _ _ _).trans ((_ ≫= hQ₁).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ret) (ι₁_partPath _ hP₁ hP₁₁)).trans ((Category.assoc _ _ _).trans ?_))))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (T₁ ≫= hg₁)).symm
    exact T₁ ≫= ((congrArg (· ≫ ret) (toParts_levelPoints (ω := ω) 1 r₁)).symm.trans
      (Category.assoc _ _ _))
  have hend₀ : ι₁ ≫ Q₀ = T₀ := by
    refine (cancel_mono (toParts ω (levelTuple σ 0) rs)).1 ?_
    refine (Category.assoc _ _ _).trans ((_ ≫= hQ₀).trans ?_)
    rw [reassoc_of% (ι₁_partPath _ hP₀ hP₀₁)]
    refine (T₀ ≫= ((congrArg (· ≫ ret) (toParts_levelPoints (ω := ω) 0 rs)).symm.trans
      ((Category.assoc _ _ _).trans ((_ ≫= hsect).trans (Category.comp_id _)))))
  have hstart : ι₀ ≫ Q₀ = ι₀ ≫ Q₁ := by
    refine (cancel_mono (toParts ω (levelTuple σ 0) rs)).1 ?_
    refine (Category.assoc _ _ _).trans ((_ ≫= hQ₀).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (_ ≫= hQ₁)).symm))
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ret)
      (ι₀_partPath _ hP₀ hP₀₀))).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ret)
      (ι₀_partPath _ hP₁ hP₁₀))).symm
  exact ⟨⟨g₁, hg₁, hg₁β, T₀, ⟨P₀, hP₀, hP₀β, hP₀₀, hP₀₁⟩, hT₀, T₁, ⟨P₁, hP₁, hP₁β, hP₁₀, hP₁₁⟩,
    hT₁, Q₀, hQ₀β, hend₀, Q₁, hQ₁β, hend₁, hstart⟩⟩

include hret hfst in
/-- **Sections descend along the retraction at the end**, onto one position of the start. -/
theorem descends_retractedPosition [Quasicategory B] [Quasicategory (B ⊗ NFin.{w})]
    (hp : InnerFibration p) (hW : leftFibrations (lift ω β))
    (hsect : levelPoints ω σ 0 ≫ ret = 𝟙 _) (hone : ∀ r, r = r₁)
    (h₀ : HasBackwardLifts ω β
      ((SubOperation.toOperation σ).map ((toCollapsedPart hleaf).app (levelPart 1 r₁))))
    (h₁ : HasBackwardLifts ω β
      ((SubOperation.toOperation σ).map (lowerHom const_zero_le (levelPart 1 r₁))))
    (hr₀ : startRoot hleaf (levelPart 1 r₁) = r₀) :
    ∃ g : partPoints ω (constantChain (levelTuple σ 1) 0) ⟶
        (positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => r₀) : SSet.{w}),
      g ≫ (positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => r₀)).ι =
          levelPoints ω σ 1 ≫ ret ∧
        MarkedPair.Descends p ((positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => r₀)).ι ≫
          vertexBase ω β (levelTuple σ 0)) g := by
  subst hr₀
  let rs : Fin (π.obj ((levelTuple σ 0).obj 0)).card := startRoot hleaf (levelPart 1 r₁)
  obtain ⟨g₁, hg₁, hg₁β, T₀, -, hT₀, T₁, -, hT₁, Q₀, hQ₀β, hend₀, Q₁, hQ₁β, hend₁, hstart⟩ :=
    nonempty_retractedPositionData hret hfst hW hsect h₀ h₁
  -- descent
  let j : B ⟶ B ⊗ NFin.{w} := lift (𝟙 B) (SSet.const (NFin.pt 1))
  have hd : ∀ {a b : Operation π} {T : operationPoints ω a ⟶ operationPoints ω b},
      IsEquivalenceOver (operationPoints.base ω β a) (operationPoints.base ω β b) T →
        MarkedPair.Descends p (operationPoints.base ω β b ≫ j) T := fun {a b T} hT => by
    refine descends_of_summands hp (ι := PUnit) (fun _ => 𝟙 (operationPoints ω b))
      (fun _ => 𝟙 (operationPoints ω a))
      (fun n => ⟨fun ⟨_, x⟩ ⟨_, y⟩ h => congrArg (Sigma.mk PUnit.unit) h,
        fun z => ⟨⟨⟨⟩, z⟩, rfl⟩⟩)
      (fun n => ⟨fun ⟨_, x⟩ ⟨_, y⟩ h => congrArg (Sigma.mk PUnit.unit) h,
        fun z => ⟨⟨⟨⟩, z⟩, rfl⟩⟩)
      hT.1 (gs := fun _ => T) (fun _ => by rw [Category.comp_id, Category.id_comp])
      (fun _ => by rw [Category.id_comp, Category.id_comp]; exact hT) j
  let R₀ : positionPoints ω (levelTuple σ 0) rs ⟶ B := operationPoints.base ω β _
  have hmid : MarkedPair.Descends p (R₀ ≫ j) (ι₀ ≫ Q₀) :=
    (MarkedPair.descends_iff_of_homotopy hp Q₀ (v := R₀ ≫ j)
      ((Category.assoc _ _ _).symm.trans ((hQ₀β =≫ j).trans (Category.assoc _ _ _)))
      rfl hend₀
      ((Category.assoc _ _ _).trans ((ι₀ ≫= ((Category.assoc _ _ _).symm.trans
        ((hQ₀β =≫ j).trans (Category.assoc _ _ _)))).trans (ι₀_fst_assoc _ _)))
      ((Category.assoc _ _ _).symm.trans (hT₀.1 =≫ j))).2 (hd hT₀)
  have hT₁g₁ : MarkedPair.Descends p (R₀ ≫ j) (T₁ ≫ g₁) :=
    (MarkedPair.descends_iff_of_homotopy hp Q₁ (v := R₀ ≫ j)
      ((Category.assoc _ _ _).symm.trans ((hQ₁β =≫ j).trans (Category.assoc _ _ _)))
      rfl hend₁
      ((Category.assoc _ _ _).trans ((ι₀ ≫= ((Category.assoc _ _ _).symm.trans
        ((hQ₁β =≫ j).trans (Category.assoc _ _ _)))).trans (ι₀_fst_assoc _ _)))
      ((Category.assoc _ _ _).trans ((T₁ ≫= ((Category.assoc _ _ _).symm.trans
        (hg₁β =≫ j))).trans ((Category.assoc _ _ _).symm.trans (hT₁.1 =≫ j))))).1
      (hstart ▸ hmid)
  have hT₁d : MarkedPair.Descends p (g₁ ≫ R₀ ≫ j) T₁ :=
    ((Category.assoc _ _ _).symm.trans (hg₁β =≫ j)).symm ▸ hd hT₁
  have hg₁d := hT₁d.of_comp_right hT₁g₁
  -- to the points over the tuples
  let Rg := positionRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => rs)
  let t := toRegion ω (levelTuple σ 0) (fun _ : PUnit.{1} => rs) PUnit.unit
  have hi₁ : IsIso (toParts ω (levelTuple σ 1) r₁) := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun d => (isIso_iff_bijective _).2 ⟨fun a b h => eq_of_heq (Sigma.mk.inj_iff.1
      ((toParts_bijective ω (levelTuple σ 1) d).1 (a₁ := ⟨⟨r₁⟩, a⟩) (a₂ := ⟨⟨r₁⟩, b⟩) h)).2,
      fun z => ?_⟩
    obtain ⟨⟨⟨r⟩, a⟩, rfl⟩ := (toParts_bijective ω (levelTuple σ 1) d).2 z
    obtain rfl := hone r
    exact ⟨a, rfl⟩
  have hi₀ : IsIso t := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun d => (isIso_iff_bijective _).2 ⟨fun a b h => eq_of_heq (Sigma.mk.inj_iff.1
      ((toRegion_bijective ω (levelTuple σ 0) (e := fun _ : PUnit.{1} => rs)
        (fun _ _ _ => rfl) d).1 (a₁ := ⟨⟨⟨⟩⟩, a⟩) (a₂ := ⟨⟨⟨⟩⟩, b⟩) h)).2, fun z => ?_⟩
    obtain ⟨⟨⟩, a, rfl⟩ := exists_toRegion_eq z
    exact ⟨a, rfl⟩
  refine ⟨inv (toParts ω (levelTuple σ 1) r₁) ≫ g₁ ≫ t, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((IsIso.inv_comp_eq _).2 ?_)
    exact (Category.assoc _ _ _).trans ((g₁ ≫= toRegion_ι _ _ _ _).trans hg₁)
  · have hv : t ≫ Rg.ι ≫ vertexBase ω β (levelTuple σ 0) = R₀ ≫ j :=
      (toRegion_ι_assoc _ _ _ _ _).trans ((_ ≫= vertexBase_eq ω β (levelTuple σ 0)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (toParts_snd_base rs))))
    exact ((MarkedPair.descends_of_isIso hp t).comp (hv.symm ▸ hg₁d)).comp
      (MarkedPair.descends_of_isIso hp _)

end LanglandsTheory

end
