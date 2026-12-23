import Canon.Lemmas.LanglandsTheory.Family.NegationHomotopy
import Canon.Lemmas.LanglandsTheory.Family.RetractedPosition
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.SignKept
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursFibration

/-!
# The half twist on the curve along the retraction of an operator

The loops that change the signs of the roots of chains on the curve lie at the position of the
module.  When an operator retracts onto its start and the position of the module at the end goes
to that at the start, the retraction there keeps these loops and is an equivalence over the base
up to homotopy.  So sections over the start are half-twisted on the curve exactly when their
restrictions to the end are.

## Main results

* `LanglandsTheory.isHalfTwistedOnCurve_toFamily_iff`: the half twist at the position of the module.
* `LanglandsTheory.isHalfTwistedOnCurve_retraction_iff`: the half twist along the retraction.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad SSet InfinityCat.MarkedPair
open LanglandsSpectral (operationPoints constantChain vertexBase vertexSections vertexFamily
  toFamily lowerPart lowerHom)
open LanglandsTheory.Sections (positionPoints toParts toParts_bijective)

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The algebra of a dg point of the global spaces. -/
abbrev globalAlgebras : dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ) ⟶ DGAlgebra k :=
  pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)

variable {χ hχ}

section Negated

variable {σ₀ : ComposableArrows HeckeActionOperad.{u + 1} 0}
  (v : (vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k) σ₀) _⦋0⦌)

/-- The values of the sections on the points over a position are negated by a loop. -/
abbrev IsNegatedThrough {C : SSet.{u + 1}} (b : C ⟶ DGAlgebra k)
    (T : C ⟶ partPoints (globalOperations χ hχ) (constantChain σ₀ 0)) (e : C _⦋1⦌) : Prop :=
  Prestack.IsNegationEdge (b.app _ (C.δ 1 e))
    ((T ≫ sectionValue v).app _ (C.δ 1 e)) ((T ≫ sectionValue v).app _ e)

omit [CharZero k] in
/-- Negation through a map at the image of a loop is negation through the composite. -/
theorem isNegatedThrough_app {C C' : SSet.{u + 1}} {b : C ⟶ DGAlgebra k} {b' : C' ⟶ DGAlgebra k}
    {T : C ⟶ partPoints (globalOperations χ hχ) (constantChain σ₀ 0)} (f : C' ⟶ C) (hb : f ≫ b = b')
    (e : C' _⦋1⦌) :
    IsNegatedThrough v b T (f.app _ e) ↔ IsNegatedThrough v b' (f ≫ T) e := by
  subst hb
  rw [IsNegatedThrough, IsNegatedThrough, ← δ_naturality_apply f 1 e, Category.assoc]
  rfl

omit [CharZero k] in
/-- The half twist on the curve of sections over a tuple, at the position of the module. -/
theorem isHalfTwistedOnCurve_toFamily_iff
    {r : Fin (HeckeActionOperad.toFinPtd.obj (σ₀.obj 0)).card}
    (hr : r = ModuleOperation.modulePosition (σ₀.obj 0)) :
    IsHalfTwistedOnCurve χ hχ ((toFamily (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) σ₀).app _ v) ↔
      ∀ e : (positionPoints (globalOperations χ hχ) σ₀ r) _⦋1⦌,
        IsGlobalNegationLoop χ hχ ((pullback.snd _ _ : positionPoints (globalOperations χ hχ) σ₀ r
          ⟶ _).app _ e) →
          IsNegatedThrough v (operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) _)
            (toParts (globalOperations χ hχ) σ₀ r) e := by
  have hv : ((toFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k) σ₀).app _
    v).2.1 = sectionValue v :=
    LanglandsSpectral.toFibre_app_vertex v
  let Q : partPoints (globalOperations χ hχ) (constantChain σ₀ 0) ⟶ _ :=
    pullback.fst (nerveMap (SubOperation.toOperation (constantChain σ₀ 0))) (globalOperations χ hχ)
  let R : partPoints (globalOperations χ hχ) (constantChain σ₀ 0) ⟶ dgPointsOver _ :=
    pullback.snd (nerveMap (SubOperation.toOperation (constantChain σ₀ 0))) (globalOperations χ hχ)
  let M := fun (s : partPoints (globalOperations χ hχ) (constantChain σ₀ 0) ⟶ moduleFamily k) =>
    ∀ e, Q.app _ e = (nerve (SubOperation HeckeActionOperad.toFinPtd (constantChain σ₀ 0))).σ 0
        ((nerve _).δ 1 (Q.app _ e)) →
      IsGlobalNegationLoop χ hχ (R.app _ e) →
      Prestack.IsNegationEdge ((R ≫ (globalAlgebras χ hχ)).app _ ((partPoints
        (globalOperations χ hχ) (constantChain σ₀ 0)).δ 1 e))
        (s.app _ ((partPoints (globalOperations χ hχ) (constantChain σ₀ 0)).δ 1 e)) (s.app _ e)
  refine (Iff.of_eq (congrArg M hv) :
    IsHalfTwistedOnCurve χ hχ ((toFamily (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) σ₀).app _ v) ↔ _).trans ?_
  have hR : ∀ r', toParts (globalOperations χ hχ) σ₀ r' ≫ R = pullback.snd _ _ := fun r' =>
    pullback.lift_snd _ _ _
  have hRe : ∀ r' (e : (positionPoints (globalOperations χ hχ) σ₀ r') _⦋1⦌),
      R.app _ ((toParts (globalOperations χ hχ) σ₀ r').app _ e) =
        (pullback.snd _ _ : positionPoints (globalOperations χ hχ) σ₀ r' ⟶ _).app _ e := fun r' e =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (hR r') _) e
  have key : ∀ r' (e : (positionPoints (globalOperations χ hχ) σ₀ r') _⦋1⦌),
      IsNegatedThrough v (R ≫ (globalAlgebras χ hχ)) (𝟙 _) ((toParts (globalOperations χ hχ) σ₀
        r').app _ e) ↔
        IsNegatedThrough v (operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) _)
          (toParts (globalOperations χ hχ) σ₀ r') e := fun r' e => by
    rw [isNegatedThrough_app v _ (toParts_snd_base r') e, Category.comp_id]
  constructor
  · intro h e he
    have hQ : toParts (globalOperations χ hχ) σ₀ r ≫ Q =
        SSet.const (nerveEquiv.symm (Sections.positionPart σ₀ r)) :=
      (pullback.lift_fst _ _ _).trans (SSet.comp_const _ _)
    let c : (nerve (SubOperation HeckeActionOperad.toFinPtd (constantChain σ₀ 0))) _⦋0⦌ :=
      nerveEquiv.symm (Sections.positionPart σ₀ r)
    have hc : Q.app _ ((toParts (globalOperations χ hχ) σ₀ r).app _ e) =
        (nerve (SubOperation HeckeActionOperad.toFinPtd (constantChain σ₀ 0))).σ 0 c :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hQ (op ⦋1⦌)) e).trans
        (const_app_one_eq_σ _ _)
    have hδ : (nerve (SubOperation HeckeActionOperad.toFinPtd (constantChain σ₀ 0))).δ 1
        ((nerve (SubOperation HeckeActionOperad.toFinPtd (constantChain σ₀ 0))).σ 0 c) = c :=
      δ_comp_σ_succ_apply (i := (0 : Fin 1)) c
    refine (key r e).1 ?_
    have hs := h ((toParts (globalOperations χ hχ) σ₀ r).app _ e)
      (hc.trans (congrArg _ (hδ.symm.trans (congrArg _ hc.symm))))
      ((hRe r e).symm ▸ he)
    rw [IsNegatedThrough, Category.id_comp]
    exact hs
  · intro h e hq he
    obtain ⟨⟨⟨r'⟩, e'⟩, rfl⟩ := (toParts_bijective (globalOperations χ hχ) σ₀ (op ⦋1⦌)).2 e
    have he' := (hRe r' e') ▸ he
    obtain rfl : r' = r :=
      (root_eq_modulePosition_of_isGlobalNegationLoop χ hχ he').trans hr.symm
    have hs := (key r' e').2 (h e' he')
    rw [IsNegatedThrough, Category.id_comp] at hs
    exact hs

/-- Negation along homotopic maps of the points at a position. -/
theorem isNegatedThrough_iff_of_homotopy {r : Fin (HeckeActionOperad.toFinPtd.obj (σ₀.obj 0)).card}
    (J : positionPoints (globalOperations χ hχ) σ₀ r ⊗ Δ[1] ⟶ positionPoints
      (globalOperations χ hχ) σ₀ r)
    (hJ : J ≫ operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) _ =
      fst _ _ ≫ operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) _)
    {e : (positionPoints (globalOperations χ hχ) σ₀ r) _⦋1⦌}
    (he : (positionPoints (globalOperations χ hχ) σ₀ r).δ 0 e = (positionPoints
      (globalOperations χ hχ) σ₀ r).δ 1 e) :
    IsNegatedThrough v (operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) _)
        ((ι₀ ≫ J) ≫ toParts (globalOperations χ hχ) σ₀ r) e ↔
      IsNegatedThrough v (operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) _)
        ((ι₁ ≫ J) ≫ toParts (globalOperations χ hχ) σ₀ r) e := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  let b₀ := operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ)
    (Sections.positionOperation σ₀ r)
  let c₀ : positionPoints (globalOperations χ hχ) σ₀ r ⟶ NFin.{u + 1} := SSet.const (NFin.pt.{u +
    1} 1)
  have hone : ∀ c, (lift b₀ c₀ ≫ snd _ _).app (op ⦋0⦌) c = NFin.pt.{u + 1} 1 := fun c =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (lift_snd b₀ c₀) (op ⦋0⦌)) c).trans
      (InfinityCat.const_app_zero _ c)
  have hv : toParts (globalOperations χ hχ) σ₀ r ≫ vertexBase (globalOperations χ hχ)
    (globalAlgebras χ hχ) σ₀ = lift b₀ c₀ := by
    rw [vertexBase_eq, ← Category.assoc, toParts_snd_base, comp_lift, Category.comp_id,
      SSet.comp_const]
  have h := isNegationEdge_iff_of_homotopy (v := vertexBase (globalOperations χ hχ)
    (globalAlgebras χ hχ) σ₀)
    (isCoCartesianFibration_moduleFamilyProj k).1 hone (J ≫ toParts (globalOperations χ hχ) σ₀ r)
      (by
      rw [Category.assoc, hv, comp_lift, hJ, comp_lift, SSet.comp_const, SSet.comp_const]) v he
  simpa only [IsNegatedThrough, Category.assoc, lift_fst] using h

end Negated

variable {σ : ComposableArrows HeckeActionOperad.{u + 1} 1}
  {hleaf : ∀ x : SubOperation HeckeActionOperad.toFinPtd σ, x.leaves.card = 1}
  {ret : partPoints (globalOperations χ hχ) σ ⟶ partPoints (globalOperations χ hχ) (constantChain
    (levelTuple σ 0) 0)}

/-- **The half twist on the curve along the retraction**: sections over the start are
half-twisted on the curve exactly when their restrictions to the end are. -/
theorem isHalfTwistedOnCurve_retraction_iff (hG : leftFibrations (nerveMap (HeckeChain.toBase
  χ hχ)))
    (hret : ret ≫ vertexBase (globalOperations χ hχ) (globalAlgebras χ hχ) (levelTuple σ 0) =
      partPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) σ)
    (hsect : levelPoints (globalOperations χ hχ) σ 0 ≫ ret = 𝟙 _)
    (hfst : ret ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (startFunctor hleaf))
    {r₁ : Fin (HeckeActionOperad.toFinPtd.obj ((levelTuple σ 1).obj 0)).card}
    (hr₁ : r₁ = ModuleOperation.modulePosition ((levelTuple σ 1).obj 0))
    (hr₀ : startRoot hleaf (levelPart 1 r₁) =
      ModuleOperation.modulePosition ((levelTuple σ 0).obj 0))
    (hlow : ((SubOperation.toOperation σ).obj (lowerPart const_zero_le (levelPart 1 r₁))).root =
      ModuleOperation.modulePosition
        ((SubOperation.toOperation σ).obj (lowerPart const_zero_le (levelPart 1 r₁))).tgt)
    (hb₀ : HasBackwardLifts (globalOperations χ hχ) (globalAlgebras χ hχ)
      ((SubOperation.toOperation σ).map ((toCollapsedPart hleaf).app (levelPart 1 r₁))))
    (hb₁ : HasBackwardLifts (globalOperations χ hχ) (globalAlgebras χ hχ)
      ((SubOperation.toOperation σ).map (lowerHom const_zero_le (levelPart 1 r₁))))
    (hu₀ : (levelPoints (globalOperations χ hχ) σ 1 ≫ ret) ≫ vertexBase (globalOperations χ hχ)
      (globalAlgebras χ hχ) (levelTuple σ 0) =
      vertexBase (globalOperations χ hχ) (globalAlgebras χ hχ) (levelTuple σ 1))
    (v : (vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
      (levelTuple σ 0)) _⦋0⦌) :
    IsHalfTwistedOnCurve χ hχ ((toFamily (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (levelTuple σ 0)).app _ v) ↔
      IsHalfTwistedOnCurve χ hχ ((toFamily (globalOperations χ hχ) (globalAlgebras χ hχ)
        (moduleFamilyProj k) (levelTuple σ 1)).app _
        ((restriction (moduleFamilyProj k) (levelPoints (globalOperations χ hχ) σ 1 ≫ ret) hu₀).app
          _ v)) := by
  have := quasicategory_dgAlgebra k
  have := LanglandsSpectral.quasicategory_moduleBase k
  have hW := LanglandsSpectral.leftFibrations_globalOperations χ hχ hG
  have hp := (isCoCartesianFibration_moduleFamilyProj k).1
  obtain ⟨g, hgp, hgβ, T₀, ⟨P₀, -, hP₀β, hP₀₀, hP₀₁⟩, ⟨hT₀β, S₀, hS₀, hi₀, hj₀⟩,
    T₁, ⟨P₁, -, hP₁β, hP₁₀, hP₁₁⟩, ⟨hT₁β, S₁, hS₁, hi₁, hj₁⟩, Q₀, hQ₀β, hQ₀, Q₁, hQ₁β, hQ₁, hQ⟩ :=
    nonempty_retractedPositionData (β := (globalAlgebras χ hχ)) hret hfst hW hsect hb₀ hb₁
  rw [isHalfTwistedOnCurve_toFamily_iff v hr₀, isHalfTwistedOnCurve_toFamily_iff _ hr₁]
  -- the maps keep the loops
  have hT₀ : KeepsNegationLoops χ hχ T₀ :=
    keepsNegationLoops_of_arrowPushforward hG hr₀ hP₀β hP₀₀ hP₀₁
  have hT₁ : KeepsNegationLoops χ hχ T₁ :=
    keepsNegationLoops_of_arrowPushforward hG hr₁ hP₁β hP₁₀ hP₁₁
  have hTg : KeepsNegationLoops χ hχ (T₁ ≫ g) := by
    rw [← hQ₁, ← keepsNegationLoops_iff_of_homotopy hG Q₁ hQ₁β, ← hQ,
      keepsNegationLoops_iff_of_homotopy hG Q₀ hQ₀β, hQ₀]
    exact hT₀
  have hS₀k : KeepsNegationLoops χ hχ S₀ := hT₀.of_inverse hG hlow hi₀ hj₀
  have hg : KeepsNegationLoops χ hχ g := by
    obtain ⟨hin, J, hJ₀, hJ₁, hJβ, hJ⟩ := hj₁
    have h := keepsNegationLoops_iff_of_homotopy hG (J ≫ g) ((Category.assoc _ _ _).trans
      ((J ≫= hgβ).trans hJβ))
    rw [reassoc_of% hJ₀, reassoc_of% hJ₁] at h
    exact h.1 ((hT₁.of_inverse hG hlow hi₁ ⟨hin, J, hJ₀, hJ₁, hJβ, hJ⟩).comp hTg)
  -- negation at the end is negation along the retraction
  have hval : ∀ (e : (positionPoints (globalOperations χ hχ) (levelTuple σ 1) r₁) _⦋1⦌),
      IsNegatedThrough ((restriction (moduleFamilyProj k) (levelPoints (globalOperations χ hχ) σ 1
        ≫ ret) hu₀).app _ v)
          (operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) _) (toParts
            (globalOperations χ hχ) (levelTuple σ 1) r₁) e ↔
        IsNegatedThrough v (operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) _)
          (g ≫ toParts (globalOperations χ hχ) _ _) e := fun e => by
    rw [IsNegatedThrough, IsNegatedThrough, sectionValue_restriction, hgp]
    simp only [Category.assoc]
  refine ⟨fun h e he => (hval e).2 ?_, fun h e he => ?_⟩
  · exact (isNegatedThrough_app v g hgβ e).1 (h _ (hg e he))
  · have hs : IsNegatedThrough v (operationPoints.base (globalOperations χ hχ)
    (globalAlgebras χ hχ) _)
        ((S₀ ≫ T₁ ≫ g) ≫ toParts (globalOperations χ hχ) _ _) e := by
      have hs := (isNegatedThrough_app v T₁ hT₁β _).1 ((hval _).1 (h _ (hT₁ _ (hS₀k e he))))
      have hs' := (isNegatedThrough_app v S₀ hS₀ e).1 hs
      simpa only [Category.assoc] using hs'
    -- homotopies over the base
    have hd := δ_eq_of_isGlobalNegationLoop χ hχ he
    have key := fun J hJ => isNegatedThrough_iff_of_homotopy v
      (r := startRoot hleaf (levelPart 1 r₁)) J hJ hd
    -- to the composite with the inverse, then to the identity
    have h₁ := (key (S₀ ▷ _ ≫ Q₁) (by
      rw [Category.assoc, hQ₁β, whiskerRight_fst_assoc, hS₀])).2
    simp only [ι₀_comp_assoc, ι₁_comp_assoc, reassoc_of% hQ₁, Category.assoc] at h₁
    have h₂ := (key (S₀ ▷ _ ≫ Q₀) (by
      rw [Category.assoc, hQ₀β, whiskerRight_fst_assoc, hS₀])).1
    simp only [ι₀_comp_assoc, ι₁_comp_assoc, reassoc_of% hQ₀, reassoc_of% hQ,
      Category.assoc] at h₂
    obtain ⟨-, J, hJ₀, hJ₁, hJβ, -⟩ := hj₀
    have h₃ := (key J (by rw [hJβ, Category.assoc, hT₀β, hS₀])).1
    simp only [hJ₀, hJ₁, Category.id_comp, Category.assoc] at h₃
    simp only [Category.assoc] at hs
    exact h₃ (h₂ (h₁ hs))

end LanglandsTheory

end
