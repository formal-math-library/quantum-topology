import Canon.Lemmas.InfinityCat.PrLDuality.ArrowFamilies
import Canon.Lemmas.InfinityCat.RightComplete.CoverTowers
import Canon.Lemmas.InfinityCat.RightComplete.TopEvaluation
import Canon.Lemmas.InfinityCat.RightComplete.TruncationUniversal
import Canon.Lemmas.InfinityCat.Stable.TruncationArrow
import Canon.Lemmas.InfinityCat.TerminalArrowHorn
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts

/-!
# The tower of the covers of an object

The covers `τ_{≥ -k} x → x` of a t-structure form a cover system.  So the last term is an
equivalence from the towers of covers with a last term to the stable infinity-category, and an
inverse of it sends each object to the tower of its covers.  Forgetting the last term gives a tower
of the right completion.

See more: Lurie, *Higher algebra*, Section 1.2.1.

## Main results

* `InfinityCat.isCoverSystem_truncationEdge`: the cover system of a t-structure.
* `InfinityCat.exists_section_lastTerm`: towers of covers with a last term are objects.
* `InfinityCat.forgetLastTerm`: forgetting the last term.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)
include h

/-- A truncation edge at `k` is a truncation arrow of the t-structure in degree `-k`. -/
theorem IsTruncationEdge.isTruncationArrow {k : ℤ} {e : Δ[1] ⟶ C}
    (he : IsTruncationEdge C P Q k e) :
    IsTruncationArrow (connectiveFrom C P (-k)) (coconnectiveUpTo C Q (-k)) e := by
  obtain ⟨F, hF, he, h₀, y, hy, hy'⟩ := he
  have := h.isStableCategory.quasicategory
  obtain ⟨q, hq⟩ := exists_isSuspension h.isStableCategory (squareCorner C F 1 1)
  refine ⟨homOfVertex F, he, hF.1, hF.2, h₀, q, ⟨y, hy, ?_⟩, hq⟩
  have := SatakeTheory.DerivedFoundations.isShift_add h.isStableCategory hy'
    (show IsShift C 1 _ q from ⟨q, hq, ⟨Iso.refl _⟩⟩)
  rwa [show -(k + 1) + 1 = -k by ring] at this

open RightCompleteness in
/-- A final horn at a truncation edge fills when its other vertices have the degrees of the
cover. -/
theorem IsTruncationEdge.exists_filler {k : ℤ} (n : ℕ)
    (σ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ C)
    (he : IsTruncationEdge C P Q k (yonedaEquiv.symm (σ.app _ (NerveCone.lastEdge n))))
    (hσ : ∀ v : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋0⦌, v.1 0 ≠ Fin.last (n + 2) →
      σ.app _ v ∈ connectiveFrom C P (-k)) :
    ∃ l : Δ[n + 2] ⟶ C, Λ[n + 2, Fin.last (n + 2)].ι ≫ l = σ := by
  have := h.isStableCategory.quasicategory
  obtain ⟨x, t, ht, het⟩ := (he.isTruncationArrow h).exists_coreflection
    (FurtherTheory.isTStructure_degree h (-k))
  let F : (fullSubcomplex C (connectiveFrom C P (-k)) : SSet.{u}) ⟶ C := (fullSubcomplex C _).ι
  have hT := isTerminalArrow_of_isStronglyFinal t ht
  have hα : arrowAt (lift (snd Δ[1] Δ[0]) (fst Δ[1] Δ[0]) ≫
      overObjects.homotopy (yonedaEquiv.symm t)) (stdSimplex.obj₀Equiv.symm 0) =
        σ.app _ (NerveCone.lastEdge n) := by
    rw [arrowAt, ← Category.assoc, comp_lift, lift_snd, lift_fst, ← het, Equiv.apply_symm_apply]
  rw [hα] at hT
  let s₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ (fullSubcomplex C (connectiveFrom C P (-k)) : SSet.{u}) :=
    Subcomplex.lift (faceBoundary n ≫ σ) (range_le_fullSubcomplex _ fun v => by
      refine hσ ((faceBoundary n).app _ v) fun hv => ?_
      exact (Fin.castSucc_lt_last (stdSimplex.asOrderHom v.1 0)).ne
        ((asOrderHom_δ_last_app _ v.1 0).symm.trans hv))
  obtain ⟨-, l, -, hl, -⟩ := IsTerminalArrow.exists_horn_last_extension (F := F) s₀ σ
    (Subcomplex.lift_ι _ _).symm fun e he₀ he₁ => by
      obtain rfl : e = NerveCone.lastEdge n := Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by
        fin_cases i
        · exact Fin.ext he₀
        · exact Fin.ext he₁)
      convert hT using 1
      refine Subtype.ext ?_
      have h₀ := congrArg (fun f => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) het
      have h₁ := congrArg (fun f => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (overObjects.ι₀_homotopy (yonedaEquiv.symm t))
      have h₂ : (faceBoundary n).app (op ⦋0⦌) (boundaryVertex n (Fin.last (n + 1))) =
          (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).δ 1 (NerveCone.lastEdge n) :=
        Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by
          fin_cases i
          exact asOrderHom_δ_last_app _ _ _)
      refine (congrArg (σ.app (op ⦋0⦌)) h₂).trans ((SSet.δ_naturality_apply σ 1 _).trans
        ((yonedaEquiv_symm_app_vertex_zero _).symm.trans (h₀.trans ?_)))
      refine Eq.trans ?_ (h₁.trans ?_)
      · exact congrArg ((overObjects.homotopy (yonedaEquiv.symm t)).app (op ⦋0⦌))
          (Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
            (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
      · exact congrArg (fun v => ((overObjects.base F x).app (op ⦋0⦌) v).1)
          ((congrArg (fun f => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
            (yonedaEquiv_symm_zero t)).trans (const_app_zero t _))
  exact ⟨l, hl⟩

open RightCompleteness in
/-- **The truncation edges of a t-structure form a cover system.** -/
theorem isCoverSystem_truncationEdge :
    IsCoverSystem (fun k => connectiveFrom C P (-k))
      fun k e => IsTruncationEdge C P Q k (yonedaEquiv.symm e) where
  mono k l hkl := SatakeTheory.DerivedFoundations.connectiveFrom_antitone h (neg_le_neg hkl)
  src_mem {k e} he := ((isTruncationEdge_iff_bijective h k (Edge.mk e rfl rfl)).1 he).1
  exists_cover k x := by
    obtain ⟨y, e, he⟩ := exists_isTruncationEdge h k x
    exact ⟨e.edge, he, e.tgt_eq⟩
  of_comp {k l} hkl t h₁ h₀ := by
    obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, c, rfl⟩ := Edge.CompStruct.exists_of_simplex t
    rw [c.d₁, isTruncationEdge_iff_bijective h] at h₁
    rw [c.d₀, isTruncationEdge_iff_bijective h] at h₀
    rw [c.d₂, isTruncationEdge_iff_bijective h]
    refine ⟨h₁.1, fun w hw => ?_⟩
    have hl := h₀.2 w (SatakeTheory.DerivedFoundations.connectiveFrom_antitone h (neg_le_neg hkl) hw)
    refine (Function.Bijective.of_comp_iff' hl _).1 ?_
    convert h₁.2 w hw using 2 with g
    exact (Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) (Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated))
  fill k n σ he hσ := IsTruncationEdge.exists_filler h n σ he hσ

omit h in
/-- The value of a map at the edge of an inequality. -/
theorem orderEdge_comp {I : Type u} [Preorder I] {a b : I} (hab : a ≤ b) (G : nerve I ⟶ C) :
    orderEdge hab ≫ G = yonedaEquiv.symm (G.app _ (ComposableArrows.mk₁ (homOfLE hab))) :=
  yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    ((congrArg (G.app _) (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm))

open RightCompleteness in
omit h in
variable (C P Q) in
/-- The towers of covers with a last term. -/
theorem coverTowers_eq_isCoverTower :
    coverTowers C P Q = fullSubcomplex _ {G | IsCoverTower
      (fun k e => IsTruncationEdge C P Q k (yonedaEquiv.symm e)) (homOfVertex G)} := by
  refine congrArg (fullSubcomplex _) (Set.ext fun G => ?_)
  simp only [Set.mem_ofPred_eq, orderEdge_comp]
  exact Iff.rfl

open RightCompleteness in
/-- The last term of a tower of covers is a trivial fibration. -/
theorem hasLiftingProperty_lastTerm (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((coverTowers C P Q).ι ≫ SSet.evalAt C (nerveEquiv.symm top)) := by
  have := h.isStableCategory.quasicategory
  rw [coverTowers_eq_isCoverTower]
  exact hasLiftingProperty_evalTop (isCoverSystem_truncationEdge h) n

omit h in
variable (C P Q) in
/-- Forgetting the last term of a tower of covers gives a tower of the right completion. -/
def forgetLastTerm : (coverTowers C P Q : SSet.{u}) ⟶ (rightCompletion C P Q : SSet.{u}) :=
  Subcomplex.lift ((coverTowers C P Q).ι ≫ (pre integersToTop).app C)
    (range_le_fullSubcomplex _ fun G k l hkl => by
      convert ((vertex_mem_fullSubcomplex_iff _).1 G.2).1 k l hkl using 1
      change _ ≫ homOfVertex (((pre integersToTop).app C).app _ G.1) = _
      rw [homOfVertex_pre_app_vertex, orderEdge_comp, orderEdge_comp]
      refine congrArg (fun e => yonedaEquiv.symm ((homOfVertex G.1).app (op ⦋1⦌) e)) ?_
      exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

omit h in
variable (C P Q) in
theorem forgetLastTerm_comp_ι : forgetLastTerm C P Q ≫ (rightCompletion C P Q).ι =
    (coverTowers C P Q).ι ≫ (pre integersToTop).app C :=
  Subcomplex.lift_ι _ _

/-- **The last term is an equivalence** from the towers of covers with a last term: it has a
section which is an equivalence, and sends each object to the tower of its covers. -/
theorem exists_section_lastTerm : ∃ s : C ⟶ (coverTowers C P Q : SSet.{u}), IsEquivalence s ∧
    s ≫ (coverTowers C P Q).ι ≫
      SSet.evalAt C (nerveEquiv.symm (ULift.up (⊤ : WithTop ℤ))) = 𝟙 C := by
  have := h.isStableCategory.quasicategory
  have : Quasicategory (coverTowers C P Q : SSet.{u}) := quasicategory_fullSubcomplex _
  have hlift := hasLiftingProperty_lastTerm h
  obtain ⟨s, -, hs, -⟩ := exists_section_homotopy_over _ hlift
  refine ⟨s, IsEquivalence.of_comp_right (isEquivalence_of_trivialFibration _ hlift) ?_, hs⟩
  rw [hs]
  exact isEquivalence_of_isIso _

end InfinityCat

end
