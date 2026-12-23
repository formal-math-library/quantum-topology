/-
The bar resolution of modules splits after forgetting.
-/
import Canon.InfinityCat.SplitSimplicialObject
import Canon.Lemmas.InfinityCat.BarResolution.Proofs.LeftModules

/-!
# The bar resolution after forgetting

Let `r : M ⟶ A` be left tensored over `p` and `B` the bar resolution of the left modules over an
algebra `a`.  At every module the underlying objects of the resolution form a split augmented
simplicial object, so the simplicial object is split after forgetting and its cone stays a colimit
cocone (Lurie, *Higher algebra*, Example 4.7.3.5 and the proof of Lemma 4.7.3.13).

## Main results

* `InfinityCat.IsLeftTensored.exists_split_forget`: the splitting.
* `InfinityCat.IsLeftTensored.isGSplit_barResolution`: the simplicial object is split after
  forgetting.
* `InfinityCat.IsLeftTensored.isColimitCocone_barResolution_forget`: its cone stays a colimit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace IsLeftTensored

open BarWedge

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {a : (algebraObjects p) _⦋0⦌}
  {B : nerve AugBotDelta.{u}ᵒᵖ ⊗ leftModulesOver p r a ⟶ leftModulesOver p r a}
  {l : Δ[1] ⊗ Shape (leftModulesOver p r a) ⟶ M}

/-- The underlying objects of the bar resolution of a module extend to all maps that keep the
least element. -/
theorem exists_split_forget (h : IsLeftTensored p r)
    (hl : IsBarLift r (MonoidalClosed.uncurry (leftModulesOverι p r a)) l)
    (hB : B ≫ leftModulesOverι p r a = barFamily l) (ℓ : (leftModulesOver p r a) _⦋0⦌) :
    ∃ W : nerve BotDelta.{u}ᵒᵖ ⟶ (tensoredUnderlying p r : SSet.{u}),
      nerveMap AugBotDelta.toBot.{u}.op ≫ W =
        lift (𝟙 _) (SSet.const ℓ) ≫ B ≫ leftModulesForget p r a := by
  have := h.quasicategory_base
  have := h.innerFibration
  have : Quasicategory M := quasicategory_of_innerFibration r
  let X : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  obtain ⟨D, hDr, hD⟩ := hl.exists_split X ℓ
  have hDp : D ≫ r ≫ p = SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    rw [reassoc_of% hDr, SSet.const_comp]
    refine congrArg SSet.const ?_
    rw [uncurry_leftModulesOverι_comp]
    exact congrArg (fun φ : NDelta.{u} 1 ⟶ NDelta.{u} 1 => φ.app (op ⦋0⦌) (nerveEquiv.symm X))
      ((vertex_mem_fullSubcomplex_iff _).1 a.2.2).1
  refine ⟨Subcomplex.lift D (range_le_fibre _ _ _ hDp), ?_⟩
  rw [← cancel_mono (tensoredUnderlying p r).ι, Category.assoc, Subcomplex.lift_ι, hD]
  simp only [leftModulesForget, leftModulesUnderlyingMap, Category.assoc]
  conv_rhs => enter [2, 2]; erw [Subcomplex.lift_ι]
  refine Eq.trans ?_ (congrArg (lift (𝟙 _) (SSet.const ℓ) ≫ ·)
    ((congrArg (· ≫ evalVertex M (NDelta.pt fun _ => ⦋0⦌)) hB).symm.trans
      (by simp only [leftModulesOverι, Category.assoc])))
  rw [barFamily, evalVertex]
  ext d y
  rfl

/-- **The bar resolution is split after forgetting.** -/
theorem isGSplit_barResolution (h : IsLeftTensored p r)
    (hl : IsBarLift r (MonoidalClosed.uncurry (leftModulesOverι p r a)) l)
    (hB : B ≫ leftModulesOverι p r a = barFamily l) (ℓ : (leftModulesOver p r a) _⦋0⦌) :
    IsGSplit (leftModulesForget p r a)
      (nerveMap AugBotDelta.ofDelta.{u}.op ≫ lift (𝟙 _) (SSet.const ℓ) ≫ B) := by
  obtain ⟨W, hW⟩ := h.exists_split_forget hl hB ℓ
  refine ⟨W, ?_⟩
  refine Eq.trans ?_ ((congrArg (nerveMap AugBotDelta.ofDelta.{u}.op ≫ ·) hW).trans
    (by simp only [Category.assoc] : _ =
      (nerveMap AugBotDelta.ofDelta.{u}.op ≫ lift (𝟙 _) (SSet.const ℓ) ≫ B) ≫
        leftModulesForget p r a))
  rfl

/-- The cone of the bar resolution of a module stays a colimit cocone after forgetting. -/
theorem isColimitCocone_barResolution_forget (h : IsLeftTensored p r)
    (hl : IsBarLift r (MonoidalClosed.uncurry (leftModulesOverι p r a)) l)
    (hB : B ≫ leftModulesOverι p r a = barFamily l)
    (haug : lift (SSet.const (nerveEquiv.symm (op AugBotDelta.augmentation))) (𝟙 _) ≫ B = 𝟙 _)
    (ℓ : (leftModulesOver p r a) _⦋0⦌) :
    IsColimitCocone ((lift AugBotDelta.cocone (SSet.const ℓ) ≫ B) ≫ leftModulesForget p r a)
      ((leftModulesForget p r a).app _ ℓ) := by
  have hq := h.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := inferInstance
  obtain ⟨W, hW⟩ := h.exists_split_forget hl hB ℓ
  have hc : (lift AugBotDelta.cocone (SSet.const ℓ) ≫ B) ≫ leftModulesForget p r a =
      nerveMap BotDelta.addBot.{u}.op ▷ Δ[1] ≫ nerveHomotopy BotDelta.toAugmentation ≫ W := by
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ W) AugBotDelta.cocone_comp_toBot).trans (Category.assoc _ _ _)))
    rw [hW, ← Category.assoc AugBotDelta.cocone, comp_lift, Category.comp_id, comp_const,
      Category.assoc]
  rw [hc]
  have e := congrArg (fun φ : nerve AugBotDelta.{u}ᵒᵖ ⟶ (tensoredUnderlying p r : SSet.{u}) =>
    φ.app (op ⦋0⦌) (nerveEquiv.symm (op AugBotDelta.augmentation))) hW
  let v : (nerve AugBotDelta.{u}ᵒᵖ) _⦋0⦌ := nerveEquiv.symm (op AugBotDelta.augmentation)
  have hv : ℓ = B.app (op ⦋0⦌) (v, (SSet.const ℓ : nerve AugBotDelta.{u}ᵒᵖ ⟶ _).app (op ⦋0⦌) v) :=
    (congrArg (fun φ : leftModulesOver p r a ⟶ leftModulesOver p r a => φ.app (op ⦋0⦌) ℓ)
      haug).symm.trans (congrArg (B.app (op ⦋0⦌)) (show
        (((SSet.const v : leftModulesOver p r a ⟶ _).app (op ⦋0⦌) ℓ, ℓ) :
          (nerve AugBotDelta.{u}ᵒᵖ ⊗ leftModulesOver p r a) _⦋0⦌) = _ from
        Prod.ext (const_app_vertex v ℓ) (const_app_vertex ℓ v).symm))
  have e' := (congrArg ((leftModulesForget p r a).app (op ⦋0⦌)) hv).trans e.symm
  exact (congrArg (fun z => IsColimitCocone _ z) e').mpr (isColimitCocone_splitAugmented W)

end IsLeftTensored

end InfinityCat
