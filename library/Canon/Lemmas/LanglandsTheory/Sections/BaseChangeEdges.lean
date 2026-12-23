import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputFibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartTransport

/-!
# Edges of a family on correspondences that are coCartesian at every point

Where the spaces over the operations depend only on the output, an edge of the family on
correspondences is coCartesian as soon as, at every point over the operation with every output, its
value from the tensor product of the inputs to the output is coCartesian: every other edge of the
points over the parts is such an edge followed by one of constant level.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main definitions and results

* `LanglandsTheory.Sections.advancePoints`: the points over the operation along the step that moves
  the level from the inputs to the outputs.
* `LanglandsTheory.Sections.isCoCartesianEdge_values_of_advancePoints`: all values are coCartesian.
* `LanglandsTheory.Sections.isCoCartesianEdge_of_advancePoints`: the criterion.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  (σ : ComposableArrows O 1)

/-- The whole operation with an output, seen at the inputs. -/
abbrev inputPart (r : Fin (π.obj (σ.obj 1)).card) : SubOperation π σ :=
  ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩

/-- The whole operation with an output, seen at the outputs. -/
abbrev outputPart (r : Fin (π.obj (σ.obj 1)).card) : SubOperation π σ :=
  ⟨0, 1, 1, Fin.zero_le _, le_rfl, r⟩

/-- The step from the inputs to the outputs. -/
def advanceHom (r : Fin (π.obj (σ.obj 1)).card) : inputPart σ r ⟶ outputPart σ r :=
  ⟨le_rfl, Fin.zero_le _, le_rfl, by
    rw [show σ.map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 _ from σ.map_id _, positionMap_id]⟩

/-- The step keeps the operation. -/
theorem partEdge_advanceHom_toOperation (r : Fin (π.obj (σ.obj 1)).card) :
    partEdge (advanceHom σ r) ≫ nerveMap (SubOperation.toOperation σ) =
      SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj (inputPart σ r))) := by
  refine SSet.yonedaEquiv.injective ?_
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Operation.Hom.ext (σ.map_id _) (σ.map_id _)

/-- The points over the operation with an output, constant along the step. -/
theorem fst_snd_toOperation (r : Fin (π.obj (σ.obj 1)).card) :
    (fst (partSpace ω (inputPart σ r)) (Δ[1] : SSet.{w}) ≫ pullback.snd _ _) ≫ ω =
      snd _ _ ≫ partEdge (advanceHom σ r) ≫ nerveMap (SubOperation.toOperation σ) := by
  rw [partEdge_advanceHom_toOperation, Category.assoc, ← pullback.condition]
  erw [SSet.comp_const]

/-- **The points over the operation with an output, along the step from the inputs to the
outputs.** -/
def advancePoints (r : Fin (π.obj (σ.obj 1)).card) :
    partSpace ω (inputPart σ r) ⊗ (Δ[1] : SSet.{w}) ⟶ partPoints ω σ :=
  partsPoints (partEdge (advanceHom σ r)) _ (fst_snd_toOperation ω σ r)

variable {ω σ} [Quasicategory B] (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β)
  (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)

omit [Quasicategory B] in
/-- **A section that is coCartesian at every point along the step is coCartesian on every edge of
points.** -/
theorem isCoCartesianEdge_values_of_advancePoints [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) {e : (correspondenceFamily ω β p) _⦋1⦌}
    (he : ∀ r (v : (partSpace ω (inputPart e.1 r)) _⦋0⦌), IsCoCartesianEdge p (e.2.1.app _
      ((advancePoints ω e.1 r).app _
        ((partSpace ω (inputPart e.1 r)).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])))))
    (a : (partPoints ω e.1) _⦋1⦌) : IsCoCartesianEdge p (e.2.1.app _ a) := by
  obtain ⟨σ, s, hs⟩ := e
  let c : (nerve (SubOperation π σ)) _⦋1⦌ :=
    (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ a
  by_cases hlev : SubOperation.IsLevelEdge c
  · exact hs.2 a hlev
  -- the step from level `0` to level `1`
  obtain ⟨x, y, f, hc⟩ := ComposableArrows.mk₁_surjective c
  rw [hc] at hlev
  obtain ⟨xf, xl, xla, hx₁, hx₂, xr⟩ := x
  obtain ⟨yf, yl, yla, hy₁, hy₂, yr⟩ := y
  have hl : xl ≤ yl := f.level_le
  obtain rfl : xl = 0 := (by decide : ∀ i j : Fin 2, i ≤ j → i ≠ j → i = 0) _ _ hl hlev
  obtain rfl : yl = 1 := (by decide : ∀ j : Fin 2, 0 ≠ j → j = 1) _ hlev
  obtain rfl : yla = 1 := le_antisymm (Fin.le_last _) hy₂
  obtain rfl : xla = 1 := le_antisymm (Fin.le_last _) f.last_le
  obtain rfl : xf = 0 := le_antisymm hx₁ (Fin.zero_le _)
  obtain rfl : xr = yr := by
    have h := f.map_root
    rw [show σ.map (homOfLE f.last_le) = 𝟙 _ from σ.map_id _, positionMap_id] at h
    exact (Option.some_injective _ h).symm
  let w : W _⦋1⦌ := (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ a
  have hw : (nerveMap (SubOperation.toOperation σ)).app (op ⦋1⦌) c = ω.app _ w := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) (op ⦋1⦌)) a
    exact h
  let g : outputPart σ xr ⟶ (⟨yf, 1, 1, hy₁, hy₂, xr⟩ : SubOperation π σ) :=
    ⟨Fin.zero_le _, le_rfl, le_rfl, f.map_root⟩
  let c₂ : (nerve (SubOperation π σ)) _⦋2⦌ := ComposableArrows.mk₂ (advanceHom σ xr) g
  have hc₂ : (nerve (SubOperation π σ)).δ 1 c₂ = c :=
    (nerve.δ₁_mk₂_eq _ _).trans ((congrArg ComposableArrows.mk₁
      (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)).trans hc.symm)
  -- the triangle of points
  have hcond : (SSet.yonedaEquiv.symm c₂ : (Δ[2] : SSet.{w}) ⟶ _) ≫
      nerveMap (SubOperation.toOperation σ) = SSet.yonedaEquiv.symm (W.σ 0 w) ≫ ω := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
    refine congrArg SSet.yonedaEquiv.symm ?_
    rw [σ_naturality_apply, ← hw, hc]
    refine nerve_ext_two ?_ ?_
    · rw [← δ_naturality_apply, nerve.δ₂_mk₂_eq]
      refine Eq.trans ?_ (δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _).symm
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans (b := (SubOperation.toOperation σ).map (𝟙 (inputPart σ xr))) ?_ ?_
      · exact Operation.Hom.ext rfl rfl
      · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · rw [← δ_naturality_apply, nerve.δ₀_mk₂_eq]
      refine Eq.trans ?_ (δ_comp_σ_self_apply (n := 1) (0 : Fin 2) _).symm
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact Operation.Hom.ext rfl rfl
  let T : (Δ[2] : SSet.{w}) ⟶ partPoints ω σ :=
    pullback.lift (SSet.yonedaEquiv.symm c₂) (SSet.yonedaEquiv.symm (W.σ 0 w)) hcond
  let t : (partPoints ω σ) _⦋2⦌ := SSet.yonedaEquiv T
  have ht₁ : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ t = c₂ := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have ht₂ : (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ t = W.σ 0 w := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have hext : ∀ {a a' : (partPoints ω σ) _⦋1⦌},
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ a =
        (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ a' →
      (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ a =
        (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ a' → a = a' :=
    fun h h' => InfinityCat.app_ext_of_isPullback (IsPullback.of_hasPullback _ _) h h'
  -- its first side is a point along the step
  have hcond₀ : (SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj (inputPart σ xr))) :
      (Δ[0] : SSet.{w}) ⟶ nerve (Operation π)) =
        SSet.yonedaEquiv.symm (W.δ 1 w) ≫ ω := by
    rw [SSet.yonedaEquiv_symm_comp]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, δ_naturality_apply ω, ← hw, hc]
    exact ComposableArrows.ext₀ rfl
  let v : (partSpace ω (inputPart σ xr)) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (𝟙 _) (SSet.yonedaEquiv.symm (W.δ 1 w))
      ((Category.id_comp _).trans hcond₀))
  have hv : (pullback.snd (SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj
      (inputPart σ xr)))) ω).app _ v = W.δ 1 w := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have hfirst : (partPoints ω σ).δ 2 t = (advancePoints ω σ xr).app _
      ((partSpace ω (inputPart σ xr)).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])) := by
    refine hext ?_ ?_
    · refine ((δ_naturality_apply _ _ _).trans ((congrArg _ ht₁).trans
        (nerve.δ₂_mk₂_eq _ _))).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_fst (f := nerveMap (SubOperation.toOperation σ)) (g := ω) _ _ _).symm _) _)
      change _ = (partEdge (advanceHom σ xr)).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
      rfl
    · refine ((δ_naturality_apply _ _ _).trans ((congrArg _ ht₂).trans
        (δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) w))).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_snd (f := nerveMap (SubOperation.toOperation σ)) (g := ω) _ _ _).symm _) _)
      change _ = (pullback.snd _ ω).app _ ((partSpace ω (inputPart σ xr)).σ 0 v)
      rw [σ_naturality_apply, hv]
  have hlong : (partPoints ω σ).δ 1 t = a := by
    refine hext ?_ ?_
    · rw [δ_naturality_apply, ht₁]
      exact hc₂
    · rw [δ_naturality_apply, ht₂]
      exact δ_comp_σ_succ_apply (n := 1) (0 : Fin 2) w
  refine hlong ▸ ?_
  have h₂ : IsCoCartesianEdge p (E.δ 2 (s.app _ t)) := by
    rw [← δ_naturality_apply, hfirst]
    exact he xr v
  have h₀ : IsCoCartesianEdge p (E.δ 0 (s.app _ t)) := by
    rw [← δ_naturality_apply]
    refine hs.2 _ ?_
    rw [δ_naturality_apply, ht₁, nerve.δ₀_mk₂_eq]
    rfl
  rw [δ_naturality_apply]
  exact Straightening.isCoCartesianEdge_long hp _ h₂ h₀

include hW hO hp hpart in
/-- **An edge that is coCartesian at every point over its operation is coCartesian.** -/
theorem isCoCartesianEdge_of_advancePoints {e : (correspondenceFamily ω β p) _⦋1⦌}
    (he : ∀ r (v : (partSpace ω (inputPart e.1 r)) _⦋0⦌), IsCoCartesianEdge p (e.2.1.app _
      ((advancePoints ω e.1 r).app _
        ((partSpace ω (inputPart e.1 r)).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1]))))) :
    IsCoCartesianEdge (correspondenceFamily.proj ω β p) e := by
  have := quasicategory_tensor_NFin B
  exact isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
    (extendsFromEdge_of_coCartesian hW hO hp hpart
      (isCoCartesianEdge_values_of_advancePoints hp he))

end LanglandsTheory.Sections

end
