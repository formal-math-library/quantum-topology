import Canon.Lemmas.FurtherTheory.StolzTeichner.Summand
import Canon.Lemmas.FurtherTheory.StolzTeichner.MapFamily

/-!
# Topological algebras as families

A complete locally convex algebra with a grading is a family over the point.

## Main definitions

* `FurtherTheory.ModuleSheaf.ofAlgebra f hPc hP`: the family, concentrated at a point of a
  supermanifold, with its multiplication `mulAlgebra f hPc hP`.

## Main results

* `FurtherTheory.ModuleSheaf.existsUnique_hom_point`: the maps of families over a point.
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory.ModuleSheaf

open CSManifold

variable {S : CSManifold.{0}} {q : ℕ} (f : CSManifold.Hom (superDomain 0 q ⊤) S)
  {E : Type} [Ring E] [Algebra ℂ E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
  [ContinuousSMul ℂ E] [CompleteSpace E] [T2Space E] [LocallyConvexSpace ℝ E]
  {P : E →ₐ[ℂ] E} (hPc : Continuous P) (hP : ∀ x, P (P x) = x)

theorem algebraMapInv_involute (v : ExteriorAlgebra ℂ (Fin q → ℂ)) :
    ExteriorAlgebra.algebraMapInv (CliffordAlgebra.involute v) = ExteriorAlgebra.algebraMapInv v :=
  DFunLike.congr_fun (f := ExteriorAlgebra.algebraMapInv.comp CliffordAlgebra.involute)
    (ExteriorAlgebra.hom_ext (LinearMap.ext fun w => by simp [ExteriorAlgebra.algebraMapInv])) v

/-- A graded topological algebra as a family over a supermanifold, concentrated at a point. -/
def ofAlgebra : ModuleSheaf S :=
  directImage f (mapFamily ⊤
    ((Algebra.ofId ℂ (Module.End ℂ E)).comp ExteriorAlgebra.algebraMapInv)
    (fun v => continuous_const_smul (ExteriorAlgebra.algebraMapInv v)) ⟨P.toLinearMap, hPc⟩ hP
    fun v x => (map_smul P _ _).trans (congrArg (· • P x) (algebraMapInv_involute v).symm))

/-- Its multiplication. -/
def mulAlgebra : Bilinear (ofAlgebra f hPc hP) (ofAlgebra f hPc hP) (ofAlgebra f hPc hP) where
  app U := LinearMap.mul ℂ (Opens.comap f.toContinuousMap U → E)
  continuous U := continuous_mul (M := Opens.comap f.toContinuousMap U → E)
  natural _ _ _ := rfl
  app_smul_left U a x y := funext fun w => smul_mul_assoc _ _ _
  app_smul_right_even U a x y _ := funext fun w => mul_smul_comm _ _ _
  app_smul_right_odd U a x y h := funext fun w => by
    have e : ExteriorAlgebra.algebraMapInv (values _ (f.pullback U a) w) = 0 := by
      have h₁ : CliffordAlgebra.involute (values _ (f.pullback U a) w) =
          -values _ (f.pullback U a) w :=
        congrFun (congrArg (values _) (((f.pullback U).map_parity a).symm.trans
          ((congrArg (f.pullback U).toAlgHom h).trans (map_neg _ _)))) w
      have h₂ := (algebraMapInv_involute _).symm.trans (congrArg ExteriorAlgebra.algebraMapInv h₁)
      exact self_eq_neg.1 (h₂.trans (map_neg _ _))
    have h' (z : E) : ExteriorAlgebra.algebraMapInv (values _ (f.pullback U a) w) • z = 0 := by
      rw [e, zero_smul]
    exact (congrArg (x w * ·) (h' (y w))).trans ((mul_zero _).trans (h' _).symm)
  app_parity U x y := funext fun w => map_mul P _ _

/-- Over a point a map of families is a continuous linear map of global sections that respects the
grading. -/
theorem existsUnique_hom_point (hS : ∀ (U : Opens S.space) x, x ∈ U → U = ⊤)
    (hc : ∀ a : S.functions ⊤, ∃ c : ℂ, a = algebraMap ℂ _ c) {V W : ModuleSheaf S}
    {F : V.sections ⊤ →ₗ[ℂ] W.sections ⊤} (hF : Continuous F)
    (hp : ∀ x, F (V.parity ⊤ x) = W.parity ⊤ (F x)) :
    ∃! L : Hom (.id S) V W, ∀ x, L.app ⊤ x = F x := by
  classical
  let app (U : Opens S.space) : V.sections U →+ W.sections U := if h : ⊤ ≤ U then
    ((W.restrict le_top).comp (F.comp (V.restrict h))).toAddMonoidHom else 0
  have h₁ (x) : app ⊤ x = F x := by
    simp only [app, dif_pos le_rfl]
    exact (W.restrict_refl ⊤ _).trans (congrArg F (V.restrict_refl ⊤ x))
  have h₀ (U : Opens S.space) : U = ⊤ ∨ ∀ x, x ∉ U :=
    or_iff_not_imp_right.2 fun h => by
      push Not at h
      exact hS U _ h.choose_spec
  refine ⟨{
    app := app
    continuous := fun U => ?_
    natural := fun {U U'} h x => ?_
    app_smul := fun U a x => ?_
    app_parity := fun U x => ?_ }, h₁, fun L hL => Hom.ext_app fun U x => ?_⟩
  · rcases h₀ U with rfl | hU
    · exact hF.congr fun x => (h₁ x).symm
    · exact continuous_const.congr fun x => W.eq_of_isEmpty hU 0 _
  · rcases h₀ U with rfl | hU
    · obtain rfl := top_unique h
      exact (congrArg (app ⊤) (V.restrict_refl ⊤ x)).trans (W.restrict_refl ⊤ _).symm
    · exact W.eq_of_isEmpty hU _ _
  · rcases h₀ U with rfl | hU
    · obtain ⟨c, rfl⟩ := hc a
      refine (congrArg (app ⊤) (algebraMap_smul (S.functions ⊤) c (show V.sections ⊤ from x))).trans
        ((h₁ _).trans ?_)
      exact (map_smul F c x).trans ((congrArg (c • ·) (h₁ x)).symm.trans
        (algebraMap_smul (S.functions ⊤) c (app ⊤ x)).symm)
    · exact W.eq_of_isEmpty hU _ _
  · rcases h₀ U with rfl | hU
    · exact (h₁ _).trans ((hp x).trans (congrArg _ (h₁ x).symm))
    · exact W.eq_of_isEmpty hU _ _
  · rcases h₀ U with rfl | hU
    · exact (hL x).trans (h₁ x).symm
    · exact W.eq_of_isEmpty hU _ _

end FurtherTheory.ModuleSheaf

end
