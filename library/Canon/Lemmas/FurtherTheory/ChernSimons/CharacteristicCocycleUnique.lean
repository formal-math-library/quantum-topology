/-
A classifying map has one characteristic differential cocycle.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.CharacteristicCocycle

/-!
# The characteristic cocycle of a classifying map

* `FurtherTheory.CharacteristicCocycle.map_injective`: a characteristic cocycle is determined by its
  classifying map.
* `FurtherTheory.CharacteristicCocycle.existsUnique_map_eq`: every classifying map has exactly one.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.CharacteristicCocycle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : ChernSimons.UniversalData I G ξ lam}
  {hA : P.IsConnection I IP hP A} {n : ℕ}
  {γ : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (n + 1)} {u : UniversalCocycle D γ}

/-- A characteristic cocycle is determined by its classifying map. -/
theorem map_injective :
    Function.Injective (CharacteristicCocycle.map : CharacteristicCocycle D hA u → _) := by
  intro x y h
  have hbase : x.base = y.base := by
    refine P.surjective_proj.injective_comp_right (funext fun p => ?_)
    exact (x.base_proj p).trans ((congrArg (fun F => D.bundle.proj (F p)) h).trans
      (y.base_proj p).symm)
  have htrans : x.transgression = y.transgression :=
    ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP
      (by rw [x.pullback_transgression, y.pullback_transgression, h])
  have hcurv : x.curvature = y.curvature :=
    ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP
      (x.pullback_curvature.trans y.pullback_curvature.symm)
  have hpush : ∀ k, pushChain x.contMDiff_base k = pushChain y.contMDiff_base k := fun k => by
    congr
  have hcoc : x.cocycle = y.cocycle := Subtype.ext (LinearMap.ext fun C => by
    rw [x.cocycle_eq, y.cocycle_eq, hpush])
  have hcoch : x.cochain = y.cochain := AddMonoidHom.ext fun C => by
    rw [x.cochain_eq, y.cochain_eq, hpush, htrans]
  cases x
  cases y
  cases h
  cases hbase
  cases htrans
  cases hcurv
  cases hcoc
  cases hcoch
  rfl

/-- **Every classifying map has exactly one characteristic cocycle.** -/
theorem existsUnique_map_eq {F : P.E → D.bundle.E} (hF : ContMDiff IP D.IP ∞ F)
    (hFg : ∀ (g : G) p, F (op g • p) = op g • F p) :
    ∃! x : CharacteristicCocycle D hA u, x.map = F := by
  obtain ⟨x, hx⟩ := exists_of_map hA u hF hFg
  exact ⟨x, hx, fun y hy => map_injective (hy.trans hx.symm)⟩

end FurtherTheory.CharacteristicCocycle

end
