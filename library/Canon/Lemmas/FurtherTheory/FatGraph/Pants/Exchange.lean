import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.Lemmas.DefectTQFT.AGS.StandardModelGroup
import Canon.Lemmas.FurtherTheory.FatGraph.Pants.Turns
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# The exchange of two punctures

An inversion of the plane without the origin exchanges its two punctures, the origin and infinity.
The automorphisms of the free group on the two loops that lift it exchange the marked points, and
the lifts of the identity keep them.

## Main results

* `FurtherTheory.FatGraph.Pants.isInducedAlong_iff`: a homeomorphism that multiplies the turns of
  the loops by a number acts by the automorphisms that do so.
* `FurtherTheory.FatGraph.Pants.exists_isLift_exchange`: the lifts of the identity and of the
  inversion.
-/

open Set Function Metric TopologicalSpace FactorizationHomology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FatGraph.Pants

open DefectTQFT.AGS Annulus

/-- The number of turns of a loop round the origin. -/
def winding (u : puncturedPlane) : FundamentalGroup puncturedPlane u ≃* Multiplicative ℤ :=
  planeWinding u

/-- The turns of an element of the free group on the two loops round the origin. -/
def turns : FreeGroup (Fin (2 * 0 + 2)) →* Multiplicative ℤ :=
  FreeGroup.lift ![Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1]

theorem winding_graphClassHom (a : FreeGroup (Fin (2 * 0 + 2))) :
    winding _ (Concat.map pantsMap rfl (graphClassHom (standardPattern 0 2) a)).unop = turns a := by
  let N : FreeGroup (Fin (2 * 0 + 2)) →* Multiplicative ℤ := MonoidHom.mk' (fun a =>
    winding _ (Concat.map pantsMap rfl (graphClassHom (standardPattern 0 2) a)).unop) fun a b => by
      rw [map_mul, map_mul, MulOpposite.unop_mul, map_mul, mul_comm]
  refine DFunLike.congr_fun (show N = turns from FreeGroup.ext_hom _ _ fun i => ?_) a
  show winding _ (Concat.map pantsMap rfl (graphClassHom (standardPattern 0 2) (.of i))).unop = _
  rw [graphClassHom, FreeGroup.lift_apply_of, map_concat_mk, turns, FreeGroup.lift_apply_of]
  match i with
  | 0 => exact planeWinding_zero
  | 1 => exact planeWinding_one

/-- An automorphism is induced by a homeomorphism that multiplies the turns by `ε` exactly when it
multiplies them by `ε`. -/
theorem isInducedAlong_iff {f : puncturedPlane ≃ₜ puncturedPlane} {ε : ℤ}
    (hf : ∀ u a, winding (f u) (FundamentalGroup.map (f : C(puncturedPlane, puncturedPlane)) u a) =
      winding u a ^ ε) (ρ : MulAut (FreeGroup (Fin (2 * 0 + 2)))) :
    IsInducedAlong pantsMap f ρ ↔ ∀ a, turns (ρ a) = turns a ^ ε := by
  have : PathConnectedSpace puncturedPlane :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0)
  have key : ∀ (γ : Path (f (pantsMap (basePoint (standardPattern 0 2))))
      (pantsMap (basePoint (standardPattern 0 2)))) a,
      winding _ (Concat.basepointChange γ (Concat.map (f : C(puncturedPlane, puncturedPlane)) rfl
        (Concat.map pantsMap rfl (graphClassHom (standardPattern 0 2) a)))).unop = turns a ^ ε := by
    intro γ a
    refine (planeWinding_mulEquivOfPath γ _).trans ?_
    rw [← winding_graphClassHom, ← hf]
    exact congrArg (winding _) (mapOfEq_rfl _ _ _)
  constructor
  · rintro ⟨γ, hγ⟩ a
    rw [← winding_graphClassHom, hγ, key]
  · intro h
    refine ⟨PathConnectedSpace.somePath _ _, fun a => MulOpposite.unop_injective
      ((winding _).injective ?_)⟩
    rw [key, ← h, winding_graphClassHom]

/-- The inversion exchanges the origin and infinity. -/
theorem exists_exchange : ∃ f : Surface.diffeoGroup
    ((Manifold.Orientation.euclidean 2).restrictOpens puncturedPlane) (∅ : Set puncturedPlane),
      ∀ v, ((f : puncturedPlane ≃ₜ puncturedPlane) v : Plane) = exchange v := by
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (V := puncturedPlane) (U := puncturedPlane)
    (fun v hv => isLocalDiffeomorphAt_exchange hv) exchange_injective.injOn
      (Subset.antisymm (image_subset_iff.2 fun v hv => exchange_ne_zero hv) fun v hv =>
        ⟨exchange v, exchange_ne_zero hv, exchange_exchange hv⟩)
  refine ⟨⟨Φ.toHomeomorph, ⟨⟨Φ.contMDiff_toFun, Φ.contMDiff_invFun, ?_⟩, fun x hx => ?_⟩,
    Set.image_empty _⟩, hΦ⟩
  · exact Manifold.Orientation.preserves_restrictOpens_of_comp hΦ
      (fun v => Φ.mdifferentiable (by simp) v)
      (fun v hv => (isLocalDiffeomorphAt_exchange hv).mdifferentiableAt (by simp))
      fun v hv => preservesAt_exchange hv
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

theorem isCiliumFilled_pantsGraph : IsCiliumFilled pantsGraph := fun v hv hv' => by
  have e : connectedComponentIn (range pantsGraph.toMap)ᶜ v = disc :=
    component_disc (mem_disc_of_mem_closure hv hv')
  obtain ⟨f⟩ := nonempty_disc_homeomorph
  have : CompactSpace ↥(closedBall (0 : Plane) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  rw [e]
  exact isCompact_iff_compactSpace.2 f.symm.compactSpace

theorem isOfType_puncturedPlane : Surface.IsOfType puncturedPlane 0 0 2 := by
  classical
  have h := Surface.isOfType_plane.compl_finset ({0} : Finset (EuclideanSpace ℝ (Fin 2)))
  rw [Finset.card_singleton] at h
  exact h.of_homeomorph ((Homeomorph.refl _).subtype fun v => not_congr Finset.mem_singleton)

/-- A lift of a diffeomorphism that multiplies the turns by `1` keeps the marked points, one of a
diffeomorphism that multiplies them by `-1` exchanges them. -/
theorem isLift_pantsGraph_iff {f : Surface.diffeoGroup
    ((Manifold.Orientation.euclidean 2).restrictOpens puncturedPlane) (∅ : Set puncturedPlane)}
    {p : Prop} [Decidable p] (hf : ∀ u a, winding ((f : puncturedPlane ≃ₜ puncturedPlane) u)
      (FundamentalGroup.map ((f : puncturedPlane ≃ₜ puncturedPlane) :
        C(puncturedPlane, puncturedPlane)) u a) = winding u a ^ (if p then 1 else -1 : ℤ))
    (ρ : MulAut (FreeGroup (Fin (2 * 0 + 2)))) :
    IsLift 0 2 pantsGraph f ρ ↔ ρ ∈ boundaryMod 0 2 ∧ (IsPureLift 0 2 ρ ↔ p) := by
  have h : IsLift 0 2 pantsGraph f ρ ↔ ρ ∈ boundaryMod 0 2 ∧
      ∀ a, turns (ρ a) = turns a ^ (if p then 1 else -1 : ℤ) :=
    ⟨fun h => ⟨h.2.2.1, (isInducedAlong_iff hf ρ).1 h.2.2.2⟩, fun h =>
      ⟨isOfType_puncturedPlane, isCiliumFilled_pantsGraph, h.1, (isInducedAlong_iff hf ρ).2 h.2⟩⟩
  refine h.trans (and_congr_right fun hρ => ?_)
  obtain ⟨s, hs⟩ := hρ.2
  have ht : ∀ j : Fin 2, turns (.of (Fin.natAdd (2 * 0) j)) =
      Multiplicative.ofAdd (if j = 0 then -1 else 1) := fun j =>
    match j with
    | 0 => FreeGroup.lift_apply_of
    | 1 => FreeGroup.lift_apply_of
  have hρt : ∀ j : Fin 2, turns (ρ (.of (Fin.natAdd (2 * 0) j))) =
      turns (.of (Fin.natAdd (2 * 0) (s j))) := fun j => isConj_iff_eq.1 (turns.map_isConj (hs j))
  have hext : (∀ a, turns (ρ a) = turns a ^ (if p then 1 else -1 : ℤ)) ↔ ∀ j : Fin 2,
      turns (ρ (.of (Fin.natAdd (2 * 0) j))) =
        turns (.of (Fin.natAdd (2 * 0) j)) ^ (if p then 1 else -1 : ℤ) :=
    ⟨fun h j => h _, fun h => DFunLike.congr_fun (show turns.comp ρ.toMonoidHom =
      (zpowGroupHom _).comp turns from FreeGroup.ext_hom _ _ fun j =>
        match j with
        | 0 => h 0
        | 1 => h 1)⟩
  have hpure : IsPureLift 0 2 ρ ↔ s = 1 := by
    refine ⟨fun h => Equiv.ext fun j => ?_, fun h j => by simpa [h] using hs j⟩
    have e := (hρt j).symm.trans (isConj_iff_eq.1 (turns.map_isConj (h j)))
    rw [ht, ht] at e
    revert e
    generalize s j = i
    revert i j
    decide
  rw [hext, hpure]
  simp only [hρt, ht]
  clear * - s
  by_cases hp : p
  · simp only [hp, if_true, iff_true, zpow_one]
    revert s
    decide
  · simp only [hp, if_false, iff_false]
    revert s
    decide

theorem winding_exchange (F : C(puncturedPlane, puncturedPlane))
    (hF : ∀ v, (F v : Plane) = exchange v) (u : puncturedPlane)
    (a : FundamentalGroup puncturedPlane u) :
    winding (F u) (FundamentalGroup.map F u a) = (winding u a)⁻¹ :=
  planeWinding_exchange F hF u a

/-- **On the plane without the origin**, a sphere with two punctures, the lifts of the identity are
the elements that keep the marked points, and those of an inversion are the ones that exchange
them. -/
theorem exists_isLift_exchange : ∃ (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (e : FatGraph (standardPattern 0 2) ((Manifold.Orientation.euclidean 2).restrictOpens U))
    (f : Surface.diffeoGroup ((Manifold.Orientation.euclidean 2).restrictOpens U) (∅ : Set U)),
      (U : Set (EuclideanSpace ℝ (Fin 2))) = {0}ᶜ ∧
      (∀ v, ‖((f : U ≃ₜ U) v : EuclideanSpace ℝ (Fin 2))‖ = 3 / ‖(v : EuclideanSpace ℝ (Fin 2))‖) ∧
      (∀ ρ, IsLift 0 2 e 1 ρ ↔ ρ ∈ boundaryMod 0 2 ∧ IsPureLift 0 2 ρ) ∧
      ∀ ρ, IsLift 0 2 e f ρ ↔ ρ ∈ boundaryMod 0 2 ∧ ¬ IsPureLift 0 2 ρ := by
  obtain ⟨f, hf⟩ := exists_exchange
  refine ⟨puncturedPlane, pantsGraph, f, rfl, fun v => by rw [hf, norm_exchange], fun ρ => ?_,
    fun ρ => ?_⟩
  · refine (isLift_pantsGraph_iff (p := True) (fun u a => ?_) ρ).trans (by rw [iff_true])
    rw [if_pos trivial, zpow_one]
    exact congrArg (winding u) (map_id_apply _ _)
  · refine (isLift_pantsGraph_iff (p := False) (fun u a => ?_) ρ).trans (by rw [iff_false])
    rw [if_neg not_false, zpow_neg_one]
    exact winding_exchange ((f : puncturedPlane ≃ₜ puncturedPlane) :
      C(puncturedPlane, puncturedPlane)) hf u a

end FurtherTheory.FatGraph.Pants
