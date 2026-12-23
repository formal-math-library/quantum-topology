/-
The fundamental group as a group of deck isometries.
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Deck isometries of a universal cover

Let `p : E → M` be a covering map from a simply connected metric space such that two points with
one image differ by a deck isometry.  The fundamental group of `M` acts on `E` by deck isometries,
freely and simply transitively on each fibre; if `M` is compact the action is cocompact, and if
`E` is proper it is discrete.

* `IsCoveringMap.eq_of_monodromy_eq`: the monodromy at one point determines a class of paths.
* `IsCoveringMap.exists_deckHom`: the action.
* `IsCoveringMap.exists_lift_dist_le`: a compact quotient is covered by a ball.
* `IsCoveringMap.finite_fiber_inter_closedBall`: a ball meets a fibre in a finite set.
-/

open Function Metric Set Topology

namespace IsCoveringMap

variable {E M : Type*} [TopologicalSpace M]

/-- In a simply connected cover the monodromy at one point determines the class of a path. -/
theorem eq_of_monodromy_eq [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → M}
    (hp : IsCoveringMap p) {x y : M} {γ γ' : Path.Homotopic.Quotient x y} (e : p ⁻¹' {x})
    (h : hp.monodromy γ e = hp.monodromy γ' e) : γ = γ' := by
  have h1 := hp.map_liftPathQuotient γ e
  have h2 := hp.map_liftPathQuotient γ' e
  have h3 : (hp.liftPathQuotient γ' e).cast rfl (congrArg Subtype.val h) =
      hp.liftPathQuotient γ e := Subsingleton.elim _ _
  rw [← h3, Path.Homotopic.Quotient.map_cast, h2] at h1
  exact (eq_of_heq ((Path.Homotopic.Quotient.cast_heq ..).symm.trans
    ((Path.Homotopic.Quotient.cast_heq ..).symm.trans
      ((heq_of_eq h1).trans (Path.Homotopic.Quotient.cast_heq ..))))).symm

variable [MetricSpace E] [SimplyConnectedSpace E] {p : E → M} (hp : IsCoveringMap p)
include hp

/-- Two deck isometries that agree at one point are equal. -/
theorem deck_ext {S T : E ≃ᵢ E} (hS : ∀ z, p (S z) = p z) (hT : ∀ z, p (T z) = p z) {z₀ : E}
    (h : S z₀ = T z₀) : S = T :=
  IsometryEquiv.ext fun z => congrFun
    (hp.eq_of_comp_eq S.continuous T.continuous (funext fun w => (hS w).trans (hT w).symm) z₀ h) z

omit [SimplyConnectedSpace E] in
/-- A deck isometry commutes with the monodromy. -/
theorem monodromy_deck {T : E ≃ᵢ E} (hT : ∀ z, p (T z) = p z) {x y : M} (γ : Path x y)
    (e : p ⁻¹' {x}) :
    (hp.monodromy (.mk γ) ⟨T e, (hT e).trans e.2⟩ : E) = T (hp.monodromy (.mk γ) e) := by
  have h0 : γ.toContinuousMap 0 = p e := γ.source.trans e.2.symm
  have h0' : γ.toContinuousMap 0 = p (T e) := h0.trans (hT e).symm
  have h : (⟨T, T.continuous⟩ : C(E, E)).comp (hp.liftPath γ e h0) = hp.liftPath γ (T e) h0' := by
    rw [hp.eq_liftPath_iff']
    refine ⟨?_, congrArg T (hp.liftPath_zero γ e h0)⟩
    funext t
    exact (hT _).trans (congrFun (hp.liftPath_lifts γ e h0) t)
  exact (congrArg (fun Γ : C(unitInterval, E) => Γ 1) h).symm

/-- The fundamental group acts by deck isometries, freely and transitively on each fibre; the
class `α` takes the base point to the end of the lift of `α⁻¹`. -/
theorem exists_deckHom
    (hdeck : ∀ a b, p a = p b → ∃ T : E ≃ᵢ E, T a = b ∧ ∀ z, p (T z) = p z)
    {x : M} (e : p ⁻¹' {x}) :
    ∃ r : FundamentalGroup M x →* (E ≃ᵢ E),
      (∀ α z, p (r α z) = p z) ∧ (∀ α z, r α z = z → α = 1) ∧
      (∀ z z', p z = p z' → ∃ α, r α z = z') ∧
      ∀ α, r α e = (hp.monodromy (α⁻¹ : FundamentalGroup M x) e : E) := by
  choose T hT hTp using fun α : FundamentalGroup M x =>
    hdeck e (hp.monodromy α e) (e.2.trans (hp.monodromy α e).2.symm)
  have hmul : ∀ α β, T (α * β) = T β * T α := fun α β => by
    refine hp.deck_ext (hTp _) (fun z => (hTp β (T α z)).trans (hTp α z)) (z₀ := (e : E)) ?_
    rw [IsometryEquiv.mul_apply, hT, hT, FundamentalGroup.mul_def, hp.monodromy_trans_apply]
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep α
    rw [← hγ]
    refine Eq.trans ?_ (hp.monodromy_deck (hTp β) γ e)
    exact congrArg (fun w => (hp.monodromy (Path.Homotopic.Quotient.mk γ) w : E))
      (Subtype.ext (hT β).symm)
  have hone : T 1 = 1 := hp.deck_ext (hTp 1) (fun z => rfl) (z₀ := (e : E)) <| by
    rw [hT, FundamentalGroup.one_def, hp.monodromy_refl]
    rfl
  refine ⟨{ toFun := fun α => T α⁻¹, map_one' := by rw [inv_one, hone],
            map_mul' := fun α β => by rw [mul_inv_rev, hmul] },
    fun α z => hTp _ z, fun α z hz => ?_, fun z z' hzz' => ?_, fun α => hT _⟩
  · have h1 : T α⁻¹ = 1 := hp.deck_ext (hTp _) (fun w => rfl) hz
    refine inv_eq_one.1 (hp.eq_of_monodromy_eq e (Subtype.ext ?_))
    rw [← hT, h1, FundamentalGroup.one_def, hp.monodromy_refl]
    rfl
  · obtain ⟨S, hS, hSp⟩ := hdeck z z' hzz'
    have hSe : p (S e) = x := (hSp e).trans e.2
    have δ : Path (e : E) (S e) := PathConnectedSpace.somePath _ _
    set α : FundamentalGroup M x := .mk ((δ.map hp.continuous).cast e.2.symm hSe.symm) with hα
    refine ⟨α⁻¹, ?_⟩
    show T α⁻¹⁻¹ z = z'
    rw [inv_inv]
    suffices T α = S by rw [this, hS]
    refine hp.deck_ext (hTp α) hSp (z₀ := (e : E)) ((hT α).trans ?_)
    exact congrArg Subtype.val (hp.monodromy_eq_of_map_eq (ex := e) (ey := ⟨S e, hSe⟩) (.mk δ)
      rfl)

omit [SimplyConnectedSpace E] in
/-- A compact space is covered by the image of a ball. -/
theorem exists_lift_dist_le [CompactSpace M] (hs : Surjective p) (z₀ : E) :
    ∃ R, ∀ z, ∃ z', p z' = p z ∧ dist z' z₀ ≤ R := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun w : E => p '' ball w 1)
    (fun w => hp.isOpenMap _ isOpen_ball) fun y _ => by
      obtain ⟨w, rfl⟩ := hs y
      exact mem_iUnion.2 ⟨w, w, mem_ball_self one_pos, rfl⟩
  obtain ⟨R, hR⟩ := (t.image fun w => dist w z₀).bddAbove
  refine ⟨R + 1, fun z => ?_⟩
  obtain ⟨w, hw, z', hz', hpz⟩ := mem_iUnion₂.1 (ht (mem_univ (p z)))
  refine ⟨z', hpz, ?_⟩
  have h1 : dist w z₀ ≤ R := hR (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hw))
  have h2 := dist_triangle z' w z₀
  rw [mem_ball] at hz'
  linarith

omit [SimplyConnectedSpace E] in
/-- A ball meets a fibre in a finite set. -/
theorem finite_fiber_inter_closedBall [T1Space M] [ProperSpace E] (x : M) (z₀ : E) (R : ℝ) :
    (p ⁻¹' {x} ∩ closedBall z₀ R).Finite :=
  ((isCompact_closedBall z₀ R).inter_left (isClosed_singleton.preimage hp.continuous)).finite
    (isDiscrete_iff_discreteTopology.2 <|
      have := (hp x).1
      DiscreteTopology.of_subset this inter_subset_left)

end IsCoveringMap
