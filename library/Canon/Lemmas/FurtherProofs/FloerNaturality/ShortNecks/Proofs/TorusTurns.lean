/-
Turns of the torus, and the models of the turned discs.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShortNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.SewnStabiliser

/-!
# Turns of the torus and of discs

The identity and the half turn of the torus multiply its coordinate at the puncture by a sign.  The
surface sewn to the torus at a disc is the one sewn at the disc with its coordinate times this sign,
with the torus turned.

## Main definitions

* `FurtherProofs.FloerNaturality.IsTorusTurn`: the identity or the half turn, and its sign.
* `FurtherProofs.FloerNaturality.IsTurnedCoordinate`: a coordinate times the sign.

## Main results

* `FurtherProofs.FloerNaturality.IsTorusStructure.turned`: turned structures of the torus.
* `FurtherProofs.FloerNaturality.IsTurnedCoordinate.exists_diffeomorph`: the two models.
-/

open Set Metric Filter FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open FloerAnalysis.PairBlend
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- `T` is the identity or the half turn of the torus, and `σ` is its sign. -/
def IsTorusTurn (T : AngleTorus → AngleTorus) (σ : ℂ) : Prop :=
  T = id ∧ σ = 1 ∨ T = OneHandle.halfTurn ∧ σ = -1

namespace IsTorusTurn

variable {σ : ℂ} {T : AngleTorus → AngleTorus} (hT : IsTorusTurn T σ)
include hT

/-- The sign is its own inverse. -/
theorem mul_self : σ * σ = 1 := by
  rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num

/-- The sign has absolute value one. -/
theorem norm_mul_eq (z : ℂ) : ‖σ * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (n := 2) (by rw [sq, hT.mul_self]) two_ne_zero,
    one_mul]

/-- Linear maps commute with the sign. -/
theorem map_mul (L : ℂ →L[ℝ] ℂ) (u : ℂ) : L (σ * u) = σ * L u := by
  rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, map_neg]

/-- The turn is its own inverse. -/
theorem apply_apply (y : AngleTorus) : T (T y) = y := by
  rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [rfl, OneHandle.halfTurn_halfTurn y]

/-- The turn in the coordinate. -/
theorem apply_centredProj (v : ℂ) : T (centredProj v) = centredProj (σ * v) := by
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [one_mul, id]
  · rw [neg_one_mul, centredProj_neg]

/-- The turn is holomorphic. -/
theorem contMDiff : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω T := by
  rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [contMDiff_id, OneHandle.contMDiff_halfTurn]

/-- The turn as a diffeomorphism. -/
def diffeomorph : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus where
  toFun := T
  invFun := T
  left_inv := hT.apply_apply
  right_inv := hT.apply_apply
  contMDiff_toFun := contMDiffOn_univ.1 (contMDiffOn_real hT.contMDiff.contMDiffOn)
  contMDiff_invFun := contMDiffOn_univ.1 (contMDiffOn_real hT.contMDiff.contMDiffOn)

/-- The derivative of the turn. -/
theorem mfderiv_apply (y : AngleTorus) (u : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) T y u) = σ * u := by
  set z := centredLift y
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) T (centredProj z) :=
    hT.diffeomorph.mdifferentiable (by simp) _
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (σ * ·) z (ContinuousLinearMap.mul ℝ ℂ σ) :=
    (ContinuousLinearMap.mul ℝ ℂ σ).hasFDerivAt.hasMFDerivAt
  have h3 := (h1.hasMFDerivAt.comp z (hasMFDerivAt_centredProj z)).mfderiv
  have h4 := ((hasMFDerivAt_centredProj (σ * z)).comp z h2).mfderiv
  rw [show T ∘ centredProj = centredProj ∘ (σ * ·) from funext hT.apply_centredProj, h4] at h3
  rw [← centredProj_centredLift y]
  exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L u) h3).symm

/-- The turn keeps the discs at the puncture. -/
theorem lt_norm_centredLift_iff {r : ℝ} (hr : r < 1) (y : AngleTorus) :
    r < ‖centredLift (T y)‖ ↔ r < ‖centredLift y‖ := by
  have key : ∀ y, ‖centredLift y‖ ≤ r → ‖centredLift (T y)‖ ≤ r := fun y hy => by
    have h1 : centredLift (T y) = σ * centredLift y := by
      conv_lhs => rw [← centredProj_centredLift y, hT.apply_centredProj]
      exact centredLift_centredProj (by rw [hT.norm_mul_eq]; linarith [Real.pi_gt_three])
    rwa [h1, hT.norm_mul_eq]
  exact not_iff_not.1 ⟨fun h => not_lt.2 (hT.apply_apply y ▸ key _ (not_lt.1 h)),
    fun h => not_lt.2 (key y (not_lt.1 h))⟩

/-- The turn keeps the coordinate circles. -/
theorem range_comp {δ : Circle → AngleTorus} (hδ : δ = torusLower ∨ δ = torusUpper) :
    range (T ∘ δ) = range δ := by
  rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rfl
  · have h : OneHandle.halfTurn ∘ δ = fun t => δ t⁻¹ := by
      rcases hδ with rfl | rfl
      · exact funext fun t => Prod.ext rfl (inv_one (G := Circle))
      · exact funext fun t => Prod.ext (inv_one (G := Circle)) rfl
    rw [h]
    exact inv_surjective.range_comp δ

/-- Neighbourhoods of the crossing of the coordinate circles are turned to neighbourhoods. -/
theorem preimage_mem_nhds {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4) {U : Set AngleTorus}
    (hU : U ∈ 𝓝 (AngleTorus.mk 1 1)) : T ⁻¹' U ∩ (newMap c).source ∈ 𝓝 (AngleTorus.mk 1 1) := by
  refine inter_mem (hT.contMDiff.continuous.continuousAt.preimage_mem_nhds ?_)
    ((newMap c).open_source.mem_nhds ?_)
  · rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hU, OneHandle.halfTurn_crossings.1.symm ▸ hU]
  · rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates (mk_notMem_torusCoord_source 1).1

end IsTorusTurn

variable {σ : ℂ} {T : AngleTorus → AngleTorus} (hT : IsTorusTurn T σ)

include hT in
/-- **Turned structures of the torus** are structures of the torus. -/
theorem IsTorusStructure.turned {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
    (hP : IsTorusStructure P) : IsTorusStructure fun y => P (T y) where
  isAlmostComplexPath :=
    have h : ModuliTransport.Intertwines hT.diffeomorph (fun _ y => P (T y)) fun _ => P :=
      fun _ x v => (hT.mfderiv_apply x (P (T x) v)).trans ((hT.map_mul (P (T x)) v).symm.trans
        (congrArg (P (T x)) (hT.mfderiv_apply x v).symm))
    (ModuliTransport.isAlmostComplexPath_iff h).1 hP.isAlmostComplexPath
  pos y u hu := hP.pos (T y) u hu
  eq_I y hy u := hP.eq_I (T y) ((not_lt.1 ((hT.lt_norm_centredLift_iff hy y).not.2
    (lt_irrefl _))).trans_lt hy) u

/-- The coordinate `c` is the coordinate `c₀` times the sign `σ`. -/
structure IsTurnedCoordinate {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (c c₀ : BoundaryCoordinates X 1) (σ : ℂ) : Prop where
  target : (c.coord 0).target = ball 0 4
  target₀ : (c₀.coord 0).target = ball 0 4
  source : (c.coord 0).source = (c₀.coord 0).source
  coord_eq : ∀ x ∈ (c₀.coord 0).source, c.coord 0 x = σ * c₀.coord 0 x

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1}

include hT in
/-- Turned coordinates exist. -/
theorem exists_isTurnedCoordinate (c₀ : BoundaryCoordinates X 1)
    (h₀ : (c₀.coord 0).target = ball 0 4) : ∃ c, IsTurnedCoordinate c c₀ σ := by
  have h0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hT.mul_self
  have hn : ‖σ‖ = 1 := by simpa using hT.norm_mul_eq 1
  have ht : (scaledChart (c₀.coord 0) 0 h0).target = ball 0 4 :=
    scaledChart_target _ _ _ (by rw [h₀, hn, div_one])
  refine ⟨{ point := c₀.point
            coord := fun _ => scaledChart (c₀.coord 0) 0 h0
            coord_mem := fun _ => scaledChart_mem_maximalAtlas (c₀.coord_mem 0) 0 h0
            point_mem := fun i => by
              obtain rfl := Subsingleton.elim i 0
              refine (mem_scaledChart_source _ 0 h0 _).2 ⟨c₀.point_mem 0, ?_⟩
              rw [c₀.coord_point 0]
              simp
            coord_point := fun i => by
              obtain rfl := Subsingleton.elim i 0
              rw [scaledChart_apply, c₀.coord_point 0]
              simp
            closedBall_subset := fun _ => ht ▸ closedBall_subset_ball (by norm_num)
            pairwise_disjoint := fun a b h => absurd (Subsingleton.elim a b) h },
    ⟨ht, h₀, Set.ext fun x => (mem_scaledChart_source _ 0 h0 x).trans (and_iff_left_of_imp
      fun hx => ?_), fun x _ => (scaledChart_apply _ _ _ _).trans (by rw [sub_zero])⟩⟩
  have := (c₀.coord 0).map_source hx
  rwa [h₀, mem_ball_zero_iff, ← hT.norm_mul_eq, ← sub_zero (c₀.coord 0 x)] at this

namespace IsTurnedCoordinate

variable (h : IsTurnedCoordinate c c₀ σ)
include hT h

omit [RiemannSurface X] in
/-- Each coordinate is the other one times the sign. -/
theorem symm : IsTurnedCoordinate c₀ c σ where
  target := h.target₀
  target₀ := h.target
  source := h.source.symm
  coord_eq x hx := by rw [h.coord_eq x (h.source ▸ hx), ← mul_assoc, hT.mul_self, one_mul]

omit [RiemannSurface X] in
/-- The absolute values agree. -/
theorem norm_eq {x : X} (hx : x ∈ (c₀.coord 0).source) : ‖c.coord 0 x‖ = ‖c₀.coord 0 x‖ := by
  rw [h.coord_eq x hx, hT.norm_mul_eq]

omit [RiemannSurface X] in
/-- Turned coordinates are divided by the same number. -/
theorem isShrunkCoordinate {n n₀ : BoundaryCoordinates X 1} {l : ℝ}
    (hn : IsTurnedCoordinate n n₀ σ) (hc : IsShrunkCoordinate c₀ n₀ l) :
    IsShrunkCoordinate c n l where
  pos := hc.pos
  le_one := hc.le_one
  target := h.target
  target₀ := hn.target
  mem_source x := by
    rw [h.source, hn.source, hc.mem_source x]
    exact and_congr_right fun hx => by rw [hn.norm_eq hT hx]
  coord_eq x hx := by
    have hx' := h.source ▸ hx
    rw [hn.coord_eq x ((hc.mem_source x).1 hx').1, hc.coord_eq x hx', h.coord_eq x hx']
    ring

/-- The old pieces of the models are the same. -/
theorem oldMap_source_eq : (oldMap c).source = (oldMap c₀).source := by
  have key : ∀ {c c₀ : BoundaryCoordinates X 1}, IsTurnedCoordinate c c₀ σ →
      (c.coord 0).symm '' closedBall 0 (1 / 4) ⊆ (c₀.coord 0).symm '' closedBall 0 (1 / 4) := by
    rintro c c₀ h _ ⟨w, hw, rfl⟩
    have ht : w ∈ (c.coord 0).target := h.target ▸ closedBall_subset_ball (by norm_num) hw
    have hs := (c.coord 0).map_target ht
    refine ⟨c₀.coord 0 ((c.coord 0).symm w), ?_, (c₀.coord 0).left_inv (h.source ▸ hs)⟩
    rw [mem_closedBall_zero_iff, ← h.norm_eq hT (h.source ▸ hs), (c.coord 0).right_inv ht]
    exact mem_closedBall_zero_iff.1 hw
  rw [oldMap_source, oldMap_source]
  exact congrArg _ ((key h).antisymm (key (h.symm hT)))

omit [RiemannSurface X] in
/-- The torus pieces of the models. -/
theorem mem_newMap_source_iff (y : AngleTorus) :
    y ∈ (newMap c).source ↔ T y ∈ (newMap c₀).source := by
  rw [newMap_source c h.target, newMap_source c₀ h.target₀, mem_compl_iff, mem_compl_iff,
    mem_torusDisc_iff (by norm_num), mem_torusDisc_iff (by norm_num), not_le, not_le,
    ← div_lt_iff₀' (by norm_num), ← div_lt_iff₀' (by norm_num)]
  exact (hT.lt_norm_centredLift_iff (by norm_num) y).symm

/-- The points that are identified in the two models. -/
theorem oldMap_eq_newMap {x : X} (hx : x ∈ (oldMap c).source) {y : AngleTorus}
    (hy : y ∈ (newMap c).source) (he : oldMap c x = newMap c y) :
    oldMap c₀ x = newMap c₀ (T y) := by
  obtain ⟨h1, -, -, h4⟩ := coord_of_oldMap_eq_newMap c hx hy he
  rw [Stab.oldMap_eq_newMap c₀ (h.oldMap_source_eq hT ▸ hx) (h.source ▸ h1)]
  refine congrArg (newMap c₀) ?_
  rw [(h.symm hT).coord_eq x h1, mul_inv, inv_eq_of_mul_eq_one_left hT.mul_self, ← h4,
    torusCoord_symm_eq, coord_torusCoordinates, ← centredProj_centredLift y, hT.apply_centredProj,
    centredProj_centredLift y]
  exact congrArg centredProj (by ring)

/-- **The turned model**: the models of the two coordinates are the same surface, with the torus
turned. -/
theorem exists_diffeomorph :
    ∃ G : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c₀, IsOrientationPreservingOn G univ ∧
      (∀ x ∈ (oldMap c).source, G (oldMap c x) = oldMap c₀ x) ∧
      ∀ y ∈ (newMap c).source, G (newMap c y) = newMap c₀ (T y) := by
  have hs := h.oldMap_source_eq hT
  have hn := h.mem_newMap_source_iff hT
  set t : OpenPartialHomeomorph AngleTorus AngleTorus :=
    hT.diffeomorph.toHomeomorph.toOpenPartialHomeomorph
  have ht : IsOrientedPiece t := (isOrientedPiece_of_contMDiffOn (e := t)
    ⟨hT.contMDiff.contMDiffOn, hT.contMDiff.contMDiffOn⟩).1
  refine exists_diffeomorph_of_parts (f₁ := oldMap c) (f₂ := newMap c) (g₁ := oldMap c₀)
    (g₂ := t ≫ₕ newMap c₀) (isOrientedPiece_of_contMDiffOn (contMDiffOn_oldMap c)).2
    (isOrientedPiece_of_contMDiffOn (contMDiffOn_newMap c)).2
    (isOrientedPiece_of_contMDiffOn (contMDiffOn_oldMap c₀)).1
    (ht.trans (isOrientedPiece_of_contMDiffOn (contMDiffOn_newMap c₀)).1) hs.subset
    (fun y hy => ⟨mem_univ y, (hn y).1 hy⟩) (eq_univ_of_forall (mem_oldMap_target_or c))
    (eq_univ_of_forall fun q => ?_) fun x hx y hy => ⟨h.oldMap_eq_newMap hT hx hy, fun he => ?_⟩
  · rcases mem_oldMap_target_or c₀ q with hq | hq
    · exact Or.inl ⟨_, hs ▸ (oldMap c₀).map_target hq, (oldMap c₀).right_inv hq⟩
    · have hy := (newMap c₀).map_target hq
      refine Or.inr ⟨T ((newMap c₀).symm q), (hn _).2 (by rwa [hT.apply_apply]), ?_⟩
      exact (congrArg (newMap c₀) (hT.apply_apply _)).trans ((newMap c₀).right_inv hq)
  · have := (h.symm hT).oldMap_eq_newMap hT (hs ▸ hx) ((hn y).1 hy) he
    rwa [hT.apply_apply] at this

variable {G : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c₀}
  (hGo : ∀ x ∈ (oldMap c).source, G (oldMap c x) = oldMap c₀ x)
  (hGn : ∀ y ∈ (newMap c).source, G (newMap c y) = newMap c₀ (T y))

include hGo hGn in
/-- The diffeomorphism of the models is holomorphic. -/
theorem mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := fun q => by
  rcases mem_oldMap_target_or c q with hq | hq
  · have hx := (oldMap c).map_target hq
    have h1 := (contMDiffOn_oldMap c).2.contMDiffAt ((oldMap c).open_target.mem_nhds hq)
    have h2 := (contMDiffOn_oldMap c₀).1.contMDiffAt ((oldMap c₀).open_source.mem_nhds
      (h.oldMap_source_eq hT ▸ hx))
    refine ((h2.comp q h1).mdifferentiableAt (by simp)).congr_of_eventuallyEq
      (eventually_of_mem ((oldMap c).open_target.mem_nhds hq) fun p hp => ?_)
    conv_lhs => rw [← (oldMap c).right_inv hp]
    exact hGo _ ((oldMap c).map_target hp)
  · have hy := (newMap c).map_target hq
    have h1 := (contMDiffOn_newMap c).2.contMDiffAt ((newMap c).open_target.mem_nhds hq)
    have h2 := (contMDiffOn_newMap c₀).1.contMDiffAt ((newMap c₀).open_source.mem_nhds
      ((h.mem_newMap_source_iff hT _).1 hy))
    refine ((h2.comp q ((hT.contMDiff _).comp q h1)).mdifferentiableAt
      (by simp)).congr_of_eventuallyEq
      (eventually_of_mem ((newMap c).open_target.mem_nhds hq) fun p hp => ?_)
    conv_lhs => rw [← (newMap c).right_inv hp]
    exact hGn _ ((newMap c).map_target hp)

end IsTurnedCoordinate

end FurtherProofs.FloerNaturality

end
