import Canon.Lemmas.Analysis.TrajectoryFlow
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Vectors

/-!
# Flows towards the vertex on families of manifolds with walls over a cube

Let `W` be a family of manifolds with walls over the cube over a stratum.  A flow field on `W` lies
over the field `1 - u` of the cube, is tangent to the manifolds and their walls and has all its
trajectories.  For the time `log 2` its flow leads to the part of `W` over the parameters half-way
between those of the cube and the vertex `u = 1`.

## Main definitions

* `HigherFusion.FramedFamily.IsFlowField W O X`: the flow fields.
* `HigherFusion.FramedFamily.flowEnd W O X`: the flow for the time `log 2`.

## Main results

* `HigherFusion.FramedFamily.IsFlowField.end_mem`: the end of a trajectory over the cube.
-/

open Set Filter Topology SmoothFlow
open scoped ContDiff

noncomputable section

/-- The flow of a smooth field is smooth where it exists. -/
theorem SmoothFlow.extendsSmoothlyOn_flow {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {O : Set A} {X : A → A} (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O)
    (R : ℝ) : ExtendsSmoothlyOn (flow O X R) {x | ∃ γ, γ 0 = x ∧ IsTrajectory O X R γ} := by
  rintro _ ⟨γ, rfl, hγ⟩
  have h : Tendsto (fun x : A => (R, x)) (𝓝 (γ 0)) (𝓝 (R, γ 0)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  refine ⟨flow O X R, (h.eventually (hγ.eventually_exists hO hX)).mono ?_, .rfl⟩
  rintro _ ⟨δ, rfl, hδ⟩
  exact (hδ.contDiffAt_flow hO hX).comp (δ 0) (contDiffAt_const.prodMk contDiffAt_id)

namespace HigherFusion.FramedFamily

open ParameterSpace (cube)

variable {P : ParameterSpace} {j : ℕ}

/-- A smooth field `X` on a neighbourhood `O` of a family of manifolds with walls over the cube,
over the field `1 - u` of the cube.  Trajectories over the cube do not leave the manifolds and do
not enter or leave the walls.  They exist for all times, and backwards as long as they lie over the
stratum. -/
structure IsFlowField (W : FramedFamily (P.prod (cube j)))
    (O : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)))
    (X : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)) :
    Prop where
  isOpen : IsOpen O
  contDiffOn : ContDiffOn ℝ ∞ X O
  base : ∀ x ∈ O, (X x).2 = (0, 1 - x.2.2)
  mem : ∀ w ∈ W.space, ∀ R γ, γ 0 = (P.prod (cube j)).toVec w → IsTrajectory O X R γ →
    (∀ t ∈ uIcc 0 R, ∀ k, (γ t).2.2 k ∈ Icc 0 1) → ∀ t ∈ uIcc 0 R, ∃ w' ∈ W.space,
      (P.prod (cube j)).toVec w' = γ t ∧ (w' ∈ W.wall ↔ w ∈ W.wall)
  exists_forward : ∀ w ∈ W.space, ∀ T, 0 ≤ T →
    ∃ γ, γ 0 = (P.prod (cube j)).toVec w ∧ IsTrajectory O X T γ
  exists_backward : ∀ w ∈ W.space, ∀ T, 0 ≤ T → (∀ k, 0 < 1 - Real.exp T * (1 - w.2.2 k)) →
    ∃ γ, γ 0 = (P.prod (cube j)).toVec w ∧ IsTrajectory O X (-T) γ

/-- The end of the flow for the time `log 2`. -/
def flowEnd (W : FramedFamily (P.prod (cube j))) (O : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)))
    (X : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ))
    (w : (P.prod (cube j)).Points W.dim) : (P.prod (cube j)).Points W.dim :=
  (P.prod (cube j)).ofVec (flow O X (Real.log 2) ((P.prod (cube j)).toVec w))

variable {W : FramedFamily (P.prod (cube j))} {O : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ))}
  {X : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)}

/-- The base points of the trajectories of a multiple of a field over the field `1 - u`. -/
theorem snd_eq_of_hasDerivAt (hX : ∀ x ∈ O, (X x).2 = (0, 1 - x.2.2)) {c : ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : 0 ∈ S) {γ : ℝ → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)}
    (hγ : ∀ t ∈ S, γ t ∈ O ∧ HasDerivAt γ (c • X (γ t)) t) {t : ℝ} (ht : t ∈ S) :
    (γ t).2 = ((γ 0).2.1, 1 - Real.exp (-(c * t)) • (1 - (γ 0).2.2)) := by
  have hd : ∀ s ∈ S, HasDerivWithinAt (fun s => ((γ s).2.1, Real.exp (c * s) • (1 - (γ s).2.2)))
      (0, 0) S s := fun s hs => by
    have h : HasDerivAt (fun s => (γ s).2) (c • (0, 1 - (γ s).2.2)) s :=
      hX _ (hγ s hs).1 ▸ (hγ s hs).2.snd
    have h₁ : HasDerivAt (fun s => (γ s).2.1) (c • 0) s := h.fst
    have h₂ : HasDerivAt (fun s => (γ s).2.2) (c • (1 - (γ s).2.2)) s := h.snd
    refine ((h₁.congr_deriv (smul_zero c)).prodMk ((((hasDerivAt_id s).const_mul c).exp.smul
      (h₂.const_sub 1)).congr_deriv ?_)).hasDerivWithinAt
    simp only [id, mul_one, mul_smul, smul_neg]
    exact neg_add_cancel _
  have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (by simp) h0 ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, Prod.ext_iff, mul_zero, Real.exp_zero, one_smul] at h
  have h₂ : Real.exp (c * t) • (1 - (γ t).2.2) = 1 - (γ 0).2.2 := h.2
  refine Prod.ext h.1 ?_
  change (γ t).2.2 = 1 - Real.exp (-(c * t)) • (1 - (γ 0).2.2)
  rw [← h₂, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, sub_sub_cancel]

/-- The base point of a trajectory. -/
theorem IsFlowField.snd_eq (hX : W.IsFlowField O X) {R : ℝ}
    {γ : ℝ → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)} (hγ : IsTrajectory O X R γ) {t : ℝ}
    (ht : t ∈ uIcc 0 R) :
    (γ t).2 = ((γ 0).2.1, fun k => 1 - Real.exp (-t) * (1 - (γ 0).2.2 k)) := by
  have h := snd_eq_of_hasDerivAt hX.base (convex_uIcc 0 R) left_mem_uIcc (fun t ht =>
    ⟨(hγ t ht).1, (hγ t ht).2.congr_deriv (one_smul ℝ _).symm⟩) ht
  rwa [one_mul] at h

/-- The parameter half-way towards the vertex. -/
def halfway (b : (P.prod (cube j)).Point) : (P.prod (cube j)).Point :=
  (b.1, fun k => 1 - (1 - b.2 k) / 2)

theorem halfway_mem {b : (P.prod (cube j)).Point} (hb : b ∈ overCube P j) :
    halfway b ∈ overStratum P j := fun k =>
  ⟨by dsimp only [halfway]; linarith [(hb k).1], by dsimp only [halfway]; linarith [(hb k).2]⟩

variable [FiniteDimensional ℝ P.Vec] {w : (P.prod (cube j)).Points W.dim} {R : ℝ}
  {γ : ℝ → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)}

/-- The end of a trajectory over the cube. -/
theorem IsFlowField.end_mem (hX : W.IsFlowField O X) (hW : ∀ w ∈ W.space, w.2 ∈ overCube P j)
    (hw : w ∈ W.space) (h0 : γ 0 = (P.prod (cube j)).toVec w) (hγ : IsTrajectory O X R γ)
    (hR : ∀ k, 0 ≤ 1 - Real.exp (-R) * (1 - w.2.2 k)) :
    ∃ w' ∈ W.space, w' = (P.prod (cube j)).ofVec (flow O X R ((P.prod (cube j)).toVec w)) ∧
      (P.prod (cube j)).toVec w' = γ R ∧
        w'.2 = (w.2.1, fun k => 1 - Real.exp (-R) * (1 - w.2.2 k)) ∧
          (w' ∈ W.wall ↔ w ∈ W.wall) := by
  have hu := hW w hw
  have hb : ∀ t ∈ uIcc 0 R, ∀ k, (γ t).2.2 k ∈ Icc 0 1 := fun t ht k => by
    have h1 : (γ t).2.2 k = 1 - Real.exp (-t) * (1 - w.2.2 k) :=
      congrFun (congrArg Prod.snd ((hX.snd_eq hγ ht).trans (by rw [h0]))) k
    have h2 : 0 ≤ 1 - w.2.2 k := sub_nonneg.2 (hu k).2
    rw [h1]
    refine ⟨?_, sub_le_self _ (mul_nonneg (Real.exp_pos _).le h2)⟩
    rcases le_total 0 R with h3 | h3
    · rw [uIcc_of_le h3] at ht
      have := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (neg_nonpos.2 ht.1)) h2
      linarith [(hu k).1]
    · rw [uIcc_of_ge h3] at ht
      have := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ht.1)) h2
      linarith [hR k]
  obtain ⟨w', hw', h1, h2⟩ := hX.mem w hw R γ h0 hγ hb R right_mem_uIcc
  refine ⟨w', hw', ?_, h1, ?_, h2⟩
  · rw [← h0, hγ.flow_eq hX.isOpen hX.contDiffOn, ← h1, ParameterSpace.ofVec_toVec]
  · have h3 := (congrArg Prod.snd h1).trans ((hX.snd_eq hγ right_mem_uIcc).trans (by rw [h0]))
    have h4 : (P.vec w'.2.1, w'.2.2) =
      (P.vec w.2.1, fun k => 1 - Real.exp (-R) * (1 - w.2.2 k)) := h3
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    refine Prod.ext ?_ h6
    rw [← P.retract_vec w'.2.1, h5, P.retract_vec]

/-- The flow up to the time `log 2`. -/
theorem IsFlowField.flowEnd_mem (hX : W.IsFlowField O X) (hW : ∀ w ∈ W.space, w.2 ∈ overCube P j)
    (hw : w ∈ W.space) : ∃ γ, γ 0 = (P.prod (cube j)).toVec w ∧ IsTrajectory O X (Real.log 2) γ ∧
      γ (Real.log 2) = (P.prod (cube j)).toVec (W.flowEnd O X w) ∧
        W.flowEnd O X w ∈ W.space ∧ (W.flowEnd O X w).2 = halfway w.2 ∧
          (W.flowEnd O X w ∈ W.wall ↔ w ∈ W.wall) := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have he : Real.exp (-Real.log 2) = 2⁻¹ := by rw [Real.exp_neg, Real.exp_log two_pos]
  obtain ⟨γ, h0, hγ⟩ := hX.exists_forward w hw _ hl
  obtain ⟨w', hw', h1, h2, h3, h4⟩ := hX.end_mem hW hw h0 hγ fun k => by
    rw [he]
    linarith [(hW w hw k).1]
  obtain rfl : w' = W.flowEnd O X w := h1
  refine ⟨γ, h0, hγ, h2.symm, hw', h3.trans (Prod.ext rfl (funext fun k => ?_)), h4⟩
  change 1 - Real.exp (-Real.log 2) * (1 - w.2.2 k) = 1 - (1 - w.2.2 k) / 2
  rw [he]
  ring

end HigherFusion.FramedFamily

end
