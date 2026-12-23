/-
A crossing of tubes followed down to the cut of a node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.AxisTubes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Slide

/-!
# A crossing followed down is a slide

A point of the tube about an ascending circle, off the core, lies on the orbit of a point of the
side of the box, with the angle and the direction of the normal coordinate exchanged.  So a
straight piece of this tube, followed down, is a meridian region of the tube of the box, and a
crossing of tubes through the core is followed down to a slide.

## Main results

* `HandleCalculus.Cerf.crossPoint_axisTube`: a point of the tube followed down;
* `HandleCalculus.Cerf.eqvGen_isKeptMove_extend_of_crossing`: a crossing followed down.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- A complex number with the norm and the unit vector is squashed to that vector scaled. -/
theorem squash_norm_mul_unit (w : ℂ) {e : ℂ} (he : ‖e‖ = 1) :
    squash ((‖w‖ : ℂ) * e) = ‖squash w‖ • e := by
  simp only [squash, norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs,
    abs_norm, he, mul_one, abs_of_nonneg (Real.sqrt_nonneg _), Complex.real_smul]
  push_cast
  ring

/-- The angle of a scaled coordinate, after a reflection. -/
theorem circleExp_arg_mul {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) {σ : ℂ → ℂ} {ε : ℝ}
    (hσ : σ = id ∧ ε = 1 ∨ σ = starRingEnd ℂ ∧ ε = -1) :
    Circle.exp (c * σ z).arg = Circle.exp (c.arg + ε * z.arg) := by
  rw [← Real.Angle.toCircle_coe, ← Real.Angle.toCircle_coe]
  congr 1
  rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [one_mul, id, Complex.arg_mul_coe_angle hc hz, Real.Angle.coe_add]
  · rw [neg_one_mul, Complex.arg_mul_coe_angle hc (by simpa using hz),
      Complex.arg_conj_coe_angle, Real.Angle.coe_add, Real.Angle.coe_neg]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h k : M → ℝ} {c : ℂ × ℂ → M} {r : ℝ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- A point whose crossing of a cut is in its level is crossed. -/
theorem mem_crossed_of_apply_crossPoint {x : M} (hx : h (crossPoint φ h x) = 0) :
    x ∈ IsFlowCut.crossed φ h :=
  ⟨_, hx⟩

variable [IsManifold (𝓡 4) ∞ M]

/-- A point of the tube about the ascending circle, followed down, is that point of the tube of
the box with the direction of the normal coordinate as angle. -/
theorem crossPoint_axisTube (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) (hc : IsFlowBox φ c)
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : IsCrossedSide φ h fun q => c (q.1, r • q.2)) (t : ℝ) {w : ℂ}
    (hw : w ≠ 0) :
    crossPoint φ h (axisTube φ k (fun q => c (r • q.1, q.2)) (t, w)) =
      sideTube φ h (fun q => c (q.1, r • q.2)) (w.arg, (‖w‖ : ℂ) * (Circle.exp t : ℂ)) := by
  have h2 : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hsq : ‖squash w‖ = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ * ‖w‖ := by
    rw [squash, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h2.le)]
  have hn : 0 < ‖squash w‖ := hsq ▸ mul_pos (inv_pos.2 h2) hwn
  have h1 : ‖r • squash w‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hr1) (norm_squash_lt_one w)
  have key := box_axis_flow_side hc (q := (r • squash w, (Circle.exp t : ℂ))) (Circle.norm_coe _)
    h1 (smul_ne_zero hr.ne' (norm_pos_iff.1 hn))
  have e : (‖r • squash w‖⁻¹ • r • squash w, ‖r • squash w‖ • (Circle.exp t : ℂ)) =
      ((Circle.exp w.arg : ℂ), r • squash ((‖w‖ : ℂ) * (Circle.exp t : ℂ))) := by
    rw [squash_norm_mul_unit w (Circle.norm_coe _), norm_smul, Real.norm_of_nonneg hr.le,
      smul_smul, smul_smul, circleExp_arg hw]
    refine Prod.ext ?_ rfl
    rw [hsq]
    simp only [squash, Complex.real_smul]
    push_cast
    field_simp
    rw [div_mul_eq_div_div, div_self (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
      (Complex.ofReal_ne_zero.2 h2.ne'))]
  have hx : φ (Real.log ‖r • squash w‖) (c (r • squash w, (Circle.exp t : ℂ))) ∈
      IsFlowCut.crossed φ h := by
    rw [key, e]
    exact hs.boxSide_mem (w.arg, (‖w‖ : ℂ) * (Circle.exp t : ℂ))
  have hx₀ : c (r • squash w, (Circle.exp t : ℂ)) ∈ IsFlowCut.crossed φ h := by
    have := (hh.crossTime_flow hφ hx (-Real.log ‖r • squash w‖)).1
    rwa [hφ.neg_apply] at this
  show crossPoint φ h (φ (-IsFlowCut.crossTime φ k _) (c (r • squash w, (Circle.exp t : ℂ)))) = _
  rw [crossPoint_flow hh hφ hx₀, ← crossPoint_flow hh hφ hx₀ (Real.log ‖r • squash w‖), key, e]
  rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- The axis of a straight piece is in the core. -/
theorem crossingMap_mem_tubeCores {n : ℕ} {K : Fin n → ℝ × ℂ → M} (j : Fin n) {t₀ μ : ℝ}
    {c : ℂ} {σ : ℂ → ℂ} (hσ : σ = id ∨ σ = starRingEnd ℂ) {p : ℂ × ℝ} (hp : p.1 = 0) :
    crossingMap (K j) t₀ μ c σ p ∈ tubeCores K :=
  mem_iUnion.2 ⟨j, t₀ + μ * p.2, by
    rcases hσ with rfl | rfl <;> simp [crossingMap, hp]⟩

/-- A straight piece of the tube about the ascending circle, followed down, is a meridian
region of the tube of the box. -/
theorem crossPoint_crossingMap (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) (hc : IsFlowBox φ c)
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : IsCrossedSide φ h fun q => c (q.1, r • q.2)) (t₀ μ : ℝ)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {σ : ℂ → ℂ} {ε : ℝ}
    (hσ : σ = id ∧ ε = 1 ∨ σ = starRingEnd ℂ ∧ ε = -1) {p : ℂ × ℝ} (hp : p.1 ≠ 0) :
    crossPoint φ h (crossingMap (axisTube φ k fun q => c (r • q.1, q.2)) t₀ μ c₀ σ p) =
      meridianMap (sideTube φ h fun q => c (q.1, r • q.2)) c₀.arg ε
        ((‖c₀‖ : ℂ) * (Circle.exp t₀ : ℂ)) μ p := by
  have hσp : σ p.1 ≠ 0 ∧ ‖σ p.1‖ = ‖p.1‖ := by
    rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hp]
  rw [crossingMap, crossPoint_axisTube hh hφ hc hr hr1 hs _ (mul_ne_zero hc₀ hσp.1)]
  simp only [sideTube, boxSide, meridianMap, circleExp_arg_mul hc₀ hp hσ, norm_mul, hσp.2,
    Circle.exp_add, Circle.coe_mul, Circle.coe_exp]
  congr 4
  push_cast
  ring_nf

variable [T2Space M]

/-- A crossing of tubes of the higher level through the core of a tube about an ascending circle
gives, followed down beside the tubes of the boxes, joined nodes. -/
theorem eqvGen_isKeptMove_extend_of_crossing (hh : IsFlowCut X h) (hk : IsFlowCut X k)
    (hφ : IsFlowOf φ X) {N : Node M} {c : Fin N.count → ℂ × ℂ → M}
    (hc : ∀ j, IsFlowBox φ (c j)) (hr : 0 < r) (hr1 : r ≤ 1)
    (hside : IsTubeSystem {x | h x = 0} fun j => sideTube φ h fun q => c j (q.1, r • q.2))
    (haxis : IsTubeSystem {x | k x = 0} fun j => axisTube φ k fun q => c j (r • q.1, q.2))
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hlow : ∀ j s w,
      N.tube j (s, w) = sideTube φ h (fun q => c j (q.1, r • q.2)) (s, shrinkDisc l w))
    {m : ℕ} {T T' : Fin m → ℝ × ℂ → M}
    (hcross : IsCrossingTubes {x | k x = 0} (fun j => axisTube φ k fun q => c j (r • q.1, q.2))
      T T')
    (h₀ : (N.extend h fun i p => crossPoint φ h (T i p)).IsRegular)
    (h₁ : (N.extend h fun i p => crossPoint φ h (T' i p)).IsRegular) :
    Relation.EqvGen Node.IsKeptMove (N.extend h fun i p => crossPoint φ h (T i p))
      (N.extend h fun i p => crossPoint φ h (T' i p)) := by
  set K : Fin N.count → ℝ × ℂ → M := fun j => axisTube φ k fun q => c j (r • q.1, q.2)
  set side : Fin N.count → ℝ × ℂ → M := fun j => sideTube φ h fun q => c j (q.1, r • q.2)
  set D := crossPoint φ h
  obtain ⟨hT, hT', i, j, t₀, μ, c₀, σ, hμ0, hμ, hc₀, hσ, hkeep, hdis, hwin, hform, hout⟩ :=
    hcross
  obtain ⟨ε, hε, hσε⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (σ = id ∧ ε = 1 ∨ σ = starRingEnd ℂ ∧ ε = -1) := by
    rcases hσ with h | h
    exacts [⟨1, .inl rfl, .inl ⟨h, rfl⟩⟩, ⟨-1, .inr rfl, .inr ⟨h, rfl⟩⟩]
  have hs : IsCrossedSide φ h fun q => c j (q.1, r • q.2) := fun q h1 h2 => by
    obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp s = ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩ :=
      ⟨_, Circle.exp_arg _⟩
    have := mem_crossed_of_apply_crossPoint (hside.mem j (s, unsquash q.2))
    rwa [boxSide, squash_unsquash h2, hs] at this
  set c' : ℂ := (‖c₀‖ : ℂ) * (Circle.exp t₀ : ℂ)
  have hc' : c' ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc₀)) (Circle.coe_ne_zero _)
  have hmer : ∀ p : ℂ × ℝ, p.1 ≠ 0 → meridianMap (side j) c₀.arg ε c' μ p =
      D (crossingMap (K j) t₀ μ c₀ σ p) := fun p hp =>
    (crossPoint_crossingMap hh hφ (hc j) hr hr1 hs t₀ μ hc₀ hσε hp).symm
  -- the crossing is one to one on the higher level
  have hD : ∀ x y, k x = 0 → k y = 0 → D x = D y → x = y := fun x y hx hy e => by
    rw [← (crossPoint_crossPoint (h := h) hk hφ hx).2,
      ← (crossPoint_crossPoint (h := h) hk hφ hy).2]
    exact congrArg (crossPoint φ k) e
  set N₀ := N.extend h fun i p => D (T i p)
  set T₁ : Fin N₀.count → ℝ × ℂ → M := Fin.append N.tube fun i p => D (T' i p)
  set i₀ : Fin N₀.count := i.natAdd N.count
  set j₀ : Fin N₀.count := j.castAdd m
  have hl₀ : ∀ a, N₀.tube (Fin.castAdd m a) = N.tube a := fun a =>
    Fin.append_left N.tube (fun i p => D (T i p)) a
  have hr₀ : ∀ a p, N₀.tube (Fin.natAdd N.count a) p = D (T a p) :=
    fun a p => congrFun (Fin.append_right N.tube (fun i p => D (T i p)) a) p
  have hr₁ : ∀ a p, T₁ (Fin.natAdd N.count a) p = D (T' a p) :=
    fun a p => congrFun (Fin.append_right N.tube (fun i p => D (T' i p)) a) p
  refine eqvGen_isKeptMove_of_meridianCrossing h₀ (T' := T₁) h₁.isTubeSystem
    (T := side j)
    { contMDiff := fun _ => hside.contMDiff j
      periodic := fun _ => hside.periodic j
      mfderiv_injective := fun _ => hside.mfderiv_injective j
      injective := fun a b s t w w' e => ⟨Subsingleton.elim a b,
        (hside.injective j j s t w w' e).2⟩
      mem := fun _ => hside.mem j }
    (i := i₀) (j := j₀) (Fin.ne_of_val_ne (by simp [i₀, j₀]; omega)) hl hl1
    (fun s w => by rw [hl₀, hlow]) (fun a ha => ?_) (a := c₀.arg) (ε := ε) (μ := μ) (c := c')
    hε hc' hμ hμ0 (fun a hai haj p hp hp0 s w hw e => ?_) (fun p hp hp0 s w hw e => ?_)
    (fun x w hx hw => ?_) fun s w hw hsk => ?_
  · induction a using Fin.addCases with
    | left a => exact (Fin.append_left N.tube (fun i p => D (T' i p)) a).trans (hl₀ a).symm
    | right a =>
      funext p
      rw [hr₀, hr₁, hkeep a fun h => ha (by rw [h])]
  · induction a using Fin.addCases with
    | left a =>
      rw [hl₀, hlow] at e
      exact haj (congrArg (Fin.castAdd m) (hside.injective j a _ _ _ _ e).1.symm)
    | right a =>
      rw [hr₀, hmer p hp0] at e
      exact disjoint_left.1 (hdis a fun h => hai (by rw [h])) ⟨p, hp, rfl⟩
        ⟨(s, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩,
          (hD _ _ (haxis.mem j _) (hT.mem a (s, w)).1 e).symm⟩
  · rw [hr₀, hmer p hp0] at e
    exact hwin s w hw ⟨p, hp, (hD _ _ (hT.mem i (s, w)).1 (haxis.mem j _) e).symm⟩
  · obtain ⟨e1, e2⟩ := hform x w hx hw
    have hne : ∀ q : ℂ × ℝ, crossingMap (K j) t₀ μ c₀ σ q ∉ tubeCores K → q.1 ≠ 0 :=
      fun q hq h => hq (crossingMap_mem_tubeCores j hσ h)
    refine ⟨?_, ?_⟩
    · rw [hr₀, e1, hmer _ (hne _ (e1 ▸ (hT.mem i _).2))]
    · rw [hr₁, e2, hmer _ (hne _ (e2 ▸ (hT'.mem i _).2))]
  · rw [hr₀, hr₁, hout s w hw hsk]

end HandleCalculus.Cerf

end
