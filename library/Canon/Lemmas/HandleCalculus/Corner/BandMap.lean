/-
Bendings of the planes across the band of a level.
-/
import Canon.HandleCalculus.Trisection
import Canon.Lemmas.HandleCalculus.AdaptedBall.Blocks
import Canon.Lemmas.HandleCalculus.Corner.Tube

/-!
# Bendings across a band

For a function `G` on three-space with a flow `Φ` raising it at unit speed near its zero level, a
bending of the plane that rests outside a small disc acts on four-space in the coordinates
`(G, x₃)`; the blocks of `G` are the pieces in which these coordinates lie in the three sectors,
shifted by one.

## Main definitions and results

* `HandleCalculus.spaceSplit`, `HandleCalculus.levelCoord`, `HandleCalculus.bentBlock`.
* `HandleCalculus.IsBand`, `HandleCalculus.bandMap`: the action.
* `HandleCalculus.IsBand.levelCoord_bandMap`: it is the bending in the coordinates.
* `HandleCalculus.exists_shift`: shifts of the line by a given amount on a given interval.
-/

open Set Function Topology
open scoped ContDiff Manifold

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Four-space as the first three coordinates and the last one. -/
def spaceSplit : E4 ≃L[ℝ] E3 × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (!₂[x 0, x 1, x 2], x 3)
      invFun := fun p => !₂[p.1 0, p.1 1, p.1 2, p.2]
      map_add' := fun x y => Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp) (by simp)
      map_smul' := fun r x => Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp) (by simp)
      left_inv := fun x => PiLp.ext fun i => by fin_cases i <;> simp
      right_inv := fun p => Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp) (by simp) }

theorem spaceSplit_apply (x : E4) : spaceSplit x = (!₂[x 0, x 1, x 2], x 3) := rfl

theorem spaceSplit_symm_apply (p : E3 × ℝ) :
    spaceSplit.symm p = !₂[p.1 0, p.1 1, p.1 2, p.2] := rfl

/-- A point of four-space is short when its two parts are. -/
theorem norm_le_spaceSplit (x : E4) : ‖x‖ ≤ ‖(spaceSplit x).1‖ + |x 3| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [add_sq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_four, sq_abs]
  have : 0 ≤ 2 * ‖(spaceSplit x).1‖ * |x 3| := by positivity
  simp only [spaceSplit_apply, Matrix.cons_val] at this ⊢
  linarith

/-- The coordinates `(G, x₃)`. -/
def levelCoord (G : E3 → ℝ) (x : E4) : E2 := !₂[G (spaceSplit x).1, x 3]

/-- The pieces in which the coordinates `(G, x₃)` lie in the three sectors, shifted by one. -/
def bentBlock (G : E3 → ℝ) (c : Fin 3) : Set E4 :=
  {x | levelCoord G x ∈ Trisection.sector (c + 1)}

/-- The blocks of the last coordinate are the sector blocks. -/
theorem bentBlock_proj (c : Fin 3) : bentBlock (fun q => q 2) c = sectorBlock (c + 1) := rfl

/-- The first value of a point of the plane is at most its norm. -/
theorem abs_apply_le_norm (w : E2) (i : Fin 2) : |w i| ≤ ‖w‖ :=
  (Real.norm_eq_abs (w i)).ge.trans (PiLp.norm_apply_le w i)

/-- `Φ` is a flow which raises `G` at unit speed on the band `|G| ≤ δ`. -/
structure IsBand (G : E3 → ℝ) (Φ : ℝ → E3 → E3) (δ : ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- The flow is smooth. -/
  contDiff_flow : ContDiff ℝ ∞ fun p : ℝ × E3 => Φ p.1 p.2
  /-- At the time zero nothing moves. -/
  map_zero : ∀ q, Φ 0 q = q
  /-- Times add. -/
  map_add : ∀ s t q, Φ (s + t) q = Φ s (Φ t q)
  /-- In the band the function grows by the time. -/
  apply_flow : ∀ s q, |G q| ≤ δ → |G q + s| ≤ δ → G (Φ s q) = G q + s

/-- The translation raises the last coordinate. -/
theorem isBand_translation (δ : ℝ) :
    IsBand (fun q => q 2) (fun s q => q + s • EuclideanSpace.single 2 1) δ where
  contDiff := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  contDiff_flow := contDiff_snd.add (contDiff_fst.smul contDiff_const)
  map_zero q := by simp
  map_add s t q := by rw [add_smul]; abel
  apply_flow s q _ _ := by simp

/-- Apply `P` in the coordinates `(G, x₃)`, moving along `Φ`. -/
def bandMap (G : E3 → ℝ) (Φ : ℝ → E3 → E3) (P : AngleFamily) (x : E4) : E4 :=
  spaceSplit.symm (Φ (P.bendPlane (levelCoord G x) 0 - G (spaceSplit x).1) (spaceSplit x).1,
    P.bendPlane (levelCoord G x) 1)

/-- For the translation the action is that on the planes. -/
theorem bandMap_translation (P : AngleFamily) (x : E4) :
    bandMap (fun q => q 2) (fun s q => q + s • EuclideanSpace.single 2 1) P x =
      splitPlane.symm ((splitPlane x).1, P.bendPlane (splitPlane x).2) := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [bandMap, spaceSplit_apply, spaceSplit_symm_apply, levelCoord, splitPlane]

namespace IsBand

variable {G : E3 → ℝ} {Φ : ℝ → E3 → E3} {δ : ℝ} (h : IsBand G Φ δ) {P Q : AngleFamily}

include h

/-- Where the bending rests the action rests. -/
theorem bandMap_eq_self {x : E4} (hx : P.bendPlane (levelCoord G x) = levelCoord G x) :
    bandMap G Φ P x = x := by
  rw [bandMap, hx]
  show spaceSplit.symm (Φ (G (spaceSplit x).1 - G (spaceSplit x).1) (spaceSplit x).1, x 3) = x
  rw [sub_self, h.map_zero]
  exact spaceSplit.symm_apply_apply x

/-- In the coordinates the action is the bending. -/
theorem levelCoord_bandMap (hP : ∀ w, δ ≤ ‖w‖ → P.bendPlane w = w) (x : E4) :
    levelCoord G (bandMap G Φ P x) = P.bendPlane (levelCoord G x) := by
  rcases le_or_gt δ ‖levelCoord G x‖ with hw | hw
  · rw [h.bandMap_eq_self (hP _ hw), hP _ hw]
  · have h0 : |G (spaceSplit x).1| ≤ δ :=
      (abs_apply_le_norm (levelCoord G x) 0).trans hw.le
    have h1 : |P.bendPlane (levelCoord G x) 0| ≤ δ :=
      (abs_apply_le_norm _ 0).trans ((P.norm_bendPlane _).trans_le hw.le)
    have h3 : bandMap G Φ P x 3 = P.bendPlane (levelCoord G x) 1 := by
      simp [bandMap, spaceSplit_symm_apply]
    rw [levelCoord, h3, bandMap, ContinuousLinearEquiv.apply_symm_apply,
      h.apply_flow _ _ h0 (by rwa [add_sub_cancel])]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp

/-- The actions compose as the bendings do. -/
theorem bandMap_bandMap (hP : ∀ w, δ ≤ ‖w‖ → P.bendPlane w = w) (x : E4) :
    bandMap G Φ Q (bandMap G Φ P x) = bandMap G Φ (P.trans Q) x := by
  have hl := h.levelCoord_bandMap hP x
  have hq : (spaceSplit (bandMap G Φ P x)).1 =
      Φ (P.bendPlane (levelCoord G x) 0 - G (spaceSplit x).1) (spaceSplit x).1 := by
    rw [bandMap, ContinuousLinearEquiv.apply_symm_apply]
  have hG : G (spaceSplit (bandMap G Φ P x)).1 = P.bendPlane (levelCoord G x) 0 :=
    congrArg (fun v : E2 => v 0) hl
  conv_lhs => rw [bandMap]
  rw [hl, hG, hq, ← h.map_add, P.bendPlane_bendPlane Q]
  rw [bandMap]
  congr 3
  ring

/-- The action of the inverse undoes the action. -/
theorem symm_bandMap_bandMap (hP : ∀ w, δ ≤ ‖w‖ → P.bendPlane w = w) (x : E4) :
    bandMap G Φ P.symm (bandMap G Φ P x) = x := by
  rw [h.bandMap_bandMap hP]
  exact h.bandMap_eq_self (by rw [← P.bendPlane_bendPlane, P.symm_bendPlane_bendPlane])

omit h in
/-- The inverse rests where the bending rests. -/
theorem bendPlane_symm_eq_self {w : E2} (hw : P.bendPlane w = w) : P.symm.bendPlane w = w := by
  conv_lhs => rw [← hw]
  exact P.symm_bendPlane_bendPlane w

/-- The action is continuous. -/
theorem continuous_bandMap (P : AngleFamily) : Continuous (bandMap G Φ P) := by
  have hq : Continuous fun x : E4 => (spaceSplit x).1 := spaceSplit.continuous.fst
  have hG := h.contDiff.continuous.comp hq
  have hl : Continuous (levelCoord G) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      exacts [hG, (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).continuous])
  have hw := P.continuous_bendPlane.comp hl
  exact spaceSplit.symm.continuous.comp ((h.contDiff_flow.continuous.comp
    ((((PiLp.continuous_apply 2 _ 0).comp hw).sub hG).prodMk hq)).prodMk
      ((PiLp.continuous_apply 2 _ 1).comp hw))

/-- The coordinates are smooth. -/
theorem contDiff_levelCoord : ContDiff ℝ ∞ (levelCoord G) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  exacts [h.contDiff.comp spaceSplit.contDiff.fst,
    (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).contDiff]

/-- Off the surface the action is smooth. -/
theorem contDiffAt_bandMap (P : AngleFamily) {x : E4} (hx : levelCoord G x ≠ 0) :
    ContDiffAt ℝ ∞ (bandMap G Φ P) x := by
  have hw : ContDiffAt ℝ ∞ (fun y => P.bendPlane (levelCoord G y)) x :=
    (P.contDiffAt_bendPlane hx).comp x h.contDiff_levelCoord.contDiffAt
  have hq : ContDiffAt ℝ ∞ (fun y : E4 => (spaceSplit y).1) x := spaceSplit.contDiff.fst.contDiffAt
  have hw' : ∀ i, ContDiffAt ℝ ∞ (fun y => P.bendPlane (levelCoord G y) i) x := fun i =>
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hw
  exact spaceSplit.symm.contDiff.contDiffAt.comp x ((h.contDiff_flow.contDiffAt.comp x
    (((hw' 0).sub (h.contDiff.contDiffAt.comp x hq)).prodMk hq)).prodMk (hw' 1))

/-- The action as a homeomorphism. -/
def bandHomeomorph (hP : ∀ w, δ ≤ ‖w‖ → P.bendPlane w = w) : E4 ≃ₜ E4 where
  toFun := bandMap G Φ P
  invFun := bandMap G Φ P.symm
  left_inv := h.symm_bandMap_bandMap hP
  right_inv x := by
    rw [h.bandMap_bandMap fun w hw => bendPlane_symm_eq_self (hP w hw)]
    exact h.bandMap_eq_self (by rw [← P.symm.bendPlane_bendPlane, P.bendPlane_symm_bendPlane])
  continuous_toFun := h.continuous_bandMap P
  continuous_invFun := h.continuous_bandMap P.symm

/-- Off the surface the action is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_bandMap (hP : ∀ w, δ ≤ ‖w‖ → P.bendPlane w = w) {x : E4}
    (hx : levelCoord G x ≠ 0) : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (bandMap G Φ P) x := by
  have hP' : ∀ w, δ ≤ ‖w‖ → P.symm.bendPlane w = w := fun w hw => bendPlane_symm_eq_self (hP w hw)
  have hne : ∀ (R : AngleFamily), (∀ w, δ ≤ ‖w‖ → R.bendPlane w = w) → ∀ y,
      levelCoord G y ≠ 0 → levelCoord G (bandMap G Φ R y) ≠ 0 := fun R hR y hy h0 => by
    rw [h.levelCoord_bandMap hR] at h0
    exact hy (norm_eq_zero.1 (by rw [← R.norm_bendPlane, h0, norm_zero]))
  have ho : IsOpen {y : E4 | levelCoord G y ≠ 0} :=
    isOpen_ne.preimage h.contDiff_levelCoord.continuous
  exact ⟨{ toFun := bandMap G Φ P
           invFun := bandMap G Φ P.symm
           source := {y | levelCoord G y ≠ 0}
           target := {y | levelCoord G y ≠ 0}
           map_source' := hne P hP
           map_target' := hne P.symm hP'
           left_inv' := fun y _ => (h.bandHomeomorph hP).left_inv y
           right_inv' := fun y _ => (h.bandHomeomorph hP).right_inv y
           open_source := ho
           open_target := ho
           contMDiffOn_toFun := fun y hy =>
             (h.contDiffAt_bandMap P hy).contMDiffAt.contMDiffWithinAt
           contMDiffOn_invFun := fun y hy =>
             (h.contDiffAt_bandMap P.symm hy).contMDiffAt.contMDiffWithinAt }, hx,
    fun _ _ => rfl⟩

end IsBand

/-- **Shifts of the line.**  A family of increasing diffeomorphisms of the line, equal to the
identity far away, whose member `d` is the shift by `d` on a given interval for bounded `d`. -/
theorem exists_shift (A B : ℝ) :
    ∃ (S I : ℝ × ℝ → ℝ) (T : ℝ), ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ I ∧
      (∀ d t, I (d, S (d, t)) = t) ∧ (∀ d t, S (d, I (d, t)) = t) ∧
      (∀ d, StrictMono fun t => S (d, t)) ∧
      (∀ d t, |t| ≤ A → |d| ≤ B → S (d, t) = t + d) ∧
      (∀ d t, T ≤ |t| → S (d, t) = t) ∧ ∀ t, S (0, t) = t := by
  set B' := |B| + 1 with hB'
  have hB : 0 < B' := by positivity
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ζ : ContDiffBump (0 : ℝ) := ⟨B', 2 * B', hB, by linarith⟩
  obtain ⟨C, hC⟩ := (b.hasCompactSupport.deriv).exists_bound_of_continuous
    ((b.contDiff (n := 1)).continuous_deriv le_rfl)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set W := |A| + 2 * B' * C + 1 with hW
  have hWpos : 0 < W := by positivity
  set S : ℝ × ℝ → ℝ := fun p => p.2 + b (p.2 / W) * (ζ p.1 * p.1) with hS
  have hζ : ∀ d, |ζ d * d| ≤ 2 * B' := fun d => by
    rcases le_or_gt (2 * B') |d| with hd | hd
    · rw [ζ.zero_of_le_dist (by simpa [Real.dist_eq] using hd), zero_mul, abs_zero]
      positivity
    · rw [abs_mul, abs_of_nonneg ζ.nonneg]
      nlinarith [ζ.le_one (x := d), ζ.nonneg (x := d), abs_nonneg d]
  have hSs : ContDiff ℝ ∞ S := contDiff_snd.add ((b.contDiff.comp (contDiff_snd.div_const _)).mul
    ((ζ.contDiff.comp contDiff_fst).mul contDiff_fst))
  have hpos : ∀ d t, 0 < deriv (fun t => S (d, t)) t := fun d t => by
    have hb : HasDerivAt (fun t => b (t / W)) (deriv b (t / W) * (1 / W)) t :=
      ((b.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
        ((hasDerivAt_id t).div_const W)
    have hd : HasDerivAt (fun t => S (d, t)) (1 + deriv b (t / W) * (1 / W) * (ζ d * d)) t :=
      (hasDerivAt_id t).add (hb.mul_const (ζ d * d))
    rw [hd.deriv]
    have h1 : |deriv b (t / W) * (1 / W) * (ζ d * d)| < 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hWpos)]
      have h2 : |deriv b (t / W)| ≤ C := hC _
      calc |deriv b (t / W)| * (1 / W) * |ζ d * d| ≤ C * (1 / W) * (2 * B') := by
            gcongr
            exact hζ d
        _ = 2 * B' * C / W := by ring
        _ < 1 := by rw [div_lt_one hWpos, hW]; linarith [abs_nonneg A]
    linarith [(abs_lt.1 h1).1]
  have hmono : ∀ d, StrictMono fun t => S (d, t) := fun d => strictMono_of_deriv_pos (hpos d)
  have hfar : ∀ d t, 2 * W ≤ |t| → S (d, t) = t := fun d t ht => by
    simp only [hS]
    rw [b.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hWpos, le_div_iff₀ hWpos]
      linarith)]
    ring
  have hbij : ∀ d, Bijective fun t => S (d, t) := fun d =>
    ⟨(hmono d).injective, fun y => by
      refine intermediate_value_univ (-(|y| + 2 * W)) (|y| + 2 * W)
        (hSs.continuous.comp (by fun_prop)) ⟨?_, ?_⟩ <;>
      simp only [comp_apply]
      · rw [hfar d _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith [abs_nonneg y])]
        linarith [neg_abs_le y]
      · rw [hfar d _ (by rw [abs_of_pos (by positivity)]; linarith [abs_nonneg y])]
        linarith [le_abs_self y]⟩
  set I : ℝ × ℝ → ℝ := fun p => (Equiv.ofBijective _ (hbij p.1)).symm p.2
  have hSI : ∀ d t, S (d, I (d, t)) = t := fun d t =>
    (Equiv.ofBijective _ (hbij d)).apply_symm_apply t
  have hIS : ∀ d t, I (d, S (d, t)) = t := fun d t =>
    (Equiv.ofBijective _ (hbij d)).symm_apply_apply t
  refine ⟨S, I, 2 * W, hSs, contDiff_fibrewiseInverse hSs hpos hSI hIS, hIS, hSI, hmono,
    fun d t ht hd => ?_, hfar, fun t => by simp [hS]⟩
  have hb1 : b (t / W) = 1 := b.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hWpos]
    exact (div_le_one hWpos).2 (ht.trans ((le_abs_self A).trans (by rw [hW]; nlinarith))))
  have hz1 : ζ d = 1 := ζ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hd.trans ((le_abs_self B).trans (lt_add_one _).le))
  simp [hS, hb1, hz1]

end HandleCalculus

end
