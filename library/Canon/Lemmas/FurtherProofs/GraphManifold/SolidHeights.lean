/-
A taut foliation of the solid torus by meridian discs.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.StripFunctions
import Canon.Lemmas.FurtherProofs.GraphManifold.TorusHeights

/-!
# The foliation of the solid torus

An action of the lattice on the line for which the meridian acts trivially and the core moves a
point comes from the foliation of the solid torus by its meridian discs.

## Main results

* `exists_isTautFoliation_solid`: the foliation.
-/

open Topology Set Function Real Metric

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The disc without its centre in polar coordinates. -/
def polarHomeo : Circle × CollarHeight ≃ₜ {p : closedBall (0 : ℂ) 1 // (p : ℂ) ≠ 0} where
  toFun q := ⟨⟨((1 - q.2 : ℝ) : ℂ) * q.1, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      norm_of_nonneg (sub_nonneg.2 q.2.2.2.le)]
    exact sub_le_self _ q.2.2.1⟩,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (sub_pos.2 q.2.2.2).ne') (Circle.coe_ne_zero _)⟩
  invFun p := (⟨(p.1 : ℂ) / ‖(p.1 : ℂ)‖, mem_sphere_zero_iff_norm.2 (by simp [p.2])⟩,
    ⟨1 - ‖(p.1 : ℂ)‖, sub_nonneg.2 (mem_closedBall_zero_iff.1 p.1.2),
      sub_lt_self _ (norm_pos_iff.2 p.2)⟩)
  left_inv q := by
    have h : ‖((1 - q.2 : ℝ) : ℂ) * q.1‖ = 1 - q.2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        norm_of_nonneg (sub_nonneg.2 q.2.2.2.le)]
    refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
    · show ((1 - q.2 : ℝ) : ℂ) * q.1 / ‖((1 - q.2 : ℝ) : ℂ) * q.1‖ = q.1
      rw [h, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (sub_pos.2 q.2.2.2).ne')]
    · show 1 - ‖((1 - q.2 : ℝ) : ℂ) * q.1‖ = q.2
      rw [h, sub_sub_cancel]
  right_inv p := by
    refine Subtype.ext (Subtype.ext ?_)
    show ((1 - (1 - ‖(p.1 : ℂ)‖) : ℝ) : ℂ) * ((p.1 : ℂ) / ‖(p.1 : ℂ)‖) = p.1
    rw [sub_sub_cancel, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 p.2))]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine .prodMk (.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun p =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 p.2)) _) (by fun_prop)

/-- A collar of the boundary torus of the solid torus. -/
theorem isOpenEmbedding_solidCollar : IsOpenEmbedding fun q : (Circle × Circle) × CollarHeight =>
    ((polarHomeo (q.1.1, q.2)).1, q.1.2) := by
  let e : (Circle × Circle) × CollarHeight ≃ₜ (Circle × CollarHeight) × Circle :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h : IsOpen {p : closedBall (0 : ℂ) 1 | (p : ℂ) ≠ 0} :=
    isOpen_ne.preimage continuous_subtype_val
  exact ((h.isOpenEmbedding_subtypeVal.comp polarHomeo.isOpenEmbedding).prodMap .id).comp
    e.isOpenEmbedding

/-- A point that is moved has a function on the line that carries the translation by one to the
homeomorphism and is strictly increasing in one of the two directions. -/
theorem exists_strictMono_mul {k : ℝ ≃o ℝ} {x : ℝ} (hx : k x ≠ x) :
    ∃ (ε : ℤ) (L : ℝ → ℝ), ε * ε = 1 ∧ Continuous L ∧ L 0 = x ∧ (∀ t, L (t + 1) = k (L t)) ∧
      StrictMono fun t => L (ε * t) := by
  rcases hx.lt_or_gt with h | h
  · obtain ⟨L, h1, h2, h3, h4⟩ := exists_strictMono_map_add_one (g := k⁻¹) (x := x) (by
      rw [← k.lt_iff_lt]
      simpa using h)
    refine ⟨-1, fun t => L (-t), by norm_num, by fun_prop, by simpa, fun t => ?_, by simpa⟩
    have h5 := h4 (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring] at h5
    beta_reduce
    rw [h5, RelIso.apply_inv_self]
  · obtain ⟨L, h1, h2, h3, h4⟩ := exists_strictMono_map_add_one h
    exact ⟨1, L, by norm_num, h1, h3, h4, by simpa⟩

/-- **The foliation of the solid torus** by meridian discs. -/
theorem exists_isTautFoliation_solid {ρ : Lattice →* (ℝ ≃o ℝ)} (h0 : ρ (.ofAdd ![1, 0]) = 1)
    {x : ℝ} (h1 : ρ (.ofAdd ![0, 1]) x ≠ x) :
    ∃ (H : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 1 × Circle → ℝ) (v : Fin 2 → ℤ)
      (f : (Fin 2 → ℝ) → ℝ), IsTorusFunction ρ v f ∧ x ∈ range f ∧
        IsTautFoliation H (range fun y : Circle × Circle => (⟨y.1, by simp [y.1.norm_coe]⟩, y.2)) ∧
          IsProductNear H (fun y : Circle × Circle => (⟨y.1, by simp [y.1.norm_coe]⟩, y.2))
            (torusHeights f) ∅ := by
  obtain ⟨ε, L, hε, hL, hL0, hL1, hLm⟩ := exists_strictMono_mul h1
  have hε' : (ε : ℝ) * ε = 1 := mod_cast hε
  have hn := apply_add_int hL1
  have hρ (n : Fin 2 → ℤ) : ρ (.ofAdd n) = ρ (.ofAdd ![0, 1]) ^ n 1 := by
    have h2 : (Multiplicative.ofAdd n : Lattice) =
        .ofAdd ![1, 0] ^ n 0 * .ofAdd ![0, 1] ^ n 1 := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      congr 1
      ext i
      fin_cases i <;> simp
    rw [h2, map_mul, map_zpow, map_zpow, h0, one_zpow, one_mul]
  -- the line covers the circle
  let c : ℝ → Circle := fun t => Circle.exp (2 * π * (ε * t))
  have hc : IsLocalHomeomorph c := Circle.isCoveringMap_exp.isLocalHomeomorph.comp
    ((Homeomorph.mulLeft₀ (ε : ℝ) (left_ne_zero_of_mul_eq_one hε')).trans
      (Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne')).isLocalHomeomorph
  have hc' (u : Circle) : c (ε * angleNear u u) = u := by
    simp only [c]
    rw [← mul_assoc (ε : ℝ), hε', one_mul, exp_angleNear]
  have hnear (t : ℝ) : SameOrder t (fun s => L (angleNear (c t) (c s))) fun s => L (ε * s) := by
    obtain ⟨n, hn'⟩ := exists_angleNear_exp (ε * t)
    refine .trans (.of_eventuallyEq ?_)
      (.of_strictMono (ρ (.ofAdd ![0, 1]) ^ n).strictMono t fun s => L (ε * s))
    filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually hn'] with s hs
    exact (congrArg L hs).trans (hn _ n)
  have hc1 : Periodic c 1 := fun t => Circle.exp_eq_exp.2 ⟨ε, by ring⟩
  clear_value c
  refine ⟨fun p q => L (angleNear p.2 q.2), ![0, ε], fun z => L (z 1), ⟨by fun_prop, fun z n => ?_,
    fun z s t hst => ?_⟩, ⟨0, hL0⟩, fun ⟨p, u⟩ hp => ?_,
      fun q => ((polarHomeo (q.1.1, q.2)).1, q.1.2), isOpenEmbedding_solidCollar, fun y => ?_,
        disjoint_empty _, fun y r _ => .refl _ _⟩
  · rw [hρ]
    exact hn _ _
  · have h2 (r : ℝ) : (z + r • fun i => ((![0, ε] i : ℤ) : ℝ)) 1 = ε * (ε * z 1 + r) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination (-(z 1)) * hε'
    beta_reduce
    rw [h2, h2]
    exact hLm (by linarith)
  · let B : Set ℂ := ball 0 1
    have hp' : ‖(p : ℂ)‖ ≠ 1 := fun h => hp ⟨(⟨p, mem_sphere_zero_iff_norm.2 h⟩, u), rfl⟩
    have hB : (p : ℂ) ∈ B := mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 p.2).lt_of_ne hp')
    obtain ⟨t, rfl⟩ : ∃ t, c t = u := ⟨_, hc' u⟩
    constructor
    · have : Nonempty B := ⟨⟨p, hB⟩⟩
      have hi : IsOpenEmbedding (inclusion ball_subset_closedBall : B → closedBall (0 : ℂ) 1) :=
        .inclusion _ (isOpen_ball.preimage continuous_subtype_val)
      have h2 := (isOpen_ball : IsOpen B).isOpenEmbedding_subtypeVal.prodMap (.id (X := ℝ))
      obtain ⟨e, he, rfl⟩ := hc t
      exact IsFoliatedAt.map (H := fun _ q : B × ℝ => L (ε * q.2)) (x := (⟨p, hB⟩, t))
        ⟨(h2.comp (isOpenEmbedding_of_strictMono (A := B) (F := fun q => L (ε * q.2)) (by fun_prop)
          fun _ => hLm)).toOpenPartialHomeomorph _, mem_univ _, fun y _ => .refl _ _⟩
        ((hi.toOpenPartialHomeomorph _).prod e) ⟨mem_univ _, he⟩
        (.of_forall fun y => (hnear y.2).comp continuousAt_snd)
    · have h2 := hc.continuous
      refine IsUpCurve.isTautAt (H := fun p q : closedBall (0 : ℂ) 1 × Circle =>
        L (angleNear p.2 q.2)) (γ := fun t => (p, c t)) ⟨by fun_prop, fun t => Prod.ext rfl (hc1 t),
          fun t => (hnear t).trans (.of_strictMono hLm t id)⟩ (disjoint_left.2 ?_) t
      rintro _ ⟨s, rfl⟩ ⟨y, hy⟩
      exact hp' (by rw [← congrArg (fun q => ‖(q.1 : ℂ)‖) hy]; exact y.1.norm_coe)
  · refine Prod.ext (Subtype.ext ?_) rfl
    show ((1 - (0 : ℝ) : ℝ) : ℂ) * y.1 = y.1
    simp

end FurtherProofs.GraphManifold
