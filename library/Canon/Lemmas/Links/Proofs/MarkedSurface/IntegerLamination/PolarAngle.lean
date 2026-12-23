import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PuncturePolar
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous angles in the plane

A map from a simply connected space to the plane without zeros has a continuous angle. If two
moving arcs that start at the origin never meet again and are straight at the start and at the end
of the motion, then the angle from the first to the second lies between the same two whole turns at
both times.

## Main results

* `exists_continuous_polarPlane_eq`, `exists_polarPlane_eq`: continuous angles.
* `exists_int_sub_mem_Ioo`: the angle between two moving arcs.
-/

noncomputable section

open Set Real Canon.MarkedSurface

namespace Published.Links.IntegerLamination

/-- A map from a simply connected space to the plane without zeros has a continuous angle with a
given value at one point. -/
theorem exists_continuous_polarPlane_eq {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {F : A → EuclideanSpace ℝ (Fin 2)} (hF : Continuous F)
    (h0 : ∀ x, F x ≠ 0) {x₀ : A} {θ : ℝ} (hθ : F x₀ = polarPlane ‖F x₀‖ θ) :
    ∃ L : A → ℝ, Continuous L ∧ L x₀ = θ ∧ ∀ x, F x = polarPlane ‖F x‖ (L x) := by
  set e := Complex.orthonormalBasisOneI.repr
  have he (r θ : ℝ) : e (r * Circle.exp θ) = polarPlane r θ := by
    ext i
    fin_cases i <;> simp [e, polarPlane, Canon.planePoint, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  have hn x : (‖F x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))
  let G : C(A, Circle) := ⟨fun x ↦ ⟨e.symm (F x) / ‖F x‖, mem_sphere_zero_iff_norm.2 <| by
      rw [norm_div, e.symm.norm_map, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (h0 x))]⟩,
    ((e.symm.continuous.comp hF).div (Complex.continuous_ofReal.comp hF.norm) hn).subtype_mk _⟩
  have hG {x : A} {θ : ℝ} : Circle.exp θ = G x ↔ F x = polarPlane ‖F x‖ θ := by
    rw [← he, ← e.symm_apply_eq, Circle.ext_iff, eq_comm, mul_comm]
    exact div_eq_iff (hn x)
  obtain ⟨L, ⟨hL, h⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G x₀ θ
    (hG.2 hθ)
  exact ⟨L, L.continuous, hL, fun x ↦ hG.1 (congrFun h x)⟩

/-- Along a path in the plane that misses the origin the angle can be followed continuously. -/
theorem exists_polarPlane_eq {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hw : ContinuousOn w (Icc 0 1))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, w s ≠ 0) {θ : ℝ} (hθ : w 0 = polarPlane ‖w 0‖ θ) :
    ∃ a : ℝ → ℝ, Continuous a ∧ a 0 = θ ∧ ∀ s ∈ Icc (0 : ℝ) 1, w s = polarPlane ‖w s‖ (a s) := by
  set p : ℝ → ℝ := fun s ↦ projIcc 0 1 zero_le_one s
  have hp s : p s ∈ Icc (0 : ℝ) 1 := Subtype.coe_prop _
  have hpid s (hs : s ∈ Icc (0 : ℝ) 1) : p s = s := congrArg Subtype.val (projIcc_of_mem _ hs)
  have hp0 : p 0 = 0 := hpid 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨a, ha, ha0, h⟩ := exists_continuous_polarPlane_eq (F := w ∘ p) (x₀ := (0 : ℝ))
    (hw.comp_continuous (by fun_prop) hp) (fun s ↦ h0 _ (hp s)) (by simpa [hp0] using hθ)
  exact ⟨a, ha, ha0, fun s hs ↦ by simpa [hpid s hs] using h s⟩

theorem polarPlane_add_pi (r θ : ℝ) : polarPlane r (θ + π) = -polarPlane r θ := by
  ext i
  fin_cases i <;> simp [polarPlane, Canon.planePoint]

/-- Two continuous angles of the same path differ by a fixed number of whole turns. -/
theorem exists_int_eq_add {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hb : ContinuousOn b (Icc 0 1)) (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, b s = a s + k * (2 * π)) :
    ∃ k : ℤ, ∀ s ∈ Icc (0 : ℝ) 1, b s = a s + k * (2 * π) := by
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := isPreconnected_Icc.eqOn_const_of_mapsTo
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range ((hb.sub ha).div_const (2 * π))
    (fun s hs ↦ (h s hs).imp fun k hk ↦
      (eq_div_iff two_pi_pos.ne').2 (sub_eq_iff_eq_add'.2 hk).symm) ⟨_, 0, rfl⟩
  exact ⟨k, fun s hs ↦ sub_eq_iff_eq_add'.1 ((div_eq_iff two_pi_pos.ne').1 (hk hs))⟩

/-- Along a segment that misses the origin the angle changes by less than half a turn. -/
theorem abs_sub_lt_pi {p q : EuclideanSpace ℝ (Fin 2)} {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, (1 - x) • p + x • q ≠ 0)
    (h : ∀ x ∈ Icc (0 : ℝ) 1,
      (1 - x) • p + x • q = polarPlane ‖(1 - x) • p + x • q‖ (a x)) : |a 1 - a 0| < π := by
  by_contra! hge
  obtain ⟨x, hx, hxπ⟩ := intermediate_value_Icc zero_le_one (f := fun x ↦ |a x - a 0|)
    (ha.sub continuousOn_const).abs ⟨by simpa using pi_nonneg, hge⟩
  have h1 := h 0 (left_mem_Icc.2 zero_le_one)
  have h2 := h x hx
  have hA := norm_pos_iff.2 (h0 0 (left_mem_Icc.2 zero_le_one))
  have hB := norm_pos_iff.2 (h0 x hx)
  have hπ : polarPlane 1 (a x) = -polarPlane 1 (a 0) := by
    obtain h | h := (abs_eq pi_nonneg).1 hxπ <;> rw [sub_eq_iff_eq_add] at h <;>
      ext i <;> fin_cases i <;> simp [polarPlane, Canon.planePoint, h, cos_add, sin_add]
  set A := ‖(1 - 0 : ℝ) • p + (0 : ℝ) • q‖
  set B := ‖(1 - x) • p + x • q‖
  rw [← mul_one A, ← smul_polarPlane] at h1
  rw [← mul_one B, ← smul_polarPlane, hπ] at h2
  refine h0 (A * x / (A + B)) ⟨by positivity [hx.1], ?_⟩ ?_
  · rw [div_le_one₀ (by positivity)]
    nlinarith [hx.2]
  · have : (1 - A * x / (A + B)) • p + (A * x / (A + B)) • q = (A + B)⁻¹ •
        (A • ((1 - x) • p + x • q) + B • ((1 - 0 : ℝ) • p + (0 : ℝ) • q)) := by
      match_scalars <;> field_simp <;> ring
    rw [this, h1, h2]
    module

/-- Two moving arcs start at the origin and never meet again. If both are straight at the start
and at the end of the motion, then the angle from the first to the second lies between the same two
whole turns at both times. -/
theorem exists_int_sub_mem_Ioo {v w : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {l m : ℝ} (hl : 0 < l)
    (hm : 0 < m) (hv : ContinuousOn v (Icc 0 1 ×ˢ Icc 0 l))
    (hw : ContinuousOn w (Icc 0 1 ×ˢ Icc 0 m)) (hv0 : ∀ s ∈ Icc (0 : ℝ) 1, v (s, 0) = 0)
    (hw0 : ∀ s ∈ Icc (0 : ℝ) 1, w (s, 0) = 0)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 l, ∀ u ∈ Icc 0 m, v (s, t) = w (s, u) → t = 0 ∧ u = 0)
    (hvs : ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc 0 l, v (s, t) = (t / l) • v (s, l))
    (hws : ∀ s ∈ ({0, 1} : Set ℝ), ∀ u ∈ Icc 0 m, w (s, u) = (u / m) • w (s, m))
    {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hva : ∀ s ∈ Icc (0 : ℝ) 1, v (s, l) = polarPlane ‖v (s, l)‖ (a s))
    (hwb : ∀ s ∈ Icc (0 : ℝ) 1, w (s, m) = polarPlane ‖w (s, m)‖ (b s)) :
    ∃ k : ℤ, ∀ s ∈ ({0, 1} : Set ℝ), b s - a s ∈ Ioo (k * (2 * π)) ((k + 1) * (2 * π)) := by
  set p : ℝ → ℝ := fun s ↦ projIcc 0 1 zero_le_one s
  have hpc : Continuous p := by fun_prop
  have hp s : p s ∈ Icc (0 : ℝ) 1 := Subtype.coe_prop _
  have hpid s (hs : s ∈ Icc (0 : ℝ) 1) : p s = s := congrArg Subtype.val (projIcc_of_mem _ hs)
  have hmul {c x : ℝ} (hc : 0 < c) (hx : x ∈ Icc (0 : ℝ) 1) : c * x ∈ Icc 0 c :=
    ⟨mul_nonneg hc.le hx.1, mul_le_of_le_one_right hc.le hx.2⟩
  have hsub {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 hx.2, sub_le_self _ hx.1⟩
  -- the vector from a point of the first arc to a point of the second
  set K : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ w (p q.1, m * (1 - p q.2)) - v (p q.1, l * p q.2)
  have hK : Continuous K :=
    (hw.comp_continuous (by fun_prop) fun q ↦ ⟨hp _, hmul hm (hsub (hp _))⟩).sub
      (hv.comp_continuous (by fun_prop) fun q ↦ ⟨hp _, hmul hl (hp _)⟩)
  have hK0 q : K q ≠ 0 := fun h ↦ by
    obtain ⟨h1, h2⟩ := hne _ (hp q.1) _ (hmul hl (hp q.2)) _ (hmul hm (hsub (hp q.2)))
      (sub_eq_zero.1 h).symm
    rw [mul_eq_zero_iff_left hl.ne'] at h1
    simp [h1, hm.ne'] at h2
  obtain ⟨θ, -, hθ⟩ := exists_eq_polarPlane (K 0)
  obtain ⟨L, hL, -, hLK⟩ := exists_continuous_polarPlane_eq hK hK0 hθ
  have hint {q : ℝ × ℝ} {c : ℝ} (hc : K q = polarPlane ‖K q‖ c) : ∃ k : ℤ, L q = c + k * (2 * π) :=
    ((polarPlane_eq_iff (norm_pos_iff.2 (hK0 q)) (norm_nonneg _)).1 (hc.symm.trans (hLK q))).2
  have hp0 : p 0 = 0 := hpid 0 (left_mem_Icc.2 zero_le_one)
  have hp1 : p 1 = 1 := hpid 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨i, hi⟩ := exists_int_eq_add hb (b := fun s ↦ L (s, 0)) (by fun_prop) fun s hs ↦ hint <| by
    simpa [K, hpid s hs, hp0, hv0 s hs] using hwb s hs
  obtain ⟨j, hj⟩ := exists_int_eq_add (a := fun s ↦ a s + π) (ha.add continuousOn_const)
    (b := fun s ↦ L (s, 1)) (by fun_prop) fun s hs ↦ hint <| by
      simpa [K, hpid s hs, hp1, hw0 s hs, polarPlane_add_pi] using hva s hs
  refine ⟨j - i, fun s hs ↦ ?_⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := by obtain rfl | rfl := hs <;> simp
  have hKs x (hx : x ∈ Icc (0 : ℝ) 1) : (1 - x) • w (s, m) + x • -v (s, l) = K (s, x) := by
    simp only [K, hpid s hs', hpid x hx, hvs s hs _ (hmul hl hx), hws s hs _ (hmul hm (hsub hx)),
      mul_div_cancel_left₀ _ hl.ne', mul_div_cancel_left₀ _ hm.ne', smul_neg, ← sub_eq_add_neg]
  have := abs_lt.1 (abs_sub_lt_pi (a := fun x ↦ L (s, x)) (by fun_prop)
    (fun x hx ↦ hKs x hx ▸ hK0 _) fun x hx ↦ hKs x hx ▸ hLK _)
  rw [hi s hs', hj s hs'] at this
  push_cast
  constructor <;> linarith

end Published.Links.IntegerLamination

end
