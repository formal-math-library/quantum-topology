/-
The frame of conormal cones is homotopic to the coordinate frame of the conormal torus.
-/
import Canon.KnotContact.CauchyRiemann
import Canon.Lemmas.KnotContact.OvalChords
import Canon.Lemmas.FurtherProofs.ConormalTorus.Parametrisation

/-!
# The frame of conormal cones and the coordinates of the conormal torus

The first two vectors of the frame of the cone over the unit conormal lift are tangent to the lift.
The second is the velocity of the meridians, the first that of the longitudes up to a multiple of
the second which depends on the longitude alone.  So the two frames of the torus are homotopic, and
they give the same spin structure.

## Main statements

* `KnotContact.hasDerivAt_torusPoint_coneFrame`: the velocities of the coordinates in the frame.
* `KnotContact.exists_homotopy_coneFrame`: the homotopy to the coordinate frame.
-/

open Real
open FurtherProofs.ConormalTorus
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N : ℝ → Space}

/-- The values of the frame of the cone at a point of the torus with coordinates. -/
private theorem coneFrame_torusPoint (h : IsSeifertNormal K N) (s θ : ℝ) (v : Fin 3 → ℝ) :
    coneFrame K (torusPoint K N s θ) v = (v 0 • deriv (K 0) s,
      (v 0 * (-⟪(torusPoint K N s θ).2, deriv (deriv (K 0)) s⟫ /
        ⟪deriv (K 0) s, deriv (K 0) s⟫)) • deriv (K 0) s +
        v 1 • cross (unitTangent K s) (torusPoint K N s θ).2 + v 2 • (torusPoint K N s θ).2) := by
  have hx : torusPoint K N s θ ∈ conormalCone K := by
    obtain ⟨h1, h2⟩ := inner_rotate (isUnitPair_unitTangent h s) θ
    rw [unitTangent, real_inner_smul_right] at h2
    exact ⟨norm_ne_zero_iff.1 (h1 ▸ one_ne_zero), s, rfl,
      (mul_eq_zero.1 h2).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)))⟩
  obtain ⟨h3, h4⟩ := deriv_parameter K s
  have h5 : (torusPoint K N s θ).1 = K 0 s := rfl
  simp only [coneFrame, if_pos hx, h5, h3, h4]
  refine Prod.ext ?_ ?_ <;> simp [Fin.sum_univ_three, unitTangent, smul_smul]

/-- The quarter turn of the covector with coordinates. -/
private theorem cross_torusPoint (h : IsSeifertNormal K N) (s θ : ℝ) :
    cross (unitTangent K s) (torusPoint K N s θ).2 =
      cos θ • cross (unitTangent K s) (N s) - sin θ • N s := by
  have hu := isUnitPair_unitTangent h s
  obtain ⟨pp, ee, pe⟩ := hu.inner_self
  obtain ⟨cc, ec, ce⟩ := inner_cross_normal hu
  rw [eq_smul_add_smul_of_inner_eq_zero hu
    (v := cross (unitTangent K s) (torusPoint K N s θ).2)
    ((real_inner_comm _ _).trans (inner_self_cross _ _).1), inner_cross_swap, inner_cross_cross,
    pp, pe]
  simp only [torusPoint, inner_add_left, real_inner_smul_left, ee, cc, ec, ce]
  module

/-- The product rule for two fields of vectors with a constant inner product. -/
private theorem inner_deriv_eq_zero {f g : ℝ → Space} {f' g' : Space} {s c : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) (h : ∀ r, ⟪f r, g r⟫ = c) :
    ⟪f s, g'⟫ + ⟪f', g s⟫ = 0 :=
  (hf.inner ℝ hg).unique ((hasDerivAt_const s c).congr_of_eventuallyEq (.of_forall h))

/-- **The velocities of the coordinates of the conormal torus** in the frame of the cone: the
second vector of the frame is that of the meridians, and the first is that of the longitudes up to a
multiple of the second. -/
theorem hasDerivAt_torusPoint_coneFrame (h : IsSeifertNormal K N) (s θ : ℝ) :
    HasDerivAt (fun r => torusPoint K N r θ) (coneFrame K (torusPoint K N s θ)
        ![1, ⟪deriv N s, cross (unitTangent K s) (N s)⟫, 0]) s ∧
      HasDerivAt (torusPoint K N s) (coneFrame K (torusPoint K N s θ) ![0, 1, 0]) θ := by
  constructor
  · have hv := ((contDiff_infty_iff_deriv.1 (K.contDiff 0)).2.differentiable (by simp)
      s).hasDerivAt
    have hN := (h.contDiff.differentiable (by simp) s).hasDerivAt
    obtain ⟨B', hB⟩ : ∃ B', HasDerivAt (fun r => cross (unitTangent K r) (N r)) B' s :=
      ⟨_, ((contDiff_cross.comp ((contDiff_unitTangent K).prodMk h.contDiff)).differentiable
        (by simp) s).hasDerivAt⟩
    have hT (r : ℝ) : deriv (K 0) r = ‖deriv (K 0) r‖ • unitTangent K r := by
      rw [unitTangent, smul_inv_smul₀ (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 r))]
    have hBv (r : ℝ) : ⟪cross (unitTangent K r) (N r), deriv (K 0) r⟫ = 0 := by
      rw [hT, real_inner_smul_right, real_inner_comm, (inner_self_cross _ _).1, mul_zero]
    have h1 := inner_deriv_eq_zero hN hN fun r => (isUnitPair_unitTangent h r).inner_self.2.1
    have h2 := inner_deriv_eq_zero hB hB fun r =>
      (inner_cross_normal (isUnitPair_unitTangent h r)).1
    have h3 := inner_deriv_eq_zero hN hB fun r =>
      (inner_cross_normal (isUnitPair_unitTangent h r)).2.1
    have h4 := inner_deriv_eq_zero hN hv h.inner_deriv
    have h5 := inner_deriv_eq_zero hB hv hBv
    rw [coneFrame_torusPoint h, cross_torusPoint h]
    refine (((K.contDiff 0).differentiable (by simp) s).hasDerivAt.prodMk
      ((hN.const_smul (cos θ)).add (hB.const_smul (sin θ)))).congr_deriv (Prod.ext (by simp) ?_)
    set v := deriv (K 0) s with hvdef
    set κ := -⟪(torusPoint K N s θ).2, deriv (deriv (K 0)) s⟫ / ⟪v, v⟫ with hκ
    have hvv : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.2 (K.deriv_ne_zero 0 s)
    have hκv : κ * ⟪v, v⟫ = cos θ * ⟪deriv N s, v⟫ + sin θ * ⟪B', v⟫ := by
      rw [hκ, div_mul_cancel₀ _ hvv]
      simp only [torusPoint, inner_add_left, real_inner_smul_left]
      linear_combination -cos θ * h4 - sin θ * h5
    have key := eq_smul_add_smul_of_inner_eq_zero (isUnitPair_unitTangent h s)
      (v := cos θ • deriv N s + sin θ • B' - κ • v) (by
        rw [unitTangent, real_inner_smul_right, inner_sub_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, ← hvdef, hκv, sub_self,
          mul_zero])
    have n1 : ⟪deriv N s, N s⟫ = 0 := by linarith [real_inner_comm (N s) (deriv N s)]
    have n2 : ⟪B', cross (unitTangent K s) (N s)⟫ = 0 := by
      linarith [real_inner_comm (cross (unitTangent K s) (N s)) B']
    have n3 : ⟪B', N s⟫ = -⟪deriv N s, cross (unitTangent K s) (N s)⟫ := by
      linarith [real_inner_comm (N s) B']
    have n4 : ⟪v, N s⟫ = 0 := (real_inner_comm _ _).trans (h.inner_deriv s)
    have n5 : ⟪v, cross (unitTangent K s) (N s)⟫ = 0 := (real_inner_comm _ _).trans (hBv s)
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, n1, n2, n3, n4, n5] at key
    simp only [Matrix.cons_val]
    linear_combination (norm := module) key
  · rw [coneFrame_torusPoint h, cross_torusPoint h]
    refine ((hasDerivAt_const θ (K 0 s)).prodMk (((hasDerivAt_cos θ).smul_const (N s)).add
      ((hasDerivAt_sin θ).smul_const (cross (unitTangent K s) (N s))))).congr_deriv ?_
    refine Prod.ext (by simp) ?_
    simp
    abel

/-- The velocity of a periodic curve is periodic. -/
private theorem periodic_deriv {f : ℝ → Space} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun s => by
  rw [← deriv_comp_add_const, show (fun y => f (y + T)) = f from funext hf]

/-- **The frame of the cone is homotopic to the coordinate frame of the conormal torus.**  The first
two vectors of the frame are joined to the velocities of the coordinates by frames of the tangent
planes of the torus. -/
theorem exists_homotopy_coneFrame (h : IsSeifertNormal K N) :
    ∃ F : ℝ → ℝ × ℝ → Fin 2 → Phase, Continuous (fun q : ℝ × ℝ × ℝ => F q.1 q.2) ∧
      (∀ t x, F t (x.1 + 2 * π, x.2) = F t x ∧ F t (x.1, x.2 + 2 * π) = F t x) ∧
      (∀ t x, LinearIndependent ℝ (F t x) ∧
        Submodule.span ℝ (Set.range (F t x)) = Submodule.span ℝ (Set.range (F 1 x))) ∧
      (∀ x, F 0 x = ![coneFrame K (torusPoint K N x.1 x.2) ![1, 0, 0],
        coneFrame K (torusPoint K N x.1 x.2) ![0, 1, 0]]) ∧
      ∀ x, HasDerivAt (fun r => torusPoint K N r x.2) (F 1 x 0) x.1 ∧
        HasDerivAt (torusPoint K N x.1) (F 1 x 1) x.2 := by
  have hT (s : ℝ) : unitTangent K (s + 2 * π) = unitTangent K s := by
    rw [unitTangent, unitTangent, periodic_deriv (K.periodic 0) s]
  have hper (s θ : ℝ) : torusPoint K N (s + 2 * π) θ = torusPoint K N s θ := by
    rw [torusPoint, torusPoint, hT, K.periodic 0 s, h.periodic s]
  have hspan (t u : ℝ) (x : ℝ × ℝ) : Submodule.span ℝ (Set.range ![coneFrame K
      (torusPoint K N x.1 x.2) ![1, t, 0], coneFrame K (torusPoint K N x.1 x.2) ![0, 1, 0]]) ≤
      Submodule.span ℝ (Set.range ![coneFrame K (torusPoint K N x.1 x.2) ![1, u, 0],
        coneFrame K (torusPoint K N x.1 x.2) ![0, 1, 0]]) := by
    have e : (![1, t, 0] : Fin 3 → ℝ) = ![1, u, 0] + (t - u) • ![0, 1, 0] := by
      ext i
      fin_cases i <;> simp
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · simp only [e, map_add, map_smul]
      exact add_mem (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · exact Submodule.subset_span ⟨1, rfl⟩
  refine ⟨fun t x => ![coneFrame K (torusPoint K N x.1 x.2)
    ![1, t * ⟪deriv N x.1, cross (unitTangent K x.1) (N x.1)⟫, 0],
    coneFrame K (torusPoint K N x.1 x.2) ![0, 1, 0]], ?_, fun t x => ⟨?_, ?_⟩,
    fun t x => ⟨?_, le_antisymm (hspan _ _ _) (hspan _ _ _)⟩, fun x => by simp, fun x => ?_⟩
  · have hv : Continuous (deriv (K 0)) := (K.contDiff 0).continuous_deriv (by simp)
    have hv' : Continuous (deriv (deriv (K 0))) :=
      (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2.continuous_deriv (by simp)
    have hN : Continuous N := h.contDiff.continuous
    have hN' : Continuous (deriv N) := h.contDiff.continuous_deriv (by simp)
    have hB : Continuous fun s => cross (unitTangent K s) (N s) :=
      (contDiff_cross.comp ((contDiff_unitTangent K).prodMk h.contDiff)).continuous
    have hp : Continuous fun x : ℝ × ℝ => torusPoint K N x.1 x.2 :=
      (contDiff_torusPoint h.contDiff).continuous
    have hvv (s : ℝ) : ⟪deriv (K 0) s, deriv (K 0) s⟫ ≠ 0 :=
      inner_self_ne_zero.2 (K.deriv_ne_zero 0 s)
    have hs : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := continuous_snd.fst
    have hq := (((hp.comp continuous_snd).snd.inner (hv'.comp hs)).neg.div
      ((hv.comp hs).inner (hv.comp hs)) fun q => hvv _).smul (hv.comp hs)
    have hX := ((continuous_cos.comp continuous_snd.snd).smul (hB.comp hs)).sub
      ((continuous_sin.comp continuous_snd.snd).smul (hN.comp hs))
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa [coneFrame_torusPoint h, cross_torusPoint h] using (hv.comp hs).prodMk
        (hq.add ((continuous_fst.mul ((hN'.comp hs).inner (hB.comp hs))).smul hX))
    · simpa [coneFrame_torusPoint h, cross_torusPoint h] using
        (continuous_const (y := (0 : Space))).prodMk hX
  · simp only [hper, hT, periodic_deriv h.periodic x.1, h.periodic x.1]
  · simp [torusPoint]
  · have hv := K.deriv_ne_zero 0 x.1
    have hX : cross (unitTangent K x.1) (torusPoint K N x.1 x.2).2 ≠ 0 := by
      obtain ⟨-, ee, -⟩ := (isUnitPair_unitTangent h x.1).inner_self
      obtain ⟨cc, ec, ce⟩ := inner_cross_normal (isUnitPair_unitTangent h x.1)
      rw [cross_torusPoint h, ← inner_self_ne_zero (𝕜 := ℝ)]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ee,
        cc, ec, ce]
      nlinarith [sin_sq_add_cos_sq x.2]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    simp only [coneFrame_torusPoint h, Matrix.cons_val] at hab
    have ha : a = 0 := by simpa [hv] using congrArg Prod.fst hab
    exact ⟨ha, by simpa [ha, hX] using congrArg Prod.snd hab⟩
  · obtain ⟨h1, h2⟩ := hasDerivAt_torusPoint_coneFrame h x.1 x.2
    exact ⟨by simpa using h1, h2⟩

end KnotContact

end
