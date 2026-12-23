/-
The circle bundle over a Möbius band, as a leg of a graph manifold.
-/
import Canon.Bridge.Proofs.Manifold.OrientationLoop
import Canon.Lemmas.FurtherProofs.GraphManifold.Legs
import Canon.Lemmas.FurtherProofs.GraphManifold.MoebiusPiece
import Canon.Lemmas.Topology.CircleBundleAnnulus

/-!
# The leg over a Möbius band

A part of an oriented 3-manifold that is a circle bundle over a Möbius band is the twisted product,
because a path once round the band would otherwise reverse the orientation.  So it is made of the
pair of pants times the circle and two solid tori.

## Main results

* `GraphManifold.exists_twisted_param_mobius`: the parametrisation of the bundle.
* `GraphManifold.exists_realisesOn_mobius`: the pieces.
-/

open Topology Metric Set Function
open scoped Manifold unitInterval

universe u

namespace FurtherProofs.GraphManifold

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) 1 Y] {X : Type*} [TopologicalSpace X] {q : Y → X} {w : Circle × ℝ → X}

/-- The homeomorphism of the line with a short interval, by which small cells are embedded. -/
private noncomputable def angle (x : ℝ) : ℝ := Real.arctan x / 2

private theorem continuous_angle : Continuous angle := Real.continuous_arctan.div_const 2

private theorem abs_angle_lt (x : ℝ) : |angle x| < 1 := by
  have h1 := Real.arctan_lt_pi_div_two x
  have h2 := Real.neg_pi_div_two_lt_arctan x
  have h3 := Real.pi_lt_four
  rw [abs_lt, angle]
  constructor <;> linarith

private theorem angle_injective : Injective angle := fun _ _ h =>
  Real.arctan_injective ((div_left_inj' two_ne_zero).1 h)

private theorem exp_angle_injective : Injective fun x => Circle.exp (angle x) := fun x y h => by
  have h1 : ∀ x, Complex.arg (Circle.exp (angle x)) = angle x := fun x => by
    have := abs_lt.1 (abs_angle_lt x)
    exact Circle.arg_exp (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
  exact angle_injective ((h1 x).symm.trans ((congrArg (fun z : Circle => Complex.arg z) h).trans
    (h1 y)))

private theorem exp_angle_ne_neg (x y : ℝ) : Circle.exp (angle y) ≠ -Circle.exp (angle x) := by
  have h1 : ∀ x, 0 < Real.cos (angle x) := fun x => Real.cos_pos_of_mem_Ioo <| by
    have := abs_lt.1 (abs_angle_lt x)
    constructor <;> linarith [Real.two_le_pi]
  intro h
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) h
  simp only [Circle.coe_exp, Circle.coe_neg, Complex.neg_re, Complex.exp_ofReal_mul_I_re] at h2
  linarith [h1 x, h1 y]

/-- A circle bundle over a Möbius band in an oriented 3-manifold is the twisted product. -/
theorem exists_twisted_param_mobius (o : Manifold.Orientation (𝓡 3) Y) (hw : Continuous w)
    (hflip : ∀ u t, w (-u, -t) = w (u, t))
    (hinj : ∀ x y : Circle × ℝ, |x.2| < 1 → |y.2| < 1 → w x = w y → y = x ∨ y = (-x.1, -x.2))
    (hloc : ∀ x, IsCircleBundleAt q (w x)) :
    ∃ P : (Circle × ℝ) × Circle → Y, Continuous P ∧ (∀ x, q (P x) = w x.1) ∧
      (∀ u t v, P ((-u, -t), v⁻¹) = P ((u, t), v)) ∧ (∀ x, Injective fun v => P (x, v)) ∧
        ∀ x y, q y = w x → ∃ v, P (x, v) = y := by
  let f : ℝ × ℝ → X := fun c => w (Circle.exp (Real.pi * c.1), c.2)
  have hf : Continuous f := by fun_prop
  have hπ : ∀ s : ℝ, Circle.exp (Real.pi * (s + 1)) = -Circle.exp (Real.pi * s) := fun s => by
    ext
    simp [mul_add, Circle.exp_add]
  obtain ⟨J, P, hJ, hPc, hPp, hPJ, hPi, hPs⟩ :=
    exists_twisted_param_involutive (p := q) (f := f) continuous_neg neg_neg
      (fun s t => by simp only [f, hπ, hflip]) fun c => by
        obtain ⟨A, hA, Φ, Ψ, h⟩ := hloc (Circle.exp (Real.pi * c.1), c.2)
        exact ⟨_, hf.continuousAt.preimage_mem_nhds hA, _, _, h.comp hf⟩
  rcases hJ with rfl | rfl
  · -- small cells that are carried once round the band come back reflected
    have ha := continuous_angle
    let F : I × EuclideanSpace ℝ (Fin 3) → Y := fun c =>
      P (((c.1 : ℝ) + angle (c.2 0) / Real.pi, angle (c.2 1)), Circle.exp (angle (c.2 2)))
    refine (o.false_of_reflected_loop F (hPc.comp (by fun_prop)) (fun u x y h => ?_)
      (SphereDegree.coordReflection 1).toLinearIsometry.toContinuousLinearMap
      (lt_of_eq_of_lt (SphereDegree.det_coordReflection 1) (by norm_num)) fun x => ?_).elim
    · have h0 := congrArg q h
      simp only [F] at h h0
      rw [hPp, hPp] at h0
      have h1 : ∀ x : ℝ, Circle.exp (Real.pi * (u + angle x / Real.pi)) =
          Circle.exp (Real.pi * u) * Circle.exp (angle x) := fun x => by
        rw [mul_add, mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_add]
      simp only [f, h1] at h0
      rcases hinj _ _ (abs_angle_lt _) (abs_angle_lt _) h0 with h2 | h2 <;>
        rw [Prod.mk.injEq] at h2
      · have e0 := exp_angle_injective (mul_left_cancel h2.1)
        have e1 := angle_injective h2.2
        rw [e0, e1] at h
        have e2 := exp_angle_injective (hPi _ h)
        ext i
        fin_cases i
        exacts [e0.symm, e1.symm, e2]
      · rw [← mul_neg] at h2
        exact (exp_angle_ne_neg _ _ (mul_left_cancel h2.1)).elim
    · have h1 : angle (-x 1) = -angle (x 1) := by rw [angle, Real.arctan_neg, neg_div, angle]
      simpa [F, SphereDegree.coordReflection_apply, h1, add_comm (1 : ℝ)] using
        hPJ (angle (x 0) / Real.pi) (-angle (x 1)) (Circle.exp (angle (x 2)))
  · obtain ⟨e, hec, hee⟩ := exists_descend_annulus
      (P := fun x => P ((2 * x.1.1, x.1.2), x.2)) (hPc.comp (by fun_prop)) fun s t v => by
        have h1 := hPJ (2 * s + 1) (-t) v
        rw [neg_neg, add_assoc, one_add_one_eq_two, hPJ] at h1
        simpa only [mul_add, mul_one, inv_inv] using h1
    have heP : ∀ s t v, e ((Circle.exp (Real.pi * s), t), v) = P ((s, t), v) := fun s t v => by
      have := hee (s / 2) t v
      rwa [mul_right_comm, mul_div_cancel₀ _ two_ne_zero, mul_comm s] at this
    have hs : ∀ u : Circle, ∃ s, Circle.exp (Real.pi * s) = u := fun u => by
      obtain ⟨x, rfl⟩ := Circle.exp_surjective u
      exact ⟨x / Real.pi, by rw [mul_div_cancel₀ _ Real.pi_ne_zero]⟩
    refine ⟨e, hec, ?_, fun u t v => ?_, ?_, ?_⟩
    · rintro ⟨⟨u, t⟩, v⟩
      obtain ⟨s, rfl⟩ := hs u
      rw [heP, hPp]
    · obtain ⟨s, rfl⟩ := hs u
      rw [← hπ, heP, heP, hPJ]
      simp only [inv_inv]
    · rintro ⟨u, t⟩ v v' hv
      obtain ⟨s, rfl⟩ := hs u
      simp only [heP] at hv
      exact hPi _ hv
    · rintro ⟨u, t⟩ y hy
      obtain ⟨s, rfl⟩ := hs u
      obtain ⟨v, hv⟩ := hPs (s, t) y hy
      exact ⟨v, (heP s t v).trans hv⟩

/-- An oriented 3-manifold that is a circle bundle over a Möbius band is a node with two solid tori
there. -/
theorem exists_realisesOn_mobius [T2Space Y] (o : Manifold.Orientation (𝓡 3) Y)
    (hw : Continuous w) (hflip : ∀ u t, w (-u, -t) = w (u, t))
    (hinj : ∀ x y : Circle × ℝ, |x.2| ≤ 1 → |y.2| ≤ 1 → w x = w y → y = x ∨ y = (-x.1, -x.2))
    (hloc : ∀ x : Circle × ℝ, |x.2| ≤ 1 → IsCircleBundleAt q (w x)) :
    ∃ (A B : Gluing) (f : Circle × Circle → Y), A.1 0 0 = 2 ∧ B.1 0 0 = 2 ∧
      (Code.node A .solid B .solid).RealisesOn (q ⁻¹' (w '' {x | |x.2| ≤ 1})) f ∧
      range f = q ⁻¹' range fun u => w (u, 1) := by
  -- the band, extended by constant paths
  let c : ℝ → ℝ := fun t => (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ)
  have hc : ∀ t, |c t| ≤ 1 := fun t => abs_le.2 (projIcc (-1 : ℝ) 1 _ t).2
  have hc1 : ∀ t, |t| ≤ 1 → c t = t := fun t ht => by
    simp only [c, projIcc_of_mem _ (abs_le.1 ht : t ∈ Icc (-1 : ℝ) 1)]
  have hcn : ∀ t, c (-t) = -c t := fun t => by
    simp only [c, coe_projIcc, max_def, min_def]
    split_ifs <;> linarith
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  obtain ⟨P, hP, hPp, hPf, hPi, hPs⟩ := exists_twisted_param_mobius (q := q)
    (w := fun x => w (x.1, c x.2)) o (by fun_prop) (fun u t => by simp only [hcn, hflip])
    (fun x y hx hy h => by
      rw [hc1 _ hx.le, hc1 _ hy.le] at h
      exact hinj x y hx.le hy.le h) fun x => hloc _ (hc _)
  have key : ∀ x : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 → q (P x) = w x.1 := fun x hx => by
    rw [hPp, hc1 _ hx]
  obtain ⟨A, B, φ, hA, hB, hφ, hr⟩ := exists_realises_moebius
    (P := fun x => (⟨P x, (x.1.1, c x.1.2), hc _, (hPp x).symm⟩ : q ⁻¹' (w '' {x | |x.2| ≤ 1})))
    (hP.subtype_mk _) (fun u t v => Subtype.ext (hPf u t v))
    (fun ⟨b, v⟩ ⟨b', v'⟩ hb hb' h => by
      have h' : P (b, v) = P (b', v') := congrArg Subtype.val h
      have h0 := congrArg q h'
      rw [key _ hb, key _ hb'] at h0
      rcases hinj b b' hb hb' h0 with rfl | rfl
      · exact .inl (Prod.ext rfl (hPi _ h'.symm))
      · rw [← hPf] at h'
        exact .inr (Prod.ext rfl (hPi _ h'.symm)))
    fun ⟨y, b, hb, hby⟩ => by
      obtain ⟨v, hv⟩ := hPs b y (by rw [hc1 _ hb, hby])
      exact ⟨(b, v), hb, Subtype.ext hv⟩
  refine ⟨A, B, fun x => φ x, hA, hB, ⟨φ, hφ, fun x => rfl⟩, ?_⟩
  rw [← comp_def, range_comp, hr, ← range_comp]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, (key ((x.1, 1), x.2) abs_one.le).symm⟩
  · rintro ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := hPs (u, 1) y (by rw [hc1 _ abs_one.le, ← hu])
    exact ⟨(u, v), rfl⟩

end FurtherProofs.GraphManifold
