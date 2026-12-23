/-
The angle of a chart on the rim of a round disc.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.FloerLinks.MorseFlat.RimBounds
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Polar
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Charts on a rim

A homeomorphism of the plane that ends an isotopy and takes a round disc onto another one turns
the rim forwards: an angle on the first rim goes to an angle on the second that increases with it.

## Main results

* `FloerLinks.Adapted.exists_rimLift`: that angle.
-/

open Set FoamCat
open Canon (circlePlanePoint)

noncomputable section

namespace FloerLinks.Adapted

/-- A homeomorphism that takes a round disc onto a round disc takes the rim to the rim. -/
theorem apply_circlePlanePoint_mem {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {o c : ℝ × ℝ} {ρ r : ℝ} (hρ : ρ ≠ 0)
    (hr : r ≠ 0) (hH : H '' roundDisc o ρ = roundDisc c r) (θ : ℝ) :
    ((H (circlePlanePoint o ρ θ)).1 - c.1) ^ 2 + ((H (circlePlanePoint o ρ θ)).2 - c.2) ^ 2 =
      r ^ 2 := by
  have h : H (circlePlanePoint o ρ θ) ∈ frontier (roundDisc c r) := by
    rw [← hH, ← H.image_frontier, H.injective.mem_set_image,
      MorseFlat.mem_frontier_iff_discFun hρ, MorseFlat.discFun, sub_eq_zero]
    exact Canon.sqDist_circlePlanePoint o ρ θ
  exact sub_eq_zero.1 ((MorseFlat.mem_frontier_iff_discFun hr).1 h)

/-- Angles of one point of a circle differ by whole turns. -/
theorem exists_turns {o : ℝ × ℝ} {ρ a b : ℝ} (hρ : ρ ≠ 0)
    (h : circlePlanePoint o ρ a = circlePlanePoint o ρ b) :
    ∃ k : ℤ, a = b + k * (2 * Real.pi) := by
  simp only [circlePlanePoint, Prod.mk.injEq, add_right_inj, mul_right_inj' hρ] at h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj h.1 h.2 : (a : Real.Angle) = (b : Real.Angle))
  exact ⟨k, by linarith⟩

/-- **The angle on the rim.**  A chart that ends an isotopy and takes a round disc onto a round
disc has an increasing angle on the rim that goes once round when the first angle does. -/
theorem exists_rimLift {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hψ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x)
    {o c : ℝ × ℝ} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hH : H '' roundDisc o ρ = roundDisc c r) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧
      (∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi) ∧
      ∀ θ, H (circlePlanePoint o ρ θ) = circlePlanePoint c r (φ θ) := by
  obtain ⟨ψ, hψ⟩ := hψ
  set e : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  set κ : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hκ : Continuous κ := continuous_subtype_val.comp continuous_projIcc
  set Q : ℝ × ℝ → ℝ × ℝ := fun p => ψ.toFun (κ p.2) (circlePlanePoint o ρ p.1)
  set P : ℝ × ℝ → ℝ × ℝ := fun p => AffineMap.lineMap (ψ.toFun (κ p.2) o) c (κ (p.2 - 1))
  have hψc : Continuous fun p : ℝ × (ℝ × ℝ) => ψ.toFun p.1 p.2 := ψ.2.1
  have hQ : Continuous Q := hψc.comp ((hκ.comp continuous_snd).prodMk (by
    show Continuous fun p : ℝ × ℝ => (o.1 + ρ * Real.cos p.1, o.2 + ρ * Real.sin p.1)
    fun_prop))
  have hP : Continuous P := by
    simp only [P, AffineMap.lineMap_apply_module]
    have h1 : Continuous fun p : ℝ × ℝ => ψ.toFun (κ p.2) o :=
      hψc.comp ((hκ.comp continuous_snd).prodMk continuous_const)
    have h2 : Continuous fun p : ℝ × ℝ => κ (p.2 - 1) := hκ.comp (by fun_prop)
    fun_prop
  have hcirc : ∀ θ, circlePlanePoint o ρ θ ≠ o := fun θ h => by
    have := Canon.sqDist_circlePlanePoint o ρ θ
    rw [h] at this
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    exact (pow_pos hρ 2).ne this
  have hne : ∀ p, Q p ≠ P p := fun p h => by
    rcases le_or_gt p.2 1 with ht | ht
    · have h0 : κ (p.2 - 1) = 0 := by
        simp only [κ, projIcc_of_le_left _ (by linarith : p.2 - 1 ≤ 0)]
      simp only [Q, P, h0, AffineMap.lineMap_apply_zero] at h
      exact hcirc _ ((ψ.toFun _).injective h)
    · have h1 : κ p.2 = 1 := by simp only [κ, projIcc_of_right_le _ ht.le]
      have hl : κ (p.2 - 1) ∈ Icc (0 : ℝ) 1 := Subtype.prop _
      have hpos : 0 < κ (p.2 - 1) := by
        simp only [κ, coe_projIcc, lt_max_iff]
        exact Or.inr (lt_min one_pos (by linarith))
      simp only [Q, P, h1, hψ] at h
      have hin : H o ∈ roundDisc c r := hH ▸ ⟨o, by simp [roundDisc, sq_nonneg], rfl⟩
      have hin' : ((H o).1 - c.1) ^ 2 + ((H o).2 - c.2) ^ 2 ≤ r ^ 2 := hin
      have hon := apply_circlePlanePoint_mem hρ.ne' hr.ne' hH p.1
      rw [h] at hon
      simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] at hon
      set l := κ (p.2 - 1)
      have hlt : (1 - l) ^ 2 * (((H o).1 - c.1) ^ 2 + ((H o).2 - c.2) ^ 2) < r ^ 2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hin' (sq_nonneg _)) (by
          have : (1 - l) ^ 2 < 1 := by nlinarith [hl.2]
          nlinarith [pow_pos hr 2])
      nlinarith
  set f : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨e (Q p - P p), fun h =>
    hne p (sub_eq_zero.1 (Complex.equivRealProdCLM.symm.injective (h.trans (map_zero _).symm)))⟩,
    (e.continuous.comp (hQ.sub hP)).subtype_mk _⟩
  have hstart : ∀ θ, (f (θ, 0) : ℂ) = ρ * Complex.exp (θ * Complex.I) := fun θ => by
    show e (Q (θ, 0) - P (θ, 0)) = _
    have h0 : κ 0 = 0 := by simp [κ, projIcc_left]
    have h1 : κ (0 - 1) = 0 := by
      simp only [κ, projIcc_of_le_left _ (by norm_num : (0 : ℝ) - 1 ≤ 0)]
    have hz : ∀ x, ψ.toFun 0 x = x := ψ.2.2
    simp only [Q, P, h0, h1, hz, AffineMap.lineMap_apply_zero]
    apply Complex.ext <;>
      simp [e, circlePlanePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f (0, 0)
    (Real.log ρ : ℂ) (Subtype.ext (by
      rw [hstart]
      simp [← Complex.ofReal_exp, Real.exp_log hρ]))
  have hexp : ∀ p, Complex.exp (F p) = (f p : ℂ) := fun p => congrArg Subtype.val (congrFun hF p)
  -- the lifts at the two ends of a turn differ by a constant
  have hconst : ∀ {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (d : X → ℂ),
      Continuous d → (∀ x, Complex.exp (d x) = 1) → ∀ x y, d x = d y := fun d hd h x y =>
    Complex.isCoveringMap_exp.const_of_comp hd
      (fun a b => Subtype.ext ((h a).trans (h b).symm)) x y
  have hzero : ∀ θ : ℝ, F (θ, 0) - θ * Complex.I = F (0, 0) := fun θ => by
    have h := hconst (fun u : ℝ => F (u, 0) - u * Complex.I - Real.log ρ) (by fun_prop)
      (fun u => by
        rw [Complex.exp_sub, Complex.exp_sub, hexp, hstart, ← Complex.ofReal_exp, Real.exp_log hρ]
        field_simp [Complex.exp_ne_zero, hρ.ne']) θ 0
    simpa using h
  have hturn : ∀ θ t, F (θ + 2 * Real.pi, t) = F (θ, t) + 2 * Real.pi * Complex.I := fun θ t => by
    have h := hconst (fun p : ℝ × ℝ => F (p.1 + 2 * Real.pi, p.2) - F p) (by fun_prop) (fun p => by
      rw [Complex.exp_sub, hexp, hexp, div_eq_one_iff_eq (f p).2]
      show e (Q _ - P _) = e (Q _ - P _)
      simp [Q, P, circlePlanePoint, Real.cos_add_two_pi, Real.sin_add_two_pi]) (θ, t) (0, 0)
    have h2 := hzero (2 * Real.pi)
    simp only [zero_add] at h
    push_cast at h2
    linear_combination h + h2
  have key : ∀ θ, H (circlePlanePoint o ρ θ) = circlePlanePoint c r (F (θ, 2)).im := fun θ => by
    have h1 : κ 2 = 1 := by simp only [κ, projIcc_of_right_le _ (by norm_num : (1 : ℝ) ≤ 2)]
    have h2 : κ (2 - 1) = 1 := by
      simp only [κ, projIcc_of_right_le _ (by norm_num : (1 : ℝ) ≤ 2 - 1)]
    have he : Complex.exp (F (θ, 2)) = e (H (circlePlanePoint o ρ θ) - c) := by
      rw [hexp]
      show e (Q (θ, 2) - P (θ, 2)) = _
      simp [Q, P, h1, h2, hψ]
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    simp [e, Complex.exp_re, Complex.exp_im] at hre him
    have hon := apply_circlePlanePoint_mem hρ.ne' hr.ne' hH θ
    rw [← hre, ← him] at hon
    have hR : Real.exp (F (θ, 2)).re = r :=
      (pow_left_inj₀ (Real.exp_pos _).le hr.le two_ne_zero).1 (by
        linear_combination hon - Real.exp (F (θ, 2)).re ^ 2 *
          Real.cos_sq_add_sin_sq (F (θ, 2)).im)
    rw [hR] at hre him
    refine Prod.ext ?_ ?_
    · show _ = c.1 + r * Real.cos _
      linarith
    · show _ = c.2 + r * Real.sin _
      linarith
  set φ : ℝ → ℝ := fun θ => (F (θ, 2)).im
  have hφc : Continuous φ := by fun_prop
  have hφt : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi := fun θ => by simp [φ, hturn]
  have hinj : Function.Injective φ := fun a b h => by
    obtain ⟨k, rfl⟩ := exists_turns hρ.ne' (H.injective
      ((key a).trans ((congrArg (circlePlanePoint c r) h).trans (key b).symm)))
    have hper : Function.Periodic (fun x => φ x - x) (2 * Real.pi) := fun x => by
      show φ (x + 2 * Real.pi) - (x + 2 * Real.pi) = φ x - x
      linarith [hφt x]
    have e : φ (b + k * (2 * Real.pi)) - (b + k * (2 * Real.pi)) = φ b - b := hper.int_mul k b
    linarith
  refine ⟨φ, hφc, (hφc.strictMono_of_inj hinj).resolve_right fun hanti => ?_, hφt, key⟩
  have := hanti Real.two_pi_pos
  have h0 := hφt 0
  rw [zero_add] at h0
  linarith [Real.two_pi_pos]

end FloerLinks.Adapted

end
