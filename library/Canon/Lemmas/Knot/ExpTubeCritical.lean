/-
A critical variant of the exponential tube of the round circle.
-/
import Canon.Lemmas.Knot.ExpTube

/-!
# The exponential tube with a critical circle outside the solid torus

The homeomorphism `x + iy ↦ ((x - 2)³ + 8) + iy` of the plane fixes the origin and is a local
diffeomorphism away from the line `x = 2`, on which its differential has rank one.  Composed with
the exponential tube in the disc coordinate, it gives a map of `ℝ × ℂ` that has every clause of a
tubular neighbourhood of the round circle, except that its differential is singular at the points
`(t, w)` with `Re w = 2`; at the points of the solid torus `‖w‖ ≤ 1` it is injective.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace ExpTube

/-- The homeomorphism `x + iy ↦ ((x - 2)³ + 8) + iy` of the plane. -/
def pinch (w : ℂ) : ℂ := ⟨(w.re - 2) ^ 3 + 8, w.im⟩

theorem pinch_zero : pinch 0 = 0 := by
  apply Complex.ext <;> norm_num [pinch]

theorem pinch_injective : Function.Injective pinch := by
  intro w w' h
  have hre : (w.re - 2) ^ 3 + 8 = (w'.re - 2) ^ 3 + 8 := (congrArg Complex.re h :)
  have him : w.im = w'.im := (congrArg Complex.im h :)
  have h3 : (w.re - 2) ^ 3 = (w'.re - 2) ^ 3 := by linarith
  have h1 := (Odd.strictMono_pow (R := ℝ) ⟨1, rfl⟩).injective h3
  exact Complex.ext (by linarith) him

/-- The exponential tube composed with `pinch` in the disc coordinate. -/
def pinchedFun (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := tubeFun (p.1, pinch p.2)

/-- The pinched tube is smooth. -/
theorem contDiff_pinchedFun : ContDiff ℝ ∞ pinchedFun := by
  have hre : ContDiff ℝ ∞ fun w : ℂ => (w.re - 2) ^ 3 + 8 :=
    ((Complex.reCLM.contDiff.sub contDiff_const).pow 3).add contDiff_const
  have h : ContDiff ℝ ∞ pinch :=
    (Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk Complex.imCLM.contDiff) :)
  exact contDiff_tubeFun.comp (contDiff_fst.prodMk (h.comp contDiff_snd))

/-- The pinched tube has period `2π` in the circle variable. -/
theorem pinchedFun_add_two_pi (t : ℝ) (w : ℂ) :
    pinchedFun (t + 2 * Real.pi, w) = pinchedFun (t, w) :=
  tubeFun_add_two_pi t (pinch w)

/-- On `ℝ × {0}` the pinched tube is the round circle. -/
theorem pinchedFun_zero (t : ℝ) : pinchedFun (t, 0) = unknotCurve t := by
  rw [pinchedFun, pinch_zero]
  exact tubeFun_zero t

/-- The pinched tube is injective modulo the period. -/
theorem pinchedFun_injective {p q : ℝ × ℂ} (h : pinchedFun p = pinchedFun q) :
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) :=
  ⟨pinch_injective (tubeFun_injective h).1, (tubeFun_injective h).2⟩

/-- The derivative of `(t, w) ↦ (t, pinch w)` along the line through `p` with direction `v`. -/
theorem hasDerivAt_pinch_line (p v : ℝ × ℂ) :
    HasDerivAt (fun s : ℝ => ((p + s • v).1, pinch (p + s • v).2))
      (v.1, ⟨3 * (p.2.re - 2) ^ 2 * v.2.re, v.2.im⟩) 0 := by
  have ht : HasDerivAt (fun s : ℝ => (p + s • v).1) v.1 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
    simpa using h
  have hre : HasDerivAt (fun s : ℝ => (p + s • v).2.re) v.2.re 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add p.2.re
    simpa using h
  have him : HasDerivAt (fun s : ℝ => (p + s • v).2.im) v.2.im 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add p.2.im
    simpa using h
  have h3 : HasDerivAt (fun s : ℝ => ((p + s • v).2.re - 2) ^ 3 + 8)
      (3 * (p.2.re - 2) ^ 2 * v.2.re) 0 := by
    simpa using ((hre.sub_const 2).pow 3).add_const 8
  have hw : HasDerivAt (fun s : ℝ => pinch (p + s • v).2)
      (⟨3 * (p.2.re - 2) ^ 2 * v.2.re, v.2.im⟩ : ℂ) 0 :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (h3.prodMk him) :)
  exact ht.prodMk hw

/-- The derivative of the pinched tube at `p`, applied to the vector `v`. -/
theorem fderiv_pinchedFun_apply (p v : ℝ × ℂ) :
    fderiv ℝ pinchedFun p v = fderiv ℝ tubeFun (p.1, pinch p.2)
      (v.1, ⟨3 * (p.2.re - 2) ^ 2 * v.2.re, v.2.im⟩) := by
  have hd : HasFDerivAt pinchedFun (fderiv ℝ pinchedFun p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (contDiff_pinchedFun.differentiable (by simp) p).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    simpa using h
  have h1 : HasDerivAt (fun s : ℝ => pinchedFun (p + s • v)) (fderiv ℝ pinchedFun p v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => p + s • v) (0 : ℝ) hd hline
  have hT : HasFDerivAt tubeFun (fderiv ℝ tubeFun (p.1, pinch p.2))
      ((p + (0 : ℝ) • v).1, pinch (p + (0 : ℝ) • v).2) := by
    rw [zero_smul, add_zero]
    exact (contDiff_tubeFun.differentiable (by simp) _).hasFDerivAt
  exact h1.unique (HasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => ((p + s • v).1, pinch (p + s • v).2)) (0 : ℝ) hT
    (hasDerivAt_pinch_line p v))

/-- At a point with `Re w ≠ 2`, in particular at the points of the solid torus, the differential
of the pinched tube is injective. -/
theorem mfderiv_pinchedFun_injective {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) pinchedFun p) := by
  rw [Tube.mfderiv_eq_fderiv_of_euclidean]
  refine (injective_iff_map_eq_zero (fderiv ℝ pinchedFun p)).2 fun v hv => ?_
  rw [fderiv_pinchedFun_apply] at hv
  have hu := (injective_iff_map_eq_zero (fderiv ℝ tubeFun (p.1, pinch p.2))).1
    (fderiv_tubeFun_injective _) _ hv
  have h1 : v.1 = 0 := congrArg Prod.fst hu
  have h2 : 3 * (p.2.re - 2) ^ 2 * v.2.re = 0 := congrArg (fun x : ℝ × ℂ => x.2.re) hu
  have h3 : v.2.im = 0 := congrArg (fun x : ℝ × ℂ => x.2.im) hu
  have hre : p.2.re ≤ 1 := ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hp
  have hne : 3 * (p.2.re - 2) ^ 2 ≠ 0 := by nlinarith
  exact Prod.ext h1 (Complex.ext ((mul_eq_zero.1 h2).resolve_left hne) h3)

/-- The differential of the pinched tube vanishes on the vector `(0, 1)` at the point `(0, 2)`. -/
theorem not_mfderiv_pinchedFun_injective :
    ¬ Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) pinchedFun ((0 : ℝ), (2 : ℂ))) := by
  rw [Tube.mfderiv_eq_fderiv_of_euclidean]
  intro h
  have h0 : fderiv ℝ pinchedFun ((0 : ℝ), (2 : ℂ)) ((0 : ℝ), (1 : ℂ)) = 0 := by
    rw [fderiv_pinchedFun_apply]
    have : (((0 : ℝ), (⟨3 * ((2 : ℂ).re - 2) ^ 2 * (1 : ℂ).re, (1 : ℂ).im⟩ : ℂ)) : ℝ × ℂ) = 0 :=
      Prod.ext rfl (Complex.ext (by simp) (by simp))
    rw [this, map_zero]
  have := (injective_iff_map_eq_zero (fderiv ℝ pinchedFun ((0 : ℝ), (2 : ℂ)))).1 h _ h0
  exact one_ne_zero (congrArg Prod.snd this : (1 : ℂ) = 0)

end ExpTube

end Knot
