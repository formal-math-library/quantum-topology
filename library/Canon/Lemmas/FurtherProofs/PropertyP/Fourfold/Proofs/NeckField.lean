/-
The complex structure on the slices of a neck around a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.NeckMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.Proofs.SurfaceUnit
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Genus
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverProduct

/-!
# The complex structure on the slices of a neck

The slices of a neck around a surface cover the product of the circle and the surface.  A constant
complex structure in the frame of the neck turns once along the circles in the frame of the slices.
So it is the conjugate of a constant by a function with the degree of a function which half a turn of
the circles preserves.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_isConjField`
-/

open scoped Quaternion Matrix Manifold ContDiff ComplexConjugate
open Set Function Manifold Real
open InstantonFloer (cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The rotation of the plane of `1` and `p` turns complex structures about `p`. -/
theorem quaternionTurn_planeMatrix_eq {p : ℍ[ℝ]} (hp : p * p = -1) {c : ℂ} (hc : ‖c‖ = 1)
    (q : ℍ[ℝ]) : quaternionTurn (planeMatrix p (complexMatrix c)) q = angleTurn p p (conj c) q := by
  obtain ⟨w, hw, rfl⟩ := exists_sq_eq hc
  have h := norm_unitQuaternion hp hw
  have h1 : star (unitQuaternion p w) = unitQuaternion p (conj w) := by
    rw [star_unitQuaternion hp]
    simp [unitQuaternion]
  rw [← pairTurn_eq_planeMatrix hp hw]
  refine (quaternionTurn_pairTurn ((norm_star _).trans h) h q).trans ?_
  rw [map_mul, angleTurn_mul_self hp ((RCLike.norm_conj w).trans hw), ← h1]

variable {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R] [ChartedSpace ℂ R]
  [IsManifold 𝓘(ℝ, ℂ) ∞ R] {α : Fin 2 → C(R, Circle)} {l : Fin 3} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (x : R) → TangentSpace 𝓘(ℝ, ℂ) x} {K : SurfaceNeck} {r : ℝ → ℝ} {v : R → ℂ}
  {d : R ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ K} {Φ : ℝ × (circleProductRoots α l).Cover → K.piece}
  [MeasurableSpace (circleProductRoots α l).Cover] [BorelSpace (circleProductRoots α l).Cover]
  {o : Manifold.Orientation (𝓡 3) (circleProductRoots α l).Cover} {f : OrientedFrame o}
  {A : (circleProductRoots α l).Cover → Matrix (Fin 4) (Fin 4) ℝ} {δ : ℍ[ℝ]}

/-- **The complex structure on the slices of a neck around a surface.** -/
theorem SurfaceNeck.exists_isConjField (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hr : ContDiff ℝ ∞ r)
    (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v) (hv1 : ∀ x, ‖v x‖ = 1)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ Φ)
    (hb : ∀ p, K.base (Φ p) = ((r p.1 : ℂ) * (((circleProductRoots α l).proj p.2).1⁻¹ : Circle) *
      v ((circleProductRoots α l).proj p.2).2, d ((circleProductRoots α l).proj p.2).2)) {t : ℝ}
    (ht : r t * deriv r t ≠ 0)
    (hf : f.toFun = (circleProductRoots α l).liftFrame (circleProductFrame n u))
    (hA : ∀ y i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Φ (t, y)
      (cylinderFrame ((circleProductRoots α l).liftFrame (circleProductFrame n u)) i (t, y)) =
        ∑ j, A y i j • K.piece.frame j (Φ (t, y))) (hA0 : ∀ y, 0 < (A y).det) (hδ : δ * δ = -1) :
    ∃ w : (circleProductRoots α l).Cover → ℍ[ℝ],
      IsHalfTurn f (fun i => (-1) ^ endDegree l i : Fin 2 → ℤˣ)
        (⟨halfRotation α l, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers (halfRotation α l))
        (fun y => normalField n ((circleProductRoots α l).proj y).2) w δ ∧
      IsConjField f (Fin 2 → ℤˣ) δ w fun y => unitTurn (A y) δ := by
  obtain ⟨B, hB, hrow, hAB⟩ := K.exists_neckMatrix hn hr hv d.contMDiff hΦ hb t
  have hp1 := fun x => K.isStableFrame.normal_mul_self x
  have hB0 : ∀ x, 0 < (B x).det := fun x => by
    obtain ⟨y, hy⟩ := RootData.surjective_proj (b := circleProductRoots α l) (1, x)
    have h1 := hA0 y
    rw [hAB y (A y) (hA y), Matrix.det_mul, det_planeMatrix (hp1 _), det_complexMatrix,
      Circle.norm_coe, one_pow, mul_one, hy] at h1
    exact h1
  obtain ⟨oK, -⟩ := K.exists_odd
  obtain ⟨g, hg⟩ := exists_isOfType oK
  obtain ⟨u₁, hu, hu1, huB⟩ := exists_unitTurn_eq hg (A := fun x => B (d.symm x))
    (fun i j => (hB i j).comp d.symm.contMDiff) (fun x => hB0 _) hδ
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ (k : ℝ) * (r t * deriv r t) < 0 := by
    rcases ht.lt_or_gt with h | h
    · exact ⟨1, .inl rfl, by simpa using h⟩
    · exact ⟨-1, .inr rfl, by simpa using h⟩
  have hko : Odd k := by rcases hk with rfl | rfl <;> decide
  have hud : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => u₁ (d x) := hu.comp d.contMDiff
  have h1 := isHalfTurn_halfRotation hn hf hud (fun x => hu1 _) hδ hko
  refine ⟨_, h1, ?_⟩
  have h2 : IsConjField f (Fin 2 → ℤˣ) δ _ fun y =>
      angleTurn (normalField n ((circleProductRoots α l).proj y).2)
        (normalField n ((circleProductRoots α l).proj y).2)
          (((circleProductRoots α l).proj y).1 ^ k : Circle)
            (unitTurn (B ((circleProductRoots α l).proj y).2) δ) := ⟨_, h1.mem, h1.smul, rfl, fun y => by
    rw [angleTurn_conj hδ (hn.normalField_mul_self _) (Circle.norm_coe _), ← huB,
      d.symm_apply_apply]⟩
  have := Fact.mk Complex.finrank_real_complex
  have hζ : ContMDiff (𝓡 3) (𝓡 1) ∞
      fun y : (circleProductRoots α l).Cover => ((circleProductRoots α l).proj y).1 :=
    ((CircleProduct.toProd R).contMDiff.comp RootData.contMDiff_proj).fst
  have hx := contMDiff_proj_snd (α := α) (l := l)
  have hk1 : ∀ ζ : Circle, ((ζ ^ k : Circle) : ℂ).re = (ζ : ℂ).re ∧
      ((ζ ^ k : Circle) : ℂ).im = k * (ζ : ℂ).im := fun ζ => by
    rcases hk with rfl | rfl
    · simp
    · simp
  have hv3 : ∀ a : Fin 3 → ℝ, ![a 0, a 1, a 2] = a := fun a => by
    ext i
    fin_cases i <;> rfl
  have h3 := h2.of_axisRotation (B := fun y => B ((circleProductRoots α l).proj y).2)
    (p := fun y => normalField K.normal (d ((circleProductRoots α l).proj y).2))
    (z := fun y => (((circleProductRoots α l).proj y).1 : ℂ)) (ε := k)
    (c := fun y => -(2 * π * r t * deriv r t * ‖v ((circleProductRoots α l).proj y).2‖ ^ 2)) hδ
    (fun i j => (hB i j).comp hx) (fun y => hB0 _)
    (K.isStableFrame.contMDiff_normalField.comp (d.contMDiff.comp hx)) (fun y => hp1 _)
    (hn.contMDiff_normalField.comp hx) (fun y => hn.normalField_mul_self _)
    (contMDiff_coe_sphere.comp hζ) (fun y => Circle.norm_coe _)
    (contMDiff_coe_sphere.comp (contMDiff_zpow hζ k)) (by rcases hk with rfl | rfl <;> simp)
    (fun y => (hk1 _).1) (fun y => (hk1 _).2) (fun y => by
      rw [hv1]
      nlinarith [pi_pos]) (fun y => (congrArg (· ᵥ* _)
        (hv3 fun i => n i _)).trans ((hrow _).trans (congrArg (_ • ·)
          (hv3 fun i => K.normal i _).symm))) fun g y => ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h4 : (fun y => unitTurn (A y) δ) = fun y => unitTurn (B ((circleProductRoots α l).proj y).2)
      (angleTurn (normalField K.normal (d ((circleProductRoots α l).proj y).2))
        (normalField K.normal (d ((circleProductRoots α l).proj y).2))
          ((circleProductRoots α l).proj y).1 δ) := funext fun y => by
    rw [hAB y (A y) (hA y), unitTurn_mul_left _ (planeMatrix_mem (hp1 _) (Circle.norm_coe _)) hδ,
      quaternionTurn_planeMatrix_eq (hp1 _) (Circle.norm_coe _), ← Circle.coe_inv_eq_conj, inv_inv]
  rw [h4]
  exact h3

end FurtherProofs.PropertyP
