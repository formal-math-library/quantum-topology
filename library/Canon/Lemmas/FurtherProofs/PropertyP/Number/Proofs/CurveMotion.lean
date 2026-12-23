/-
The motions of the cylinder over a slice of genus two, and the copy of the surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.StripMotion
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.PlanePlace
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Number.StripField

/-!
# The motions of the cylinder over a slice

On the product of the line and a slice of genus two the translations of the line and the rotations
of the circle are motions which preserve the frame.  The projection to the punctured plane is turned
by the label of the surface, so that its fibre is the slice of the neck at the time zero.

## Main results

* `FurtherProofs.PropertyP.exists_isPlaneMotion_curve`: the motions, with the complex structure.
* `FurtherProofs.PropertyP.setOf_place_eq_one`: the fibre of the projection.
-/

open scoped ComplexConjugate ContDiff Manifold Quaternion Real
open Set Manifold
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {α : Fin 2 → C(Curve 2, Circle)} {r : Fin 2 → Curve 2 → ℂ}
  (h : ∀ i x, (α i x : ℂ) = r i x ^ 2 * curveRoots.toFun i x) (hr : ∀ i, Continuous (r i))
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {j : OpenPartialHomeomorph (ℝ × (circleProductRoots α 0).Cover) M}
  (hj : IsProductPart (Fin 2 → ℤˣ) ((circleProductRoots α 0).liftFrame (circleProductFrame n u)) e
    univ τ (fun _ => 1) j)

include h hr hj in
/-- **The motions of the cylinder**, with the complex structure and the projection whose fibre is
the copy of the surface. -/
theorem exists_isPlaneMotion_curve (hα : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ (α 0))
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (he : IsLocalFrameOn I E₄ ∞ e univ) :
    ∃ (v : Fin 4 → M → ℂ) (ϱ : M → ℂ) (μ : ℂ → M → M) (s : M → ℍ[ℝ]),
      IsPlaneMotion (Fin 2 → ℤˣ) e v ϱ μ ∧ (∀ (t r : ℝ) y, μ t (j (r, y)) = j (r + t, y)) ∧
      (∀ t y, ϱ (j (t, y)) = Complex.exp (2 * π * t) * conj ((circleProductRoots α 0).toFun 0
        ((circleProductRoots α 0).proj y))) ∧
      IsComplexField he (Fin 2 → ℤˣ) s ∧ (∀ x, leftCommutator he s x = 0) ∧
      ∀ x, moveVector v Complex.I x = s x * moveVector v 1 x := by
  have hP := isStripCover_curve h hr hj
  obtain ⟨s, hs, hsP, hs0⟩ := hP.exists_isComplexField he (hn.liftFrame curveRoots)
    fun i a p => by rw [RootData.proj_smul]
  obtain ⟨v, ρ, μ, hμ, hμP, hρP, hI⟩ := hP.exists_isPlaneMotion (hn.liftFrame curveRoots)
    (by decide)
  have hw : ∀ w p, (fun z : ℂ × curveRoots.Cover => conj (α 0 (curveRoots.proj z.2) : ℂ))
      (w + Complex.I, endSign 0 • p) = conj (α 0 (curveRoots.proj p) : ℂ) := fun w p => by
    simp only [RootData.proj_smul]
  set w := hP.descend fun z => conj (α 0 (curveRoots.proj z.2) : ℂ)
  have hwP : ∀ z, w (j (cylinderCover h 0 z)) = conj (α 0 (curveRoots.proj z.2) : ℂ) :=
    hP.descend_apply_of_forall hw
  have := Fact.mk Complex.finrank_real_complex
  have hα₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => (α 0 x : ℂ) := contMDiff_coe_sphere.comp hα
  have hα' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => conj (α 0 x : ℂ) :=
    Complex.conjCLE.contDiff.contMDiff.comp hα₀
  have hwc : ContMDiff I 𝓘(ℝ, ℂ) ∞ w := hP.contMDiff_descend
    (hα'.comp (RootData.contMDiff_proj.comp contMDiff_snd)) fun w p _ _ => hw w p
  have hsurj : ∀ x, ∃ z, j (cylinderCover h 0 z) = x := fun x =>
    (hP.exists_eq x).imp fun z hz => hz.2
  refine ⟨v, fun x => ρ x * w x, μ, s, hμ.mul_place hwc (fun x => ?_) fun c x => ?_,
    fun t r y => ?_, fun t y => ?_, hs, congrFun hs0, hI s hsP⟩
  · obtain ⟨z, rfl⟩ := hsurj x
    rw [hwP, RCLike.norm_conj, Circle.norm_coe]
  · obtain ⟨z, rfl⟩ := hsurj x
    rw [hμP c z, hwP, hwP]
  · obtain ⟨s, p, -, hy⟩ := exists_cylinderCover_eq_of_slice h y
    have h1 := hμP t (⟨r, s⟩, p)
    have h2 : ((⟨r, s⟩ : ℂ) + (t : ℂ)) = ⟨r + t, s⟩ := Complex.ext (by simp) (by simp)
    rw [h2, hy, hy] at h1
    exact h1
  · obtain ⟨s, p, -, hy⟩ := exists_cylinderCover_eq_of_slice h y
    have h1 := hρP (⟨t, s⟩, p)
    have h2 := hwP (⟨t, s⟩, p)
    have h3 : y = sliceCover h 0 (s, p) := (congrArg Prod.snd (hy t)).symm
    rw [hy] at h1 h2
    show ρ (j (t, y)) * w (j (t, y)) = _
    have h4 : ((⟨t, s⟩ : ℂ)) = t + s * Complex.I := Complex.ext (by simp) (by simp)
    have h5 : (circleProductRoots α 0).toFun 0 ((circleProductRoots α 0).proj y) =
        (((Circle.exp (2 * π * s)) ^ (-1 : ℤ) * α 0 (curveRoots.proj p) : Circle) : ℂ) := by
      rw [h3]
      rfl
    rw [h1, h2, h5, zpow_neg_one, Circle.coe_mul, map_mul, ← mul_assoc, Circle.coe_inv_eq_conj,
      Complex.conj_conj, Circle.coe_exp, ← Complex.exp_add, h4]
    push_cast
    ring_nf

omit [IsManifold I ∞ M] in
include hj in
/-- **The fibre of the projection** is the slice of the neck. -/
theorem setOf_place_eq_one {f : Fin 3 → (y : (circleProductRoots α 0).Cover) → TangentSpace (𝓡 3) y}
    {d d' : Fin 3 → Fin 2 → ℤˣ} {p q : ℝ × ℂ → (circleProductRoots α 0).Cover}
    (hN : IsFramedNeck (𝓡 3) f pairTwist d d' p q)
    (hpq : ∀ i, endDegree 0 i = -1 → ∀ m, ∀ x ∈ sheet, (circleProductRoots α 0).toFun i
      ((circleProductRoots α 0).proj (![p, q] m x)) = Circle.exp (-(2 * π * x.1)))
    {ϱ : M → ℂ} (hϱ : ∀ t y, ϱ (j (t, y)) = Complex.exp (2 * π * t) *
      conj ((circleProductRoots α 0).toFun 0 ((circleProductRoots α 0).proj y))) :
    {x | ϱ x = 1} = (fun y => j (0, y)) '' neckSlice (Fin 2 → ℤˣ) p q := by
  have h1 := (hj.isSlicePlace hN (O := univ) (c := 1)
    (u := fun y => conj ((circleProductRoots α 0).toFun 0 ((circleProductRoots α 0).proj y)))
    (p := fun x => 1 - neckRadius (1 * τ x) *
      conj ((circleProductRoots α 0).toFun 0 ((circleProductRoots α 0).proj (j.symm x).2)))
    (fun g y => by rw [RootData.proj_smul]) (fun i x hx => ?_) one_ne_zero (fun _ => mem_univ _)
    fun t y => ?_).zeros_eq
  · refine Eq.trans (ext fun x => ?_) h1
    obtain ⟨y, hy⟩ := hj.exists_eq (mem_univ (τ x))
    have h2 : j.symm x = (τ x, y) := by
      rw [← hy, j.left_inv (hj.mem_source (mem_univ _)), hj.height (τ x, y) (mem_univ _)]
    have h3 : ‖(circleProductRoots α 0).toFun 0 ((circleProductRoots α 0).proj y)‖ = 1 :=
      Circle.norm_coe _
    have h4 := hϱ (τ x) y
    rw [hy] at h4
    have h5 : ∀ a : ℝ, 0 < a → ∀ c : ℂ, ‖c‖ = 1 → (a * c = 1 ↔ a = 1 ∧ c = 1) := fun a ha c hc =>
      ⟨fun h => by
        have h6 := congrArg norm h
        rw [norm_mul, hc, mul_one, norm_one, Complex.norm_real, Real.norm_of_nonneg ha.le] at h6
        rw [h6, Complex.ofReal_one, one_mul] at h
        exact ⟨h6, h⟩, fun h => by rw [h.1, h.2, Complex.ofReal_one, one_mul]⟩
    have h6 : Complex.exp (2 * π * τ x) = (Real.exp (2 * π * τ x) : ℝ) := by push_cast; rfl
    have h7 : Real.exp (2 * π * τ x) = 1 ↔ neckRadius (τ x) = 1 := by
      rw [Real.exp_eq_one_iff, ← neckRadius_zero, injective_neckRadius.eq_iff]
      simp [Real.pi_ne_zero]
    simp only [mem_ofPred_eq, mem_univ, true_and, h2, h4, one_mul]
    rw [← RCLike.norm_conj] at h3
    rw [sub_eq_zero, eq_comm (a := (1 : ℂ)), h6, h5 _ (Real.exp_pos _) _ h3,
      h5 _ (neckRadius_pos _) _ h3, h7]
  · rw [hpq 0 rfl i x hx, Circle.coe_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring_nf
  · simp only [hj.height (t, y) (mem_univ _), j.left_inv (hj.mem_source (p := (t, y)) (mem_univ _))]

end FurtherProofs.PropertyP
