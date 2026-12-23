/-
The Gordon–Litherland form by the transfer of the ends of a tubular neighbourhood.
-/
import Canon.Lemmas.Knot.GordonLitherland.NormalTube
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.LinkingPairing
import Canon.Lemmas.SingularHomology.DoubleCoverTransfer

/-!
# The Gordon–Litherland form and the transfer homomorphism

The normal segments of a small length make up a closed tubular neighbourhood of a spanning surface
`F`, a bundle of segments.  Their ends lie off `F` and cover it twice.  A closed curve of `F` goes
to its preimage in the ends of the segments, and this gives the transfer homomorphism `τ` of the
first homology of `F` to that of its complement.  The Gordon–Litherland form is
`(x, y) ↦ lk (x, τ y)`.

## Main definitions

* `FurtherTheorems.GordonLitherland.tubeTransfer`: the transfer homomorphism.

## Main results

* `FurtherTheorems.GordonLitherland.isGordonLitherlandForm_iff_transfer`: the form.
-/

open scoped Manifold ContDiff Topology
open Filter Set Knot Knot.GordonLitherland AlgebraicTopology SingularHomology
open Knot.IsGordonLitherlandForm (curveClass)

noncomputable section

namespace FurtherTheorems.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {r : ℝ}

/-- The class of a closed curve is the image of the generator of the circle. -/
theorem curveClass_eq_map_circleGenerator (a : C(Circle, F)) :
    curveClass a = integralH1.map a integralH1.circleGenerator :=
  (curveClass_eq_loopClass a).trans (integralH1.map_circleGenerator a).symm

/-- The ends of the segments cover the surface. -/
theorem isCoveringMap_foot (hF : L.IsSpanningSurface F) (h : IsTubeRadius F r) :
    IsCoveringMap (tubeFoot F r) :=
  isCoveringMap_tubeFoot L.isCompact_carrier.isClosed hF.2.2.1 hF.2.2.2 hF.1 h.pos

/-- A segment has finitely many ends. -/
theorem finite_foot (hF : L.IsSpanningSurface F) (h : IsTubeRadius F r) (x : F) :
    (tubeFoot F r ⁻¹' {x}).Finite :=
  finite_of_ncard_ne_zero (by
    rw [ncard_preimage_tubeFoot L.isCompact_carrier.isClosed hF.2.2.1 hF.2.2.2 h.pos]
    exact two_ne_zero)

/-- The **transfer homomorphism** from the first homology of the surface to that of its complement:
a closed curve goes to its preimage in the ends of the segments of a tubular neighbourhood. -/
def tubeTransfer (hF : L.IsSpanningSurface F) (h : IsTubeRadius F r) :
    integralH1 F →ₗ[ℤ] integralH1 ↥Fᶜ :=
  integralH1.map (tubeEndPoint h) ∘ₗ
    integralH1.transfer (isCoveringMap_foot hF h) (finite_foot hF h)

/-- The values of the Gordon–Litherland form are linking numbers with transfers. -/
theorem apply_eq_linking_tubeTransfer (hF : L.IsSpanningSurface F) (h : IsTubeRadius F r)
    {G : LinearMap.BilinForm ℤ (integralH1 F)} (hG : IsGordonLitherlandForm F G)
    {lk : integralH1 F →ₗ[ℤ] integralH1 ↥Fᶜ →ₗ[ℤ] ℤ} (hlk : IsLinkingPairing F lk)
    (x y : integralH1 F) : G x y = lk x (tubeTransfer hF h y) := by
  obtain ⟨m, v, a, ha, -, hv⟩ := exists_loop_basis hF
  refine LinearMap.congr_fun (LinearMap.congr_fun (f := G) (g := lk.compl₂ (tubeTransfer hF h))
    (v.ext fun i => v.ext fun j => ?_) x) y
  rw [hv, hv]
  obtain ⟨ν, hν, hev⟩ := hG.2 _ _ (ha i) (ha j)
  obtain ⟨ε, hε, he⟩ := (hev.and (Ioo_mem_nhdsGT h.pos)).exists
  have hj := isLoopIn_circleMap (ha j)
  have hp := hν.periodic_double hF.2.2.1 hF.2.2.2 hj.mem hj.periodic
  obtain ⟨c, hc⟩ := exists_circleMap_of_periodic (f := fun t : ℝ => (⟨(a j (Circle.exp (2 * t)),
    r • ν (2 * t)), ⟨(a j _).2, fun w hw => by rw [inner_smul_left, (hν.2 _).2 w hw, mul_zero]⟩, by
      rw [norm_smul, (hν.2 _).1, mul_one, Real.norm_of_nonneg h.pos.le]⟩ : tubeEnds F r))
    (by have := hν.1.continuous; fun_prop) fun t => Subtype.ext (Prod.ext (by
      have h0 : Circle.exp (2 * (t + 2 * Real.pi)) = Circle.exp (2 * t) := by
        rw [mul_add, two_mul (2 * Real.pi), ← add_assoc, Circle.periodic_exp,
          Circle.periodic_exp]
      exact congrArg (fun z => (a j z : E3)) h0) (congrArg (r • ·) (hp t)))
  have h2 := integralH1.two_zsmul_transfer (isCoveringMap_foot hF h) (finite_foot hF h)
    (d := tubeFlip F r) (fun _ => rfl) (tubeFlip_ne h.pos)
    (fun q q' => (tubeFoot_eq_iff L.isCompact_carrier.isClosed hF.2.2.1 hF.2.2.2).1)
    (b := a j) (c := c) fun z => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hc, ← Circle.exp_nsmul, nsmul_eq_mul]
      rfl
  have key : ∀ (z : C(Circle, ↥Fᶜ)) (s : ℝ),
      (∀ t, (z (Circle.exp t) : E3) = a j (Circle.exp (2 * t)) + s • ν (2 * t)) →
        lk (curveClass (a i)) (curveClass z) = curveLinkingNumber (fun t => a i (Circle.exp t))
          fun t => a j (Circle.exp (2 * t)) + s • ν (2 * t) := fun z s hz => by
    rw [hlk _ z (ha i) ?_, funext hz]
    rw [funext hz]
    exact (hj.contDiff.comp (contDiff_const.mul contDiff_id)).add
      ((hν.1.comp (contDiff_const.mul contDiff_id)).const_smul s)
  obtain ⟨f, hf, hhf⟩ := exists_homotopic_tubeEndPoint h (s := ε / r)
    ⟨div_pos he.1 h.pos, (div_le_one h.pos).2 he.2.le⟩
  have h3 := congrArg (fun x => lk (curveClass (a i)) (integralH1.map f x)) h2
  rw [map_zsmul, map_zsmul, map_add, map_add, ← integralH1.map_comp_apply,
    ← integralH1.map_comp_apply, ← curveClass_eq_map_circleGenerator,
    ← curveClass_eq_map_circleGenerator, ← curveClass_eq_map_circleGenerator,
    key _ ε fun t => ?_, key _ (-ε) fun t => ?_] at h3
  · rw [LinearMap.compl₂_apply, tubeTransfer, integralH1.map_eq_of_homotopic hhf]
    simp only [neg_smul, ← sub_eq_add_neg, smul_eq_mul] at h3
    exact mul_left_cancel₀ two_ne_zero (hε.symm.trans h3.symm)
  · refine (hf _).trans ?_
    show (c (Circle.exp t)).1.1 + (ε / r) • -(c (Circle.exp t)).1.2 = _
    rw [hc, smul_neg, smul_smul, div_mul_cancel₀ _ h.pos.ne', neg_smul]
  · refine (hf _).trans ?_
    rw [hc, smul_smul, div_mul_cancel₀ _ h.pos.ne']

/-- **The Gordon–Litherland form is `(x, y) ↦ lk (x, τ y)`.**  Let the normal segments of
half-length `r` make up a closed tubular neighbourhood of the spanning surface `F`; every small
number `r` is such a radius.  Here `τ` is the transfer homomorphism of the two-sheeted cover of `F`
by the ends of the segments, which lie off `F`, and `lk` is the linking pairing of the first
homology of `F` with that of its complement. -/
theorem isGordonLitherlandForm_iff_transfer (hF : L.IsSpanningSurface F) (h : IsTubeRadius F r)
    {lk : integralH1 F →ₗ[ℤ] integralH1 ↥Fᶜ →ₗ[ℤ] ℤ} (hlk : IsLinkingPairing F lk)
    {G : LinearMap.BilinForm ℤ (integralH1 F)} :
    IsGordonLitherlandForm F G ↔ ∀ x y, G x y = lk x (tubeTransfer hF h y) := by
  refine ⟨fun hG => apply_eq_linking_tubeTransfer hF h hG hlk, fun hG => ?_⟩
  obtain ⟨G', hG'⟩ := exists_isGordonLitherlandForm hF
  rwa [LinearMap.ext₂ fun x y =>
    (hG x y).trans (apply_eq_linking_tubeTransfer hF h hG' hlk x y).symm]

end FurtherTheorems.GordonLitherland
