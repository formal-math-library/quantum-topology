/-
The matrices of Dehn twists of the torus.
-/
import Canon.Lemmas.FurtherTheory.TorusAction.Orientation
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Surface.AnnulusDualMap
import Canon.Lemmas.Surface.TwistTransvection.Twist

/-!
# Dehn twists on the classes of loops of the torus

A twist about an essential curve acts by a conjugate of the matrix with rows `(1, 1)` and `(0, 1)`,
a twist about a null-homotopic curve acts trivially.

## Main results

* `Torus.loopMatrix_of_homeomorph_twist`: a twist about the preimage of `Circle × {1}` under a
  homeomorphism of known matrix.
* `Torus.loopMatrix_twist`: all twists.
-/

open scoped Manifold ContDiff
open Set Surface Surface.AnnulusTwist Manifold Matrix

noncomputable section

namespace Torus

variable {h f : Circle × Circle ≃ₜ Circle × Circle} {e : Circle × Icc (0 : ℝ) 1 → Circle × Circle}

/-- A twist about a curve which a homeomorphism of determinant one carries onto `Circle × {1}`. -/
theorem loopMatrix_of_homeomorph_twist (hh : (loopMatrix h).det = 1)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e) (hinj : Function.Injective e)
    (hor : (circleOrientation.prod (Orientation.icc 0 1)).Preserves torusOrientation e)
    (hc : h '' (e '' {p | (p.2 : ℝ) = 1 / 2}) = range loopFst)
    (hf : ∀ p, f (e p) = e (twist 1 p)) (hf' : ∀ x, x ∉ range e → f x = x) :
    loopMatrix h * loopMatrix f = !![1, 1; 0, 1] * loopMatrix h := by
  let g := h.symm.trans (f.trans h)
  have hg : loopMatrix g = !![1, 1; 0, 1] := loopMatrix_eq_of_forall fun γ => by
    rw [loopClass_comp_of_homeomorph_twist (n := 1) (homeomorphPreserves_iff.2 hh) hsm hinj hor hc
      (fun p => ?_) fun x hx => ?_]
    · ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    · show h (f (h.symm (h (e p)))) = _
      rw [h.symm_apply_apply, hf, Int.cast_one]
    · show h (f (h.symm x)) = x
      rw [hf' _ fun ⟨p, hp⟩ => hx ⟨p, by simp [hp]⟩, h.apply_symm_apply]
  rw [← hg, ← loopMatrix_comp, ← loopMatrix_comp]
  refine congrArg _ (ContinuousMap.ext fun x => ?_)
  show h (f x) = h (f (h.symm (h x)))
  rw [h.symm_apply_apply]

/-- A twist about a null-homotopic curve acts trivially on the classes of loops. -/
theorem loopMatrix_twist_of_loopClass_eq_zero {e : C(Circle × Icc (0 : ℝ) 1, Circle × Circle)}
    (he : Topology.IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e)
    (hor : (circleOrientation.prod (Orientation.icc 0 1)).Preserves torusOrientation e)
    (hf : ∀ p, f (e p) = e (twist 1 p)) (hf' : ∀ x, x ∉ range e → f x = x)
    (h0 : loopClass (core e) = 0) : loopMatrix f = 1 := by
  have hbij := AnnulusExtension.bijective_mfderiv_of_preserves hor
  obtain ⟨d, hd, hdo⟩ := exists_dualMap he hsm hbij
  have key : ∀ u : C(Circle × Circle, Circle), Circle.degree (u.comp (core e)) = 0 →
      ∀ γ, Circle.degree ((u.comp f).comp γ) = Circle.degree (u.comp γ) := fun u hu γ => by
    have := cls_comp_twist (f := (f : C(Circle × Circle, Circle × Circle))) he hsm hbij hf hf' hd
      hdo u
    rw [Bruschlinsky.degree_cls, hu, zero_zsmul, add_zero] at this
    exact congrArg (Bruschlinsky.degree γ) this
  refine loopMatrix_eq_of_forall fun γ => ?_
  rw [one_mulVec]
  ext i
  fin_cases i
  · exact key _ (congrFun h0 0) γ
  · exact key _ (congrFun h0 1) γ

/-- A twist acts trivially or by a conjugate of the matrix with rows `(1, 1)` and `(0, 1)`. -/
theorem loopMatrix_twist (he : Topology.IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e)
    (hor : (circleOrientation.prod (Orientation.icc 0 1)).Preserves torusOrientation e)
    (hf : ∀ p, f (e p) = e (twist 1 p)) (hf' : ∀ x, x ∉ range e → f x = x) :
    loopMatrix f = 1 ∨ ∃ N : Matrix (Fin 2) (Fin 2) ℤ, N.det = 1 ∧
      N * loopMatrix f = !![1, 1; 0, 1] * N := by
  let e' : C(Circle × Icc (0 : ℝ) 1, Circle × Circle) := ⟨e, he.continuous⟩
  by_cases h0 : loopClass (core e') = 0
  · exact .inl (loopMatrix_twist_of_loopClass_eq_zero (e := e') he hsm hor hf hf' h0)
  right
  obtain ⟨k, hk⟩ := Jordan.exists_homeomorph_torus_meridian (core e').continuous
    (fun z w h => congrArg Prod.fst (he.injective h)) fun hn => h0 (loopClass_eq_zero_iff.2 hn)
  have hc : k.symm '' (e '' {p | (p.2 : ℝ) = 1 / 2}) = range loopFst := by
    have hk' : ∀ z, k.symm (core e' z) = loopFst z := fun z =>
      (congrArg k.symm (hk z).symm).trans (k.symm_apply_apply _)
    rw [image_image]
    refine Subset.antisymm ?_ (range_subset_iff.2 fun z => ⟨_, rfl, hk' z⟩)
    rintro _ ⟨⟨z, t⟩, ht, rfl⟩
    obtain rfl : t = ⟨1 / 2, by norm_num⟩ := Subtype.ext ht
    exact ⟨z, (hk' z).symm⟩
  rcases det_loopMatrix_homeomorph k.symm with h1 | h1
  · exact ⟨_, h1, loopMatrix_of_homeomorph_twist h1 hsm he.injective hor hc hf hf'⟩
  · let c := (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)
    have h2 : (loopMatrix (k.symm.trans c)).det = 1 := by
      rw [loopMatrix_trans, det_mul, h1, loopMatrix_reflection]
      simp
    refine ⟨_, h2, loopMatrix_of_homeomorph_twist h2 hsm he.injective hor ?_ hf hf'⟩
    change (c ∘ k.symm) '' _ = _
    rw [image_comp, hc, ← range_comp]
    exact congrArg range (funext fun z => Prod.ext rfl inv_one)

end Torus
