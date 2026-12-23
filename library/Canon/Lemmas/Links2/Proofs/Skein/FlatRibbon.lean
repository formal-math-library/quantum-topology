/-
Flat ribbons of the once-punctured torus and the official annuli along curves.
-/
import Canon.Lemmas.Knot.CircleWinding
import Canon.Lemmas.Skein.ChebyshevFrobenius.Crossing
import Canon.Lemmas.Skein.Punctured.Cover
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy
import Canon.Lemmas.Surface.SmoothPrimitive
import Canon.Published2.TorusRibbon

/-!
# Flat ribbons of the once-punctured torus

`Skein.KCF.IsFlatRibbon τ (p, q)` describes the slope of an annulus in the once-punctured torus by
a curve of the plane that covers its centre line and advances by `(p, q)` or `(-p, -q)` in one turn.
The official `Published2.TorusRibbon.IsAnnulus τ p q` describes it by the homotopy class of the
centre line in the torus.

## Main results

* `Published2.Links.TorusRibbon.homotopic_torusCurve_iff`: the homotopy class of a closed curve of
  the torus is the vector by which its lifts advance.
* `Published2.Links.TorusRibbon.isFlatRibbon_iff`: the two notions agree.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.TorusRibbon

open Skein Skein.Punctured

/-- The degree of a map of the circle is determined by its homotopy class. -/
theorem eq_of_homotopy {m n : ℤ} {θ : Circle → ℝ} (hθ : Continuous θ)
    {H : unitInterval × Circle → Circle} (hH : Continuous H)
    (h0 : ∀ z, H (0, z) = z ^ m * Circle.exp (θ z)) (h1 : ∀ z, H (1, z) = z ^ n) : m = n := by
  refine sub_eq_zero.1 (Circle.zpow_homotopic_exp_comp
    (fun x => H x * (Circle.exp (θ x.2))⁻¹ * x.2 ^ (-n)) (by fun_prop)
    (fun z => ?_) (θ := fun z => -θ z) (by fun_prop) fun z => ?_)
  · rw [h0, mul_inv_cancel_right, ← zpow_add, sub_eq_add_neg]
  · rw [h1, Circle.exp_neg, mul_right_comm, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]

/-- A closed curve of the torus is homotopic to the `(p, q)` curve exactly when its lifts to the
plane advance by `(p, q)` in one turn. -/
theorem homotopic_torusCurve_iff {γ : C(Circle, Circle × Circle)} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}
    (hc : Continuous c) (hw : ∀ s, c (s + 1) = c s + ((w.1 : ℝ), (w.2 : ℝ)))
    (hγ : ∀ s : ℝ, γ (Circle.exp (2 * Real.pi * s)) = pexp (c s)) (p q : ℤ) :
    γ.Homotopic (torusCurve p q) ↔ w = (p, q) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  -- the difference from the straight curve, on the circle
  let d : ℝ → ℝ × ℝ := fun t => c (t / (2 * Real.pi)) -
    ((w.1 : ℝ) * (t / (2 * Real.pi)), (w.2 : ℝ) * (t / (2 * Real.pi)))
  have hd : Function.Periodic d (2 * Real.pi) := fun t => by
    simp only [d, add_div, div_self hpi, hw]
    ext <;> simp <;> ring
  let θ : Circle → ℝ × ℝ := Manifold.circleDescent d
  have hθc : Continuous θ := (Manifold.contMDiff_circleDescent (J := 𝓘(ℝ, ℝ × ℝ)) (n := 0)
    (contMDiff_zero_iff.2 (by fun_prop)) hd).continuous
  have hθ : ∀ t : ℝ, θ (Circle.exp t) = d t := fun t => Manifold.circleDescent_exp hd t
  have key : ∀ z, γ z = (z ^ w.1 * Circle.exp (2 * Real.pi * (θ z).1),
      z ^ w.2 * Circle.exp (2 * Real.pi * (θ z).2)) := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have h := hγ (t / (2 * Real.pi))
    rw [mul_div_cancel₀ t hpi] at h
    rw [h, hθ, Cover.pexp_apply, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
      ← Circle.exp_add, ← Circle.exp_add]
    simp only [d, Prod.fst_sub, Prod.snd_sub]
    congr 2 <;> field_simp <;> ring
  constructor
  · rintro ⟨H⟩
    exact Prod.ext (eq_of_homotopy (θ := fun z => 2 * Real.pi * (θ z).1) (by fun_prop)
        (H := fun x => (H x).1) (by fun_prop) (fun z => by simp [key]) fun z =>
        congrArg Prod.fst (H.apply_one z))
      (eq_of_homotopy (θ := fun z => 2 * Real.pi * (θ z).2) (by fun_prop)
        (H := fun x => (H x).2) (by fun_prop) (fun z => by simp [key]) fun z =>
        congrArg Prod.snd (H.apply_one z))
  · rintro rfl
    exact ⟨{
      toFun x := (x.2 ^ p * Circle.exp (2 * Real.pi * ((1 - (x.1 : ℝ)) * (θ x.2).1)),
        x.2 ^ q * Circle.exp (2 * Real.pi * ((1 - (x.1 : ℝ)) * (θ x.2).2)))
      continuous_toFun := by fun_prop
      map_zero_left z := by simp [key]
      map_one_left z := by simp [torusCurve] }⟩

/-- An annulus in the once-punctured torus is a flat ribbon of slope `±(p, q)` exactly when it runs
along a `(p, q)` curve in the official sense. -/
theorem isFlatRibbon_iff (τ : ℝ × ℝ → Surface.puncturedTorus) (p q : ℤ) :
    KCF.IsFlatRibbon τ (p, q) ↔ Published2.TorusRibbon.IsAnnulus τ p q := by
  refine and_congr_right fun hτ => ?_
  have hα : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun s => τ (s, 0) :=
    (hτ.1 0).comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hαp : Function.Periodic (fun s => τ (s, 0)) 1 := fun s => hτ.2.1 0 s 0
  have hαi : ∀ s t, τ (s, 0) = τ (t, 0) → ∃ k : ℤ, t = s + k := fun s t h =>
    (hτ.2.2.2.1 0 0 s 0 t 0 (by simp) (by simp) h).2.2
  constructor
  · rintro ⟨c, w, hw, ⟨hc, hshift, -, hoff, hinj⟩, hr⟩
    have hβ : Continuous fun s => proj (c s) := (contMDiff_proj_comp hc.contMDiff hoff).continuous
    -- the centre line is the covered curve, run through forwards or backwards
    obtain ⟨g, ε, hg, hε, hgε, hgc⟩ := Surface.exists_lift_of_range_subset_range hα.continuous hαp
      hαi hβ (fun s => (proj_eq_proj_iff (hoff _) (hoff _)).2 (by
        rw [hshift, add_sub_cancel_left]
        exact ⟨w, rfl⟩)) (fun s t h => hinj s t ((proj_eq_proj_iff (hoff _) (hoff _)).1 h)) hr.le
    obtain ⟨w', hw', hcg⟩ : ∃ w' : ℤ × ℤ, (w' = w ∨ w' = -w) ∧
        ∀ s, c (g (s + 1)) = c (g s) + ((w'.1 : ℝ), (w'.2 : ℝ)) := by
      rcases hε with rfl | rfl
      · exact ⟨w, .inl rfl, fun s => by rw [hgε, hshift]⟩
      · refine ⟨-w, .inr rfl, fun s => ?_⟩
        have := hshift (g s + -1)
        rw [neg_add_cancel_right] at this
        rw [hgε, this]
        ext <;> simp
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hd : Function.Periodic (fun t => (τ (t / (2 * Real.pi), 0) : Circle × Circle))
        (2 * Real.pi) := fun t => by
      simpa only [add_div, div_self hpi] using congrArg Subtype.val (hαp (t / (2 * Real.pi)))
    let γ : C(Circle, Circle × Circle) := ⟨Manifold.circleDescent _,
      (Manifold.contMDiff_circleDescent (J := (𝓡 1).prod (𝓡 1)) (n := 0) (contMDiff_zero_iff.2
        (continuous_subtype_val.comp (hα.continuous.comp (continuous_id.div_const _)))) hd)
        |>.continuous⟩
    have hγ : ∀ s : ℝ, γ (Circle.exp (2 * Real.pi * s)) = τ (s, 0) := fun s =>
      (Manifold.circleDescent_exp hd _).trans (by rw [mul_div_cancel_left₀ s hpi])
    have key := homotopic_torusCurve_iff (hc.continuous.comp hg) hcg fun s => by
      rw [hγ, ← hgc, coe_proj_of_notMem (hoff _)]
      rfl
    refine ⟨γ, hγ, ?_⟩
    rw [key, key]
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
    exacts [.inl rfl, .inr rfl, .inr rfl, .inl (neg_neg _)]
  · rintro ⟨γ, hγ, h⟩
    obtain ⟨c, w, hc, hoff, hproj, hshift⟩ := exists_lift hα hαp
    have key := homotopic_torusCurve_iff hc.continuous hshift fun s => by
      rw [hγ, ← hproj, coe_proj_of_notMem (hoff s)]
    refine ⟨c, w, h.imp (key p q).1 (key (-p) (-q)).1,
      ⟨hc, hshift, fun s => ?_, hoff, fun s t h => ?_⟩,
      congrArg range (funext fun s => (hproj s).symm)⟩
    · refine (injective_mfderiv_proj_comp_iff hc hoff s).1 ?_
      rw [funext hproj]
      have hcomp : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => τ (s, 0)) s =
          (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) τ (s, 0)).comp
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, (0 : ℝ))) s) :=
        mfderiv_comp s ((hτ.1 0 _).mdifferentiableAt (by simp))
          ((contDiff_id.prodMk contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
      rw [hcomp]
      exact (hτ.2.2.1 0 s 0 (by simp)).comp (Surface.injective_mfderiv_prodMk_const 0 s)
    · refine hαi s t ?_
      rw [← hproj, ← hproj]
      exact (proj_eq_proj_iff (hoff s) (hoff t)).2 h

end Published2.Links.TorusRibbon
