/-
Potentials of local cocycles on a tube without its core.
-/
import Canon.Lemmas.FloerAnalysis.MOV.StarPotential
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Tube

/-!
# Potentials on a punctured tube

The universal cover of a tube without its core has the coordinate along the tube and polar
coordinates.  There a local cocycle has a potential, which is periodic in the angle if the cocycle
is trivial round the core.

## Main results

* `FurtherProofs.ContactClass.DualCore.exists_potential`
-/

open scoped Real
open Set Filter Topology Function IsLocalCocycle

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- A cocycle on a punctured tube that is trivial round the core has a potential. -/
theorem exists_potential {G : Type*} [Group G] {ψ : ℝ × PuncturedDisc → ℝ × PuncturedDisc → G}
    (hψ : IsLocalCocycle ψ) {p : ℝ × PuncturedDisc} {l : Path p p}
    (hl : ∀ s, l s = (p.1, p.2.turn (2 * π * s)))
    (h1 : hψ.holonomy p (Path.Homotopic.Quotient.mk l) = 1) :
    ∃ k : ℝ × PuncturedDisc → G, ∀ y, ∀ᶠ z in 𝓝 y, k z = k y * ψ y z := by
  -- the universal cover in polar coordinates
  let S : Set (ℝ × ℝ × ℝ) := univ ×ˢ univ ×ˢ Ioc 0 1
  have hS : Convex ℝ S := convex_univ.prod (convex_univ.prod (convex_Ioc 0 1))
  let F : S → ℝ × PuncturedDisc := fun q =>
    (q.1.1, (PuncturedDisc.ofRadius ⟨q.1.2.2, q.2.2.2⟩).turn q.1.2.1)
  have hF : Continuous F := by
    unfold F PuncturedDisc.ofRadius PuncturedDisc.turn
    fun_prop
  have hmem : ∀ (t θ : ℝ) (w : PuncturedDisc), (t, θ, ‖(w : ℂ)‖) ∈ S := fun t θ w =>
    ⟨trivial, trivial, norm_pos_iff.2 w.2.2, w.2.1⟩
  obtain ⟨ν, hν⟩ := FloerAnalysis.exists_follows_starConvex hψ (hS.starConvex (hmem 0 0 p.2)) hF
  have hFw : ∀ (t θ : ℝ) (w : PuncturedDisc), Complex.exp (θ * Complex.I) * ‖(w : ℂ)‖ = w →
      F ⟨_, hmem t θ w⟩ = (t, w) := fun t θ w h => Prod.ext rfl (Subtype.ext h)
  have hadd : ∀ (q : S) (θ : ℝ), (q.1.1, q.1.2.1 + θ, q.1.2.2) ∈ S := fun q θ =>
    ⟨trivial, trivial, q.2.2.2⟩
  have hargp : ∀ w : PuncturedDisc, Complex.exp (Complex.arg w * Complex.I) * ‖(w : ℂ)‖ = w :=
    fun w => by rw [mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have hper : ∀ q : S, ν ⟨_, hadd q (2 * π)⟩ = ν q := by
    have : PreconnectedSpace S := Subtype.preconnectedSpace hS.isPreconnected
    have hFT : ∀ q : S, F ⟨_, hadd q (2 * π)⟩ = F q := fun q =>
      Prod.ext rfl (Subtype.ext (by simp [F, PuncturedDisc.turn, Circle.exp_add]))
    have h2 := hν.comp (f := fun q : S => (⟨_, hadd q (2 * π)⟩ : S)) (by fun_prop)
    have h2' : Follows ψ F fun q : S => ν ⟨_, hadd q (2 * π)⟩ := by
      simpa [Function.comp_def, hFT] using h2
    set s₀ : S := ⟨_, hmem p.1 (Complex.arg p.2) p.2⟩
    refine fun q => congrFun (h2'.eq hν (s₀ := s₀) ?_) q
    have h3 : ∀ s : unitInterval, F ⟨_, hadd s₀ (2 * π * s)⟩ = l s := fun s => by
      rw [hl]
      refine Prod.ext rfl (Subtype.ext ?_)
      show ((Circle.exp (Complex.arg p.2 + 2 * π * s) : Circle) : ℂ) * ‖(p.2 : ℂ)‖ =
        (Circle.exp (2 * π * s) : Circle) * (p.2 : ℂ)
      conv_rhs => rw [← hargp p.2]
      rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp (Complex.arg p.2)]
      ring
    have h4 := hν.comp (f := fun s : unitInterval => (⟨_, hadd s₀ (2 * π * s)⟩ : S)) (by fun_prop)
    have h5 := hψ.holonomy_eq l (fun s => (ν ⟨_, hadd s₀ (2 * π * s)⟩)⁻¹) fun t => by
      filter_upwards [h4 t] with s hs
      simp only [Function.comp_apply, h3, smul_eq_mul] at hs
      rw [hs, mul_inv_rev, inv_mul_cancel_right]
    rw [h1, inv_inv, eq_comm, mul_inv_eq_one] at h5
    simpa using h5
  have hνF : ∀ q q' : S, F q = F q' → ν q = ν q' := by
    rintro ⟨⟨t, θ, r⟩, hq⟩ ⟨⟨t', θ', r'⟩, hq'⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    have h2 : (Circle.exp θ : ℂ) * (r : ℂ) = Circle.exp θ' * (r' : ℂ) :=
      congrArg (fun w : ℝ × PuncturedDisc => (w.2 : ℂ)) h
    have h3 : r = r' := by
      simpa [abs_of_pos hq.2.2.1, abs_of_pos hq'.2.2.1] using congrArg norm h2
    subst h3
    obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 (Circle.ext
      (mul_right_cancel₀ (by exact_mod_cast hq.2.2.1.ne') h2))
    have h4 : Periodic (fun x => ν ⟨_, hadd ⟨(t, θ', r), hq'⟩ x⟩) (2 * π) := fun x => by
      simpa [add_assoc] using hper ⟨_, hadd ⟨(t, θ', r), hq'⟩ x⟩
    simpa using h4.int_mul_eq k
  have hlift : ∀ y : ℝ × PuncturedDisc, F ⟨_, hmem y.1 (Complex.arg y.2) y.2⟩ = y := fun y =>
    hFw _ _ _ (hargp _)
  refine ⟨fun y => (ν ⟨_, hmem y.1 (Complex.arg y.2) y.2⟩)⁻¹, fun y => ?_⟩
  let σ : ℝ × PuncturedDisc → S := fun z =>
    ⟨_, hmem z.1 (Complex.arg ((z.2 : ℂ) / y.2) + Complex.arg y.2) z.2⟩
  have hσ : ContinuousAt σ y := by
    refine IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_fst.prodMk (ContinuousAt.prodMk
      (ContinuousAt.add (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_)
        (by fun_prop)) continuousAt_const) (by fun_prop)))
    rw [div_self y.2.2.2]
    exact Complex.one_mem_slitPlane
  have hFσ : ∀ z, F (σ z) = z := fun z => hFw _ _ _ (by
    have h7 := Complex.norm_mul_exp_arg_mul_I ((z.2 : ℂ) / y.2)
    have h8 := Complex.norm_mul_exp_arg_mul_I (y.2 : ℂ)
    have h9 : (‖(z.2 : ℂ)‖ : ℂ) = ‖(z.2 : ℂ) / y.2‖ * ‖(y.2 : ℂ)‖ := by
      rw [← Complex.ofReal_mul, ← norm_mul, div_mul_cancel₀ _ y.2.2.2]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, h9]
    calc _ = (‖(z.2 : ℂ) / y.2‖ * Complex.exp (Complex.arg ((z.2 : ℂ) / y.2) * Complex.I)) *
          (‖(y.2 : ℂ)‖ * Complex.exp (Complex.arg y.2 * Complex.I)) := by ring
      _ = _ := by rw [h7, h8, div_mul_cancel₀ _ y.2.2.2])
  filter_upwards [hσ.eventually (hν (σ y))] with z hz
  rw [hFσ, hFσ, smul_eq_mul] at hz
  rw [hνF _ (σ z) ((hlift z).trans (hFσ z).symm), hνF _ (σ y) ((hlift y).trans (hFσ y).symm), hz]
  group

end FurtherProofs.ContactClass.DualCore
