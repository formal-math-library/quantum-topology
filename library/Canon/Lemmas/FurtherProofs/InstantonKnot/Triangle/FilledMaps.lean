/-
Maps to the circle on the manifolds of a triangle of surgeries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Surgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Surgered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SurgeryClass
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Maps to the circle on the manifolds of a triangle of surgeries

A map to the circle whose class off a solid torus extends over a surgered manifold has degree zero
on the core of the solid torus.  So up to homotopy it is constant near the core, and then it goes
over to the surgered manifold.

## Main results

* `FurtherProofs.InstantonKnot.Marked.IsSurgery.exists_eq_one`: maps which are constant near the
  core.
* `FurtherProofs.InstantonKnot.Marked.IsSurgery.exists_comp_eq`: the surgered manifold.
-/

open scoped Manifold ContDiff
open Set Clasper FurtherTheory.NullMove
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot.Marked.IsSurgery

variable {A B : Marked} {κ : ℝ × ℂ → A.Y} {f : A.Y → B.Y} {ν : ℝ × ℂ → B.Y}
  (h : A.IsSurgery B κ f ν)
include h

/-- **A map which extends over a surgered manifold** is constant near the core, up to homotopy. -/
theorem exists_eq_one {θ : A.Y → ℂ} {θ' : B.Y → ℂ} (hθ : IsCircleMap θ) (hθ' : IsCircleMap θ')
    (hs : SameClassOn (solidTorus κ)ᶜ θ (θ' ∘ f)) :
    ∃ η : A.Y → ℂ, IsCircleMap η ∧ SameClassOn univ θ η ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ < 1 / 2 → η (κ p) = 1 := by
  obtain ⟨⟨K, T, rfl⟩, h, -, -, -⟩ := h
  have hcore (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
      T 0 (t, w) ∉ GraphClasper.tubeCores fun _ : Unit => T 0 := fun hp => by
    obtain ⟨_, s, hs⟩ := mem_iUnion.1 hp
    exact hw (T.injective hs).2.1.symm
  have hopen : IsOpen (GraphClasper.tubeCores fun _ : Unit => T 0)ᶜ :=
    h.1.isCompact_tubeCores.isClosed.isOpen_compl
  -- on the new discs the map has an angle
  have hdisc : Continuous disc := (OpenPartialHomeomorph.contDiff_univUnitBall (n := 0)).continuous
  have hD : Continuous fun w : ℂ => θ' (ν (0, disc w)) := hθ'.contMDiff.continuous.comp
    ((h.2.2.2.2.1 ()).continuousOn.comp_continuous (continuous_const.prodMk hdisc)
      fun w => ⟨mem_univ _, disc_mem w⟩)
  let D : C(ℂ, Circle) :=
    ⟨fun w => ⟨_, mem_sphere_zero_iff_norm.2 (hθ'.norm_eq_one (ν (0, disc w)))⟩, hD.subtype_mk _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    D 0 (Complex.arg (D 0)) (Circle.exp_arg _)
  have hLD (w : ℂ) : θ' (ν (0, disc w)) = Complex.exp (L w * Complex.I) :=
    (congrArg Subtype.val (congrFun hL w)).symm
  -- so it has one on the punctured solid torus
  have hexp (t : ℝ) : Complex.exp ((t + 2 * Real.pi : ℝ) * Complex.I) =
      Complex.exp (t * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨L₁, hL₁, hp₁, e₁⟩ := exists_periodic_angle
    (X := fun p => θ' (f (T 0 (p.1, Complex.exp p.2))))
    (h := fun t => L (Complex.exp (t * Complex.I))) (w₀ := Complex.log ((√2)⁻¹ : ℝ))
    (contMDiff_iff_contDiff.1 (hθ'.contMDiff.comp fun p =>
      (h.2.1.contMDiffAt (hopen.mem_nhds (hcore p.1 (Complex.exp_ne_zero p.2)))).comp p
        ((T.contMDiff_self 0).comp (contDiff_fst.prodMk contDiff_snd.cexp).contMDiff p)))
    (fun p => hθ'.norm_eq_one _) (fun t w => by rw [T.periodic]) (by fun_prop)
    (fun t => by simp only [hexp]) fun t => by
      have h2 : (√2)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
        ⟨by positivity, inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))⟩
      have h3 := h.2.2.2.2.2.2.2.2.2 () t 0 _ h2
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, neg_zero] at h3
      rw [← hLD, disc_apply, Complex.norm_exp_ofReal_mul_I, one_pow, one_add_one_eq_two,
        Complex.real_smul]
      exact (congrArg (fun w => θ' (f (T 0 (t, w)))) (Complex.exp_log
        (Complex.ofReal_ne_zero.2 h2.1.ne'))).trans (congrArg θ' h3)
  -- and the first map has one outside the solid torus
  obtain ⟨g, hg, e⟩ := hs
  have hout (t : ℝ) : T 0 (t, 2) ∈ (solidTorus (T 0))ᶜ := by
    rintro ⟨q, hq, e⟩
    have h2 := mem_closedBall_zero_iff.1 hq.2
    rw [(T.injective e).2.1] at h2
    norm_num at h2
  obtain ⟨L₂, hL₂, hp₂, e₂⟩ := exists_periodic_angle (X := θ ∘ T 0)
    (h := fun t => L₁ (t, Complex.log 2) - g (T 0 (t, 2))) (w₀ := 2)
    (contMDiff_iff_contDiff.1 (hθ.contMDiff.comp (T.contMDiff_self 0))) (fun p => hθ.norm_eq_one _)
    (fun t w => congrArg θ (T.periodic 0 t w))
    ((hL₁.continuous.comp (by fun_prop)).sub (hg.comp_continuous ((T.continuous 0).comp
      (by fun_prop)) hout)) (fun t => by simp only [hp₁, T.periodic]) fun t => by
      have h2 := (e _ (hout t)).symm.trans
        ((congrArg (fun w => θ' (f (T 0 (t, w)))) (Complex.exp_log two_ne_zero).symm).trans
          (e₁ (t, Complex.log 2)))
      rw [Circle.coe_exp] at h2
      push_cast
      rw [sub_mul, Complex.exp_sub, ← h2, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
      rfl
  obtain ⟨η, h1, h2, -, h3, a, ha, e₃⟩ := exists_eq_const_near_core T hθ.contMDiff hθ.norm_eq_one
    (h := fun t => L₂ (t, 0)) (hL₂.continuous.comp (by fun_prop)) (fun t => hp₂ t 0) fun t => by
      rw [← T.core, ← Circle.coe_exp]
      exact e₂ (t, 0)
  exact ⟨η, ⟨h1, h2⟩, ⟨a, ha.continuousOn, fun y _ => e₃ y⟩, h3⟩

/-- **A map which is constant near the core** goes over to the surgered manifold. -/
theorem exists_comp_eq {η : A.Y → ℂ} (hη : IsCircleMap η) {r : ℝ} (hr : 0 < r)
    (hηr : ∀ p : ℝ × ℂ, ‖p.2‖ < r → η (κ p) = 1) :
    ∃ η' : B.Y → ℂ, IsCircleMap η' ∧
      (∀ y ∉ GraphClasper.tubeCores fun _ : Unit => κ, η' (f y) = η y) ∧
      (∀ y ∉ f '' (GraphClasper.tubeCores fun _ : Unit => κ)ᶜ, η' y = 1) ∧ ∀ {θ'}, IsCircleMap θ' →
        SameClassOn (solidTorus κ)ᶜ η (θ' ∘ f) → SameClassOn univ θ' η' := by
  obtain ⟨⟨K, T, rfl⟩, h, -, -, -⟩ := h
  obtain ⟨η', h1, h2, h3⟩ := exists_comp_eq_of_isFramedSurgery h hη.contMDiff hr hηr
  have h4 (y : B.Y) (hy : y ∉ f '' (GraphClasper.tubeCores fun _ : Unit => T 0)ᶜ) : η' y = 1 := by
    obtain ⟨x, ⟨s, w⟩, hq, rfl⟩ := (mem_or_mem_of_isFramedSurgery h y).resolve_left hy
    obtain rfl : w = 0 := by_contra fun hw => hy
      ⟨_, (apply_tube_of_isFramedSurgery h x s hw (mem_ball_zero_iff.1 hq.2)).2⟩
    exact h3 s
  have h5 (y : B.Y) : ‖η' y‖ = 1 := by
    by_cases hy : y ∈ f '' (GraphClasper.tubeCores fun _ : Unit => T 0)ᶜ
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [h2 p hp, hη.norm_eq_one]
    · rw [h4 y hy, norm_one]
  refine ⟨η', ⟨h1, h5⟩, h2, h4, fun {θ'} hθ' hs => sameClassOn_univ_of_isFramedSurgery T h
    hθ'.contMDiff.continuous hθ'.norm_eq_one h1.continuous h5 (hs.symm.congr (fun _ _ => rfl) ?_)⟩
  refine fun y hy => (h2 y fun hy' => hy ?_).symm
  obtain ⟨_, t, rfl⟩ := mem_iUnion.1 hy'
  exact ⟨(t, 0), by simp, rfl⟩

end FurtherProofs.InstantonKnot.Marked.IsSurgery
