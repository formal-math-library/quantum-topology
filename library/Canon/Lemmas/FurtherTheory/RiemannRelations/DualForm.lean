/-
The holomorphic form that is dual to a loop on a compact Riemann surface.
-/
import Canon.Lemmas.FurtherTheory.RiemannRelations.Winding

/-!
# The form of a loop

A product of dipoles along a curve is a weak solution whose divisor is the difference of the end
points, which equals one off a neighbourhood of the curve, and whose form pairs with a holomorphic
form to `π` times the integral of it.

## Main results

* `exists_isWeakSolution_of_curve`: the product.
-/

open Set Filter Metric StableMappingClass.Moduli RiemannSurface CurveField.Complex
open scoped Topology ContDiff Manifold ComplexConjugate Real

noncomputable section

namespace FurtherTheory.RiemannRelations

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A primitive along a curve changes, on an interval where the curve stays in a disc of a chart,
as a primitive on the disc. -/
theorem IsPrimitiveAlong.sub_eq_of_mem_ball {θ : atlas ℂ X → ℂ → ℂ} {γ : ℝ → X} {Φ : ℝ → ℂ}
    (hΦ : IsPrimitiveAlong θ γ Φ) (hθ : θ ∈ holomorphicOneForms X) (hγ : Continuous γ)
    (e : atlas ℂ X) {c : ℂ} {r : ℝ} {G : ℂ → ℂ} (hG : ∀ z ∈ ball c r, HasDerivAt G (θ e z) z)
    {I : Set ℝ} (hI : IsPreconnected I) (hγI : ∀ s ∈ I, γ s ∈ e.1.source ∧ e.1 (γ s) ∈ ball c r)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    Φ t - Φ s = G (e.1 (γ t)) - G (e.1 (γ s)) := by
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 hI
  have h : IsLocallyConstant fun x : I => Φ x - G (e.1 (γ x)) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      continuous_subtype_val.continuousAt.eventually (hΦ.eventually_sub_eq hθ hγ x (hγI x x.2).1
        ((isOpen_ball.eventually_mem (hγI x x.2).2).mono hG))
  linear_combination h.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨s, hs⟩

variable [CompactSpace X]

/-- The pairing is additive in the form of type `(0, 1)`. -/
theorem formPairing_add_left {σ τ θ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X)
    (hτ : τ ∈ zeroOneForms X) (hθ : θ ∈ holomorphicOneForms X) :
    formPairing (σ + τ) θ = formPairing σ θ + formPairing τ θ := by
  have h := LinearMap.congr_fun (map_add (dualPairing X) ⟨σ, hσ⟩ ⟨τ, hτ⟩) ⟨θ, hθ⟩
  simpa only [LinearMap.add_apply, dualPairing_apply, Submodule.coe_add] using h

/-- The pairing respects signs in the form of type `(0, 1)`. -/
theorem formPairing_neg_left {σ θ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X)
    (hθ : θ ∈ holomorphicOneForms X) : formPairing (-σ) θ = -formPairing σ θ := by
  have h := LinearMap.congr_fun (map_neg (dualPairing X) ⟨σ, hσ⟩) ⟨θ, hθ⟩
  simpa only [LinearMap.neg_apply, dualPairing_apply, Submodule.coe_neg] using h

/-- **Weak solutions along a curve.** The end points of a piece of a curve have a weak solution
which is one next to a given closed set off the curve, and whose form pairs with a holomorphic
form to `π` times its integral. -/
theorem exists_isWeakSolution_of_curve {γ : ℝ → X} (hγ : Continuous γ) {C : Set X}
    (hC : IsClosed C) (hd : ∀ t, γ t ∉ C) (s t : ℝ) :
    ∃ (f : X → ℂ) (σ : atlas ℂ X → ℂ → ℂ),
      IsWeakSolution (Finsupp.single (γ t) 1 - Finsupp.single (γ s) 1 : X →₀ ℤ) f σ ∧
      (∀ θ ∈ holomorphicOneForms X, ∀ Φ, IsPrimitiveAlong θ γ Φ →
        formPairing σ θ = π * (Φ t - Φ s)) ∧
      ∀ y ∈ C, f =ᶠ[𝓝 y] 1 := by
  classical
  let R : ℝ → ℝ → Prop := fun s t => ∃ (f : X → ℂ) (σ : atlas ℂ X → ℂ → ℂ),
      IsWeakSolution (Finsupp.single (γ t) 1 - Finsupp.single (γ s) 1 : X →₀ ℤ) f σ ∧
      (∀ θ ∈ holomorphicOneForms X, ∀ Φ, IsPrimitiveAlong θ γ Φ →
        formPairing σ θ = π * (Φ t - Φ s)) ∧
      ∀ y ∈ C, f =ᶠ[𝓝 y] 1
  show R s t
  have htrans : ∀ {a b c}, R a b → R b c → R a c := by
    rintro a b c ⟨f, σ, hf, hσ, hf1⟩ ⟨g, τ, hg, hτ, hg1⟩
    refine ⟨f * g, σ + τ, by simpa using hf.mul hg, fun θ hθ Φ hΦ => ?_, fun y hy => ?_⟩
    · rw [formPairing_add_left hf.mem hg.mem hθ, hσ θ hθ Φ hΦ, hτ θ hθ Φ hΦ]
      ring
    · filter_upwards [hf1 y hy, hg1 y hy] with x h1 h2
      simp [h1, h2]
  have hsymm : ∀ {a b}, R a b → R b a := by
    rintro a b ⟨f, σ, hf, hσ, hf1⟩
    refine ⟨f⁻¹, -σ, by simpa using hf.inv, fun θ hθ Φ hΦ => ?_, fun y hy => ?_⟩
    · rw [formPairing_neg_left hf.mem hθ, hσ θ hθ Φ hΦ]
      ring
    · filter_upwards [hf1 y hy] with x h1
      simp [h1]
  have hnear : ∀ a, ∀ᶠ b in 𝓝 a, R a b := fun a => by
    let e : atlas ℂ X := ⟨chartAt ℂ (γ a), chart_mem_atlas ℂ _⟩
    have hae : γ a ∈ e.1.source := mem_chart_source ℂ _
    obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1
      ((e.1.isOpen_inter_preimage_symm hC.isOpen_compl).mem_nhds
        (show e.1 (γ a) ∈ e.1.target ∩ e.1.symm ⁻¹' Cᶜ from
          ⟨e.1.map_source hae, by rw [mem_preimage, e.1.left_inv hae]; exact hd a⟩))
    set c := e.1 (γ a)
    set r := ρ / 12 with hr
    have hr0 : 0 < r := by positivity
    have h12 : closedBall c (12 * r) ⊆ e.1.target ∩ e.1.symm ⁻¹' Cᶜ := by
      rwa [hr, mul_div_cancel₀ _ (by norm_num : (12 : ℝ) ≠ 0)]
    have hev : ∀ᶠ b in 𝓝 a, γ b ∈ e.1.source ∧ e.1 (γ b) ∈ ball c r :=
      (hγ.continuousAt.eventually (e.1.open_source.mem_nhds hae)).and
        (((e.1.continuousAt hae).comp hγ.continuousAt).eventually (ball_mem_nhds _ hr0))
    obtain ⟨ε, hε, hI⟩ := Metric.eventually_nhds_iff_ball.1 hev
    filter_upwards [ball_mem_nhds a hε] with b hb
    obtain ⟨f, σ, hf, hσ, -, A, -, hfA, hA, -⟩ := exists_dipole_exp e hr0
      (h12.trans inter_subset_left) (hI b hb).2 (mem_ball_self hr0)
    refine ⟨f, σ, ?_, fun θ hθ Φ hΦ => ?_, fun y hy => ?_⟩
    · rwa [e.1.left_inv (hI b hb).1, e.1.left_inv hae] at hf
    · obtain ⟨G, hG⟩ := ((hθ e e).1.mono (ball_subset_closedBall.trans
        ((closedBall_subset_closedBall (by linarith : 5 * r ≤ 12 * r)).trans
          (h12.trans inter_subset_left)))).isExactOn_ball
      rw [hσ θ hθ G hG, hΦ.sub_eq_of_mem_ball hθ hγ e hG (convex_ball a ε).isPreconnected
        (fun s hs => ⟨(hI s hs).1, ball_subset_ball (by linarith) (hI s hs).2⟩)
        (mem_ball_self hε) hb]
    · have hK : IsClosed (e.1.symm '' closedBall c (4 * r)) :=
        ((isCompact_closedBall c (4 * r)).image_of_continuousOn (e.1.continuousOn_symm.mono
          ((closedBall_subset_closedBall (by linarith)).trans
            (h12.trans inter_subset_left)))).isClosed
      have hyK : y ∉ e.1.symm '' closedBall c (4 * r) := by
        rintro ⟨z, hz, rfl⟩
        exact (h12 (closedBall_subset_closedBall (by linarith) hz)).2 hy
      filter_upwards [hK.isOpen_compl.mem_nhds hyK] with x hx
      rw [hfA x fun h => hx (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))) h), hA x hx, Complex.exp_zero, Pi.one_apply]
  have hR : {t | R s t} = univ := by
    refine IsClopen.eq_univ ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩,
      isOpen_iff_mem_nhds.2 fun x hx => ?_⟩ ⟨s, (hnear s).self_of_nhds⟩
    · filter_upwards [hnear x] with y hy hy'
      exact hx (htrans hy' (hsymm hy))
    · filter_upwards [hnear x] with y hy
      exact htrans hx hy
  exact (hR.symm ▸ mem_univ t : t ∈ {t | R s t})

/-- The holomorphic form `η` is dual to the curve `γ` on the interval `[0, 1]`: the pairing of its
conjugate with a holomorphic form is `π` times the integral of the form along the curve. -/
def IsDualForm (η : atlas ℂ X → ℂ → ℂ) (γ : ℝ → X) : Prop :=
  η ∈ holomorphicOneForms X ∧ ∀ θ ∈ holomorphicOneForms X, ∀ Φ, IsPrimitiveAlong θ γ Φ →
    formPairing (fun e z => conj (η e z)) θ = π * (Φ 1 - Φ 0)

/-- Every curve has a dual form. -/
theorem exists_isDualForm {γ : ℝ → X} (hγ : Continuous γ) : ∃ η, IsDualForm η γ := by
  obtain ⟨f, σ, hf, hσ, -⟩ :=
    exists_isWeakSolution_of_curve hγ isClosed_empty (fun _ => notMem_empty _) 0 1
  obtain ⟨η, hη⟩ := formToDual_surjective (dualPairing X ⟨σ, hf.mem⟩)
  exact ⟨η.1, η.2, fun θ hθ Φ hΦ => (LinearMap.congr_fun hη ⟨θ, hθ⟩).trans (hσ θ hθ Φ hΦ)⟩

/-- A form of type `(0, 1)` that pairs as a curve is the conjugate of the dual form of the curve
plus `∂̄` of a function. -/
theorem IsDualForm.exists_eq_add_dbar {η σ : atlas ℂ X → ℂ → ℂ} {γ : ℝ → X} (hη : IsDualForm η γ)
    (hγ : ∀ θ ∈ holomorphicOneForms X, ∃ Φ, IsPrimitiveAlong θ γ Φ) (hσ : σ ∈ zeroOneForms X)
    (h : ∀ θ ∈ holomorphicOneForms X, ∀ Φ, IsPrimitiveAlong θ γ Φ →
      formPairing σ θ = π * (Φ 1 - Φ 0)) :
    ∃ u, IsSmoothFunction u ∧ σ = (fun e z => conj (η e z)) + dbar u := by
  have hc := conjForm_mem hη.1
  obtain ⟨u, hu, hud⟩ := (exists_dbar_eq_iff (sub_mem hσ hc)).2 fun θ hθ => by
    obtain ⟨Φ, hΦ⟩ := hγ θ hθ
    rw [sub_eq_add_neg, formPairing_add_left hσ (neg_mem hc) hθ, formPairing_neg_left hc hθ,
      h θ hθ Φ hΦ, hη.2 θ hθ Φ hΦ, add_neg_cancel]
  exact ⟨u, hu, by rw [hud, add_sub_cancel]⟩

/-- **Disjoint loops.** The integral of the dual form of a loop along a disjoint loop is real. -/
theorem IsDualForm.im_eq_zero_of_disjoint [ConnectedSpace X] {η : atlas ℂ X → ℂ → ℂ}
    {γ δ : ℝ → X} (hη : IsDualForm η δ) (hδ : Continuous δ) (hδ01 : δ 1 = δ 0)
    (hδp : ∀ θ ∈ holomorphicOneForms X, ∃ Φ, IsPrimitiveAlong θ δ Φ) (hγ : Continuous γ)
    (hγ01 : γ 1 = γ 0) (hd : Disjoint (range γ) (range δ)) {Ψ : ℝ → ℂ}
    (hΨ : IsPrimitiveAlong η γ Ψ) : (Ψ 1 - Ψ 0).im = 0 := by
  obtain ⟨f, σ, hf, hσ, hf1⟩ := exists_isWeakSolution_of_curve hδ
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hγ).isClosed
    (fun t h => disjoint_left.1 hd (image_subset_range _ _ h) (mem_range_self t)) 0 1
  obtain ⟨u, hu, hu'⟩ := hη.exists_eq_add_dbar hδp hf.mem hσ
  rw [hδ01, sub_self] at hf
  have h := log_sub_log_eq hf hη.1 hu hu' hγ hΨ (J := 0) zero_le_one continuousOn_const
    (fun x hx => continuousAt_const.congr (hf1 _ (mem_image_of_mem γ hx)).symm)
    fun x hx => by simpa using (hf1 _ (mem_image_of_mem γ hx)).self_of_nhds
  rw [hγ01, sub_self, zero_sub, Pi.zero_apply, Pi.zero_apply, sub_zero, eq_comm, neg_eq_zero] at h
  exact_mod_cast (mul_eq_zero.1 h).resolve_left (by simp)

end FurtherTheory.RiemannRelations
