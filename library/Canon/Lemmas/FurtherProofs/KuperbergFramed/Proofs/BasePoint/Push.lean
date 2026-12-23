/-
An upper circle of a framed Heegaard diagram is pushed over the base point of a lower circle.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.Diagram
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BaseReading
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.PushedCircle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.MovingScalar

/-!
# Diagrams pushed over a base point

In a chart of the surface around a crossing of a lower and an upper circle, near the base point of
the lower one, the upper circle is pushed over this base point. The new diagram presents the same
framing with the same scalar.

## Main definitions

* `IsCrossingChart o h α β χ i₀ j₀ a c ψ`: a chart around a crossing.

## Main results

* `IsLooseElement.push`: the new diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Kuperberg Manifold
open AdditionalLemmas.Hennings (pairSign_isotopy)
open scoped Manifold ContDiff Topology Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ ψ : EuclideanSpace ℝ (Fin 3) → M} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C} [HopfObj H]
  {P : TypedIntegrals H L} {z : End (𝟙_ C)} {i₀ j₀ : Fin g} {a c : ℝ → ℝ} {b b' : ℝ}

/-- The chart `ψ` shows a crossing of the circles `α i₀` and `β j₀`, which are the axes of its
plane, with the angles `a` and `c`, and no other points of the circles and of the unit ball of
`χ`. -/
structure IsCrossingChart (o : Manifold.Orientation (𝓡 3) M) (h : M → ℝ) (α β : Fin g → Circle → M)
    (χ : EuclideanSpace ℝ (Fin 3) → M) (i₀ j₀ : Fin g) (a c : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  chart : IsSurfaceChart o h ψ
  off : ∀ v, ‖v‖ ≤ 1 → χ v ∉ range ψ
  lower : ∀ x : ℝ, ψ (planePoint x) = α i₀ (Circle.exp (a x))
  upper : ∀ y : ℝ, ψ (planePoint ⟨0, y⟩) = β j₀ (Circle.exp (c y))
  lower_mem : ∀ i w v, α i w = ψ v → i = i₀ ∧ ∃ x : ℝ, v = planePoint x
  upper_mem : ∀ j w v, β j w = ψ v → j = j₀ ∧ ∃ y : ℝ, v = planePoint ⟨0, y⟩

/-- **An upper circle is pushed over the base point of a lower circle.** -/
theorem IsLooseElement.push (hz : IsLooseElement P o F h α β χ z)
    (hψ : IsCrossingChart o h α β χ i₀ j₀ a c ψ) (ha : Differentiable ℝ a)
    (ha' : ∀ x, 0 < deriv a x) (haπ : ∀ x, |a x| < 2 * π) (hb : a b = 0) (hb0 : b < 0)
    (hc : Differentiable ℝ c) (hc' : ∀ y, 0 < deriv c y) (hcI : ∀ y, c y ∈ Ioo 0 (2 * π))
    (hS : ∃ r > 0, ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ A, IsAngleOn (chartTurn F h ψ 0) A (halfDisc b r ε) ∧
      ∀ x ∈ Ioo 0 r, |A ((b + x : ℝ) : ℂ)| < 1 / 4 ∧ |A ((b - x : ℝ) : ℂ) - ε / 2| < 1 / 4)
    {Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {X : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ψ p.1 p.2) (h0 : ∀ x, Ψ 0 x = x)
    (hfix : ∀ t, ∀ x ∉ ψ '' closedBall 0 R, Ψ t x = x)
    (hsign : ∀ t p, SignType.sign (h (Ψ t p)) = SignType.sign (h p)) (hX : ContDiff ℝ ∞ X)
    (hΨX : ∀ y : ℝ, Ψ (-1) (ψ (planePoint ⟨0, y⟩)) = ψ (planePoint ⟨X y, y⟩))
    (hXR : ∀ y, R ≤ |y| → X y = 0) (hX0 : X 0 < b) :
    IsLooseElement P o F h α (fun j w => Ψ (-1) (β j w)) χ z := by
  classical
  obtain ⟨hF, θl, ϑl, ψl, θu, ϑu, ψu, hC, hval⟩ := hz
  have hinj : ∀ {z w : ℂ}, ψ (planePoint z) = ψ (planePoint w) → z = w := fun {z w} e => by
    have h1 := hψ.chart.2.1 e
    exact Complex.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h1)
  have hexp : InjOn Circle.exp (Ico 0 (2 * π)) := Circle.exp_injOn_Ico (by linarith)
  have hexp1 : ∀ {s : ℝ}, s ∈ Ioo 0 (2 * π) → Circle.exp s ≠ 1 := fun {s} hs h1 =>
    hs.1.ne' (hexp ⟨hs.1.le, hs.2⟩ ⟨le_rfl, Real.two_pi_pos⟩ (h1.trans Circle.exp_zero.symm))
  have hplane : ∀ z : ℂ, h (ψ (planePoint z)) = 0 := fun z => by
    rw [← sign_eq_zero_iff, hψ.chart.2.2.2, planePoint_apply_two, sign_zero]
  -- the zeros of the combing
  have hzero : ∀ z, IsCombingZero F h (ψ (planePoint z)) → z = b := fun z hz => by
    rcases hF.mem_of_isCombingZero (hplane z) (hC.regular _ (hplane z)) hz with
      ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨v, hv, e⟩
    · obtain ⟨rfl, -⟩ := hψ.lower_mem i 1 _ hi.symm
      refine hinj (hi.trans ?_)
      rw [hψ.lower, hb, Circle.exp_zero]
    · obtain ⟨rfl, y, hy⟩ := hψ.upper_mem j 1 _ hj.symm
      rw [hy, hψ.upper] at hj
      exact (hexp1 (hcI y) ((hC.isHeegaardDiagram.upper_isEmbedding j).injective hj)).elim
    · exact (hψ.off v hv ⟨_, e.symm⟩).elim
  -- the points which the isotopy moves
  have hK : IsOpen (ψ '' closedBall 0 R)ᶜ :=
    ((isCompact_closedBall 0 R).image hψ.chart.1.continuous).isClosed.isOpen_compl
  have hβ1 : ∀ j, β j 1 ∉ range ψ := by
    rintro j ⟨v, hv⟩
    obtain ⟨rfl, y, rfl⟩ := hψ.upper_mem j 1 v hv.symm
    rw [hψ.upper] at hv
    exact hexp1 (hcI y) ((hC.isHeegaardDiagram.upper_isEmbedding j).injective hv)
  have hβc : ∀ j, Continuous (β j) := fun j => (hC.isHeegaardDiagram.upper_isEmbedding j).continuous
  have himage : ∀ {x}, x ∉ range ψ → x ∈ (ψ '' closedBall 0 R)ᶜ := fun hx h =>
    hx (image_subset_range _ _ h)
  have hpres : IsLooselyPresented o F h α (fun j w => Ψ (-1) (β j w)) χ := by
    refine ⟨hF.chart, fun v hv i w => ⟨(hF.off v hv i w).1, fun e => (hF.off v hv i w).2
      ((Ψ (-1)).injective ((hfix _ _ (himage (hψ.off v hv))).trans e))⟩, hF.lower, ?_⟩
    refine hF.upper.isotopy (Φ := fun t => Ψ (-t)) (.inl rfl) hβc hC.contMDiff (fun x hx h2 => ?_)
      (hΨ.comp (((contDiff_neg (𝕜 := ℝ) (F := ℝ)).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) (fun p => ?_) (fun t p => ?_) ?_
    · obtain ⟨i, hi⟩ := hC.regular x hx
      exact hi (by rw [frameGradient, h2]; rfl)
    · rw [neg_zero, h0]
    · rw [← sign_nonpos_iff, ← sign_nonneg_iff, hsign, sign_nonpos_iff, sign_nonneg_iff]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have hsub : sideZeros β χ 1 ⊆ (ψ '' closedBall 0 R)ᶜ := by
        rintro _ (⟨j, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact himage (hβ1 j)
        · exact himage (hψ.off v (norm_le_one_of_mem_startBall (.inl rfl) hv))
      filter_upwards [hK.mem_nhdsSet.2 hsub] with p hp t using hfix _ p hp
  have hdiag : Manifold3.IsHeegaardDiagram g {p | h p ≤ 0} {p | 0 ≤ h p} α
      fun j w => Ψ (-1) (β j w) := by
    have h2 : ∀ {A : Set M}, (∀ x, Ψ (-1) x ∈ A ↔ x ∈ A) → (Ψ (-1)).toHomeomorph '' A = A :=
      fun {A} hA => subset_antisymm (image_subset_iff.2 fun x hx => (hA x).2 hx) fun x hx => by
        obtain ⟨y, rfl⟩ := (Ψ (-1)).surjective x
        exact ⟨y, (hA y).1 hx, rfl⟩
    refine (hC.isHeegaardDiagram.symm.map_lower (Ψ (-1)).toHomeomorph (h2 fun x => ?_)
      (h2 fun x => ?_)).symm
    · rw [mem_ofPred_eq, mem_ofPred_eq, ← sign_nonneg_iff, hsign, sign_nonneg_iff]
    · rw [mem_ofPred_eq, mem_ofPred_eq, ← sign_nonpos_iff, hsign, sign_nonpos_iff]
  -- the angles around the base point
  obtain ⟨ψl₀, -, hl⟩ := hC.lower i₀
  obtain ⟨ψu₀, hψu₀, hu⟩ := hC.upper j₀
  obtain ⟨aR, aL, cR, cL, haR, haL, hcR, hcL, hR1, hL1, hjump⟩ :=
    exists_slitAngles hC.isFraming hC.contMDiff hψ.chart hl ha ha' hb haπ hψ.lower hzero hS
  obtain ⟨m, hm⟩ := hl.2.1
  have hcm : StrictMono c := strictMono_of_deriv_pos hc'
  have hβs := hu.1.1
  have hXnear : ∀ y, R + 1 ≤ |y| → X =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (by
      show R < |y|
      linarith)] with x hx using hXR x (le_of_lt hx)
  have hββ' : ∀ τ ∈ Icc 0 (2 * π), τ ∉ Ioo (c (-(R + 1))) (c (R + 1)) →
      (fun s : ℝ => Ψ (-1) (β j₀ (Circle.exp s))) =ᶠ[𝓝 τ] fun s => β j₀ (Circle.exp s) := by
    intro τ hτ hτY
    have h1 : β j₀ (Circle.exp τ) ∈ (ψ '' closedBall 0 R)ᶜ := by
      rintro ⟨v, hv, e⟩
      obtain ⟨-, y, rfl⟩ := hψ.upper_mem j₀ _ v e.symm
      rw [hψ.upper] at e
      have h1 := (hC.isHeegaardDiagram.upper_isEmbedding j₀).injective e
      have h2 : c y = τ := by
        rcases hτ.2.lt_or_eq with h3 | rfl
        · exact hexp ⟨(hcI y).1.le, (hcI y).2⟩ ⟨hτ.1, h3⟩ h1
        · exact (hexp1 (hcI y) (h1.trans Circle.exp_two_pi)).elim
      rw [mem_closedBall_zero_iff, norm_planePoint] at hv
      have h3 := (Complex.abs_im_le_norm _).trans hv
      refine hτY ?_
      rw [← h2]
      exact ⟨hcm (by linarith [neg_abs_le y]), hcm (by linarith [le_abs_self y])⟩
    filter_upwards [hβs.continuous.continuousAt.eventually_mem (hK.mem_nhds h1)] with s hs
    exact hfix _ _ hs
  obtain ⟨ϑ, η, hup, hlow, hhigh, ⟨N, hN, hN'⟩, ht⟩ := exists_pushedCircle hC.isFraming
    hC.contMDiff hψ.chart hb0 hzero haR haL hcR hcL (m := m + 1)
    (β' := fun w => Ψ (-1) (β j₀ w)) (fun z hz => by
      obtain ⟨h1, h2⟩ := hjump 1 (.inl rfl) z (by simpa using hz)
      rw [hm] at h1 h2
      push_cast
      exact ⟨by linarith, by linarith⟩) (fun z hz => by
      obtain ⟨h1, h2⟩ := hjump (-1) (.inr rfl) z (by simpa using hz)
      rw [hm] at h1 h2
      push_cast
      exact ⟨by linarith, by linarith⟩) hu ((Ψ (-1)).contMDiff.comp hβs) (Y := R + 1) (by linarith)
    hc hc' hcI (hX.of_le (by simp)) hXnear hX0 hψ.upper (fun y => by rw [← hΨX, hψ.upper]) hββ'
  have ham : StrictMono a := strictMono_of_deriv_pos ha'
  have hβj : ∀ j, j ≠ j₀ → (fun w => Ψ (-1) (β j w)) = β j := fun j hj => funext fun w =>
    hfix _ _ (himage fun ⟨v, hv⟩ => hj (hψ.upper_mem j w v hv.symm).1)
  -- the points of the axes
  have hax : ∀ x : ℝ, x ≠ 0 → ∀ j w, α i₀ (Circle.exp (a x)) ≠ β j w := fun x hx j w e => by
    rw [← hψ.lower] at e
    obtain ⟨-, y, hy⟩ := hψ.upper_mem j w _ e.symm
    exact hx (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hy)
  have hay : ∀ x y : ℝ, y ≠ 0 → ∀ i w, α i w ≠ ψ (planePoint ⟨x, y⟩) := fun x y hy i w e => by
    obtain ⟨-, x', hx'⟩ := hψ.lower_mem i w _ e
    exact hy (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hx')
  refine ⟨hpres, θl, ϑl, ψl, Function.update θu j₀ (θu j₀ - 1), Function.update ϑu j₀ ϑ,
    Function.update ψu j₀ η, ⟨hC.isFraming, hdiag, hC.contMDiff, rfl, rfl, hC.regular, hC.lower,
      fun j => ?_⟩, ?_⟩
  · by_cases hj : j = j₀
    · subst hj
      simp only [Function.update_self]
      exact ⟨ψu₀, hψu₀, hup⟩
    · simp only [Function.update_of_ne hj, hβj j hj]
      exact hC.upper j
  · have hs := pairSign_isotopy (o := o) (H₁ := {p | h p ≤ 0}) (H₂ := {p | 0 ≤ h p}) (α := α)
      (Φ := fun t => Ψ (-t)) (hΨ.continuous.comp (continuous_fst.neg.prodMk continuous_snd))
      (fun x => by rw [neg_zero, h0]) (fun t x hx =>
        ⟨sign_nonpos_iff.1 ((hsign _ x).trans_le (sign_nonpos_iff.2 hx.1)),
          sign_nonneg_iff.1 ((sign_nonneg_iff.2 hx.2).trans_eq (hsign _ x).symm)⟩) hβc
      (fun j w => hC.isHeegaardDiagram.upper_subset j (mem_range_self w)) 1 zero_le_one
    rw [hs]
    refine hval.pass_lower (i₀ := i₀) (s₀ := a 0) (s₁ := a (X 0) + 2 * π) (u₀ := c 0) (m := m + 1)
      (N := N) ?_ ?_ ?_ ?_ (hcI 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun i i' w w' e => by
        by_cases hi : i = i'
        · subst hi
          exact ⟨rfl, (hC.isHeegaardDiagram.lower_isEmbedding i).injective e⟩
        · exact (disjoint_left.1 (hC.isHeegaardDiagram.lower_disjoint hi) ⟨w, rfl⟩
            ⟨w', e.symm⟩).elim
    · exact fun j j' w w' e => by
        by_cases hj : j = j'
        · subst hj
          exact ⟨rfl, (hC.isHeegaardDiagram.upper_isEmbedding j).injective e⟩
        · exact (disjoint_left.1 (hC.isHeegaardDiagram.upper_disjoint hj) ⟨w, rfl⟩
            ⟨w', e.symm⟩).elim
    · have h1 := ham hb0
      rw [hb] at h1
      exact ⟨h1, (le_abs_self _).trans_lt (haπ 0)⟩
    · have h1 := ham hX0
      rw [hb] at h1
      exact ⟨by linarith [neg_abs_le (a (X 0)), haπ (X 0)], by linarith⟩
    · rw [← hψ.upper, ← hψ.lower]
      rfl
    · rw [← hψ.upper, hΨX, Circle.exp_add, Circle.exp_two_pi, mul_one, ← hψ.lower]
      rfl
    · intro i j w w' hjw
      by_cases hx : β j w' ∈ range ψ
      · obtain ⟨v, hv⟩ := hx
        obtain ⟨rfl, y, rfl⟩ := hψ.upper_mem j w' v hv.symm
        have hy : y ≠ 0 := by
          rintro rfl
          rw [hψ.upper] at hv
          exact hjw.elim (fun h => h rfl) fun h =>
            h ((hC.isHeegaardDiagram.upper_isEmbedding j).injective hv).symm
        rw [← hv, hΨX]
        exact iff_of_false (hay _ y hy i w) (hay _ y hy i w)
      · rw [hfix _ _ (himage hx)]
    · intro s hs j w
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo hb0.le ha.continuous.continuousOn
        (show s ∈ Ioo (a b) (a 0) by rwa [hb])
      exact hax x hx.2.ne j w
    · intro s hs j w
      obtain ⟨x, hx, e⟩ := intermediate_value_Ico hX0.le ha.continuous.continuousOn
        (show s - 2 * π ∈ Ico (a (X 0)) (a b) by
          rw [hb]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have h1 : Circle.exp s = Circle.exp (a x) := by
        rw [e, Circle.exp_sub, Circle.exp_two_pi, div_one]
      rw [h1]
      exact hax x (hx.2.trans hb0).ne j w
    · rw [hm]
      push_cast
      ring
    · rw [← (hR1 0 hb0).1]
      exact hN
    · rw [← (hL1 (X 0) hX0).1]
      exact hN'
    · rw [← (hL1 (X 0) hX0).2, ← (hR1 0 hb0).2]
      exact ht
    · intro s hs i w e
      refine hlow s ⟨hs.1, hs.2.trans (hcI 0).2⟩ (not_lt.1 fun h1 => ?_)
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Ioo (by linarith) hc.continuous.continuousOn
        (⟨h1, hs.2⟩ : s ∈ Ioo (c (-(R + 1))) (c 0))
      rw [← hψ.upper] at e
      exact hay 0 y hy.2.ne i w e
    · intro s hs i w e
      refine hhigh s ⟨(hcI 0).1.trans hs.1, hs.2⟩ (not_lt.1 fun h1 => ?_)
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Ioo (by linarith) hc.continuous.continuousOn
        (⟨hs.1, h1⟩ : s ∈ Ioo (c 0) (c (R + 1)))
      rw [← hψ.upper] at e
      exact hay 0 y hy.1.ne' i w e

end FurtherProofs.KuperbergFramed
