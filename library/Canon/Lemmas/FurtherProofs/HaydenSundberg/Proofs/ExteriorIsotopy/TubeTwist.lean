/-
Turning a solid torus along and around its core.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.NearKnot.TubeIsotopy

/-!
# Turns of a tube

A tube of a link is turned along its core and around it, by a smooth isotopy of the manifold that
keeps the link and the exterior of the tube and is the identity far from the core.  After whole
turns it is the identity on the tube again, and the points of the boundary torus have run through
a closed curve of any given class.

## Main results

* `FurtherProofs.HaydenSundberg.exists_tubeTwist`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- A smooth function on the plane that is one on the unit disc and zero outside the disc of
radius two. -/
private def cutOff (w : ℂ) : ℝ := Real.smoothTransition (2 - ‖w‖ ^ 2)

private theorem contDiff_cutOff : ContDiff ℝ ∞ cutOff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private theorem cutOff_of_le {w : ℂ} (hw : ‖w‖ ≤ 1) : cutOff w = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w])

private theorem cutOff_of_ge {w : ℂ} (hw : 2 ≤ ‖w‖) : cutOff w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- The turn of the solid torus by `s * a` periods along the core and `s * b` around it, cut off
outside the disc of radius two. -/
private def turn (a b s : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + s * a * cutOff p.2 * (2 * Real.pi),
    Complex.exp (((s * b * cutOff p.2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * p.2)

private theorem norm_turn (a b s : ℝ) (p : ℝ × ℂ) : ‖(turn a b s p).2‖ = ‖p.2‖ := by
  simp only [turn, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem turn_neg_turn (a b s : ℝ) (p : ℝ × ℂ) : turn a b (-s) (turn a b s p) = p := by
  have h : cutOff (turn a b s p).2 = cutOff p.2 := by simp only [cutOff, norm_turn]
  refine Prod.ext ?_ ?_
  · show (turn a b s p).1 + -s * a * cutOff (turn a b s p).2 * (2 * Real.pi) = p.1
    rw [h]
    simp only [turn]
    ring
  · show Complex.exp (((-s * b * cutOff (turn a b s p).2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) *
      (turn a b s p).2 = p.2
    rw [h]
    simp only [turn]
    rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    simp

private theorem turn_of_ge (a b s : ℝ) {p : ℝ × ℂ} (hp : 2 ≤ ‖p.2‖) : turn a b s p = p := by
  simp [turn, cutOff_of_ge hp]

private theorem contDiff_turn (a b : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => turn a b q.1 q.2 := by
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => cutOff q.2.2 :=
    contDiff_cutOff.comp (contDiff_snd.comp contDiff_snd)
  have hm : ∀ c : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ =>
      q.1 * c * cutOff q.2.2 * (2 * Real.pi) := fun c =>
    ((contDiff_fst.mul contDiff_const).mul hc).mul contDiff_const
  exact ((contDiff_fst.comp contDiff_snd).add (hm a)).prodMk
    ((Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (hm b)).mul contDiff_const)).mul
      (contDiff_snd.comp contDiff_snd))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- **Turns of a tube.**  For any two numbers of turns, along the core of a solid torus of a tube
and around it, there is a smooth isotopy through diffeomorphisms that keep the link and the
exterior of the tube and that turn the solid torus uniformly. -/
theorem exists_tubeTwist [T2Space M] (T : Knot.Tube L) (i : Fin n) (a b : ℝ) :
    ∃ χ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, IsPairIsotopy L.carrier χ ∧
      (∀ s x, χ s x ∈ T.exterior ↔ x ∈ T.exterior) ∧
      ∀ (s t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → χ s (T i (t, w)) =
        T i (t + s * a * (2 * Real.pi),
          Complex.exp (((s * b * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) := by
  classical
  let f : ℝ → M → M := fun s x =>
    if h : ∃ p : ℝ × ℂ, T i p = x then T i (turn a b s h.choose) else x
  have hcongr : ∀ s (p q : ℝ × ℂ), T i p = T i q → T i (turn a b s p) = T i (turn a b s q) := by
    rintro s ⟨t', w'⟩ ⟨t, w⟩ h
    obtain ⟨-, rfl, k, hk⟩ := T.injective h
    have : turn a b s (t', w') =
        ((turn a b s (t, w')).1 + k * (2 * Real.pi), (turn a b s (t, w')).2) :=
      Prod.ext (by simp only [turn]; linarith) rfl
    rw [this, T.apply_add_int_mul]
  have happ : ∀ s p, f s (T i p) = T i (turn a b s p) := fun s p => by
    have h : ∃ q : ℝ × ℂ, T i q = T i p := ⟨_, rfl⟩
    exact (dif_pos h).trans (hcongr s _ _ h.choose_spec)
  have hout : ∀ s x, (∀ p, T i p ≠ x) → f s x = x := fun s x hx =>
    dif_neg fun ⟨p, h⟩ => hx p h
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => f q.1 q.2 := by
    rintro ⟨s, x⟩
    by_cases hx : ∃ p : ℝ × ℂ, T i p = x
    · obtain ⟨p, rfl⟩ := hx
      obtain ⟨g, hg0, hg, hfg⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
        ((T.contMDiff_self i) p) (T.mfderiv_self_bijective i p)
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℂ) ∞
          (fun q : ℝ × M => g q.2) (s, T i p) :=
        ContMDiffAt.comp (s, T i p) (g := g) (f := Prod.snd) hg contMDiffAt_snd
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : ℝ × M => T i (turn a b q.1 (g q.2))) (s, T i p) :=
        (T.contMDiff_self i _).comp (s, T i p)
          (((contDiff_turn a b).contMDiff _).comp (s, T i p) (contMDiffAt_fst.prodMk_space h1))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (s, T i p)).eventually hfg] with q hq
      conv_lhs => rw [← hq]
      rw [happ]
    · have hC : IsClosed (T i '' (univ ×ˢ closedBall 0 2)) :=
        (T.isCompact_image_closedBall i 2).isClosed
      have hxC : x ∉ T i '' (univ ×ˢ closedBall 0 2) := fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (s, x)).eventually (hC.isOpen_compl.mem_nhds hxC)]
        with q hq
      by_cases hq' : ∃ p, T i p = q.2
      · obtain ⟨p, hp⟩ := hq'
        have h2 : 2 ≤ ‖p.2‖ := by
          by_contra hlt
          exact hq ⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_le.1 hlt).le⟩, hp⟩
        show f q.1 q.2 = q.2
        rw [← hp, happ, turn_of_ge a b _ h2]
      · exact hout _ _ fun p hp => hq' ⟨p, hp⟩
  have hinv : ∀ s x, f (-s) (f s x) = x := fun s x => by
    by_cases hx : ∃ p, T i p = x
    · obtain ⟨p, rfl⟩ := hx
      rw [happ, happ, turn_neg_turn]
    · have h : ∀ p, T i p ≠ x := fun p hp => hx ⟨p, hp⟩
      rw [hout s x h, hout _ x h]
  have hslice : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (f s) := fun s =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  let χ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := fun s =>
    { toFun := f s
      invFun := f (-s)
      left_inv := hinv s
      right_inv := fun x => by simpa using hinv (-s) x
      contMDiff_toFun := hslice s
      contMDiff_invFun := hslice (-s) }
  have hcar : ∀ s, ∀ x ∈ L.carrier, f s x ∈ L.carrier := by
    intro s x hx
    by_cases h : ∃ p, T i p = x
    · obtain ⟨⟨t, w⟩, rfl⟩ := h
      obtain ⟨j, t', ht⟩ := mem_iUnion.1 hx
      rw [← T.core] at ht
      obtain ⟨rfl, rfl, -⟩ := T.injective ht
      rw [happ]
      refine mem_iUnion.2 ⟨j, (turn a b s (t, 0)).1, ?_⟩
      rw [← T.core]
      congr 1
      simp [turn]
    · rwa [hout s x fun p hp => h ⟨p, hp⟩]
  refine ⟨χ, ⟨hsm, ?_, fun x => ?_, fun s => Subset.antisymm ?_ fun x hx => ?_⟩, fun s x => ?_,
    fun s t w hw => ?_⟩
  · exact hsm.comp ((contMDiff_fst.neg).prodMk contMDiff_snd)
  · show f 0 x = x
    by_cases h : ∃ p, T i p = x
    · obtain ⟨p, rfl⟩ := h
      rw [happ]
      congr 1
      simp [turn]
    · exact hout 0 x fun p hp => h ⟨p, hp⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hcar s x hx
  · exact ⟨f (-s) x, hcar (-s) x hx, (χ s).apply_symm_apply x⟩
  · show f s x ∈ T.exterior ↔ x ∈ T.exterior
    by_cases h : ∃ p, T i p = x
    · obtain ⟨⟨t, w⟩, rfl⟩ := h
      rw [happ, T.apply_mem_exterior_iff, T.apply_mem_exterior_iff, norm_turn]
    · rw [hout s x fun p hp => h ⟨p, hp⟩]
  · show f s (T i (t, w)) = _
    rw [happ]
    simp only [turn, cutOff_of_le hw, mul_one]

end FurtherProofs.HaydenSundberg
