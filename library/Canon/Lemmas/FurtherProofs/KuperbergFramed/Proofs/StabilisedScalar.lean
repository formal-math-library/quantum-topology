/-
The scalar of a framed Heegaard diagram after a bend of its surface.
-/
import Canon.Lemmas.Hennings.SignOrder.Proofs.Bend
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendPresented
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StabiliseReading

/-!
# Stabilisation and the scalar of a framed diagram

A Heegaard surface is bent in a chart in which the framing is constant. The framing is then turned
around the bend, so that the bent surface with the two ovals of the bend as new circles is a diagram
which presents it, with the same scalar.

## Main results

* `IsLooseElement.stabilise`: the scalar of the new diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Kuperberg Manifold Manifold3.KKT
open AdditionalLemmas.SignOrder (pairSign_bend)
open Canon.BirthModel (Space flat height)
open FloerAnalysis.BendLevel (ovalLoop inter_ovalLoop)
open scoped Manifold ContDiff Topology Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h h' : M → ℝ} {g : ℕ} {α β : Fin g → Circle → M} {χ : VecThree → M} {z : End (𝟙_ C)}
  {ψ : OpenPartialHomeomorph M Space}

/-- **The scalar of a framed diagram after a bend of its surface**, for the framing which is turned
around the bend. -/
theorem IsLooseElement.bend (hz : IsLooseElement P o F h α β χ z) (hb : IsBentSurface h h' ψ)
    (hFψ : ∀ y ∈ closedBall (0 : Space) 128, ∀ v : VecThree,
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree))
    (hα : ∀ i, Disjoint ψ.source (range (α i))) (hβ : ∀ j, Disjoint ψ.source (range (β j)))
    (hχψ : Disjoint ψ.source (χ '' closedBall 0 1)) :
    ∃ χ' : VecThree → M, χ' 0 = χ 0 ∧
      IsLooseElement P o (lastTurnFrame F (chartAngle ψ bendAngle)) h'
        (Fin.cons (fun z => ψ.symm (bendOval 1 z)) α)
        (Fin.cons (fun z => ψ.symm (bendFlip (bendOval (-1) z))) β) χ' z := by
  obtain ⟨hF, θl, ϑl, ψl, θu, ϑu, ψu, hc, hr⟩ := hz
  obtain ⟨hFr, hD, -, -, -, -, hlow, hupp⟩ := id hc
  obtain ⟨χ', h0, hF'⟩ := hF.bend hD hb hFψ hα hβ hχψ
  have hFr' := isFraming_lastTurnFrame hFr
    (continuous_chartAngle hb.closedBall_subset continuous_bendAngle)
  set F' := lastTurnFrame F (chartAngle ψ bendAngle)
  have hψ3 : ∀ {y}, y ∈ closedBall (0 : Space) 3 → ‖y‖ ≤ 60 ∧ y ∈ closedBall (0 : Space) 128 :=
    fun hy => ⟨(mem_closedBall_zero_iff.1 hy).trans (by norm_num),
      closedBall_subset_closedBall (by norm_num) hy⟩
  -- the new circles
  obtain ⟨ψ₀, hψ₀, ϑa, ψa, hla, hϑa, hψa⟩ := exists_isLowerCircle_bendOval hFr' hb (d := 1)
    (fun y hy v => by
      rw [← chartAngle_symm (u := bendAngle) hb.closedBall_subset (hψ3 hy).1]
      exact lastTurnFrame_chart (hFψ y (hψ3 hy).2) v) (.inl rfl)
  obtain ⟨ψ₁, hψ₁, ϑb, ψb, hlb, hϑb, hψb⟩ := exists_isLowerCircle_bendOval (d := -1)
    (F := turnFrame F') (isFraming_twistFrame hFr' continuous_const) hb.flip (fun y hy v => by
      have hy' : bendFlip y ∈ closedBall (0 : Space) 3 := by
        rwa [mem_closedBall_zero_iff, bendFlip.norm_map, ← mem_closedBall_zero_iff]
      rw [← sub_sub_cancel (π / 2) (bendAngle y), ← bendAngle_bendFlip,
        ← chartAngle_symm (u := bendAngle) hb.closedBall_subset (hψ3 hy').1]
      exact turnFrame_lastTurnFrame_chart hb.mem_maximalAtlas
        (hb.closedBall_subset (hψ3 hy').2) (hFψ _ (hψ3 hy').2) v) (.inr rfl)
  have hlb' : IsUpperCircle o F' h' (fun z => ψ.symm (bendFlip (bendOval (-1) z))) (-1 / 2)
      (fun s => -ϑb s) ψb ψ₁ := by
    have h1 := isUpperCircle_turnFrame hlb
    simp only [turnFrame_turnFrame, neg_neg] at h1
    rwa [← neg_div] at h1
  -- the old circles
  have hclosed : IsClosed (ψ.symm '' closedBall (0 : Space) 120) :=
    ((isCompact_closedBall (0 : Space) 120).image_of_continuousOn (ψ.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset))).isClosed
  have hold : ∀ {c : Circle → M}, Disjoint ψ.source (range c) →
      range c ⊆ {p | h p ≤ 0} ∩ {p | 0 ≤ h p} → (∀ z, h (c z) = 0) ∧
        (∀ z, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (c z) ≠ 0) ∧ (∀ z, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' (c z) ≠ 0) ∧
        ∀ᶠ p in 𝓝ˢ (range c), SignType.sign (h' p) = SignType.sign (h p) ∧ F' p = F p := by
    intro c hc hc0
    have h1 : ∀ z, h (c z) = 0 := fun z => le_antisymm (hc0 ⟨z, rfl⟩).1 (hc0 ⟨z, rfl⟩).2
    have h2 : ∀ᶠ p in 𝓝ˢ (range c), SignType.sign (h' p) = SignType.sign (h p) ∧ F' p = F p := by
      filter_upwards [hclosed.isOpen_compl.mem_nhdsSet.2 (show range c ⊆ _ by
        rintro p hp ⟨y, hy, rfl⟩
        exact disjoint_left.1 hc (ψ.map_target (hb.closedBall_subset
          (closedBall_subset_closedBall (by norm_num) hy))) hp)] with p hp
      exact ⟨hb.sign_eq_sign fun h3 =>
        hp (image_mono (closedBall_subset_closedBall (by norm_num)) h3),
        lastTurnFrame_eq_self (chartAngle_eq_zero hp)⟩
    exact ⟨h1, fun z => hb.regular _ (h1 z), fun z => hb.regular_bent _ (by
      rw [← sign_eq_zero_iff, (h2.self_of_nhdsSet _ ⟨z, rfl⟩).1, h1, sign_zero]), h2⟩
  have ht := hb.bendOval_mem_target (d := 1) (.inl rfl)
  have ht' := hb.bendOval_mem_target (d := -1) (.inr rfl)
  have hc' : IsCombed o F' {p | h' p ≤ 0} {p | 0 ≤ h' p}
      (Fin.cons (fun z => ψ.symm (bendOval 1 z)) α)
      (Fin.cons (fun z => ψ.symm (bendFlip (bendOval (-1) z))) β) h' (Fin.cons (-1 / 2) θl)
      (Fin.cons ϑa ϑl) (Fin.cons ψa ψl) (Fin.cons (-1 / 2) θu) (Fin.cons (fun s => -ϑb s) ϑu)
      (Fin.cons ψb ψu) := by
    refine ⟨hFr', hb.isHeegaardDiagram o hD hα hβ (.inl rfl) (.inr rfl), hb.contMDiff_bent, rfl,
      rfl, fun p hp => ?_, fun i => ?_, fun j => ?_⟩
    · by_contra! h1
      refine hb.regular_bent p hp (ContinuousLinearMap.ext fun v => ?_)
      exact (mfderiv_eq_sum_frameGradient F' h' p v).trans
        (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (h1 i))
    · cases i using Fin.cases with
      | zero => exact ⟨ψ₀, hψ₀, hla⟩
      | succ i =>
        obtain ⟨ψ₂, hψ₂, hi⟩ := hlow i
        obtain ⟨h1, h2, h3, h4⟩ := hold (hα i) (hD.lower_subset i)
        exact ⟨ψ₂, hψ₂,
          isLowerCircle_of_eventually hi h1 hFr hb.contMDiff h2 hb.contMDiff_bent h3 h4⟩
    · cases j using Fin.cases with
      | zero => exact ⟨ψ₁, hψ₁, hlb'⟩
      | succ j =>
        obtain ⟨ψ₂, hψ₂, hj⟩ := hupp j
        obtain ⟨h1, h2, h3, h4⟩ := hold (hβ j) (hD.upper_subset j)
        exact ⟨ψ₂, hψ₂,
          isUpperCircle_of_eventually hj h1 hFr hb.contMDiff h2 hb.contMDiff_bent h3 h4⟩
  -- the new crossing
  have hone : ∀ z w, ψ.symm (bendOval 1 z) = ψ.symm (bendFlip (bendOval (-1) w)) →
      ψ.symm (bendOval 1 z) = ψ.symm (bendOval 1 (Circle.exp (π + 1 * (π / 2)))) := by
    intro z w hzw
    have h1 : bendOval 1 z ∈ range (ovalLoop 1 1) ∩ range (ovalLoop (-1) 2) := by
      refine ⟨(range_bendOval (.inl rfl)).2.1 ▸ mem_range_self z, ?_⟩
      rw [ψ.symm.injOn (ht z).1 (ht' w).2 hzw]
      exact (range_bendOval (d := -1) (.inr rfl)).2.2.1 ▸ mem_range_self w
    rw [inter_ovalLoop, mem_singleton_iff] at h1
    rw [h1, bendOval_crossing (.inl rfl)]
  obtain ⟨hr', c, lower, upper, n, t, hread, hread'⟩ := hr.stabilise (s := π + 1 * (π / 2))
    (u := π + -1 * (π / 2)) (ϑa := ϑa) (ψa := ψa) (ϑb := fun s => -ϑb s) (ψb := ψb)
    (by constructor <;> linarith [Real.pi_pos]) (by constructor <;> linarith [Real.pi_pos])
    (by rw [bendOval_crossing (.inl rfl), bendOval_crossing (.inr rfl), map_zero]) hone
    (fun j z w h1 => disjoint_left.1 (hβ j) (ψ.map_target (ht z).1) ⟨w, h1.symm⟩)
    (fun i z w h1 => disjoint_left.1 (hα i) (ψ.map_target (ht' w).2) ⟨z, h1⟩)
    (by rw [hϑa, hϑb]; norm_num) (by rw [hϑa, hϑb]; norm_num) (by rw [hψa, hψb])
  exact ⟨χ', h0, hF', _, _, _, _, _, _, hc',
    by rwa [pairSign_bend hb hα hβ hF hc hread hF' hc' hread']⟩

/-- **Stabilisation of a framed diagram.** A Heegaard surface is bent in a chart in which the
framing is constant, off the circles of the diagram. A homotopic framing has the same scalar for the
diagram on the bent surface with the two ovals of the bend as new circles. -/
theorem IsLooseElement.stabilise (hz : IsLooseElement P o F h α β χ z)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hball : closedBall 0 128 ⊆ ψ.target)
    (hF : ∀ y ∈ closedBall (0 : Space) 128, ∀ v : VecThree,
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree))
    (hh : ∀ x ∈ ψ.source, SignType.sign (h x) = SignType.sign (flat 1 (-1) (ψ x)))
    (hh' : ∀ x ∈ ψ.source, SignType.sign (h' x) = SignType.sign (height 1 (-1) 0 (ψ x)))
    (hout : ∀ x ∉ ψ.source, SignType.sign (h' x) = SignType.sign (h x))
    (hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h')
    (hreg : ∀ p, h' p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' p ≠ 0)
    (hα : ∀ i, Disjoint ψ.source (range (α i))) (hβ : ∀ j, Disjoint ψ.source (range (β j)))
    (hχ : Disjoint ψ.source (χ '' closedBall 0 1)) :
    ∃ (F' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (a b : Circle → M) (χ' : VecThree → M),
      FramingHomotopic o F F' ∧ range a = ψ.symm '' range (ovalLoop 1 1) ∧
        range b = ψ.symm '' range (ovalLoop (-1) 2) ∧ χ' 0 = χ 0 ∧
        IsLooseElement P o F' h' (Fin.cons a α) (Fin.cons b β) χ' z := by
  obtain ⟨_, _, _, _, _, _, hc, -⟩ := hz.2
  have hb : IsBentSurface h h' ψ := by
    refine ⟨hc.contMDiff, fun p hp h0 => ?_, hsmooth, hreg, hψ, hball, fun y hy => ?_,
      fun y hy => ?_, fun p hp => ?_⟩
    · obtain ⟨i, hi⟩ := hc.regular p hp
      exact hi (by rw [frameGradient, h0]; rfl)
    · rw [hh _ (ψ.map_target (hball hy)), ψ.right_inv (hball hy)]
    · rw [hh' _ (ψ.map_target (hball hy)), ψ.right_inv (hball hy)]
    · by_cases h1 : p ∈ ψ.source
      · have h2 : 64 < ‖ψ p‖ := not_le.1 fun h2 =>
          hp ⟨ψ p, mem_closedBall_zero_iff.2 h2, ψ.left_inv h1⟩
        rw [hh' p h1, hh p h1, height_eq_flat (by linarith)]
      · exact hout p h1
  obtain ⟨χ', h0, h1⟩ := hz.bend hb hF hα hβ hχ
  refine ⟨_, _, _, χ', framingHomotopic_lastTurnFrame hc.isFraming
    (continuous_chartAngle hball continuous_bendAngle), ?_, ?_, h0, h1⟩
  · rw [← (range_bendOval (d := 1) (.inl rfl)).2.1]
    exact range_comp ψ.symm (bendOval 1)
  · rw [← (range_bendOval (d := -1) (.inr rfl)).2.2.1]
    exact range_comp ψ.symm (bendFlip ∘ bendOval (-1))

end FurtherProofs.KuperbergFramed
