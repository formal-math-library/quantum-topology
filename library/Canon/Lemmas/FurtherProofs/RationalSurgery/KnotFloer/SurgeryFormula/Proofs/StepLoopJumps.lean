/-
The jumps of the domains of two steps on their curves.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepJumps

/-!
# The two jumps of a domain of two steps

The strands of two steps do not meet on the core of the meridian, which crosses `q` of each in a
turn, all in one direction.  A domain of the two families returns to its value after the turn, so
if it jumps by one number on each of the two curves the two numbers cancel.

## Main results

* `KnotFloer.SurgeryFormula.IsBandStrands.exists_window`: the strands in a turn.
* `KnotFloer.SurgeryFormula.IsStepSystem.jumps_add_eq_zero`: the jumps cancel.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Manifold3.TunnelFilling
  FloerAnalysis FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The strands in a turn that begins off all of them are `q` consecutive ones. -/
theorem IsBandStrands.exists_window {q : ℕ} {N : ℤ} {ε b : ℝ} {L : ℤ → ℝ → ℝ}
    (hL : IsBandStrands q N ε b L) {θ x : ℝ} (hx : ∀ j, x ≠ L j θ) :
    ∃ k : ℤ, ∀ j, L j θ ∈ Ioo x (x + 2 * π) ↔ j ∈ Ico k (k + q) := by
  have hm : StrictMono fun j => L j θ := hL.strictMono θ
  have hπ := Real.two_pi_pos
  have hzero : ∀ l : ℤ, L (l * q) θ = L 0 θ + l * (2 * π) := fun l => by
    simpa using hL.add_mul 0 l θ
  obtain ⟨l, h1, h2⟩ : ∃ l : ℤ, L 0 θ + l * (2 * π) ≤ x ∧ x < L 0 θ + (l + 1) * (2 * π) := by
    refine ⟨⌊(x - L 0 θ) / (2 * π)⌋, ?_, ?_⟩
    · linarith [(le_div_iff₀ hπ).1 (Int.floor_le ((x - L 0 θ) / (2 * π)))]
    · linarith [(div_lt_iff₀ hπ).1 (Int.lt_floor_add_one ((x - L 0 θ) / (2 * π)))]
  obtain ⟨k, hk, hmin⟩ := Int.exists_least_of_bdd (P := fun j => x < L j θ)
    ⟨l * q, fun j hj => le_of_lt (hm.lt_iff_lt.1
      (show L (l * q) θ < L j θ by rw [hzero]; linarith))⟩
    ⟨(l + 1) * q, by rw [hzero]; push_cast; exact h2⟩
  have hiff : ∀ j, x < L j θ ↔ k ≤ j := fun j =>
    ⟨hmin j, fun h => hk.trans_le (hm.monotone h)⟩
  refine ⟨k, fun j => ?_⟩
  have hup : x + 2 * π ≤ L j θ ↔ k + q ≤ j := by
    rw [show j = j - q + q by ring, hL.add_q, add_le_add_iff_right, (hx (j - q)).le_iff_lt, hiff]
    omega
  rw [mem_Ioo, mem_Ico, hiff, ← not_le, hup, not_le]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {q : ℕ} {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S}
  {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

/-- **The jumps cancel**: a domain of the families of two steps with one jump on each of the two
curves at the meridian has opposite jumps. -/
theorem IsStepSystem.jumps_add_eq_zero [Nonempty S]
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
    {x y : SymmetricProductSpace S (t + 1)}
    {c : WhitneyClass (torus (range ∘ waveFamily F v' γ')) (torus (range ∘ waveFamily F v γ)) x y}
    {g : S → ℤ} (hg : IsDomain (range ∘ waveFamily F v' γ') (range ∘ waveFamily F v γ) c g)
    {ma mb : ℤ}
    (hja : ∀ θ, (∀ j, waveFamily F v' γ' F.μ (Circle.exp θ) ∉ range (waveFamily F v γ j)) →
      HasJump g (waveFamily F v' γ' F.μ) θ ma)
    (hjb : ∀ θ, (∀ j, waveFamily F v γ F.μ (Circle.exp θ) ∉ range (waveFamily F v' γ' j)) →
      HasJump g (waveFamily F v γ F.μ) θ mb) : ma + mb = 0 := by
  classical
  have hA : IsCurveFamily (waveFamily F v' γ') := D.isMovePair.isCurveFamily
  have hB : IsCurveFamily (waveFamily F v γ) := D.isMovePair.isCurveFamily'
  have hconst := eq_of_domain_component hA hB hg
  have hclA : IsClosed (circleSet (waveFamily F v' γ')) := DomainBoundary.isClosed_curves hA
  have hclB : IsClosed (circleSet (waveFamily F v γ)) := DomainBoundary.isClosed_curves hB
  have hne : ∀ i j, L' j 0 ≠ L i 0 := fun i j =>
    D.strands_ne (fun h => (D.zone 0 h).1 rfl) i j
  obtain ⟨x₀, hx₀⟩ := (((countable_range fun j => L' j 0).union
    (countable_range fun j => L j 0)).dense_compl ℝ).nonempty
  rw [mem_compl_iff, mem_union, not_or] at hx₀
  obtain ⟨k', hk'⟩ := D.upper.strands.exists_window (θ := 0) fun j e => hx₀.1 ⟨j, e.symm⟩
  obtain ⟨k, hk⟩ := D.lower.strands.exists_window (θ := 0) fun j e => hx₀.2 ⟨j, e.symm⟩
  set e : Fin q ⊕ Fin q → ℝ :=
    Sum.elim (fun i => L' (k' + (i : ℕ)) 0) fun i => L (k + (i : ℕ)) 0 with he
  have hinj : Injective e := by
    rintro (i | i) (i' | i') h <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h
    · have := (D.upper.strands.strictMono 0).injective h
      exact congrArg Sum.inl (Fin.ext (by omega))
    · exact absurd h (hne _ _)
    · exact absurd h.symm (hne _ _)
    · have := (D.lower.strands.strictMono 0).injective h
      exact congrArg Sum.inr (Fin.ext (by omega))
  set f : ℝ → ℤ := fun s => g (F.band F.μ (s, 0)) with hf
  set J : ℝ → ℤ := Function.extend e (Sum.elim (fun _ => ma) fun _ => mb) 0
  have hJe : ∀ z, J (e z) = Sum.elim (fun _ => ma) (fun _ => mb) z :=
    fun z => hinj.extend_apply _ _ z
  -- near a strand the two families are its curve
  have hloc : ∀ {A B : Fin (t + 1) → Circle → S} {g₀ : Circle → S} {p : S}, IsCurveFamily A →
      A F.μ = g₀ → IsClosed (circleSet B) → p ∈ range g₀ → p ∉ circleSet B →
      ∀ᶠ z in 𝓝 p, z ∈ circleSet A ∪ circleSet B → z ∈ range g₀ := by
    intro A B g₀ p hfam hμ hcl hp hpB
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨V, hV, hpV, hVc⟩ := exists_isOpen_arc hfam F.μ s (A := univ) univ_mem
    rw [hμ] at hpV
    filter_upwards [hV.mem_nhds hpV, hcl.isOpen_compl.mem_nhds hpB] with z hzV hzc hz
    obtain ⟨j, w, rfl⟩ := mem_iUnion.1 (hz.resolve_right hzc)
    obtain rfl := (hVc j w hzV).1
    exact ⟨w, (congrFun hμ w).symm⟩
  have h0 : |(0 : ℝ)| ≤ 3 / 4 := by norm_num
  have h0' : |(0 : ℝ)| < 3 / 4 := by norm_num
  have key := sub_eq_sum_jumps (f := f) (J := J) (Finset.univ.image e) (A := x₀)
    (B := x₀ + 2 * π) (by linarith [Real.pi_pos]) ?_ ?_ ?_
  · rw [show f (x₀ + 2 * π) = f x₀ from congrArg g ((F.isBand F.μ).periodic x₀ 0), sub_self,
      Finset.sum_image fun _ _ _ _ h => hinj h, Fintype.sum_sum_type] at key
    simp only [hJe, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_add] at key
    exact (mul_eq_zero.1 key.symm).resolve_left (by exact_mod_cast D.upper.strands.pos.ne')
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i | i, rfl⟩
    exacts [(hk' _).2 ⟨by omega, by omega⟩, (hk _).2 ⟨by omega, by omega⟩]
  · intro u w hu huw hw hfree
    refine (Plus.eq_of_isPreconnected hconst
      ((isPreconnected_Icc (a := u) (b := w)).image (fun s => F.band F.μ (s, 0))
        (((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)) ?_
      ⟨u, left_mem_Icc.2 huw, rfl⟩ ⟨w, right_mem_Icc.2 huw, rfl⟩).symm
    -- a strand on the segment is one of the window
    have hwin : ∀ {M : ℤ → ℝ → ℝ} {b₁ : ℝ} {l : ℤ}, IsBandStrands q N ε b₁ M →
        x₀ ∉ range (fun j => M j 0) →
        (∀ j, M j 0 ∈ Ioo x₀ (x₀ + 2 * π) ↔ j ∈ Ico l (l + q)) →
        ∀ j, M j 0 ∈ Icc u w → ∃ i : Fin q, M j 0 = M (l + (i : ℕ)) 0 := by
      intro M b₁ l hM hoff hl j hj
      obtain ⟨h1, h2⟩ := (hl j).1 ⟨(hu.trans hj.1).lt_of_ne fun h => hoff ⟨j, h.symm⟩,
        (hj.2.trans hw).lt_of_ne fun h => hoff ⟨j - q, by
          have := hM.add_q (j - q) 0
          rw [sub_add_cancel] at this
          show M (j - q) 0 = x₀
          linarith⟩⟩
      exact ⟨⟨(j - l).toNat, by omega⟩, by
        rw [show l + ((j - l).toNat : ℤ) = j by omega]⟩
    rintro _ ⟨s, hs, rfl⟩ hm
    rcases hm with hm | hm
    · obtain ⟨j, rfl⟩ : ∃ j, s = L' j 0 := by
        by_contra! hc
        exact D.upper.band_notMem_wave D.waves.small' h0 hc hm
      obtain ⟨i, hi⟩ := hwin D.upper.strands hx₀.1 hk' j hs
      exact hfree (e (.inl i)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (by simpa [he, ← hi] using hs)
    · obtain ⟨j, rfl⟩ : ∃ j, s = L j 0 := by
        by_contra! hc
        exact D.lower.band_notMem_wave D.waves.small h0 hc hm
      obtain ⟨i, hi⟩ := hwin D.lower.strands hx₀.2 hk j hs
      exact hfree (e (.inr i)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (by simpa [he, ← hi] using hs)
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i | i, rfl⟩ <;> rw [hJe] <;> simp only [he, Sum.elim_inl, Sum.elim_inr]
    · have hoff := D.lower.band_notMem_wave D.waves.small h0 fun j => hne j (k' + (i : ℕ))
      have hpt := D.upper.apply_strandParam (k' + (i : ℕ)) h0
      have hn := hja ((a₀ + strandWindow q N (k' + (i : ℕ)) * (2 * π) - δ₀ * 0) / q) fun j h =>
        hoff (mem_iUnion.2 ⟨j, by rw [waveFamily_self] at h; exact hpt ▸ h⟩)
      rw [waveFamily_self] at hn
      exact D.upper.eventually_sub_eq hA (waveFamily_self v' γ') (hclA.union hclB) hconst h0' hn
        (hloc hA (waveFamily_self v' γ') hclB ⟨_, hpt⟩ hoff)
    · have hoff := D.upper.band_notMem_wave D.waves.small' h0
        fun j => (hne (k + (i : ℕ)) j).symm
      have hpt := D.lower.apply_strandParam (k + (i : ℕ)) h0
      have hn := hjb ((a₀ + strandWindow q N (k + (i : ℕ)) * (2 * π) - δ₀ * 0) / q) fun j h =>
        hoff (mem_iUnion.2 ⟨j, by rw [waveFamily_self] at h; exact hpt ▸ h⟩)
      rw [waveFamily_self] at hn
      refine D.lower.eventually_sub_eq hB (waveFamily_self v γ) (hclA.union hclB) hconst h0' hn ?_
      filter_upwards [hloc hB (waveFamily_self v γ) hclA ⟨_, hpt⟩ hoff] with z hz hz'
      exact hz hz'.symm

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
