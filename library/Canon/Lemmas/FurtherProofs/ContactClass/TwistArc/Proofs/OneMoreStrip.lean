/-
A strip is added to a system of strips in a page.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.ArcBasis
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Thin

/-!
# One more strip

A strip in a page that misses the middle lines of a system of strips is added to the system after
the others are made thin.

## Main results

* `FurtherProofs.ContactClass.exists_isStripSystem_cons`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact

/-- A strip whose middle line misses a closed set misses it after it is made thin. -/
theorem exists_thin_notMem {X : Type*} [TopologicalSpace X] {F : ℝ × ℝ → X}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ Icc (-1) 1)) {K : Set X} (hK : IsClosed K)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, F (s, 0) ∉ K) :
    ∃ μ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1, |u| ≤ μ → F (s, u) ∉ K := by
  have hb : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have h1 : IsCompact (Prod.snd '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∩ F ⁻¹' K)) :=
    (hb.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hb.isClosed hK)
      inter_subset_left).image continuous_snd
  obtain ⟨μ, hμ, h2⟩ := Metric.isOpen_iff.1 h1.isClosed.isOpen_compl 0 (by
    rintro ⟨⟨s, u⟩, ⟨⟨hs, -⟩, hsK⟩, hu⟩
    obtain rfl : u = 0 := hu
    exact h s hs hsK)
  refine ⟨μ / 2, by positivity, fun s hs u hu hu' hK' => h2 (?_ : u ∈ Metric.ball (0 : ℝ) μ)
    ⟨(s, u), ⟨⟨hs, hu⟩, hK'⟩, rfl⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **One more strip.**  A strip that misses the middle lines of a system of strips is added to the
system after the others are made thin. -/
theorem exists_isStripSystem_cons [T2Space M] {k : ℕ} {F : Fin k → ℝ × ℝ → M} {δ δ₀ : ℝ}
    (hF : IsStripSystem π T δ F) {F₀ : ℝ × ℝ → M} (hF₀ : IsStripSystem π T δ₀ fun _ : Unit => F₀)
    (h : ∀ i, Disjoint (F i '' (Icc 0 1 ×ˢ {0})) (F₀ '' (Icc 0 1 ×ˢ Icc (-1) 1))) :
    ∃ δ' μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ IsStripSystem π T δ'
      (Fin.cons F₀ fun i p => F i (p.1, μ * p.2) : Fin (k + 1) → ℝ × ℝ → M) := by
  have hK : IsClosed (F₀ '' (Icc 0 1 ×ˢ Icc (-1) 1)) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hF₀.continuousOn ())).isClosed
  choose m hm hmK using fun i => exists_thin_notMem (hF.continuousOn i) hK fun s hs hs' =>
    disjoint_left.1 (h i) ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩ hs'
  obtain ⟨μ, hμ, hμ1, hμm⟩ := exists_pos_le_forall hm one_pos
  have hμI : ∀ u ∈ Icc (-1 : ℝ) 1, μ * u ∈ Icc (-1 : ℝ) 1 ∧ |μ * u| ≤ μ := fun u hu => by
    have h1 : |μ * u| ≤ μ := by
      rw [abs_mul, abs_of_pos hμ]
      nlinarith [abs_le.2 hu]
    exact ⟨abs_le.1 (h1.trans hμ1), h1⟩
  have h0 : ∀ i, Disjoint (F₀ '' (Icc 0 1 ×ˢ Icc (-1) 1))
      ((fun p => F i (p.1, μ * p.2)) '' (Icc 0 1 ×ˢ Icc (-1) 1)) := fun i => by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨p, hp, rfl⟩
    exact hmK i _ hp.1 _ (hμI _ hp.2).1 ((hμI _ hp.2).2.trans (hμm i)) hx
  have hsub : ∀ i, (fun p => F i (p.1, μ * p.2)) '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆
      F i '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun i => by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1, μ * p.2), ⟨hp.1, (hμI _ hp.2).1⟩, rfl⟩
  have hδ : 0 < min δ δ₀ := lt_min hF.pos hF₀.pos
  have h1 : ∀ i, IsStripSystem π T (min δ δ₀) fun _ : Unit =>
      (Fin.cons F₀ fun i p => F i (p.1, μ * p.2) : Fin (k + 1) → ℝ × ℝ → M) i := by
    refine Fin.cases ?_ fun i => hF.thin i hδ (min_le_left _ _) hμ hμ1
    have h2 := hF₀.thin () hδ (min_le_right _ _) one_pos le_rfl
    simp only [one_mul] at h2
    exact h2
  refine ⟨min δ δ₀, μ, hμ, hμ1, hδ, (min_le_left _ _).trans hF.le_quarter,
    fun i => (h1 i).continuousOn (), fun i => (h1 i).injOn (), fun i l hil => ?_,
    fun i => (h1 i).mem_page (), fun i => (h1 i).contMDiffOn (),
    fun i => (h1 i).mfderiv_injective (), fun i => (h1 i).exists_end_one (),
    fun i => (h1 i).exists_end_zero ()⟩
  induction i using Fin.cases with
  | zero =>
    induction l using Fin.cases with
    | zero => exact absurd rfl hil
    | succ l => exact h0 l
  | succ i =>
    induction l using Fin.cases with
    | zero => exact (h0 i).symm
    | succ l => exact (hF.disjoint fun h => hil (congrArg Fin.succ h)).mono (hsub i) (hsub l)

end FurtherProofs.ContactClass
