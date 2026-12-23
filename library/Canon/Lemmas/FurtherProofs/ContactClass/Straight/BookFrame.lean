/-
Frames followed by the contact diagrams of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.ContactBook
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.SingleMiddle
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Relation

/-!
# Frames for the contact diagrams of an open book

On the Heegaard surface of a contact diagram, the circles of other contact diagrams of the open book
follow a frame in the closed page freely, and the distinguished generator is the only one with a
point in each window.

## Main definitions

* `FurtherProofs.ContactClass.IsFramed D Z Ψ D' x`: the circles of `D'` follow a frame on the
  surface of `D`, and only the generator `x` of `D'` has a point in each window.

## Main results

* `FurtherProofs.ContactClass.IsContactBook.isFramed`: circles that follow a frame in the page.
-/

open Set Function Filter Topology Metric FarFloer.Contact FloerAnalysis FloerAnalysis.Contact
  HeegaardFloer
open Complex (I)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A lengthwise and a crosswise flat graph cross in the square of the window. -/
theorem IsGraphOn.exists_mem_square {S : Type*} [TopologicalSpace S]
    {Ψ : OpenPartialHomeomorph S ℂ} {r₁ r₂ : ℝ} {A B : Set S} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsGraphOn Ψ 1 r₁ A g₁) (h₂ : IsGraphOn Ψ I r₂ B g₂) (hr₁ : 1 / 2 < r₁)
    (hr₂ : 1 / 2 < r₂) : ∃ p ∈ square Ψ, p ∈ A ∧ p ∈ B := by
  have hsub : ∀ {r : ℝ}, 1 / 2 < r → Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ Icc (-r) r := fun hr =>
    Icc_subset_Icc (neg_le_neg (le_trans (by norm_num) hr.le)) (le_trans (by norm_num) hr.le)
  have hg : ∀ x ∈ Icc (-(1 / 4) : ℝ) (1 / 4), g₁ x ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := fun x hx =>
    abs_le.1 (h₁.abs_lt x (hsub hr₁ hx)).le
  have hc : ContinuousOn (fun x => x + g₂ (g₁ x)) (Icc (-(1 / 4) : ℝ) (1 / 4)) := fun x hx =>
    (continuousAt_id.add ((h₂.contDiffAt _ (hsub hr₂ (hg x hx))).continuousAt.comp
      (h₁.contDiffAt x (hsub hr₁ hx)).continuousAt)).continuousWithinAt
  have hlt : ∀ x ∈ Icc (-(1 / 4) : ℝ) (1 / 4), |g₂ (g₁ x)| < 1 / 4 := fun x hx =>
    h₂.abs_lt _ (hsub hr₂ (hg x hx))
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by norm_num) hc (show (0 : ℝ) ∈ Icc _ _ from
    ⟨by linarith [(_root_.abs_lt.1 (hlt (-(1 / 4)) (by norm_num))).2],
      neg_le_iff_add_nonneg'.1 (_root_.abs_lt.1 (hlt (1 / 4) (by norm_num))).1.le⟩)
  refine ⟨Ψ.symm (1 * (x + g₁ x * I)), ⟨_, ⟨?_, ?_⟩, rfl⟩,
    (h₁.mem_iff x (hsub hr₁ hx) _ (hsub hr₁ (hg x hx))).2 rfl, ?_⟩
  · have := abs_le.2 hx
    simpa using this.trans (by norm_num)
  · have := abs_le.2 (hg x hx)
    simpa using this.trans (by norm_num)
  · have h3 : (1 : ℂ) * (x + g₁ x * I) = I * ((g₁ x : ℝ) + (g₂ (g₁ x) : ℝ) * I) := by
      have h4 : (x : ℂ) = -(g₂ (g₁ x) : ℝ) := by exact_mod_cast eq_neg_of_add_eq_zero_left hx0
      rw [h4]
      linear_combination -(g₂ (g₁ x) : ℂ) * Complex.I_sq
    rw [h3]
    have h5 := hlt x hx
    exact (h₂.mem_iff _ (hsub hr₂ (hg x hx)) _ (hsub hr₂ (abs_le.1 h5.le))).2 rfl

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {κ : Type*}

/-- On the surface of the diagram `D` the circles of the diagram `D'` follow a frame freely, and `x`
is the only generator of `D'` with a point in each window. -/
structure IsFramed (D : AnalyticDiagram o) (Z : Set D.Surface)
    (Ψ : κ → OpenPartialHomeomorph D.Surface ℂ) (D' : AnalyticDiagram o) (x : D'.Generator) :
    Prop where
  lower : FollowsFreely Z Ψ 1 (range fun i => D.inclusion ⁻¹' range (D'.inclusion ∘ D'.lower i))
  upper : FollowsFreely Z Ψ I (range fun i => D.inclusion ⁻¹' range (D'.inclusion ∘ D'.upper i))
  meeting_eq : meeting D' (fun j => D.inclusion '' square (Ψ j)) = {x}

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {H H' : ℝ → M ≃ₜ M}
  {D D' : AnalyticDiagram (-o)} {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M}
  {F' : Fin (D'.genus + 1 - 1) → ℝ × ℝ → M}

namespace IsContactBook

/-- The circles cross on the page only in the middles of the strips. -/
theorem exists_eq_middle (h : IsContactBook L π H D F) {q : D.Surface}
    (hq : D.inclusion q ∈ openPage L π) (hl : q ∈ ⋃ i, range (D.lower i))
    (hu : q ∈ ⋃ i, range (D.upper i)) : ∃ i, stripMap D.inclusion (F i) (1 / 2) = q := by
  obtain ⟨hP, -⟩ := h.isPage
  obtain ⟨i, hi⟩ := mem_iUnion.1 hl
  obtain ⟨k, hk⟩ := mem_iUnion.1 hu
  obtain ⟨⟨w, ⟨hw, hwl⟩, rfl⟩, -⟩ := (hP.lower i (mem_univ i)).le ⟨hi, hq⟩
  obtain ⟨⟨v, ⟨hv, hvu⟩, he⟩, -⟩ := (hP.upper k (mem_univ k)).le ⟨hk, hq⟩
  obtain rfl : k = i := hP.disjoint.elim_set (mem_univ k) (mem_univ i) _ ⟨v, hv, rfl⟩
    ⟨w, hw, he.symm⟩
  obtain rfl := hP.injOn k (mem_univ k) hv hw he
  refine ⟨k, congrArg _ (Complex.ext ?_ ?_)⟩
  · rw [hvu] at hwl
    norm_num
    linarith
  · rw [hvu]
    norm_num

/-- **Frames for contact diagrams.** -/
theorem isFramed (h : IsContactBook L π H D F) (h' : IsContactBook L π H' D' F') {Z : Set D.Surface}
    {Ψ : κ → OpenPartialHomeomorph D.Surface ℂ} (hΨ : ∀ j, IsWindow (Ψ j))
    (hΨP : ∀ j, (Ψ j).source ⊆ D.inclusion ⁻¹' openPage L π)
    (hZ : Z ⊆ (D.inclusion ⁻¹' openPage L (-π))ᶜ)
    (hZe : (Z ∩ closure (D.inclusion ⁻¹' openPage L (-π))).Nonempty)
    (hlow : Follows Z Ψ 1 (⋃ i, D.inclusion ⁻¹' range (D'.inclusion ∘ D'.lower i)))
    (hup : Follows Z Ψ I (⋃ i, D.inclusion ⁻¹' range (D'.inclusion ∘ D'.upper i)))
    (e : Fin (D'.genus + 1 - 1) ≃ κ)
    (hsep : ∀ i k, D'.inclusion (stripMap D'.inclusion (F' k) (1 / 2)) ∈
      D.inclusion '' (Ψ (e i)).source → k = i) {x : D'.Generator}
    (hx : SymmetricProductSpace.mk (fun i => stripMap D'.inclusion (F' i) (1 / 2)) = x.1) :
    IsFramed D Z Ψ D' x := by
  obtain ⟨hl, hu⟩ := h.leavesRoom h' hΨ hΨP hZ hZe
  refine ⟨⟨by rwa [sUnion_range], _, hl⟩, ⟨by rwa [sUnion_range], _, hu⟩, ?_⟩
  have he := D'.isDiagram.complexStructure.isEmbedding.injective
  set p := fun i => stripMap D'.inclusion (F' i) (1 / 2) with hp
  have hsq : ∀ j, D.inclusion '' square (Ψ j) ⊆ D.inclusion '' (Ψ j).source := fun j => by
    refine image_mono ?_
    rintro _ ⟨w, hw, rfl⟩
    refine (Ψ j).map_target ?_
    rw [(hΨ j).target_eq, mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply]
    have h1 := abs_le.1 hw.1
    have h2 := abs_le.1 hw.2
    nlinarith
  have huniq : ∀ i, ∀ q ∈ ⋃ k, range (D'.lower k), q ∈ ⋃ k, range (D'.upper k) →
      D'.inclusion q ∈ D.inclusion '' square (Ψ (e i)) → q = p i := fun i q h1 h2 h3 => by
    obtain ⟨s, hs, hsq'⟩ := hsq _ h3
    obtain ⟨k, rfl⟩ := h'.exists_eq_middle (hsq' ▸ hΨP _ hs) h1 h2
    obtain rfl := hsep i k (hsq _ h3)
    rfl
  have hpW : ∀ i, D'.inclusion (p i) ∈ D.inclusion '' square (Ψ (e i)) := fun i => by
    obtain ⟨r₁, g₁, hr₁, -, hg₁⟩ := hlow.exists_isGraphOn (e i)
    obtain ⟨r₂, g₂, hr₂, -, hg₂⟩ := hup.exists_isGraphOn (e i)
    obtain ⟨s, hs, hs1, hs2⟩ := hg₁.exists_mem_square hg₂ hr₁ hr₂
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 hs1
    obtain ⟨l, v, hv⟩ := mem_iUnion.1 hs2
    have h1 : D'.inclusion (D'.lower k u) ∈ D.inclusion '' square (Ψ (e i)) := ⟨s, hs, hu.symm⟩
    rw [← huniq i _ (mem_iUnion.2 ⟨k, mem_range_self u⟩)
      (mem_iUnion.2 ⟨l, v, he (hv.trans hu.symm)⟩) h1]
    exact h1
  have hpc : ∀ i, p i ∈ range (D'.lower i) ∩ range (D'.upper i) := fun i => by
    obtain ⟨hP, -⟩ := h'.isPage
    have h1 : (1 / 2 : ℂ) ∈ closedStrip := by norm_num [closedStrip]
    have h2 := (hP.mem_iff i (mem_univ i) _ h1).2 (by norm_num)
    exact ⟨((hP.lower i (mem_univ i)).ge ⟨⟨_, ⟨h1, by norm_num⟩, rfl⟩, h2⟩).1,
      ((hP.upper i (mem_univ i)).ge ⟨⟨_, ⟨h1, by norm_num⟩, rfl⟩, h2⟩).1⟩
  ext y
  rw [mem_singleton_iff]
  constructor
  · refine fun hy => eq_of_points hx hpc (J := univ) (by simp) (by simp) fun i _ => ?_
    obtain ⟨q, hq, hqW⟩ := hy (e i)
    rwa [← huniq i q ?_ ?_ hqW]
    · obtain ⟨r, hr, hry⟩ := y.2.1
      rw [← hry, SymmetricProductSpace.mem_points_mk] at hq
      obtain ⟨k, rfl⟩ := hq
      exact mem_iUnion.2 ⟨k, hr k⟩
    · obtain ⟨r, hr, hry⟩ := y.2.2
      rw [← hry, SymmetricProductSpace.mem_points_mk] at hq
      obtain ⟨k, rfl⟩ := hq
      exact mem_iUnion.2 ⟨k, hr k⟩
  · rintro rfl j
    refine ⟨p (e.symm j), ?_, by simpa using hpW (e.symm j)⟩
    rw [← hx, SymmetricProductSpace.mem_points_mk]
    exact ⟨_, rfl⟩

end IsContactBook

end FurtherProofs.ContactClass
