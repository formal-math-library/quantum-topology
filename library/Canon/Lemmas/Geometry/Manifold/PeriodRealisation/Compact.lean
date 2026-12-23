/-
Closed forms with prescribed periods on relatively compact open sets.
-/
import Canon.Lemmas.Geometry.Manifold.PeriodRealisation.Periods
import Canon.Lemmas.Geometry.Manifold.PeriodRealisation.Retraction
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Periods on relatively compact open sets

Let `O` be an open set with compact closure in a Hausdorff manifold `M` without boundary and `c` a
real cochain of positive degree on the smooth simplices of `M` that vanishes on boundaries.  Near
the closure `M` is a retract of an open set of a Euclidean space, and finitely many balls there
give a partition of unity on `O` that is good for straight simplices.  So a closed form on `O` has
the value of `c` as its integral over every smooth cycle of `O`: the surjectivity half of de
Rham's theorem.

## Main results

* `Manifold.PeriodRealisation.exists_closedForm_of_isCompact`: the closed form.
-/

open Set CechDeRham Topology Filter
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Manifold.PeriodRealisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ}

/-- Finitely many balls of an open set around a compact set, each with room for the balls that
meet it, and a smooth partition of unity on the compact set subordinate to them. -/
theorem exists_ballPartition {d : ℕ} {L U : Set (EuclideanSpace ℝ (Fin d))} (hL : IsCompact L)
    (hU : IsOpen U) (hLU : L ⊆ U) :
    ∃ (m : ℕ) (p : Fin m → EuclideanSpace ℝ (Fin d)) (ε : Fin m → ℝ)
      (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ a, ContDiff ℝ ∞ (f a)) ∧ (∀ y ∈ L, ∑ a, f a y = 1) ∧
      (∀ a, tsupport (f a) ⊆ Metric.ball (p a) (ε a)) ∧ ∀ a, Metric.ball (p a) (8 * ε a) ⊆ U := by
  classical
  have hball : ∀ y ∈ L, ∃ e > 0, Metric.ball y (8 * e) ⊆ U := fun y hy => by
    obtain ⟨e, he, heU⟩ := Metric.isOpen_iff.1 hU y (hLU hy)
    exact ⟨e / 8, by positivity, by rwa [mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0)]⟩
  choose e he heU using hball
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover
    (fun y : L => Metric.ball (y : EuclideanSpace ℝ (Fin d)) (e y y.2))
    (fun _ => Metric.isOpen_ball) fun y hy =>
      mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (he y hy)⟩
  let q : Fin t.card → L := fun a => (t.equivFin.symm a).1
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) hL.isClosed
    (fun a => Metric.ball (q a : EuclideanSpace ℝ (Fin d)) (e _ (q a).2))
    (fun _ => Metric.isOpen_ball) fun y hy => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, by simpa [q] using hyz⟩
  refine ⟨t.card, fun a => q a, fun a => e _ (q a).2, fun a => f a,
    fun a => contMDiff_iff_contDiff.1 (f a).contMDiff, fun y hy => ?_, hf, fun a => heU _ (q a).2⟩
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one hy

/-- **A cochain that vanishes on boundaries has the periods of a closed form on every open set
with compact closure.** -/
theorem exists_closedForm_of_isCompact (O : TopologicalSpace.Opens M)
    (hO : IsCompact (closure (O : Set M))) (c : (SmoothSimplex I M (n + 1) →₀ ℤ) →+ ℝ)
    (hc : ∀ B, c (chainBoundary (n + 1) B) = 0) :
    ∃ η : (x : O) → TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] ℝ, IsSmoothForm I η ∧
      extDeriv I η = 0 ∧ ∀ z : SmoothSimplex I O (n + 1) →₀ ℤ, chainBoundary n z = 0 →
        chainIntegral I η z = c (pushChain (J := I) contMDiff_subtype_val (n + 1) z) := by
  classical
  rcases isEmpty_or_nonempty O with hemp | hne
  · refine ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, funext fun x => isEmptyElim x,
      fun z _ => ?_⟩
    have : IsEmpty (SmoothSimplex I O (n + 1)) :=
      ⟨fun σ => isEmptyElim (σ.1 (stdSimplex.vertex 0))⟩
    rw [Subsingleton.elim z 0, map_zero, map_zero, map_zero]
  obtain ⟨x₀⟩ := hne
  have : Nonempty M := ⟨x₀⟩
  obtain ⟨d, ι, U, r, W, hι, hU, hr, -, hOW, hrι⟩ :=
    exists_smooth_retraction_near_isCompact (I := I) hO
  have hsub : ∀ x : O, ι x ∈ U ∧ r (ι x) = (x : M) := fun x => hrι _ (hOW (subset_closure x.2))
  set U₀ := U ∩ r ⁻¹' (O : Set M)
  have hU₀ : IsOpen U₀ := hr.continuousOn.isOpen_inter_preimage hU O.isOpen
  set r₀ : EuclideanSpace ℝ (Fin d) → O := fun w => if h : r w ∈ O then ⟨r w, h⟩ else x₀
  have hr₀v : ∀ w ∈ U₀, r w = (r₀ w : M) := fun w hw => by
    simp only [r₀, dif_pos (show r w ∈ O from hw.2)]
  have hr₀ : ContMDiffOn (𝓡 d) I ∞ r₀ U₀ := fun w hw =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
      (((hr w hw.1).mono inter_subset_left).congr (fun z hz => (hr₀v z hz).symm) (hr₀v w hw).symm)
  obtain ⟨m, p, ε, f, hf, hsum, hsupp, hball⟩ := exists_ballPartition
    (hO.image hι.continuous) hU (by rintro _ ⟨x, hx, rfl⟩; exact (hrι x (hOW hx)).1)
  have hι₀ : ContMDiff I (𝓡 d) ∞ (ι ∘ (Subtype.val : O → M)) := hι.comp contMDiff_subtype_val
  have hρ : IsPartition I fun a => f a ∘ ι ∘ (Subtype.val : O → M) :=
    ⟨fun a => (hf a).contMDiff.comp hι₀, fun x => hsum _ ⟨x, subset_closure x.2, rfl⟩⟩
  refine exists_closedForm_of_partition (J := I) (U₀ := U₀) (r₀ := r₀) (p := p)
    contMDiff_subtype_val hι₀ hU₀ hr₀ (fun x => ?_) hU hr hr₀v hρ (fun x => ?_) c hc
  · have h : (r₀ (ι x) : M) = x := by
      rw [← hr₀v _ ⟨(hsub x).1, by simp [(hsub x).2]⟩, (hsub x).2]
    exact Subtype.ext h
  set y := ι (x : M)
  have hy0 : y ∈ U₀ := ⟨(hsub x).1, by simp [y, (hsub x).2]⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a, y ∈ tsupport (f a) := by
    by_contra h
    push Not at h
    have h1 := hsum y ⟨x, subset_closure x.2, rfl⟩
    rw [Finset.sum_eq_zero fun a _ => image_eq_zero_of_notMem_tsupport (h a)] at h1
    exact zero_ne_one h1
  obtain ⟨a₁, ha₁, hmax⟩ := (Finset.univ.filter fun a => y ∈ tsupport (f a)).exists_max_image ε
    ⟨a₀, by simp [ha₀]⟩
  have ha₁' : dist y (p a₁) < ε a₁ := hsupp a₁ (Finset.mem_filter.1 ha₁).2
  have hpos : 0 < ε a₁ := dist_nonneg.trans_lt ha₁'
  have hcont : ContinuousAt (ι ∘ r) y :=
    hι.continuous.continuousAt.comp ((hr.continuousOn.continuousAt (hU.mem_nhds (hsub x).1)))
  have hev : ∀ᶠ w in 𝓝 y, w ∈ U₀ ∧ dist w y < ε a₁ ∧
      ∀ a, ι (r w) ∈ tsupport (f a) → y ∈ tsupport (f a) := by
    refine (hU₀.eventually_mem hy0).and (Filter.Eventually.and (Metric.ball_mem_nhds y hpos)
      (eventually_all.2 fun a => ?_))
    by_cases ha : y ∈ tsupport (f a)
    · exact Eventually.of_forall fun _ _ => ha
    · have hy' : (ι ∘ r) y ∈ (tsupport (f a))ᶜ := by simpa [y, (hsub x).2] using ha
      exact (hcont.eventually_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hy')).mono
        fun w hw h => absurd h hw
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨Metric.ball y δ, Metric.ball (p a₁) (4 * ε a₁), Metric.ball_mem_nhds y hδ,
    convex_ball _ _, fun w hw => (hδP w hw).1, fun w hw => Metric.mem_ball.2 ?_, convex_ball _ _,
    (Metric.ball_subset_ball (by linarith)).trans (hball a₁), fun w hw a ha => ?_⟩
  · linarith [dist_triangle w y (p a₁), (hδP w hw).2.1]
  · obtain ⟨hw0, -, hwa⟩ := hδP w hw
    have h1 : ι (r₀ w : M) ∈ tsupport (f a) :=
      tsupport_comp_subset_preimage _ hι₀.continuous ha
    rw [← hr₀v w hw0] at h1
    have h2 : y ∈ tsupport (f a) := hwa a h1
    have h3 := hmax a (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
    have h4 : dist y (p a) < ε a := hsupp a h2
    rw [Metric.mem_ball]
    linarith [dist_triangle_left (p a) (p a₁) y]

end Manifold.PeriodRealisation
