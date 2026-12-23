/-
Triangles avoiding the test points keep their points in a confining open set.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleBlock
import Canon.Lemmas.FloerAnalysis.HS.AvoidDense
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.OpenCount

/-!
# Confined triangles

A holomorphic triangle that avoids the test points of a confining open set `O` has all its points
in `O`.  A point off the curves near a point outside `O` is avoided by the positivity of the
multiplicities, the structures being standard along the triangle near it; a point on a curve near
such a point would, by the minimum modulus, be a point of the triangle at every parameter, also on
the arc of the family it misses.

## Main results

* `FloerTheory.BorderedUniqueness.IsConfining.mem_of_triangle`: the points lie in the open set.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The complement of the circles of three families is dense. -/
theorem dense_compl_iUnion_curves {d : ℕ} {a b c : Fin d → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hc : CurveFamily.IsCurveFamily c) :
    Dense (⋃ j, (range ∘ a) j ∪ (range ∘ b) j ∪ (range ∘ c) j)ᶜ := by
  have hcl : ∀ {a : Fin d → Circle → S}, CurveFamily.IsCurveFamily a →
      IsOpen (⋃ j, range (a j))ᶜ := fun ha => (isClosed_iUnion_of_finite fun j =>
        (isCompact_range (ha.continuous j)).isClosed).isOpen_compl
  simp only [Function.comp_apply, iUnion_union_distrib, compl_union]
  exact ((dense_compl_iUnion_range ha).inter_of_isOpen_left (dense_compl_iUnion_range hb)
    (hcl ha)).inter_of_isOpen_left (dense_compl_iUnion_range hc) ((hcl ha).inter (hcl hb))

variable [Nonempty S] {d k : ℕ} {a b c : Fin d → Set S} {w : Fin k → S} {O : Set S}
  {x y v : SymmetricProductSpace S d}
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **Confinement.**  A holomorphic triangle in a class avoiding the test points of a confining
open set has all its points in it, if the curves are closed with dense complement. -/
theorem IsConfining.mem_of_triangle (h : IsConfining a b c w O J)
    (hcl : ∀ j, IsClosed (a j) ∧ IsClosed (b j) ∧ IsClosed (c j))
    (hdense : Dense (⋃ j, a j ∪ b j ∪ c j)ᶜ)
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
        J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (hfree : IsWFreeTriangle w
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus a) (torus b) (torus c) x y v))
    (z : closedBall (0 : ℂ) 1) : ∀ p ∈ points (u z), p ∈ O := by
  classical
  intro p hp
  by_contra hpO
  obtain ⟨O', hO', hpO', hJ⟩ := h.standard p hpO
  -- near `p`: the structures are standard along the triangle
  have hK : IsCompact (range u \ O') := (isCompact_range u.continuous).diff hO'
  obtain ⟨N₀, hN₀, hpN₀, hN₀u⟩ : ∃ N₀ : Set S, IsOpen N₀ ∧ p ∈ N₀ ∧
      ∀ q ∈ N₀, ∀ s ∈ range u, q ∈ points s → s ∈ O' := by
    have hev : ∀ᶠ q in 𝓝 p, ∀ s ∈ range u \ O', q ∉ points s := by
      refine hK.eventually_forall_of_forall_eventually fun s hs => ?_
      obtain ⟨A, B, hA, hB, hpA, hsB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact
        (isCompact_singleton (x := p)) (points s).toFinset.finite_toSet.isCompact
        (disjoint_singleton_left.2 fun hps => hs.2 (hpO' s (Multiset.mem_toFinset.1 hps)))
      filter_upwards [prod_mem_nhds (hA.mem_nhds (singleton_subset_iff.1 hpA))
        ((isOpen_setOf_forall_mem hB).mem_nhds fun r hr => hsB (Multiset.mem_toFinset.2 hr))]
        with qs hqs hq using disjoint_left.1 hAB hqs.1 (hqs.2 _ hq)
    obtain ⟨N₀, hsub, hN₀, hpN₀⟩ := _root_.mem_nhds_iff.1 hev
    exact ⟨N₀, hN₀, hpN₀, fun q hq s hs hqs => by_contra fun hn => hsub hq s ⟨hs, hn⟩ hqs⟩
  -- near `p`: the points off the curves are avoided and one family is missed
  obtain ⟨t, hmiss⟩ : ∃ t : closedBall (0 : ℂ) 1, ∀ᶠ q in 𝓝 p, q ∉ points (u t) := by
    rcases h.misses p hpO with hm | hm | hm
    · refine ⟨⟨1, by simp⟩, ?_⟩
      filter_upwards [((isClosed_iUnion_of_finite fun j => (hcl j).1).isOpen_compl).mem_nhds
        (show p ∈ (⋃ j, a j)ᶜ by simpa using hm)] with q hq
      exact notMem_points_of_mem_torus (by simpa using hq) (hu.2.2.2.1 _ (by simp) (by simp))
    · refine ⟨⟨-1, by simp⟩, ?_⟩
      filter_upwards [((isClosed_iUnion_of_finite fun j => (hcl j).2.1).isOpen_compl).mem_nhds
        (show p ∈ (⋃ j, b j)ᶜ by simpa using hm)] with q hq
      exact notMem_points_of_mem_torus (by simpa using hq)
        (hu.2.2.2.2.1 _ (by simp) (by simp) (by simp))
    · refine ⟨⟨-1, by simp⟩, ?_⟩
      filter_upwards [((isClosed_iUnion_of_finite fun j => (hcl j).2.2).isOpen_compl).mem_nhds
        (show p ∈ (⋃ j, c j)ᶜ by simpa using hm)] with q hq
      exact notMem_points_of_mem_torus (by simpa using hq)
        (hu.2.2.2.2.2 _ (by simp) (by simp) (by simp))
  obtain ⟨N, hNsub, hN, hpN⟩ := _root_.mem_nhds_iff.1
    ((hmiss.and (h.region p hpO)).and (hN₀.mem_nhds hpN₀))
  -- modified structures, standard near every point of `N`
  set J' : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
    fun ζ s => if s ∈ range u then J ζ s else StandardDisk.smulI 0 s with hJ'
  have hext : ∀ ζ ∈ ball (0 : ℂ) 1, diskExtension u ζ ∈ range u := fun ζ hζ =>
    ⟨⟨ζ, ball_subset_closedBall hζ⟩, (Pinch.diskExtension_coe u _).symm⟩
  have hav : ∀ q ∈ N, q ∈ (⋃ j, a j ∪ b j ∪ c j)ᶜ → ∀ ζ, q ∉ points (u ζ) := by
    intro q hq hqc
    obtain ⟨i, hi⟩ := (hNsub hq).1.2 hqc
    refine Stab.notMem_points_of_triangle hi
      ⟨O' ∪ (range u)ᶜ, hO'.union (isCompact_range u.continuous).isClosed.isOpen_compl,
        fun s hs => ?_, fun ζ hζ s hs X => ?_⟩ hu hsm (J := J') (fun ζ hζ => ?_)
      ((hfree i 0).2 rfl)
    · by_cases hsu : s ∈ range u
      exacts [Or.inl (hN₀u q (hNsub hq).2 s hsu hs), Or.inr hsu]
    · simp only [J']
      split_ifs with hsu
      · exact hJ ζ hζ s (hs.resolve_right (fun hn => hn hsu)) X
      · rfl
    · rw [hhol ζ hζ]
      simp only [J', if_pos (hext ζ hζ)]
  -- the triangle is complex differentiable where it meets a point of `N`
  set f := diskExtension u with hf
  have hfc : ContinuousOn f (closedBall 0 1) :=
    MultiplicityUnique.continuousOn_diskExtension u
  have hmd : ∀ ζ ∈ ball (0 : ℂ) 1, f ζ ∈ O' →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) f ζ := fun ζ hζ hO => by
    refine mdifferentiableAt_iff_target.2
      ⟨hfc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hζ) ball_subset_closedBall),
        mdifferentiableAt_iff_differentiableAt.2 ?_⟩
    exact Bubble.differentiableAt_chartAt_comp_of_mfderiv
      ((hsm.contMDiffAt (isOpen_ball.mem_nhds hζ)).mdifferentiableAt (by simp))
      ((hhol ζ hζ).trans (hJ ζ hζ _ hO _)) (mem_chart_source _ _)
  -- no interior parameter meets a point of `N`
  have hinner : ∀ q ∈ N, ∀ ζ ∈ ball (0 : ℂ) 1, q ∉ points (f ζ) := by
    intro q hq ζ₀ hζ₀ hq₀
    set Z : Set ℂ := {ζ | q ∈ points (f ζ)}
    have hclosed : IsClosed {s : SymmetricProductSpace S d | q ∈ points s} := by
      rw [← isQuotientMap_mk.isClosed_preimage]
      have : SymmetricProductSpace.mk ⁻¹' {s : SymmetricProductSpace S d | q ∈ points s} =
          ⋃ i, {P : Fin d → S | P i = q} := by
        ext P
        simp [mem_points_mk]
      rw [this]
      exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
    have hopen : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ∈ Z → ∀ᶠ η in 𝓝 ζ, η ∈ Z := by
      intro ζ hζ hζZ
      have hfO : f ζ ∈ O' := hN₀u q (hNsub hq).2 _ (hext ζ hζ) hζZ
      obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1
        (inter_mem (isOpen_ball.mem_nhds hζ)
          ((hfc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hζ)
            ball_subset_closedBall)).preimage_mem_nhds (hO'.mem_nhds hfO)))
      filter_upwards [closedBall_mem_nhds ζ hr] with η hη
      by_contra hηZ
      obtain ⟨Ω, hΩ, hqΩ, hΩN, hΩη⟩ : ∃ Ω : Set S, IsOpen Ω ∧ q ∈ Ω ∧ Ω ⊆ N ∧
          ∀ p' ∈ Ω, p' ∉ points (f η) := by
        refine ⟨N \ {p' | p' ∈ points (f η)}, hN.sdiff ?_, ⟨hq, hηZ⟩, sdiff_subset,
          fun p' hp' => hp'.2⟩
        exact ((points (f η)).toFinset.finite_toSet.subset fun p' hp' =>
          Multiset.mem_toFinset.2 hp').isClosed
      set φ : ℂ → ℂ := fun ξ => ζ + r * ξ
      have hφ : ∀ ξ ∈ closedBall (0 : ℂ) 1, φ ξ ∈ closedBall ζ r := fun ξ hξ => by
        simpa [φ, abs_of_pos hr] using mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hξ)
      refine forall_mem_of_avoids_dense (u := f ∘ φ) (Ω := Ω)
        (A := Ω ∩ (⋃ j, a j ∪ b j ∪ c j)ᶜ) (z₁ := (η - ζ) / r) ?_ ?_ hΩ
        (hdense.open_subset_closure_inter hΩ) ?_ ?_ ?_ 0 (mem_closedBall_self zero_le_one) q hqΩ
        (by simpa [φ, Z] using hζZ)
      · exact hfc.comp (by fun_prop) fun ξ hξ =>
          ball_subset_closedBall (hrsub (hφ ξ hξ)).1
      · intro ξ hξ
        refine (hmd _ (hrsub (hφ ξ (ball_subset_closedBall hξ))).1
          (hrsub (hφ ξ (ball_subset_closedBall hξ))).2).comp ξ ?_
        exact mdifferentiableAt_iff_differentiableAt.2 (by fun_prop)
      · intro ξ hξ p' hp'
        have hb := (hrsub (hφ ξ (ball_subset_closedBall hξ))).1
        have hpt := hav p' (hΩN hp'.1) hp'.2 ⟨φ ξ, ball_subset_closedBall hb⟩
        rw [← Pinch.diskExtension_coe u] at hpt
        exact hpt
      · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
          div_le_one hr]
        exact mem_closedBall_iff_norm.1 hη
      · have hne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        simpa [φ, mul_div_cancel₀ _ hne] using hΩη
    have hball : ball (0 : ℂ) 1 ⊆ Z := fun ξ hξ => interior_subset
      ((convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
        (isOpen_interior (s := Z)) ⟨ζ₀, hζ₀, mem_interior_iff_mem_nhds.2 (hopen ζ₀ hζ₀ hq₀)⟩
        (fun η ⟨hη, hηb⟩ => mem_interior_iff_mem_nhds.2 (hopen η hηb
          ((closure_minimal (t := {s | q ∈ points s}) (by rintro _ ⟨v, hv, rfl⟩; exact hv) hclosed)
            (((hfc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hηb)
              ball_subset_closedBall)).continuousWithinAt (s := Z)).mem_closure_image
              (closure_mono interior_subset hη))))) hξ)
    have h1 := ContinuousOn.image_closure (f := f) (s := ball (0 : ℂ) 1)
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [closure_ball (0 : ℂ) one_ne_zero] at h1
    refine (hNsub hq).1.1 ?_
    rw [← Pinch.diskExtension_coe u t]
    exact closure_minimal (t := {s | q ∈ points s})
      (by rintro _ ⟨v, hv, rfl⟩; exact hball hv) hclosed (h1 (mem_image_of_mem f t.2))
  -- so none at all
  have hmem : f z ∈ closure (f '' ball (0 : ℂ) 1) := by
    refine ContinuousOn.image_closure (by rwa [closure_ball (0 : ℂ) one_ne_zero]) ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact mem_image_of_mem f z.2
  obtain ⟨_, ⟨q, hq, hqN⟩, ⟨ζ, hζ, rfl⟩⟩ :=
    mem_closure_iff.1 hmem _ (Bubble.isOpen_setOf_exists_mem hN)
      ⟨p, by rwa [hf, Pinch.diskExtension_coe], hpN⟩
  exact hinner q hqN ζ hζ hq

end FloerTheory.BorderedUniqueness

end
