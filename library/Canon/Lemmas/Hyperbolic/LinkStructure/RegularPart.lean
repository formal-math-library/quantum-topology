/-
The regular part of a connected cone manifold.
-/
import Canon.Lemmas.BranchedCover.FlatChartShrink
import Canon.Lemmas.FurtherTheory.ConeManifoldChart
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The regular part of a connected cone manifold

A closed set that is locally a line does not separate: a dense subset of a connected space is path
connected when every point has a neighbourhood whose part in the subset is.

## Main results

* `Hyperbolic.isPathConnected_of_dense_of_local`.
* `Hyperbolic.IsConeManifold.isPathConnected_compl`.
-/

open Set Metric Filter Topology

noncomputable section

namespace Hyperbolic

/-- A dense subset of a connected space is path connected if it is so near every point. -/
theorem isPathConnected_of_dense_of_local {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {D : Set X} (hne : D.Nonempty) (hd : Dense D)
    (h : ∀ x, ∃ U ∈ 𝓝 x, IsPathConnected (U ∩ D)) : IsPathConnected D := by
  obtain ⟨d₀, h₀⟩ := hne
  let A : Set X := {x | ∃ U ∈ 𝓝 x, ∀ d ∈ U ∩ D, JoinedIn D d₀ d}
  have hmeet : ∀ {x : X} {U V : Set X}, U ∈ 𝓝 x → V ∈ 𝓝 x → ∃ d, d ∈ U ∩ D ∧ d ∈ V ∩ D :=
    fun hU hV => by
      obtain ⟨d, hdD, hd'⟩ := hd.inter_nhds_nonempty (inter_mem hU hV)
      exact ⟨d, ⟨hd'.1, hdD⟩, hd'.2, hdD⟩
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun x ⟨U, hU, hj⟩ =>
    mem_of_superset (eventually_mem_nhds_iff.2 hU) fun y hy => ⟨U, hy, hj⟩
  have hclosed : IsClosed A := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨U, hU, hp⟩ := h x
    refine mem_of_superset (eventually_mem_nhds_iff.2 hU) fun y hy ⟨V, hV, hj⟩ => hx ?_
    obtain ⟨d, hdU, hdV⟩ := hmeet hy hV
    exact ⟨U, hU, fun e he => (hj d hdV).trans
      ((hp.joinedIn d hdU e he).mono inter_subset_right)⟩
  have hA : A = univ := by
    refine IsClopen.eq_univ ⟨hclosed, hopen⟩ ?_
    obtain ⟨U, hU, hp⟩ := h d₀
    exact ⟨d₀, U, hU, fun d hd => (hp.joinedIn d₀ ⟨mem_of_mem_nhds hU, h₀⟩ d hd).mono
      inter_subset_right⟩
  refine ⟨d₀, h₀, fun {d} hdD => ?_⟩
  obtain ⟨U, hU, hj⟩ := hA.superset (mem_univ d)
  exact hj d ⟨mem_of_mem_nhds hU, hdD⟩

/-- In a connected cone manifold the complement of the singular locus is path connected. -/
theorem IsConeManifold.isPathConnected_compl {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    {S : Set Y} {α : Y → ℝ} (hS : IsClosed S) (h : IsConeManifold Y S α) :
    IsPathConnected Sᶜ := by
  have hax : ∀ y ∈ S, ∃ φ : OpenPartialHomeomorph Y (ℂ × ℝ), y ∈ φ.source ∧ φ.target = univ ∧
      ∀ x ∈ φ.source, x ∈ S ↔ (φ x).1 = 0 := fun y hy => by
    obtain ⟨e, he, hS⟩ := FurtherTheory.exists_openPartialHomeomorph_of_cone hy (h.2 y hy).2
    exact e.exists_univ_of_straighten (fun z hz => (hS z hz).symm) he hy
  have himg : ∀ (φ : OpenPartialHomeomorph Y (ℂ × ℝ)), φ.target = univ →
      (∀ x ∈ φ.source, x ∈ S ↔ (φ x).1 = 0) →
      φ.source ∩ Sᶜ = φ.symm '' ({0}ᶜ ×ˢ univ) := fun φ ht hφ => by
    refine Subset.antisymm (fun x hx => ⟨φ x, ⟨fun h0 => hx.2 ((hφ x hx.1).2 h0), trivial⟩,
      φ.left_inv hx.1⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hs := φ.map_target (ht ▸ mem_univ p)
    refine ⟨hs, fun hm => hp.1 ?_⟩
    rw [hφ _ hs, φ.right_inv (ht ▸ mem_univ p)] at hm
    exact hm
  have hC : IsPathConnected ({0}ᶜ ×ˢ univ : Set (ℂ × ℝ)) :=
    (isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0).prod isPathConnected_univ
  have hdense : Dense Sᶜ := fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨φ, h1, h2, h3⟩ := hax y hy
      have hcl : φ y ∈ closure ({0}ᶜ ×ˢ univ : Set (ℂ × ℝ)) := by
        rw [closure_prod_eq, (dense_compl_singleton (0 : ℂ)).closure_eq, closure_univ]
        exact ⟨trivial, trivial⟩
      have := (φ.symm.continuousAt (x := φ y)
        (φ.map_source h1)).continuousWithinAt.mem_closure_image hcl
      rw [φ.left_inv h1, ← himg φ h2 h3] at this
      exact closure_mono inter_subset_right this
    · exact subset_closure hy
  obtain ⟨y₀⟩ := ‹ConnectedSpace Y›.toNonempty
  refine isPathConnected_of_dense_of_local (hdense.nonempty) hdense fun y => ?_
  by_cases hy : y ∈ S
  · obtain ⟨φ, h1, h2, h3⟩ := hax y hy
    refine ⟨φ.source, φ.open_source.mem_nhds h1, ?_⟩
    rw [himg φ h2 h3]
    exact hC.image' (φ.continuousOn_symm.mono (h2 ▸ subset_univ _))
  · obtain ⟨e, he⟩ := FurtherTheory.exists_openPartialHomeomorph_of_smooth (h.1 y hy)
    let e' := e.restrOpen Sᶜ hS.isOpen_compl
    have he' : y ∈ e'.source := ⟨he, hy⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 e'.open_target _ (e'.map_source he')
    refine ⟨e'.symm '' ball (e' y) r, ?_, ?_⟩
    · have := e'.symm.image_mem_nhds (e'.map_source he') (ball_mem_nhds _ hr)
      rwa [e'.left_inv he'] at this
    · have hS : e'.symm '' ball (e' y) r ⊆ Sᶜ :=
        image_subset_iff.2 fun p hp => (e'.map_target (hsub hp)).2
      rw [inter_eq_left.2 hS]
      exact ((convex_ball _ _).isPathConnected ⟨_, mem_ball_self hr⟩).image'
        (e'.continuousOn_symm.mono hsub)

end Hyperbolic
