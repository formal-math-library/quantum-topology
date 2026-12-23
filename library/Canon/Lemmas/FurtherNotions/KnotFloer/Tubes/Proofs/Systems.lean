/-
Systems of circles on a surface with tubes.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Exchange
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StabilisedFamilies
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Basic

/-!
# Systems of circles on a surface with tubes

Circles off the feet of the tubes are circles on the surface with tubes.  Whether they cut that
surface is decided by functions that are locally constant off the circles and agree at the two feet
of every tube.

## Main results

* `FurtherNotions.KnotFloer.IsPlumbing.isPreconnected_compl_image`: the complement stays connected when
  circles change inside an open set that the new ones do not cut.
* `FurtherNotions.KnotFloer.systemsJoined_of_disjoint`: two systems that differ in one circle are joined
  by isotopies and handleslides off one point.
-/

open Set Function Filter FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

section Complement

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {f : OpenPartialHomeomorph S S'} {R : Set (S × S)}

/-- The feet of the tubes are limits of other points. -/
theorem IsPlumbing.dense_source [T1Space S] (hf : IsPlumbing f R) : Dense f.source := by
  have h : ∀ x : S, (𝓝[≠] x).NeBot := fun x => neBot_iff.2 fun h => by
    have h' := (chartAt ℂ x).isOpen_image_of_subset_source
      ((isOpen_singleton_iff_punctured_nhds x).2 h) (singleton_subset_iff.2 (mem_chart_source _ _))
    rw [image_singleton] at h'
    exact not_isOpen_singleton _ h'
  rw [hf.source_eq, compl_eq_univ_sdiff]
  exact dense_univ.sdiff_finite ((hf.finite.image _).union (hf.finite.image _))

/-- **Circles changed inside an open set.**  If circles off the feet of the tubes have connected
complement on the surface with tubes, other circles have it too, which differ from them only inside
an open set that they do not cut. -/
theorem IsPlumbing.isPreconnected_compl_image [T1Space S] (hf : IsPlumbing f R) {A A' N : Set S}
    (hA : IsClosed A) (hA' : IsClosed A') (hAs : A ⊆ f.source) (hAs' : A' ⊆ f.source)
    (hN : IsOpen N) (hAA : A \ N = A' \ N) (hNc : IsPreconnected (N \ A')) {y : S} (hy : y ∈ N)
    (hyA : y ∉ A) (hyA' : y ∉ A') (hys : y ∈ f.source) (hc : IsPreconnected (f '' A)ᶜ) :
    IsPreconnected (f '' A')ᶜ := by
  classical
  have hoff : ∀ {B : Set S}, B ⊆ f.source → ∀ {x}, x ∈ f.source → x ∉ B → f x ∈ (f '' B)ᶜ := by
    rintro B hB x hx hxB ⟨b, hb, e⟩
    exact hxB (f.injOn (hB hb) hx e ▸ hb)
  have hAN : ∀ {x}, x ∉ N → (x ∈ A ↔ x ∈ A') := fun {x} hx => by
    simpa [hx] using Set.ext_iff.1 hAA x
  refine isPreconnected_of_forall_constant fun χ' hχ' => ?_
  obtain ⟨χ, hχ, hχf, hχR, hχt⟩ := hf.exists_pull A' hA' hAs' χ' hχ'
  -- the function is constant in the open set, so it extends over the old circles
  set ξ : S → Bool := fun x => if x ∈ N then χ y else χ x with hξ
  have hξχ : ∀ x ∉ A', ξ x = χ x := fun x hx => by
    by_cases hxN : x ∈ N
    · refine (if_pos hxN).trans ?_
      exact hNc.constant (hχ.mono fun _ h => h.2) ⟨hy, hyA'⟩ ⟨hxN, hx⟩
    · exact if_neg hxN
  have hξc : ContinuousOn ξ Aᶜ := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxN : x ∈ N
    · exact continuousAt_const.congr (eventually_of_mem (hN.mem_nhds hxN) fun z hz =>
        (if_pos hz).symm)
    · have hx' : A'ᶜ ∈ 𝓝 x := hA'.isOpen_compl.mem_nhds fun h => hx ((hAN hxN).2 h)
      exact (hχ.continuousAt hx').congr (eventually_of_mem hx' fun z hz => (hξχ z hz).symm)
  have hfoot : ∀ r ∈ R, r.1 ∉ A' ∧ r.2 ∉ A' := fun r hr => by
    have h := hf.source_eq
    exact ⟨fun h' => (h ▸ hAs' h') (Or.inl ⟨r, hr, rfl⟩),
      fun h' => (h ▸ hAs' h') (Or.inr ⟨r, hr, rfl⟩)⟩
  obtain ⟨ξ', hξ', hξf⟩ := hf.exists_push A hA hAs ξ hξc fun r hr => by
    rw [hξχ _ (hfoot r hr).1, hξχ _ (hfoot r hr).2, hχR r hr]
  have key : ∀ x ∈ f.source, x ∉ A' → χ x = χ y := fun x hx hxA' => by
    by_cases hxA : x ∈ A
    · have hxN : x ∈ N := by
        by_contra h
        exact hxA' ((hAN h).1 hxA)
      exact (hξχ x hxA').symm.trans (if_pos hxN)
    · rw [← hξχ x hxA', ← hξf x hx, hc.constant hξ' (hoff hAs hx hxA) (hoff hAs hys hyA),
        hξf y hys, hξχ y hyA']
  have hall : ∀ p ∈ (f '' A')ᶜ, χ' p = χ y := fun p hp => by
    by_cases hpt : p ∈ f.target
    · have hs := f.map_target hpt
      have hpA : f.symm p ∉ A' := fun h => hp ⟨_, h, f.right_inv hpt⟩
      rw [← key _ hs hpA, hχf _ hs, f.right_inv hpt]
    · obtain ⟨r, hr, hpr⟩ := hχt p hpt
      have hO : A'ᶜ ∈ 𝓝 r.1 := hA'.isOpen_compl.mem_nhds (hfoot r hr).1
      obtain ⟨x, hxs, hxr, hxA⟩ := hf.dense_source.inter_nhds_nonempty (inter_mem
        ((hχ.continuousAt hO).preimage_mem_nhds (isOpen_discrete {χ r.1} |>.mem_nhds rfl)) hO)
      rw [hpr, ← key x hxs hxA]
      exact (mem_singleton_iff.1 hxr).symm
  exact fun p hp q hq => (hall p hp).trans (hall q hq).symm

/-- The inverse of the map off the tubes preserves orientation. -/
theorem IsPlumbing.isOrientationPreservingOn_symm (hf : IsPlumbing f R) :
    IsOrientationPreservingOn f.symm f.target := by
  intro y hy
  have hx := f.map_target hy
  have h := det_mfderiv_pos_of_leftInverse (g := f.symm) (f := f) (x := f.symm y)
    ((hf.contMDiffOn_symm.contMDiffAt (f.open_target.mem_nhds (f.map_source hx))).mdifferentiableAt
      (by simp)) ((hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)) (eventually_of_mem (f.open_source.mem_nhds hx) fun x hx => f.left_inv hx)
    (hf.isOrientationPreservingOn _ hx)
  rwa [f.right_inv hy] at h

end Complement

section Systems

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {f : OpenPartialHomeomorph S S'}
  {R : Set (S × S)} {n : ℕ} {c c' : Fin n → Circle → S} {x₀ : S}

/-- Circles off the feet of the tubes are a system on the surface with tubes. -/
theorem IsPlumbing.isSystem_comp (hf : IsPlumbing f R)
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hs : ∀ i t, c i t ∈ f.source) (h₀ : x₀ ∈ f.source) (h : ∀ i, x₀ ∉ range (c i))
    (hconn : IsPreconnected (f '' ⋃ i, range (c i))ᶜ) :
    MOV.IsSystem {f x₀} fun i => f ∘ c i where
  isSmoothEmbedding i := MOV.isSmoothEmbedding_comp_of_source hf.contMDiffOn
    hf.isOrientationPreservingOn (hc i) (hs i)
  disjoint i j hij := by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
    exact disjoint_left.1 (hd hij) ⟨t, rfl⟩ ⟨u, f.injOn (hs j u) (hs i t) hu⟩
  disjoint_avoid i := by
    refine disjoint_singleton_right.2 ?_
    rintro ⟨t, ht⟩
    exact h i ⟨t, f.injOn (hs i t) h₀ ht⟩
  isPreconnected_compl := by
    simpa only [image_iUnion, ← range_comp] using hconn

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Systems that differ in one circle, disjoint from the old one, are joined if one point is to be
avoided. -/
theorem systemsJoined_of_disjoint [CompactSpace S'] (hS : Surface.IsOfType S' n 0 0) {e : S'}
    (hc : MOV.IsSystem {e} fun i => f ∘ c i) (hc' : MOV.IsSystem {e} fun i => f ∘ c' i)
    (hs : ∀ i t, c i t ∈ f.source) (hs' : ∀ i t, c' i t ∈ f.source) {k : Fin n}
    (hk : ∀ i, i ≠ k → c' i = c i) (hd : Disjoint (range (c' k)) (range (c k))) :
    MOV.SystemsJoined {e} (fun i => f ∘ c i) fun i => f ∘ c' i := by
  refine MOV.IsExchange.systemsJoined hS ⟨hc, hc', k, fun l hl => by simp only [hk l hl], ?_, {e},
    isPreconnected_singleton, subset_rfl, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
    exact disjoint_left.1 hd ⟨t, rfl⟩ ⟨u, f.injOn (hs k u) (hs' k t) hu⟩
  · refine disjoint_union_right.2 ⟨disjoint_iUnion_right.2 fun i => (hc.disjoint_avoid i).symm,
      (hc'.disjoint_avoid k).symm⟩

end Systems

end FurtherNotions.KnotFloer
