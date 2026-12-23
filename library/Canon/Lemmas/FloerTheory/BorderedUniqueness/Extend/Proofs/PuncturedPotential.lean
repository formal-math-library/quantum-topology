/-
Potentials on a surface without one point, and cocycles extended over closed sets.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Proofs.Planar

/-!
# Potentials off a system on a punctured surface

A surface of genus `n` cut along a system of `n` circles is a plane with punctures.  A point off
the circles can be sent to infinity, so that also on the surface without this point a local
cocycle with a potential on each circle has one off the circles.  A cocycle that is trivialised
near a compact set by a potential pulls back, across any map that stays near the set around a
closed set, to a cocycle that is trivial on the closed set.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.killed_compl_of_isSystem_punctured`: the potentials.
* `FloerTheory.BorderedUniqueness.Extend.exists_cocycle_extended`: the extended pullback.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function BorderedFloer FloerAnalysis FloerAnalysis.MOV

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

variable {G : Type*} [Group G]

/-- **Off a system and one point** a local cocycle of the surface without the point has a
potential, when it has one on each circle. -/
theorem killed_compl_of_isSystem_punctured {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {n : ℕ} (hn : 0 < n) {avoid : Set X}
    {γ : Fin n → Circle → X} (hX : Surface.IsOfType X n 0 0) (hγ : IsSystem avoid γ) {a : X}
    (ha : a ∉ ⋃ i, range (γ i)) {φ : ({a}ᶜ : Set X) → ({a}ᶜ : Set X) → G} (hφ : IsLocalCocycle φ)
    (h : ∀ i, Killed φ (Subtype.val ⁻¹' range (γ i))) :
    Killed φ (Subtype.val ⁻¹' (⋃ i, range (γ i))ᶜ) := by
  classical
  obtain ⟨e, -, -, hmodel⟩ := exists_planeModel hX hγ
  obtain ⟨E⟩ : Nonempty (Fin n × Bool ≃ Option (Fin (2 * n - 1))) :=
    ⟨Fintype.equivOfCardEq (by simp; omega)⟩
  obtain ⟨f, g, δ, hf, hg, hinv, hfA, hgA, -, -, -, -⟩ := hmodel E
  set Q : Set ℂ := range fun l : Fin (2 * n - 1) => ((l : ℕ) : ℂ)
  set C : Set X := ⋃ i, range (γ i)
  have hc : ∀ i, IsCompact (range (γ i)) := fun i =>
    isCompact_range (hγ.isSmoothEmbedding i).isEmbedding.continuous
  have hCc : IsClosed C := isClosed_iUnion_of_finite fun i => (hc i).isClosed
  have haU : IsOpen ({a}ᶜ : Set X) := isOpen_compl_singleton
  have hsub : ∀ i, range (γ i) ⊆ range (Subtype.val : ({a}ᶜ : Set X) → X) := fun i x hx => by
    rw [Subtype.range_coe]
    exact fun he => ha (mem_iUnion.2 ⟨i, (mem_singleton_iff.1 he) ▸ hx⟩)
  -- a potential near the circles
  obtain ⟨N, hN, hKN, k, hk⟩ := (Killed.iUnion
    (fun i => ((hc i).isClosed.preimage continuous_subtype_val))
    (fun i j hij => (hγ.disjoint hij).preimage Subtype.val) h).exists_isOpen hφ
    (isCompact_iUnion fun i => Subtype.isCompact_iff.2 (by
      rw [image_preimage_eq_of_subset (hsub i)]
      exact hc i))
  set N' : Set X := Subtype.val '' N
  have hN'o : IsOpen N' := haU.isOpenMap_subtype_val _ hN
  have hCN : C ⊆ N' := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨u, rfl⟩ := hsub i hi
    exact ⟨u, hKN (mem_iUnion.2 ⟨i, hi⟩), rfl⟩
  -- off a compact part of the plane the model is near the circles
  set K₀ : Set ℂ := g '' N'ᶜ
  have hK₀ : IsCompact K₀ := hN'o.isClosed_compl.isCompact.image_of_continuousOn
    (hg.continuousOn.mono (compl_subset_compl.2 hCN))
  have hKQ : K₀ ⊆ Qᶜ := image_subset_iff.2 fun x hx => hgA (compl_subset_compl.2 hCN hx)
  have hfN : ∀ z ∉ Q, z ∉ K₀ → f z ∈ N' := fun z hz hzK =>
    by_contra fun hh => hzK ⟨f z, hh, hinv.1 hz⟩
  have hga : g a ∉ Q := hgA ha
  set za := g a with hza
  -- the inverted model
  set T : ℂ → ℂ := fun z => za + z⁻¹
  set P : Set ℂ := insert 0 ((fun p => (p - za)⁻¹) '' Q)
  have hP : P.Finite := ((finite_range _).image _).insert 0
  have hTQ : ∀ z ∉ P, T z ∉ Q := fun z hz hTz => hz (Or.inr ⟨T z, hTz, by simp [T]⟩)
  have hT0 : ∀ z ∉ P, z ≠ 0 := fun z hz he => hz (Or.inl he)
  have hTa : ∀ z ∉ P, f (T z) ∈ ({a}ᶜ : Set X) := fun z hz he => by
    have := congrArg g (mem_singleton_iff.1 he)
    rw [hinv.1 (hTQ z hz)] at this
    exact inv_ne_zero (hT0 z hz) (add_left_cancel (this.trans (add_zero za).symm))
  obtain ⟨p₀, hp₀⟩ : ({a}ᶜ : Set X).Nonempty := by
    obtain ⟨x, hx⟩ := range_nonempty (γ ⟨0, hn⟩)
    obtain ⟨u, hu⟩ := hsub _ hx
    exact ⟨_, u.2⟩
  let ψ : ℂ → ({a}ᶜ : Set X) := fun z =>
    if hz : f (T z) ∈ ({a}ᶜ : Set X) then ⟨f (T z), hz⟩ else ⟨p₀, hp₀⟩
  have hψ : ∀ z ∉ P, (ψ z : X) = f (T z) := fun z hz => by simp only [ψ, dif_pos (hTa z hz)]
  have hTc : ∀ z, z ≠ 0 → ContinuousAt T z := fun z hz =>
    continuousAt_const.add (continuousAt_inv₀ hz)
  have hQo : IsOpen Qᶜ := (finite_range _).isClosed.isOpen_compl
  have hψc : ContinuousOn ψ (univ \ P) := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr ?_
      fun z hz => hψ z hz.2)
    exact fun z hz => ((hf.continuousOn.continuousAt (hQo.mem_nhds (hTQ z hz.2))).comp
      (hTc z (hT0 z hz.2))).continuousWithinAt
  have hgood : ∀ p ∈ P, ∀ᶠ z in 𝓝[≠] p, ψ z ∈ N := by
    intro p hp
    have hoff : ∀ᶠ z in 𝓝[≠] p, z ∉ P := by
      filter_upwards [nhdsWithin_le_nhds (((hP.sdiff (t := {p})).isClosed.isOpen_compl).mem_nhds
        (fun h => h.2 rfl)), self_mem_nhdsWithin] with z hz hne h
      exact hz ⟨h, hne⟩
    suffices hK : ∀ᶠ z in 𝓝[≠] p, T z ∉ K₀ by
      filter_upwards [hK, hoff] with z hz hzP
      obtain ⟨u, hu, he⟩ := hfN _ (hTQ z hzP) hz
      rwa [← show u = ψ z from Subtype.ext (he.trans (hψ z hzP).symm)]
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · have ht : Tendsto (fun z : ℂ => za + z⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
        (tendsto_const_add_cobounded za).comp tendsto_inv₀_nhdsNE_zero
      exact ht.eventually hK₀.isBounded
    · have hne : (q - za)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 fun e => hga (e ▸ hq))
      refine nhdsWithin_le_nhds ((hTc _ hne).eventually
        (hK₀.isClosed.isOpen_compl.mem_nhds ?_))
      show T (q - za)⁻¹ ∉ K₀
      simp only [T, inv_inv, add_sub_cancel]
      exact fun hm => hKQ hm hq
  obtain ⟨V, hV, hVd⟩ := hP.t2_separation
  have hex : ∀ p ∈ P, ∃ r > 0, ball p r ⊆ V p ∧ ∀ z ∈ ball p r, z ≠ p → ψ z ∈ N := fun p hp => by
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1
      (inter_mem ((hV p).2.mem_nhds (hV p).1) (mem_nhdsWithin_iff_eventually.1 (hgood p hp)))
    exact ⟨r, hr, fun z hz => (hrs hz).1, fun z hz hne => (hrs hz).2 hne⟩
  choose! r hr hrV hrN using hex
  have hdisj : P.PairwiseDisjoint fun p => ball p (r p) := fun p hp q hq hne =>
    (hVd hp hq hne).mono (hrV p hp) (hrV q hq)
  obtain ⟨u, hu⟩ := exists_potential_punctured hφ (Ω := univ) isOpen_univ
    (convex_univ.starConvex (mem_univ (0 : ℂ))) hP (g := ψ) hψc hr hdisj
    (κ := fun _ z => k (ψ z)) fun p hp b hb hne => by
      have hbP : b ∈ univ \ P := ⟨trivial, fun hbP => hne
        (hdisj.elim hbP hp (not_disjoint_iff.2 ⟨b, mem_ball_self (hr _ hbP), hb⟩))⟩
      exact (hψc.continuousAt ((isOpen_univ.sdiff hP.isClosed).mem_nhds hbP)).eventually
        (hk _ (hrN p hp b hb hne))
  -- back on the surface
  refine ⟨fun x => u (g x - za)⁻¹, fun x hx => nhdsWithin_le_nhds ?_⟩
  have hxC : (x : X) ∈ Cᶜ := hx
  have hgx : g x - za ≠ 0 := sub_ne_zero.2 fun e => x.2 (mem_singleton_iff.2 (by
    rw [← hinv.2 hxC, e, hza, hinv.2 ha]))
  have hxP : (g x - za)⁻¹ ∉ P := by
    rintro (h0 | ⟨q, hq, he⟩)
    · exact inv_ne_zero hgx h0
    · exact hgA hxC (by rwa [← sub_left_inj.1 (inv_inj.1 he)])
  have hback : ∀ y : ({a}ᶜ : Set X), (y : X) ∈ Cᶜ → (g y - za)⁻¹ ∉ P → ψ (g y - za)⁻¹ = y :=
    fun y hy hyP => Subtype.ext (by rw [hψ _ hyP]; simp [T, hinv.2 hy])
  have hgc : ContinuousAt (fun y : ({a}ᶜ : Set X) => (g y - za)⁻¹) x :=
    (((hg.continuousOn.continuousAt (hCc.isOpen_compl.mem_nhds hxC)).comp
      continuous_subtype_val.continuousAt).sub continuousAt_const).inv₀ hgx
  filter_upwards [hgc.eventually (hu _ ⟨trivial, hxP⟩),
    hgc.eventually (hP.isClosed.isOpen_compl.mem_nhds hxP),
    continuous_subtype_val.continuousAt.eventually (hCc.isOpen_compl.mem_nhds hxC)]
    with y hy hyP hyC
  rwa [hback x hxC hxP, hback y hyC hyP] at hy

variable {X Z : Type*} [TopologicalSpace X] [RegularSpace X] [TopologicalSpace Z]

/-- **The extended pullback.** Let a cocycle have a potential on a compact set and let a map stay
near this set around a closed set `B`.  Some cocycle, trivial on `B`, has a potential on a set
off `B` exactly when the given one has on its image, the map having a continuous inverse
there. -/
theorem exists_cocycle_extended {φ : X → X → G} (hφ : IsLocalCocycle φ) {K : Set X}
    (hK : IsCompact K) (hφK : Killed φ K) {B : Set Z} (hB : IsClosed B) {m : Z → X}
    (hm : ContinuousOn m Bᶜ)
    (hnear : ∀ N, IsOpen N → K ⊆ N → ∀ z ∈ B, ∀ᶠ y in 𝓝 z, y ∈ B ∨ m y ∈ N) :
    ∃ ψ : Z → Z → G, IsLocalCocycle ψ ∧
      (∀ S T, T ⊆ Bᶜ → MapsTo m T S → Killed φ S → Killed ψ T) ∧
      ∀ S T (r : X → Z), T ⊆ Bᶜ → ContinuousOn r S → MapsTo r S T → (∀ s ∈ S, m (r s) = s) →
        Killed ψ T → Killed φ S := by
  classical
  obtain ⟨N, hN, hKN, u, hu⟩ := hφK.exists_isOpen hφ hK
  set φ' : X → X → G := fun x y => (u x)⁻¹ * φ x y * u y
  have htriv : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, φ' x y = 1 := fun x hx =>
    (hu x hx).mono fun y hy => by simp [φ', mul_assoc, ← hy]
  set ψ : Z → Z → G := fun x y => if x ∉ B ∧ y ∉ B then φ' (m x) (m y) else 1
  have hmc : ∀ x ∉ B, ContinuousAt m x := fun x hx =>
    hm.continuousAt (hB.isOpen_compl.mem_nhds hx)
  refine ⟨ψ, ⟨fun x => ?_, fun x => ?_⟩, fun S T hT hmT ⟨ν, hν⟩ => ?_,
    fun S T r hT hr hrT hmr ⟨ν, hν⟩ => ?_⟩
  · simp only [ψ]
    split_ifs
    · simp [φ', hφ.self]
    · rfl
  · by_cases hx : x ∈ B
    · filter_upwards [(hnear N hN hKN x hx)] with y hy
      by_cases hyB : y ∈ B
      · exact Eventually.of_forall fun z => by simp [ψ, hx, hyB]
      · filter_upwards [(hmc y hyB).eventually (htriv _ (hy.resolve_left hyB)),
          hB.isOpen_compl.mem_nhds hyB] with z hz hzB
        simp [ψ, hx, hyB, show z ∉ B from hzB, hz]
    · filter_upwards [(hmc x hx).eventually (hφ.trans (m x)), hB.isOpen_compl.mem_nhds hx]
        with y hy hyB
      filter_upwards [(hmc y hyB).eventually hy, hB.isOpen_compl.mem_nhds hyB] with z hz hzB
      simp [ψ, φ', hx, show y ∉ B from hyB, show z ∉ B from hzB, hz, mul_assoc]
  · refine ⟨fun x => (u (m x))⁻¹ * ν (m x), fun x hx => ?_⟩
    have hxB : x ∉ B := hT hx
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨(hmc x hxB).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun y hy => hmT hy⟩).eventually (hν _ (hmT hx)),
      nhdsWithin_le_nhds (hB.isOpen_compl.mem_nhds hxB)] with y hy hyB
    simp [ψ, φ', hxB, show y ∉ B from hyB, hy, mul_assoc]
  · refine ⟨fun s => u s * ν (r s), fun s hs => ?_⟩
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hr s hs,
      eventually_mem_nhdsWithin.mono fun y hy => hrT hy⟩).eventually (hν _ (hrT hs)),
      self_mem_nhdsWithin] with y hy hyS
    rw [show ψ (r s) (r y) = φ' s y by
      show (if r s ∉ B ∧ r y ∉ B then φ' (m (r s)) (m (r y)) else 1) = φ' s y
      rw [if_pos ⟨hT (hrT hs), hT (hrT hyS)⟩, hmr s hs, hmr y hyS]] at hy
    simp [hy, φ', mul_assoc]

end FloerTheory.BorderedUniqueness.Extend

end
