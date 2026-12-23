/-
Parts of a page that are joined to the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.PageBouquet
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PageHomogeneity
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.PageParts

/-!
# Parts of a page that are joined to the binding

A strip that runs to the binding can be removed from a page whose points are joined to the binding.

## Main definitions

* `FurtherProofs.ContactClass.MeetsEnd T U`: the part `U` contains the page near a point of the
  binding.
* `FurtherProofs.ContactClass.ReachesEnd π T Z`: the page off `Z` is joined to such points.

## Main results

* `FurtherProofs.ContactClass.ReachesEnd.union`: a set is removed.
* `FurtherProofs.ContactClass.ReachesBinding.reachesEnd`: pages that are joined to the binding.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {U Z K N : Set M}

/-- The part `U` of a page contains the page near a point of the binding. -/
def MeetsEnd (T : Knot.Tube L) (U : Set M) : Prop :=
  ∃ (j : Fin n) (t η : ℝ), 0 < η ∧
    ∀ s r : ℝ, |s - t| < η → 0 < r → r < η → T j (s, ((-r : ℝ) : ℂ)) ∈ U

/-- The points of the page off `Z` are joined off `Z` to the page near a point of the binding. -/
def ReachesEnd (π : M → ℂ) (T : Knot.Tube L) (Z : Set M) : Prop :=
  ∀ x ∈ openPage L π \ Z, ∃ C ⊆ openPage L π \ Z, IsPreconnected C ∧ x ∈ C ∧ MeetsEnd T C

/-- A part of a page that contains the page near each of its points is open in the page. -/
theorem exists_isOpen_inter_eq (hU : U ⊆ openPage L π)
    (h : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, y ∈ openPage L π → y ∈ U) :
    ∃ W, IsOpen W ∧ U = W ∩ openPage L π :=
  ⟨{x | ∀ᶠ y in 𝓝 x, y ∈ openPage L π → y ∈ U}, isOpen_setOfPred_eventually_nhds,
    Subset.antisymm (fun x hx => ⟨h x hx, hU hx⟩) fun _ hx => hx.1.self_of_nhds hx.2⟩

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]
  (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)

include hsm

/-- A page is locally connected. -/
theorem exists_isPreconnected_page (hZ : IsClosed Z) {x : M} (hx : x ∈ openPage L π \ Z) :
    ∃ B ⊆ openPage L π \ Z, IsPreconnected B ∧ x ∈ B ∧ ∀ᶠ y in 𝓝 x, y ∈ openPage L π → y ∈ B := by
  obtain ⟨f, R, -, hR, hf, -, -, hfB, hfN, hxf, hev⟩ := exists_pagePatch L.isClosed_carrier hsm
    hx.1.2 hx.1.1 (hZ.isOpen_compl.mem_nhds hx.2)
  exact ⟨f '' R, fun y hy => ⟨by obtain ⟨p, hp, rfl⟩ := hy; exact hfB p hp, hfN hy⟩,
    hR.image f hf.continuousOn, hxf, hev.mono fun y hy h => hy h.1⟩

/-- The components of the page off a closed set are open in the page. -/
theorem exists_isOpen_component (hZ : IsClosed Z) (x : M) :
    ∃ W, IsOpen W ∧ connectedComponentIn (openPage L π \ Z) x = W ∩ openPage L π := by
  have hU := connectedComponentIn_subset (openPage L π \ Z) x
  refine exists_isOpen_inter_eq (hU.trans sdiff_subset) fun y hy => ?_
  obtain ⟨B, hB, hBp, hyB, hev⟩ := exists_isPreconnected_page hsm hZ (hU hy)
  filter_upwards [hev] with z hz hzp
  rw [connectedComponentIn_eq hy]
  exact hBp.subset_connectedComponentIn hyB hB (hz hzp)

/-- **A set is removed** from a page that is joined to the binding if the page near it is. -/
theorem ReachesEnd.union (hR : ReachesEnd π T Z) (hZ : IsClosed Z) (hK : IsClosed K)
    (hN : IsOpen N) (hKN : (openPage L π \ Z) ∩ K ⊆ N)
    (h : ∀ x ∈ (openPage L π ∩ N) \ (Z ∪ K), ∃ C ⊆ openPage L π \ (Z ∪ K),
      IsPreconnected C ∧ x ∈ C ∧ MeetsEnd T C) : ReachesEnd π T (Z ∪ K) := by
  intro x hx
  by_contra hno
  let G : Set M := {x | ∃ C ⊆ openPage L π \ (Z ∪ K), IsPreconnected C ∧ x ∈ C ∧ MeetsEnd T C}
  have hG : ∀ y ∈ openPage L π \ (Z ∪ K), ∀ᶠ z in 𝓝 y, z ∈ openPage L π →
      z ∉ Z ∪ K ∧ (z ∈ G ↔ y ∈ G) := fun y hy => by
    obtain ⟨B, hB, hBp, hyB, hev⟩ := exists_isPreconnected_page hsm (hZ.union hK) hy
    have key : ∀ {y z}, y ∈ B → z ∈ B → y ∈ G → z ∈ G := by
      rintro y z hy hz ⟨C, hC, hCp, hyC, j, t, η, hη, hT⟩
      exact ⟨C ∪ B, union_subset hC hB, hCp.union y hyC hy hBp, Or.inr hz, j, t, η, hη,
        fun s r h1 h2 h3 => Or.inl (hT s r h1 h2 h3)⟩
    filter_upwards [hev] with z hz hzp
    exact ⟨(hB (hz hzp)).2, key (hz hzp) hyB, key hyB (hz hzp)⟩
  obtain ⟨C, hC, hCp, hxC, hCT⟩ := hR x ⟨hx.1, fun h => hx.2 (Or.inl h)⟩
  let V : Set M := {y | ∀ᶠ z in 𝓝 y, z ∈ openPage L π → z ∉ Z ∪ K ∧ z ∉ G}
  let W : Set M := N ∪ {y | ∀ᶠ z in 𝓝 y, z ∈ openPage L π → z ∈ G}
  have hxV : x ∈ V := (hG x hx).mono fun z hz hzp => ⟨(hz hzp).1, fun h => hno ((hz hzp).2.1 h)⟩
  have hCVW : C ∩ (V ∩ W) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro y ⟨hy, hyV, hyN | hyG⟩
    · have h1 := hyV.self_of_nhds (hC hy).1
      exact h1.2 (h y ⟨⟨(hC hy).1, hyN⟩, h1.1⟩)
    · exact (hyV.self_of_nhds (hC hy).1).2 (hyG.self_of_nhds (hC hy).1)
  have hCV : C ⊆ V := by
    refine (isPreconnected_iff_subset_of_disjoint.1 hCp V W isOpen_setOfPred_eventually_nhds
      (hN.union isOpen_setOfPred_eventually_nhds) (fun y hy => ?_) hCVW).resolve_right fun h1 =>
        notMem_empty x (hCVW ▸ ⟨hxC, hxV, h1 hxC⟩)
    by_cases hyK : y ∈ K
    · exact Or.inr (Or.inl (hKN ⟨hC hy, hyK⟩))
    have h1 := hG y ⟨(hC hy).1, fun h => h.elim (hC hy).2 hyK⟩
    by_cases hyG : y ∈ G
    · exact Or.inr (Or.inr (h1.mono fun z hz hzp => (hz hzp).2.2 hyG))
    · exact Or.inl (h1.mono fun z hz hzp => ⟨(hz hzp).1, fun h => hyG ((hz hzp).2.1 h)⟩)
  exact hno ⟨C, fun y hy => ⟨(hC hy).1, ((hCV hy).self_of_nhds (hC hy).1).1⟩, hCp, hxC, hCT⟩

/-- A page that is joined to the binding off a closed set is joined to parts near the binding. -/
theorem ReachesBinding.reachesEnd
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (h : ReachesBinding π L Z)
    (hZ : IsClosed Z) (hZL : Disjoint Z (⋃ i, range (L i))) : ReachesEnd π T Z := by
  intro x hx
  set U := connectedComponentIn (openPage L π \ Z) x
  have hU : U ⊆ openPage L π \ Z := connectedComponentIn_subset _ _
  have hxU : x ∈ U := mem_connectedComponentIn hx
  obtain ⟨W, hW, hUW : U = W ∩ openPage L π⟩ := exists_isOpen_component hsm hZ x
  have hV : ∀ y ∈ (openPage L π \ Z) \ U, ∀ᶠ z in 𝓝 y, z ∈ openPage L π →
      z ∈ (openPage L π \ Z) \ U := fun y hy => by
    obtain ⟨B, hB, hBp, hyB, hev⟩ := exists_isPreconnected_page hsm hZ hy.1
    filter_upwards [hev] with z hz hzp
    refine ⟨hB (hz hzp), fun hzU => hy.2 ?_⟩
    have h1 := hBp.subset_connectedComponentIn (hz hzp) hB hyB
    rwa [← connectedComponentIn_eq hzU] at h1
  obtain ⟨W', hW', hVW⟩ := exists_isOpen_inter_eq (sdiff_subset.trans sdiff_subset) hV
  by_cases hcl : (closure U ∩ ⋃ i, range (L i)).Nonempty
  · obtain ⟨q, hq, hqL⟩ := hcl
    exact ⟨U, hU, isPreconnected_connectedComponentIn, hxU, exists_mem_of_mem_closure hπ hZ hW hUW
      hW' hVW disjoint_sdiff_right (union_sdiff_cancel hU) hq hqL
        fun h => disjoint_left.1 hZL h hqL⟩
  · obtain ⟨C, hC, hCp, hxC, y, hy, hyL⟩ := h x hx
    have hLc : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
    have hW'U : ∀ y ∈ W', y ∉ closure U := fun y hy h1 => by
      obtain ⟨z, hz, hzU⟩ := mem_closure_iff.1 h1 W' hW' hy
      exact (hVW ▸ (⟨hz, (hU hzU).1⟩ : z ∈ W' ∩ openPage L π) : z ∈ (openPage L π \ Z) \ U).2 hzU
    have hpg : ∀ y ∈ C, y ∉ ⋃ i, range (L i) → y ∈ openPage L π \ Z := fun y hy hyL =>
      ⟨⟨(hC hy).1.resolve_left hyL, hyL⟩, (hC hy).2⟩
    refine absurd hyL (isPreconnected_iff_subset_of_disjoint.1 hCp (W \ ⋃ i, range (L i))
      (closure U)ᶜ (hW.sdiff hLc) isClosed_closure.isOpen_compl (fun y hy => ?_)
        (eq_empty_of_forall_notMem fun y hy => hy.2.2 (subset_closure ?_)) |>.resolve_right
          (fun h1 => h1 hxC (subset_closure hxU)) hy).2
    · by_cases hyL : y ∈ ⋃ i, range (L i)
      · exact Or.inr fun h1 => hcl ⟨y, h1, hyL⟩
      by_cases hyU : y ∈ U
      · exact Or.inl ⟨(hUW ▸ hyU : y ∈ W ∩ openPage L π).1, hyL⟩
      · exact Or.inr (hW'U y (hVW ▸ (⟨hpg y hy hyL, hyU⟩ : y ∈ (openPage L π \ Z) \ U) :
          y ∈ W' ∩ openPage L π).1)
    · rw [hUW]
      exact ⟨hy.2.1.1, (hpg y hy.1 hy.2.1.2).1⟩

end FurtherProofs.ContactClass
