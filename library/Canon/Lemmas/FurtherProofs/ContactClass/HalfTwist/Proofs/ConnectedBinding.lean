/-
Every contact form has supporting open books with connected binding and arbitrarily large genus.
-/
import Canon.Lemmas.ContactOpenBook.Supporting
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.ArcBasis
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Components
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.JoiningStrip
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.BoxExists
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.SeveralTwists
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.TwistedBook
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TubeStrip
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.BasePoint
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.KnotPage

/-!
# Supporting open books with connected binding

A half twist along an arc of a page that joins two components of the binding makes one component of
them; `2 n` half twists along an arc near one component add `n` to the genus of the pages and keep
the binding connected.

## Main results

* `HalfTwist.exists_isCompact_forall_genus`: a supporting open book with connected binding can be
  changed near the binding so that its pages have any given large genus.
* `HalfTwist.exists_supportingOpenBook_genus_ge`: every contact form on a closed connected
  three-manifold has supporting open books whose binding is a knot and whose pages have arbitrarily
  large genus.
* `HalfTwist.exists_supportingOpenBook_connected`: in particular it has one whose pages have genus
  at least two.
-/

open Set Function Filter Topology Manifold3 FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A supporting open book with several binding components can be replaced by one with fewer. -/
theorem exists_numBinding_lt (B : OpenBook o)
    (hB : IsSupportingOpenBook o α B.binding B.proj) (hn : 2 ≤ B.numBinding) :
    ∃ B' : OpenBook o, IsSupportingOpenBook o α B'.binding B'.proj ∧
      B'.numBinding < B.numBinding := by
  obtain ⟨hsm, -, T, hT, hπ⟩ := B.isOpenBook
  obtain ⟨d, F, δ, Q, b, hF, hQ, -⟩ := exists_arcBasis B.numBinding_pos hT hsm hπ
  obtain ⟨i, j₁, j₀, t₁, t₀, hne, h1, h0⟩ := exists_ne_of_isPageCut hF hQ hn
  obtain ⟨s, Φ, ε, k₁, k₀, u₁, u₀, c₁, c₀, hs, hΦ, -, hc₁, hc₀, h1', h0', he₁, he₀⟩ :=
    exists_isTwistBox B.isOpenBook hT hπ hF i isOpen_univ fun _ _ => mem_univ _
  have hk : k₁ ≠ k₀ := by
    rw [(B.binding.injective (h1'.symm.trans h1)).1, (B.binding.injective (h0'.symm.trans h0)).1]
    exact hne
  obtain ⟨χ, a, h⟩ := exists_isTwist 1 hΦ.pos
  obtain ⟨B', hB', hcar, -⟩ := exists_isSupportingOpenBook_twist hB hs hΦ h
  obtain ⟨S, hS, hsub, hcov⟩ := exists_cover_of_odd hs hΦ h odd_one hk hc₁ hc₀ he₁ he₀
  refine ⟨B', hB', (card_le_of_cover B'.binding (Finset.univ.erase k₀) hS (hcar ▸ hsub)
    (hcar ▸ hcov)).trans_lt ?_⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have := B.numBinding_pos
  omega

/-- Every contact form has a supporting open book with connected binding. -/
theorem exists_numBinding_eq_one (hα : IsContactForm o α) :
    ∃ B : OpenBook o, IsSupportingOpenBook o α B.binding B.proj ∧ B.numBinding = 1 := by
  obtain ⟨B, hB⟩ := ContactOpenBook.exists_supportingOpenBook hα
  induction hn : B.numBinding using Nat.strong_induction_on generalizing B with
  | _ n ih =>
    rcases lt_or_ge B.numBinding 2 with h | h
    · exact ⟨B, hB, by have := B.numBinding_pos; omega⟩
    · obtain ⟨B', hB', hlt⟩ := exists_numBinding_lt B hB h
      exact ih _ (hn ▸ hlt) B' hB' rfl

/-- **The genus grows near the binding.**  A supporting open book with connected binding can be
changed inside one compact part of a given neighbourhood of the binding, so that it supports the
same contact form, has connected binding and pages of any given large genus. -/
theorem exists_isCompact_forall_genus {L : Knot.Link (𝓡 3) M 1} {π : M → ℂ}
    (hB : IsSupportingOpenBook o α L π) {O : Set M} (hO : IsOpen O) (hLO : L.carrier ⊆ O) :
    ∃ (C : Set M) (g₀ : ℕ), IsCompact C ∧ C ⊆ O ∧ ∀ g, g₀ ≤ g →
      ∃ (K : Knot.Link (𝓡 3) M 1) (θ : M → ℂ), IsSupportingOpenBook o α K θ ∧ K.carrier ⊆ C ∧
        (∀ x ∉ C, θ x = π x) ∧ Surface.IsOfType ↥({q | θ q = 1} \ range (K 0)) g 0 1 := by
  obtain ⟨hsm, -, T, hT, hπ⟩ := hB.2.1
  obtain ⟨d, F, δ, Q, b, hF, hQ, hd⟩ := exists_arcBasis one_pos hT hsm hπ
  have hS : IsStripBook o T π δ F := ⟨one_pos, hB.2.1, hT, hπ, hF, ⟨Q, b, hQ⟩, hd⟩
  obtain ⟨g₀, rfl, -⟩ := hS.exists_isOfType_page
  -- a box near the binding, off the strips
  obtain ⟨j, t, ht⟩ := hF.exists_core_ne one_pos
  have hW : IsOpen (O ∩ (⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1))ᶜ) :=
    hO.inter (isClosed_iUnion_of_finite fun i => ((isCompact_Icc.prod
      isCompact_Icc).image_of_continuousOn (hF.continuousOn i)).isClosed).isOpen_compl
  obtain ⟨G, hG, hGW⟩ := exists_isStripSystem_tube T hπ (hW.mem_nhds (x := L j t)
    ⟨hLO (mem_iUnion.2 ⟨j, mem_range_self t⟩), fun h => by
      obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
      exact ht i p hp (he.trans (T.core j t).symm)⟩)
  obtain ⟨s, Φ, ε, k₁, k₀, u₁, u₀, c₁, c₀, hs, hΦ, hΦW, -⟩ :=
    exists_isTwistBox hB.2.1 hT hπ hG () hW fun s hs => hGW (s, 0) ⟨hs, by norm_num⟩
  refine ⟨L.carrier ∪ Φ '' twistCore ε, g₀, L.isCompact_carrier.union ((isCompact_twistCore
    ε).image_of_continuousOn fun p hp => (hΦ.isLocalDiffeomorphAt p (twistCore_subset_box hΦ.pos
      hp)).contMDiffAt.continuousAt.continuousWithinAt), union_subset hLO ((image_mono
        (twistCore_subset_box hΦ.pos)).trans (hΦW.trans inter_subset_left)), fun g hg => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨χ, a, n', L', T', ρ', δ', F', h, hs', hS'⟩ := hS.exists_isTwist hs hΦ
    (fun i p hp hpΦ => (hΦW hpΦ).2 (mem_iUnion.2 ⟨i, p, hp, rfl⟩)) (2 * n)
  obtain ⟨⟨m, hm, K, θ, hKθ⟩, hB', hcar, hθ⟩ := exists_isSupportingOpenBook_twist hB hs hΦ h
  change K.carrier = _ at hcar
  change θ = _ at hθ
  change IsSupportingOpenBook o α K θ at hB'
  have hcar' : L'.carrier = {x | twist χ a s Φ ε x = 0} := by
    ext x
    exact (hs'.eq_zero_iff x).symm
  -- the binding is connected
  obtain ⟨f, hf, hfz⟩ := hΦ.exists_image_eq_zeros h (even_two_mul n)
  have hconn : IsPreconnected {x | twist χ a s Φ ε x = 0} := by
    rw [hfz]
    refine IsPreconnected.image ?_ f hf
    have hz : {x | s x = 0} = range (L 0) := by
      ext x
      rw [mem_ofPred_eq, hs.eq_zero_iff, mem_iUnion, Fin.exists_fin_one]
    rw [hz]
    exact isPreconnected_range (L.contMDiff 0).continuous
  have hone : ∀ {k : ℕ} (J : Knot.Link (𝓡 3) M k), J.carrier = {x | twist χ a s Φ ε x = 0} →
      k ≤ 1 := fun J hJ => by
    simpa using card_le_of_cover J {()} (S := fun _ : Unit => J.carrier) (fun _ => hJ ▸ hconn)
      (fun _ => le_rfl) fun x hx => mem_iUnion₂.2 ⟨(), by simp, hx⟩
  obtain rfl : m = 1 := le_antisymm (hone K hcar) hm
  obtain rfl : n' = 1 := le_antisymm (hone L' hcar') hS'.pos
  obtain ⟨g, hg, hP⟩ := hS'.exists_isOfType_page
  obtain rfl : g = g₀ + n := by omega
  have hK : ∀ J : Knot.Link (𝓡 3) M 1, J.carrier = range (J 0) := fun J => ciSup_unique
  refine ⟨K, θ, hB', fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [hcar] at hx
    by_contra hc
    have h3 : s x = 0 := (hΦ.twist_of_notMem h fun h4 => hc (Or.inr h4)).symm.trans hx
    exact hc (Or.inl ((hs.eq_zero_iff x).1 h3))
  · rw [hθ, ← hs.div_norm fun h1 => hx (Or.inl h1)]
    dsimp only
    rw [hΦ.twist_of_notMem h fun h1 => hx (Or.inr h1)]
  · have h1 : {q | θ q = 1} \ range (K 0) = {q | ρ' q = 1} \ range (L' 0) := by
      rw [← hK, ← hK, hcar, ← hcar']
      ext x
      refine and_congr_left fun hx => ?_
      rw [mem_ofPred_eq, mem_ofPred_eq, hθ, ← hs'.div_norm hx]
    rwa [h1]

/-- **Supporting open books with connected binding and large genus.** -/
theorem exists_supportingOpenBook_genus_ge (hα : IsContactForm o α) (N : ℕ) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (π : M → ℂ) (g : ℕ), IsSupportingOpenBook o α K π ∧ N ≤ g ∧
      Surface.IsOfType ↥({q | π q = 1} \ range (K 0)) g 0 1 := by
  obtain ⟨⟨n, hn, L, π, hLπ⟩, hB, h1⟩ := exists_numBinding_eq_one hα
  obtain rfl : n = 1 := h1
  obtain ⟨C, g₀, -, -, h⟩ := exists_isCompact_forall_genus hB isOpen_univ (subset_univ _)
  obtain ⟨K, θ, hK, -, -, hP⟩ := h (max g₀ N) (le_max_left _ _)
  exact ⟨K, θ, _, hK, le_max_right _ _, hP⟩

/-- **Supporting open books with connected binding.** -/
theorem exists_supportingOpenBook_connected (hα : IsContactForm o α) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (π : M → ℂ) (g : ℕ), IsSupportingOpenBook o α K π ∧ 2 ≤ g ∧
      Surface.IsOfType ↥({q | π q = 1} \ range (K 0)) g 0 1 :=
  exists_supportingOpenBook_genus_ge hα 2

end FurtherProofs.ContactClass.HalfTwist
