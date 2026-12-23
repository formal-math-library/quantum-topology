/-
The number of solutions does not depend on its data.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Agreement
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Existence
import Canon.Lemmas.FurtherProofs.PropertyP.Count.TrivialIndex

/-!
# Independence of the data

The number of solutions at given places is the number of solutions with any insertions in general
position near the surfaces of these places.

## Main definition

* `FurtherProofs.PropertyP.Insertions.IsAtWithin C D`: insertions at the places in a list, such
  that the regions may also meet in the sets `D i`.

## Main results

* `FurtherProofs.PropertyP.insertionCount_eq_number`
* `FurtherProofs.PropertyP.IsCountData.insertionCount_eq`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace}

/-- Insertions whose points are joined to given surfaces by a linear homotopy. -/
theorem Insertions.isJoined_of_isCompact {ι κ : Type} [Fintype ι] [Fintype κ]
    {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ}
    (hC : C.IsAdmissible P) (hG : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ C.domain i, g • x ∈ C.domain i)
    {W : Set X} (hW : IsOpen W) (hGW : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W) {p : ι → X → ℂ}
    (hp : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (p i) (C.domain i))
    (hcpt : ∀ i, IsCompact {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ C.domain i ∧
      (1 - z.1) • p i z.2 + z.1 • C.place i z.2 = 0})
    (hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C.domain i,
      (1 - t) • p i x + t • C.place i x = 0 → x ∈ W) :
    C.IsJoined W p (fun i z => (1 - z.1) • C.place i z.2 + z.1 • p i z.2) fun _ _ => 1 := by
  have h1 : ∀ {i} {t : ℝ} {x : X}, (1 - t) • C.place i x + t • p i x =
      (1 - (1 - t)) • p i x + (1 - t) • C.place i x := fun {i t x} => by
    rw [sub_sub_cancel, add_comm]
  have h2 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  refine ⟨⟨fun i => (hC.isOpen_domain i).inter hW, fun i g x hx => ⟨hG i g x hx.1, hGW g x hx.2⟩,
    fun i => ?_, fun i => contMDiffOn_const, fun i x hx => ⟨one_ne_zero, by simp⟩, fun i => ?_⟩,
    fun i x hx => by simp, fun i x hx h0 => hmem i 1 (by simp) x hx (by simp [h0])⟩
  · have h3 : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ fun z : ℝ × X => z.1 := contMDiff_fst
    exact ((contMDiff_const.sub h3).smul
      ((hC.contMDiff_place i).comp contMDiff_snd)).contMDiffOn.add (h3.contMDiffOn.smul
        ((hp i).comp contMDiffOn_snd fun z hz => hz.2.1))
  · convert (hcpt i).image ((continuous_const.sub continuous_fst).prodMk continuous_snd :
      Continuous fun z : ℝ × X => (1 - z.1, z.2)) using 1
    refine Set.ext fun ⟨t, x⟩ => ⟨fun hz => ⟨(1 - t, x), ⟨h2 hz.1, hz.2.1.1, h1.symm.trans hz.2.2⟩,
      Prod.ext (sub_sub_cancel 1 t) rfl⟩, ?_⟩
    rintro ⟨⟨s, y⟩, ⟨hs, hy, h0⟩, h3⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h3
    refine ⟨h2 hs, ⟨hy, hmem i s hs y hy h0⟩, ?_⟩
    show (1 - (1 - s)) • C.place i y + (1 - s) • p i y = 0
    rw [sub_sub_cancel, add_comm]
    exact h0

variable {l : List (Place X.toPiece)} {κ : Type}
  {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
  {C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ} {A₀ : Fin 4 → X → ℍ[ℝ]}

/-- The insertions are at the places in the list `l`, and outside the sets `D i`, which contain
their domains, the paths run in disjoint sets. -/
structure Insertions.IsAtWithin (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ)
    (D : Fin l.length → Set X) : Prop where
  smul_mem_region (i : Fin l.length) (g : Fin 2 → ℤˣ) {x : X} : x ∈ C.region i → g • x ∈ C.region i
  smul_mem_domain (i : Fin l.length) (g : Fin 2 → ℤˣ) {x : X} : x ∈ C.domain i → g • x ∈ C.domain i
  domain_subset (i : Fin l.length) : C.domain i ⊆ (l.get i).region
  zeros_subset (i : Fin l.length) : (l.get i).zeros ⊆ C.domain i
  isCompact (i : Fin l.length) : IsCompact {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ C.domain i ∧
    (1 - z.1) • (l.get i).toFun z.2 + z.1 • C.place i z.2 = 0}
  subset (i : Fin l.length) : C.domain i ⊆ D i
  disjoint {i j : Fin l.length} : i ≠ j → Disjoint (D i) (D j)
  disjoint_region {i j : Fin l.length} : i ≠ j → Disjoint (C.region i \ D i) (C.region j \ D j)

theorem Insertions.IsAt.isAtWithin (h : C.IsAt l) : C.IsAtWithin C.domain :=
  ⟨h.smul_mem_region, h.smul_mem_domain, h.domain_subset, h.zeros_subset, h.isCompact,
    fun _ => subset_rfl, h.disjoint_domain, h.disjoint_region⟩

variable [Fintype κ]

/-- **Comparison with late perturbations.** -/
theorem exists_insertionCount_eq_of_isThin (hX : X.IsConnected) (hdom : P.HasCompactDomain)
    (hS : ∃ (r : ℝ) (S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r), P.IsSlicedBy S)
    (hC : C.IsAdmissible P) {D : Fin l.length → Set X} (hD : C.IsAtWithin D) {W : Set X}
    (hW : IsFreePart X P W) (hDW : ∀ i, C.domain i ⊆ W)
    (hgen : IsInGeneralPosition X.isLocalFrameOn P C) (hA₀ : IsTrivialFarOut X A₀)
    (hind : ∃ D, IsLinearization X.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧ D.toLinearMap.index = 2 * l.length) :
    ∃ T₀, ∀ {T ε : ℝ} {κ' : Type} [Fintype κ'] {P' : Perturbation (I := 𝓡 4) X.frame pairTwist}
      {C' : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ' ℂ} {K : Fin l.length → Set X}
      {k : Fin X.card}, T₀ < T → C'.IsThin P' k K (fun i => (l.get i).toFun) ε T → C'.IsAt l →
      (∀ i, C'.domain i ⊆ C.domain i ∧ C'.region i ⊆ {x | X.time x < T}) →
      insertionCount P C A₀ X.isTwist X.isComplexField =
        insertionCount P' C' A₀ X.isTwist X.isComplexField := by
  obtain ⟨T₀, hT₀⟩ := hW.exists_subset
  choose S hS' using fun i => ((hD.isCompact i).image
    (X.isEndSystem.contMDiff.continuous.comp continuous_snd)).bddAbove
  obtain ⟨R, hR⟩ := (finite_range S).bddAbove
  refine ⟨max (max T₀ 0) R, fun {T ε κ'} _ {P' C' K k} hT h' hat hC' => ?_⟩
  have hT0 : max T₀ 0 < T := (le_max_left _ _).trans_lt hT
  obtain ⟨W', hW'W, hW', hfree⟩ := hW.exists_of_isExtended h'.isExtended (le_max_right T₀ 0)
    (fun x hx => hT₀ ((le_max_left T₀ 0).trans_lt hx)) hT0
  have hf : IsFreePart X P W' := hfree P subset_union_left
  refine insertionCount_eq_of_isJoined hX ⟨hdom, hS, hC, hgen, hD.smul_mem_region⟩
    ⟨h'.hasCompactDomain, h'.exists_isSlicedBy ((le_max_right T₀ 0).trans_lt hT0), h'.isAdmissible,
      h'.isInGeneralPosition, hat.smul_mem_region⟩
    (D := D) ⟨hD.subset, fun i j => hD.disjoint, fun i j => hD.disjoint_region⟩
    ⟨fun i => (hC' i).1.trans (hD.subset i), fun i j => hD.disjoint, fun i j hij => ?_⟩ hf
    (hfree P' fun x hx => .inr ⟨hx, id⟩) (p := fun i => (l.get i).toFun)
    (fun i => (l.get i).contMDiffOn.mono
      (union_subset (inter_subset_left.trans (hD.domain_subset i))
        (inter_subset_left.trans (hat.domain_subset i))))
    (fun i g x hx => (l.get i).apply_smul g (hx.elim (fun h => hD.domain_subset i h.1)
      fun h => hat.domain_subset i h.1))
    (fun i x _ h0 => ⟨fun hx => hat.zeros_subset i ⟨hD.domain_subset i hx, h0⟩,
      fun hx => (hC' i).1 hx⟩)
    (Insertions.isJoined_of_isCompact hC (fun i g x => hD.smul_mem_domain i g) hf.isOpen
      (fun g x => hf.smul_mem g) (fun i => (l.get i).contMDiffOn.mono (hD.domain_subset i))
      hD.isCompact fun i t ht x hx h0 => hW' x (hDW i hx) ?_)
    (Insertions.isJoined_of_isCompact h'.isAdmissible (fun i g x => hat.smul_mem_domain i g)
      hf.isOpen (fun g x => hf.smul_mem g)
      (fun i => (l.get i).contMDiffOn.mono (hat.domain_subset i)) hat.isCompact
      fun i t ht x hx h0 => hW' x (hDW i ((hC' i).1 hx))
        ((hC' i).2 (h'.isAdmissible.domain_subset i hx))) hA₀ (by rwa [Fintype.card_fin])
  · have h1 : ∀ i, C'.region i \ D i ⊆ C'.region i \ C'.domain i := fun i =>
      sdiff_subset_sdiff_right ((hC' i).1.trans (hD.subset i))
    exact (hat.disjoint_region hij).mono (h1 i) (h1 j)
  · exact ((hS' i ⟨(t, x), ⟨ht, hx, h0⟩, rfl⟩).trans (hR (mem_range_self i))).trans_lt
      ((le_max_right _ _).trans_lt hT)

/-- **Independence.**  The number is the number of solutions with any insertions at the places. -/
theorem insertionCount_eq_number (hX : X.IsConnected) (hl : IsSeparated l)
    (hdom : P.HasCompactDomain)
    (hS : ∃ (r : ℝ) (S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r), P.IsSlicedBy S)
    (hC : C.IsAdmissible P) {D : Fin l.length → Set X} (hD : C.IsAtWithin D) {W : Set X}
    (hW : IsFreePart X P W) (hDW : ∀ i, C.domain i ⊆ W)
    (hgen : IsInGeneralPosition X.isLocalFrameOn P C) (hA₀ : IsTrivialFarOut X A₀)
    (hind : ∃ D, IsLinearization X.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧ D.toLinearMap.index = 2 * l.length) :
    insertionCount P C A₀ X.isTwist X.isComplexField = number X l := by
  obtain ⟨T₀, h₀⟩ := exists_insertionCount_eq_of_isThin hX hdom hS hC hD hW hDW hgen hA₀ hind
  have key : ∀ {N : Fin l.length → Set X}, (∀ i, IsOpen (N i)) →
      (∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ N i, g • x ∈ N i) → (∀ i, (l.get i).zeros ⊆ N i) →
      ∀ T₀, ∃ (T : ℝ) (κ : Type) (_ : Fintype κ) (P : Perturbation (I := 𝓡 4) X.frame pairTwist)
        (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ) (K : Fin l.length → Set X),
          T₀ < T ∧ C.IsThin P ⟨0, hX.1⟩ K (fun i => (l.get i).toFun) 1 T ∧ C.IsAt l ∧
            ∀ i, C.domain i ⊆ N i ∧ C.region i ⊆ {x | X.time x < T} := fun hN hGN hlN T₀ => by
    obtain ⟨T, κ, _, P, C, K, hT, h, hC, h'⟩ := exists_isAt hX hl hX.isFreePart hN hGN
      (fun i => subset_inter (hlN i) (subset_univ _)) ⟨0, hX.1⟩ T₀ one_pos
    exact ⟨T, κ, inferInstance, P, C, K, hT, h, hC, fun i =>
      ⟨(h' i).1, fun x hx => ((h' i).2 hx).2⟩⟩
  have hcount : ∃ N, IsCount X l N := by
    obtain ⟨T, κ, _, P, C, K, hT, h, hC, h'⟩ := key (fun i => isOpen_univ)
      (fun i g x _ => mem_univ _) (fun i => subset_univ _) 0
    exact ⟨_, κ, inferInstance, P, C, A₀,
      h.isCountData hT (fun i => (h' i).2) hX hC hA₀ hind, rfl⟩
  rw [number, dif_pos hcount]
  obtain ⟨κ₁, _, P₁, C₁, A₁, h₁, hN⟩ := hcount.choose_spec
  obtain ⟨W₁, hW₁, hDW₁⟩ := h₁.exists_isFreePart
  have h₁' := h₁.isAt.isAtWithin
  obtain ⟨T₁, hT₁⟩ := exists_insertionCount_eq_of_isThin hX h₁.hasCompactDomain
    h₁.exists_isSlicedBy h₁.isAdmissible h₁' hW₁ hDW₁ h₁.isInGeneralPosition hA₀ hind
  obtain ⟨T, κ', _, P', C', K, hT, h', hC', hCD'⟩ := key
    (fun i => (hC.isOpen_domain i).inter (h₁.isAdmissible.isOpen_domain i))
    (fun i g x hx => ⟨hD.smul_mem_domain i g hx.1, h₁'.smul_mem_domain i g hx.2⟩)
    (fun i => subset_inter (hD.zeros_subset i) (h₁'.zeros_subset i)) (max T₀ T₁)
  obtain ⟨N, hN'⟩ := X.exists_structureFunction_le
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  obtain ⟨D₀, hD₀, hi₀⟩ := hind
  obtain ⟨D₁, hD₁, hi₁⟩ := h₁.exists_index_eq
  rw [← hN, insertionCount_eq_of_inClass X.isTwist hK₀ X.denseRange_smoothJet h₁.isAdmissible
      X.isComplexField h₁.hasCompactDomain X.isExhaustion hN' hA₀.exists_norm_le
        h₁.isTrivialFarOut.exists_norm_le (h₁.isTrivialFarOut.inClass_of_index_eq hX hA₀ hD₁ hD₀
          (hi₁.trans hi₀.symm)),
    h₀ ((le_max_left _ _).trans_lt hT) h' hC' fun i =>
      ⟨(hCD' i).1.trans inter_subset_left, (hCD' i).2⟩,
    hT₁ ((le_max_right _ _).trans_lt hT) h' hC' fun i =>
      ⟨(hCD' i).1.trans inter_subset_right, (hCD' i).2⟩]

theorem number_eq_zero (h : ∀ A₀, IsTrivialFarOut X A₀ → ¬∃ D, IsLinearization X.isLocalFrameOn
    (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧ D.toLinearMap.index = 2 * l.length) :
    number X l = 0 := by
  rw [number, dif_neg]
  rintro ⟨N, κ, _, P, C, A₀, h', -⟩
  exact h A₀ h'.isTrivialFarOut h'.exists_index_eq

theorem IsCountData.insertionCount_eq (h : IsCountData X l P C A₀) (hX : X.IsConnected)
    (hl : IsSeparated l) : insertionCount P C A₀ X.isTwist X.isComplexField = number X l :=
  insertionCount_eq_number hX hl h.hasCompactDomain h.exists_isSlicedBy h.isAdmissible
    h.isAt.isAtWithin h.exists_isFreePart.choose_spec.1 h.exists_isFreePart.choose_spec.2
      h.isInGeneralPosition h.isTrivialFarOut h.exists_index_eq

end FurtherProofs.PropertyP
