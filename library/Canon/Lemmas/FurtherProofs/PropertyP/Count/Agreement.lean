/-
Insertions whose points can be moved to the same surfaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Cut
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Thin

/-!
# Insertions at the same surfaces

Two families of insertions in general position, whose points can be moved to the same surfaces, have
the same number of solutions: both are compared with thin insertions.

## Main definitions

* `FurtherProofs.PropertyP.IsRegularPair P C`: a perturbation and insertions in general position.
* `FurtherProofs.PropertyP.Insertions.IsJoined C W p h u`: the points can be moved to the zeros of
  the functions `p i`.
* `FurtherProofs.PropertyP.Insertions.IsSpread C D`: no point lies in many of the regions.

## Main result

* `FurtherProofs.PropertyP.insertionCount_eq_of_isJoined`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace}

/-- A perturbation along the slices of necks and insertions in general position. -/
structure IsRegularPair {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : Perturbation (I := 𝓡 4) X.frame pairTwist) (C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ) :
    Prop where
  hasCompactDomain : P.HasCompactDomain
  exists_isSlicedBy : ∃ (r : ℝ) (S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r), P.IsSlicedBy S
  isAdmissible : C.IsAdmissible P
  isInGeneralPosition : IsInGeneralPosition X.isLocalFrameOn P C
  smul_mem_region (i : ι) (g : Fin 2 → ℤˣ) {x : X} : x ∈ C.region i → g • x ∈ C.region i

/-- The points of the insertions lie in the set `W`, and there they can be moved to the zeros of the
functions `p i`. -/
structure Insertions.IsJoined {ι κ : Type} (C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ) (W : Set X)
    (p : ι → X → ℂ) (h : ι → ℝ × X → ℂ) (u : ι → X → ℂ) : Prop where
  isMotion : IsMotion X (fun i => C.domain i ∩ W) h p u
  apply_zero (i : ι) {x : X} : x ∈ C.domain i → h i (0, x) = C.place i x
  mem (i : ι) {x : X} : x ∈ C.domain i → C.place i x = 0 → x ∈ W

/-- The domains of the insertions lie in disjoint sets `D i`, and outside of these the regions are
disjoint. -/
structure Insertions.IsSpread {ι κ : Type} (C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ)
    (D : ι → Set X) : Prop where
  subset (i : ι) : C.domain i ⊆ D i
  disjoint : Pairwise fun i j => Disjoint (D i) (D j)
  disjoint_region : Pairwise fun i j => Disjoint (C.region i \ D i) (C.region j \ D j)

/-- **Comparison with thin insertions.** -/
theorem exists_comparison_isThin (hX : X.IsConnected) (B : ℝ) (m : ℕ) : ∃ E₀,
    ∀ {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {ι κ : Type} [Fintype ι] [Fintype κ]
      {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ} {W : Set X} {p : ι → X → ℂ} {h : ι → ℝ × X → ℂ}
      {u : ι → X → ℂ}, Fintype.card ι = m → P.IsNearTo 0 B → IsRegularPair P C →
      IsFreePart X P W → C.IsJoined W p h u → ∃ (T₀ δ : ℝ) (V L : ι → Set X), 0 < δ ∧
        (∀ i, (IsOpen (V i) ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V i, g • x ∈ V i) ∧
          IsCompact (closure (V i)) ∧ closure (V i) ⊆ C.domain i ∩ W) ∧ (IsCompact (L i) ∧
            L i ⊆ V i) ∧ ∀ x ∈ C.domain i ∩ W, p i x = 0 → x ∈ V i) ∧
        ∀ {k : Fin X.card} {E T T' T₁ ε : ℝ} {κ' : Type} [Fintype κ']
          {P' : Perturbation (I := 𝓡 4) X.frame pairTwist}
          {C' : Insertions X.frame (Fin 2 → ℤˣ) ι κ' ℂ} {K M N O M' N' : ι → Set X}
          {A₀ : Fin 4 → X → ℍ[ℝ]}, T₀ ≤ T → T ≤ T' → T' < T₁ → IsTubeSystem X W M N O E T T' →
          IsTubeSystem X W M' N' C'.region E T T' → E₀ ≤ E → C'.IsThin P' k K p ε T₁ →
          ε < δ → ε ≤ B → (∀ i, L i ⊆ M i ∧ C'.domain i ⊆ V i ∧ V i ⊆ K i) →
          (∀ x, {i | x ∈ C.region i ∪ (O i ∪ C'.region i)}.ncard ≤ 3) → IsTrivialFarOut X A₀ →
          (∃ D, IsLinearization X.isLocalFrameOn
            (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧ D.toLinearMap.index = 2 * m) →
          insertionCount P C A₀ X.isTwist X.isComplexField =
            insertionCount P' C' A₀ X.isTwist X.isComplexField := by
  obtain ⟨E₀, hE₀⟩ := exists_comparison hX B m
  refine ⟨E₀, fun {P ι κ} _ _ {C W p h u} hm hPB hC hW hh => ?_⟩
  obtain ⟨r, S, hS⟩ := hC.exists_isSlicedBy
  obtain ⟨V, L, δ, hδ, hV, key⟩ := hE₀ hm hh.isMotion
  have hτ := X.isEndSystem.contMDiff.continuous
  have h0 : ∀ i, ∀ x ∈ C.domain i, C.place i x = 0 → x ∈ V i := fun i x hx hx0 =>
    (hV i).2.2 0 (by simp) x ⟨hx, hh.mem i hx hx0⟩ ((hh.apply_zero i hx).trans hx0)
  -- bounded domains and regions
  have hZ : ∀ i, IsCompact {x | x ∈ C.domain i ∧ C.place i x = 0} := fun i => by
    convert ((hh.isMotion.isCompact i).inter_right (isClosed_eq continuous_fst continuous_const :
      IsClosed {z : ℝ × X | z.1 = 0})).image continuous_snd using 1
    refine Set.ext fun x => ⟨fun hx => ⟨(0, x), ⟨⟨by simp, ⟨hx.1, hh.mem i hx.1 hx.2⟩,
      (hh.apply_zero i hx.1).trans hx.2⟩, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨⟨t, x⟩, ⟨⟨-, h2, h3⟩, rfl : t = 0⟩, rfl⟩
    exact ⟨h2.1, (hh.apply_zero i h2.1).symm.trans h3⟩
  have hsub : ∀ i, V i ⊆ C.domain i := fun i x hx => ((hV i).1.2.2.2 (subset_closure hx)).1
  obtain ⟨w, T₀, hw, hcut⟩ := hC.isAdmissible.exists_isSimilar_cut X.isLocalFrameOn hτ hZ
    (fun i => (hV i).1.1) hsub (fun i => by
      obtain ⟨T, hT⟩ := ((hV i).1.2.2.1.image hτ).bddAbove
      exact ⟨T, fun x hx => hT ⟨x, subset_closure hx, rfl⟩⟩) h0
  refine ⟨max T₀ (max r 0 + 1), δ, V, L, hδ, fun i => ⟨(hV i).1, (hV i).2.1, fun x hx hx0 =>
    (hV i).2.2 1 (by simp) x hx (by rw [(hh.isMotion.apply_one i hx).2, hx0, mul_zero])⟩,
    fun {k E T T' T₁ ε κ'} _ {P' C' K M N O M' N' A₀} hT hTT' hT₁ hO hR hE h' hε hεB hK hcard hA₀
      hind => ?_⟩
  obtain ⟨hC₁, hs⟩ := hcut T ((le_max_left _ _).trans hT)
  have hT₂ : max r 0 < T := (lt_add_one _).trans_le ((le_max_right _ _).trans hT)
  have hT₃ : max r 0 < T₁ := hT₂.trans (hTT'.trans_lt hT₁)
  obtain ⟨r', S', hS', hSS'⟩ := h'.isExtended.exists_isSlicedBy (S := S.later (le_max_left r 0))
    (le_max_right r 0) hT₃ .zero
  have hP' := h'.isTimedPair hR hT₁ ((le_max_right r 0).trans_lt hT₃) hεB
  have hP'T : ∀ x ∈ P'.support, T' < X.time x := fun x hx => hT₁.trans_le
    ((h'.isExtended.mem_or_le_time ((le_max_right r 0).trans_lt hT₃) hx).resolve_left id)
  obtain ⟨hgen, hcount⟩ := hs.transfer hC.isAdmissible hC₁ hC.hasCompactDomain
  rw [← hcount A₀ hA₀.exists_norm_le]
  refine key
    { hasCompactDomain := hC.hasCompactDomain
      isNearTo := hPB
      notMem_Icc := fun {x} hx hx' =>
        ((hS.le_of_mem x hx).trans_lt ((le_max_left r 0).trans_lt hT₂)).not_ge hx'.1
      isAdmissible := hC₁
      isInGeneralPosition := hgen hC.isInGeneralPosition
      smul_mem_region := fun i g x hx => ⟨hC.smul_mem_region i g hx.1,
        (X.isEndSystem.smul g x).trans_lt hx.2⟩
      tsupport_subset := fun i k => (hw i k).2.trans (hC₁.domain_subset i)
      lt := fun i x hx => hx.2.trans_le hTT' } hP' ⟨r', S', hSS' P (hS.later _), hS'⟩
    ⟨fun i x hx => by
      rwa [show C.place i x - h i (0, x) = 0 by rw [hh.apply_zero i (hsub i hx), sub_self],
        norm_zero], fun i x _ => .rfl⟩
    (h'.isNear (fun i => (hK i).2.2) (fun i => (hK i).2.1) hε) hO hE (fun i => (hK i).1)
    (fun i => ((hC₁.domain_subset i).trans subset_union_left).trans subset_union_left)
    (fun i => disjoint_left.2 ?_) (fun x => (ncard_le_ncard (fun i hi => ?_) (toFinite _)).trans
      (hcard x)) hA₀ hind
  · rintro x ((hx | hx) | hx) (hx' | hx')
    · exact disjoint_left.1 (hC₁.disjoint_support i) hx hx'
    · exact ((hP'T x hx').trans hx.2).not_ge hTT'
    · exact disjoint_left.1 hW.disjoint (hR.closure_subset i (subset_closure hx)) hx'
    · exact (hP'T x hx').not_gt (hR.lt i hx)
    · exact disjoint_left.1 hW.disjoint (hO.closure_subset i (subset_closure hx)) hx'
    · exact (hP'T x hx').not_gt (hO.lt i hx)
  · exact hi.elim (.imp And.left .inr) fun h3 => .inr (.inl h3)

/-- **Two families of insertions** whose points can be moved to the same surfaces have the same
number of solutions. -/
theorem insertionCount_eq_of_isJoined (hX : X.IsConnected) {ι κ κ' : Type} [Fintype ι] [Fintype κ]
    [Fintype κ'] {P P' : Perturbation (I := 𝓡 4) X.frame pairTwist}
    {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ} {C' : Insertions X.frame (Fin 2 → ℤˣ) ι κ' ℂ}
    (hC : IsRegularPair P C) (hC' : IsRegularPair P' C') {D : ι → Set X} (hD : C.IsSpread D)
    (hD' : C'.IsSpread D) {W : Set X} (hW : IsFreePart X P W) (hW' : IsFreePart X P' W)
    {p : ι → X → ℂ} {h h' : ι → ℝ × X → ℂ} {u u' : ι → X → ℂ}
    (hp : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (p i) (C.domain i ∩ W ∪ C'.domain i ∩ W))
    (hpg : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ C.domain i ∩ W ∪ C'.domain i ∩ W, p i (g • x) = p i x)
    (hp0 : ∀ i, ∀ x ∈ W, p i x = 0 → (x ∈ C.domain i ↔ x ∈ C'.domain i)) (hh : C.IsJoined W p h u)
    (hh' : C'.IsJoined W p h' u') {A₀ : Fin 4 → X → ℍ[ℝ]} (hA₀ : IsTrivialFarOut X A₀)
    (hind : ∃ D, IsLinearization X.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧
        D.toLinearMap.index = 2 * Fintype.card ι) :
    insertionCount P C A₀ X.isTwist X.isComplexField =
      insertionCount P' C' A₀ X.isTwist X.isComplexField := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) (𝓡 4)
  obtain ⟨r, S, hS⟩ := hC.exists_isSlicedBy
  obtain ⟨r', S', hS'⟩ := hC'.exists_isSlicedBy
  obtain ⟨B₁, hB₁⟩ := Perturbation.exists_isNearTo_zero hS.le_of_mem
  obtain ⟨B₂, hB₂⟩ := Perturbation.exists_isNearTo_zero hS'.le_of_mem
  obtain ⟨E₁, hE₁⟩ := exists_comparison_isThin hX (max 1 (max B₁ B₂)) (Fintype.card ι)
  obtain ⟨E₂, hE₂⟩ := exists_isThin hX (Fintype.card ι)
  obtain ⟨T₁, δ₁, V₁, L₁, hδ₁, hV₁, h₁⟩ := hE₁ rfl
    (hB₁.mono ((le_max_left _ _).trans (le_max_right _ _))) hC hW hh
  obtain ⟨T₂, δ₂, V₂, L₂, hδ₂, hV₂, h₂⟩ := hE₁ rfl
    (hB₂.mono ((le_max_right _ _).trans (le_max_right _ _))) hC' hW' hh'
  set G : ι → Set X := fun i => C.domain i ∩ W ∪ C'.domain i ∩ W
  have hGo : ∀ i, IsOpen (G i) := fun i => (hh.isMotion.isOpen i).union (hh'.isMotion.isOpen i)
  have hGg : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ G i, g • x ∈ G i := fun i g x =>
    .imp (hh.isMotion.smul_mem i g) (hh'.isMotion.smul_mem i g)
  have hGD : ∀ i, G i ⊆ D i := fun i =>
    union_subset (inter_subset_left.trans (hD.subset i)) (inter_subset_left.trans (hD'.subset i))
  have hGW : ∀ i, G i ⊆ W := fun i => union_subset inter_subset_right inter_subset_right
  set K : ι → Set X := fun i => closure (V₁ i) ∪ closure (V₂ i)
  have hK : ∀ i, IsCompact (K i) := fun i => (hV₁ i).1.2.2.1.union (hV₂ i).1.2.2.1
  have hKG : ∀ i, K i ⊆ G i := fun i => union_subset_union (hV₁ i).1.2.2.2 (hV₂ i).1.2.2.2
  have hVK₁ : ∀ i, V₁ i ⊆ K i := fun i => subset_closure.trans subset_union_left
  have hVK₂ : ∀ i, V₂ i ⊆ K i := fun i => subset_closure.trans subset_union_right
  have hUo : ∀ i, IsOpen (V₁ i ∩ V₂ i) := fun i => (hV₁ i).1.1.inter (hV₂ i).1.1
  have hUg : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ V₁ i ∩ V₂ i, g • x ∈ V₁ i ∩ V₂ i := fun i g x hx =>
    ⟨(hV₁ i).1.2.1 g x hx.1, (hV₂ i).1.2.1 g x hx.2⟩
  -- the zeros of the functions `p i`
  have h0 : ∀ i, ∀ x ∈ K i, p i x = 0 → x ∈ V₁ i ∩ V₂ i := fun i x hx hx0 => by
    have h3 : x ∈ C.domain i ∩ W ∧ x ∈ C'.domain i ∩ W := (hKG i hx).elim
      (fun h => ⟨h, (hp0 i x h.2 hx0).1 h.1, h.2⟩) fun h => ⟨⟨(hp0 i x h.2 hx0).2 h.1, h.2⟩, h⟩
    exact ⟨(hV₁ i).2.2 x h3.1 hx0, (hV₂ i).2.2 x h3.2 hx0⟩
  have hZ : ∀ i, IsCompact (K i ∩ p i ⁻¹' {0}) := fun i => (hK i).of_isClosed_subset
    (((hp i).continuousOn.mono (hKG i)).preimage_isClosed_of_isClosed (hK i).isClosed
      isClosed_singleton) inter_subset_left
  obtain ⟨ε, hε, hε₁, hε₂, hε1⟩ : ∃ ε > 0, ε < δ₁ ∧ ε < δ₂ ∧ ε ≤ 1 :=
    ⟨min 1 (min δ₁ δ₂) / 2, by positivity, by
      have := (min_le_right 1 (min δ₁ δ₂)).trans (min_le_left _ _)
      linarith, by
      have := (min_le_right 1 (min δ₁ δ₂)).trans (min_le_right _ _)
      linarith, by
      have := min_le_left 1 (min δ₁ δ₂)
      linarith⟩
  obtain ⟨O, R, T, hT, hO, hR, hOR⟩ := hW.exists_isTubeSystem hX (L := fun i => L₁ i ∪ L₂ i)
    (D := G) (L' := fun i => K i ∩ p i ⁻¹' {0}) (U := fun i => V₁ i ∩ V₂ i)
    (fun i => (hV₁ i).2.1.1.union (hV₂ i).2.1.1) (fun i => (union_subset_union
      ((hV₁ i).2.1.2.trans subset_closure) ((hV₂ i).2.1.2.trans subset_closure)).trans (hKG i))
    hGo hGW hGg hZ (fun i x hx => h0 i x hx.1 hx.2) hUo
    (fun i => (inter_subset_left.trans (hVK₁ i)).trans (hKG i)) hUg (max E₁ E₂) (max T₁ T₂)
  obtain ⟨ν, _, C₀, P₀, hC₀R, hC₀, hthin⟩ := hE₂ rfl hR (le_max_right _ _)
    (fun i j hij => (hD.disjoint hij).mono
      (((inter_subset_left.trans (hVK₁ i)).trans (hKG i)).trans (hGD i))
      (((inter_subset_left.trans (hVK₁ j)).trans (hKG j)).trans (hGD j)))
    (K := K) (D := fun i => V₁ i ∩ V₂ i ∩ R i) hGo hp hpg hK hKG
    (fun i => (hUo i).inter (hR.isOpen i)) (fun i g x hx => ⟨hUg i g x hx.1, hR.smul_mem i g hx.2⟩)
    (fun i x hx => ⟨hVK₁ i hx.1.1, hx.2⟩) (fun i x hx hx0 => ⟨h0 i x hx hx0, hR.subset i ⟨hx, hx0⟩⟩)
    ⟨0, hX.1⟩ (T + 1) ε hε
  rw [← hC₀R] at hR hOR
  have hOD : Pairwise fun i j => Disjoint ((O i ∪ C₀.region i) \ D i) ((O j ∪ C₀.region j) \ D j) :=
    fun i j hij => (hOR hij).mono (sdiff_subset_sdiff_right (hGD i))
      (sdiff_subset_sdiff_right (hGD j))
  have hC₀V : ∀ i, C₀.domain i ⊆ V₁ i ∩ V₂ i := fun i => hC₀ ▸ inter_subset_left
  exact (h₁ (le_max_left _ _) hT (lt_add_one T) hO hR (le_max_left _ _) hthin hε₁
    (hε1.trans (le_max_left _ _)) (fun i => ⟨subset_union_left, (hC₀V i).trans inter_subset_left,
      hVK₁ i⟩) (ncard_union_le_three hD.disjoint hD.disjoint_region hOD) hA₀ hind).trans
    (h₂ (le_max_right _ _) hT (lt_add_one T) hO hR (le_max_left _ _) hthin hε₂
      (hε1.trans (le_max_left _ _)) (fun i => ⟨subset_union_right,
        (hC₀V i).trans inter_subset_right, hVK₂ i⟩)
      (ncard_union_le_three hD.disjoint hD'.disjoint_region hOD) hA₀ hind).symm

end FurtherProofs.PropertyP
