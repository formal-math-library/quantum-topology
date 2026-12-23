/-
Insertions in general position with small perturbations far out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Comparison
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Overlap

/-!
# Thin insertions

Near given surfaces there are insertions in general position, in given regions with loops, such that
the perturbation consists of small terms far out on an end.

## Main definition

* `FurtherProofs.PropertyP.Insertions.IsThin`

## Main result

* `FurtherProofs.PropertyP.exists_isThin`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Insertions in general position whose points lie near the zeros of the functions `p i` in the
sets `K i`.  The perturbation consists of small terms on the end `k` after the time `T`. -/
structure Insertions.IsThin (C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ)
    (P : Perturbation (I := 𝓡 4) X.frame pairTwist) (k : Fin X.card) (K : ι → Set X)
    (p : ι → X → ℂ) (ε T : ℝ) : Prop where
  isExtended : Perturbation.IsExtended 0 k T P
  isNearTo : P.IsNearTo 0 ε
  isAdmissible : C.IsAdmissible P
  isInGeneralPosition : IsInGeneralPosition X.isLocalFrameOn P C
  runsIn (i : ι) (k : κ) : (C.path i k).RunsIn (C.region i)
  apply_smul (i : ι) (g : Fin 2 → ℤˣ) {x : X} : x ∈ C.domain i → C.place i (g • x) = C.place i x
  norm_place_sub_le (i : ι) {x : X} : x ∈ K i → ‖C.place i x - p i x‖ ≤ ε
  mem_domain (i : ι) {x : X} : x ∈ K i → C.place i x = 0 → x ∈ C.domain i
  isCompact (i : ι) : IsCompact {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ C.domain i ∧
    (1 - z.1) • p i z.2 + z.1 • C.place i z.2 = 0}

namespace Insertions.IsThin

variable {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ}
  {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {k : Fin X.card} {K : ι → Set X}
  {p : ι → X → ℂ} {ε T₁ : ℝ} (h : C.IsThin P k K p ε T₁)
include h

theorem hasCompactDomain : P.HasCompactDomain :=
  h.isExtended.hasCompactDomain Perturbation.hasCompactDomain_zero

theorem exists_isSlicedBy (hT : 0 < T₁) :
    ∃ (r : ℝ) (S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r), P.IsSlicedBy S := by
  obtain ⟨r, S, hS, -⟩ := h.isExtended.exists_isSlicedBy (r := 0) (S := default) le_rfl hT .zero
  exact ⟨r, S, hS⟩

theorem isTimedPair {W : Set X} {L U : ι → Set X} {B E T T' : ℝ}
    (hR : IsTubeSystem X W L U C.region E T T') (hT : T' < T₁) (h0 : 0 < T₁) (hε : ε ≤ B) :
    IsTimedPair P C B T T' where
  hasCompactDomain := h.hasCompactDomain
  isNearTo := h.isNearTo.mono hε
  notMem_Icc hx hx' :=
    (((h.isExtended.mem_or_le_time h0 hx).resolve_left id).trans hx'.2).not_gt hT
  isAdmissible := h.isAdmissible
  isInGeneralPosition := h.isInGeneralPosition
  smul_mem_region := hR.smul_mem
  tsupport_subset i k x hx := by
    have h1 := (h.isAdmissible.isTransportWeight i).tsupport_subset k hx
    have h2 := hR.smul_mem i (C.path i k).element⁻¹
      ((C.path i k).point_one h1 ▸ h.runsIn i k x h1 1)
    rwa [inv_smul_smul] at h2
  lt := hR.lt

theorem isNear {V : ι → Set X} {δ : ℝ} (hVK : ∀ i, V i ⊆ K i) (hV : ∀ i, C.domain i ⊆ V i)
    (hδ : ε < δ) : C.IsNear V p δ :=
  ⟨fun i _ hx => (h.norm_place_sub_le i (hVK i hx)).trans_lt hδ,
    fun i _ h0 => ⟨fun hx => h.mem_domain i (hVK i hx) h0, fun hx => hV i hx⟩⟩

end Insertions.IsThin

/-- **Existence of thin insertions** in given regions. -/
theorem exists_isThin (hX : X.IsConnected) (m : ℕ) : ∃ E₀, ∀ {ι : Type} [Fintype ι] {W : Set X}
    {L U R : ι → Set X} {E T T' : ℝ}, Fintype.card ι = m → IsTubeSystem X W L U R E T T' → E₀ ≤ E →
      (Pairwise fun i j => Disjoint (U i) (U j)) → ∀ {G K D : ι → Set X} {p : ι → X → ℂ},
      (∀ i, IsOpen (G i)) → (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (p i) (G i)) →
      (∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ G i, p i (g • x) = p i x) → (∀ i, IsCompact (K i)) →
      (∀ i, K i ⊆ G i) → (∀ i, IsOpen (D i)) → (∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ D i, g • x ∈ D i) →
      (∀ i, D i ⊆ K i ∩ R i) → (∀ i, ∀ x ∈ K i, p i x = 0 → x ∈ D i) →
      ∀ (k : Fin X.card) (T₁ : ℝ), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ)
        (C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ) (P : Perturbation (I := 𝓡 4) X.frame pairTwist),
          C.region = R ∧ C.domain = D ∧ C.IsThin P k K p ε T₁ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) (𝓡 4)
  obtain ⟨E₀, hE₀⟩ := exists_isInGeneralPosition_near X hX 0 m
  refine ⟨E₀, fun {ι} _ {W L U R E T T'} hm hR hE hU {G K D p} hG hp hpg hK hKG hD hDG hDK h0 k T₁ ε
    hε => ?_⟩
  have hZ : ∀ i, IsCompact (K i ∩ p i ⁻¹' {0}) := fun i => (hK i).of_isClosed_subset
    (((hp i).continuousOn.mono (hKG i)).preimage_isClosed_of_isClosed (hK i).isClosed
      isClosed_singleton) inter_subset_left
  choose L' hL' hZL' hLD' using fun i =>
    exists_compact_between (hZ i) (hD i) fun x hx => h0 i x hx.1 hx.2
  -- a smooth extension of the functions `p i`
  choose F hF hFp using fun i => exists_contMDiff_eq_of_mem (Z := ℝ) (hG i) (hK i) (hKG i)
    (f := fun y : ℝ × X => p i y.2) ((hp i).comp contMDiffOn_snd fun y hy => hy.2)
  have hδ : ∀ i, ∃ δ > 0, ∀ x ∈ K i, ‖F i (0, x)‖ < δ → x ∈ L' i := fun i => by
    obtain ⟨δ, hδ, h1⟩ := exists_forall_mem_of_norm_lt (isCompact_singleton (x := (0 : ℝ))) (hK i)
      (isOpen_interior (s := L' i)) (hF i).continuous fun t _ x hx h0 =>
        hZL' i ⟨hx, (hFp i t x hx).symm.trans h0⟩
    exact ⟨δ, hδ, fun x hx h2 => interior_subset (h1 0 rfl x hx h2)⟩
  choose δ hδ hδL using hδ
  obtain ⟨ε', hε', hεε', hεi⟩ : ∃ ε' > 0, ε' < ε ∧ ∀ i, ε' < δ i := by
    have h1 : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ := fun hδ =>
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
    exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((h1 hε).and (Filter.eventually_all.2 fun i => h1 (hδ i)))).exists
  choose b hb using fun i => (hR.isConnected i).nonempty
  set C₀ : Insertions X.frame (Fin 2 → ℤˣ) ι Empty ℂ :=
    { base := b
      path := fun _ k => k.elim
      region := R
      domain := D
      weight := fun _ k => k.elim
      place := fun i x => F i (0, x) }
  obtain ⟨ν, _, P, γ, v, φ, hP, hP', hadm, hgen, hγ⟩ := hE₀ (P := 0) (r := 0) (T := T)
    (T' := T') (S := default) (C := C₀) (O := R) (L := L') Perturbation.hasCompactDomain_zero
      (fun A _ i => ⟨fun x => by simp, fun p _ => by simp⟩) .zero (fun x hx => hx.elim) hm
      { isOpen_region := hR.isOpen
        isOpen_domain := hD
        domain_subset := fun i x hx => (hDK i hx).2
        disjoint_support := fun i => disjoint_empty _
        isTransportWeight := fun i => ⟨fun k => k.elim, fun k => k.elim⟩
        point_mem := fun i k => k.elim
        contMDiff_place := fun i => (hF i).comp (contMDiff_const.prodMk contMDiff_id) }
      { smul_mem_region := hR.smul_mem
        smul_mem_domain := hDG
        ncard_le := fun x => by
          simpa using ncard_union_le_three hU (fun i j => hR.disjoint) (fun i j => hR.disjoint) x
        lt := hR.lt
        isOpen := hR.isOpen
        isConnected := hR.isConnected
        smul_mem := hR.smul_mem
        subset := fun i => subset_rfl
        base_mem := hb
        hasLoops := fun i => (hR.hasLoops i).mono (quietConnections_mono hE le_rfl le_rfl)
        isCompact := hL'
        subset_inter := fun i x hx => ⟨(hDK i (hLD' i hx)).2, hLD' i hx⟩ }
      (fun i x hx h0 => hδL i x (hDK i hx).1 (by
        rw [show F i (0, x) = 0 from h0, norm_zero]
        exact hδ i)) T₁ ε' hε' k
  have hφ : ∀ i, ∀ x ∈ K i, ‖φ i x - p i x‖ ≤ ε' := fun i x hx => by
    have h1 := (hγ i).2.2.1 x
    rwa [show C₀.place i x = p i x from hFp i 0 x hx] at h1
  have hφL : ∀ i, ∀ x ∈ K i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p i x + t • φ i x = 0 → x ∈ L' i :=
    fun i x hx t ht h0 => by
      have h1 : p i x = -(t • (φ i x - p i x)) := by
        rw [smul_sub, eq_neg_iff_add_eq_zero, ← h0, sub_smul, one_smul]
        abel
      refine hδL i x hx (lt_of_le_of_lt ?_ (hεi i))
      rw [hFp i 0 x hx, h1, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hφ i x hx)
  refine ⟨_, inferInstance, _, P, rfl, rfl,
    { isExtended := hP
      isNearTo := hP'.mono hεε'.le
      isAdmissible := hadm
      isInGeneralPosition := hgen
      runsIn := fun i => Sum.rec (fun k => k.elim) (hγ i).1
      apply_smul := fun i g x hx => (hγ i).2.2.2 g x ?_
      norm_place_sub_le := fun i x hx => (hφ i x hx).trans hεε'.le
      mem_domain := fun i x hx h0 => hLD' i (hφL i x hx 1 (by simp) (by
        rw [sub_self, zero_smul, zero_add, one_smul]
        exact h0))
      isCompact := fun i => ?_ }⟩
  · have h1 : ∀ y ∈ D i, F i (0, y) = p i y := fun y hy => hFp i 0 y (hDK i hy).1
    exact (h1 _ (hDG i g x hx)).trans ((hpg i g x (hKG i (hDK i hx).1)).trans (h1 x hx).symm)
  · have h1 : Continuous fun z : ℝ × X => (1 - z.1) • F i (0, z.2) + z.1 • φ i z.2 :=
      ((continuous_const.sub continuous_fst).smul ((hF i).continuous.comp
        (continuous_const.prodMk continuous_snd))).add
          (continuous_fst.smul ((hadm.contMDiff_place i).continuous.comp continuous_snd))
    convert (isCompact_Icc.prod (hL' i)).inter_right (isClosed_eq h1 continuous_const) using 1
    ext ⟨t, x⟩
    constructor
    · rintro ⟨ht, hx, h0⟩
      have h2 : x ∈ K i := (hDK i hx).1
      exact ⟨⟨ht, hφL i x h2 t ht h0⟩, (congrArg (fun z => (1 - t) • z + t • φ i x)
        (hFp i 0 x h2)).trans h0⟩
    · rintro ⟨⟨ht, hx⟩, h0⟩
      exact ⟨ht, hLD' i hx, (congrArg (fun z => (1 - t) • z + t • φ i x)
        (hFp i 0 x (hDK i (hLD' i hx)).1)).symm.trans h0⟩

end FurtherProofs.PropertyP
