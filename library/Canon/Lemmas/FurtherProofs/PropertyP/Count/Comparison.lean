/-
Two families of insertions have the same number of solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Analysis
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Homotopy
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Joined
import Canon.Lemmas.FurtherProofs.PropertyP.Count.NearPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Count.TubePath

/-!
# Comparison of insertions

Two families of insertions in general position, whose points are joined by homotopies, have the same
number of solutions.  The perturbations may be large, but there must be a long interval of times in
which they have no terms, and the regions must lie before its end.

## Main definitions

* `FurtherProofs.PropertyP.IsTimedPair P C B T T'`: a perturbation and insertions in general
  position, without terms between the times `T` and `T'`.
* `FurtherProofs.PropertyP.Insertions.IsNear C V p δ`: the points lie near the zeros of the
  functions `p i`.
* `FurtherProofs.PropertyP.IsMotion X D h p u`: homotopies which end with the functions `p i`.

## Main result

* `FurtherProofs.PropertyP.exists_comparison`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace}

/-- General position and the number of solutions for similar conditions. -/
theorem Insertions.IsSimilar.transfer {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
    {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ}
    {C' : Insertions X.frame (Fin 2 → ℤˣ) ι κ' ℂ} (h : C.IsSimilar X.isLocalFrameOn C' pairTwist)
    (hC : C.IsAdmissible P) (hC' : C'.IsAdmissible P) (hP : P.HasCompactDomain) :
    (IsInGeneralPosition X.isLocalFrameOn P C → IsInGeneralPosition X.isLocalFrameOn P C') ∧
      ∀ A₀ : Fin 4 → X → ℍ[ℝ], (∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) →
        insertionCount P C' A₀ X.isTwist X.isComplexField =
          insertionCount P C A₀ X.isTwist X.isComplexField := by
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  exact ⟨h.isInGeneralPosition X.isTwist hK₀ X.denseRange_smoothJet hC hC' X.isComplexField hP
    X.isExhaustion hN, fun A₀ hA₀ => insertionCount_congr X.isTwist hK₀ X.denseRange_smoothJet hC
      hC' X.isComplexField hP X.isExhaustion hN hA₀ h⟩

/-- A perturbation of size at most `B` without terms between the times `T` and `T'`, and insertions
in general position with regions before the time `T'`. -/
structure IsTimedPair {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : Perturbation (I := 𝓡 4) X.frame pairTwist) (C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ)
    (B T T' : ℝ) : Prop where
  hasCompactDomain : P.HasCompactDomain
  isNearTo : P.IsNearTo 0 B
  notMem_Icc {x : X} : x ∈ P.support → X.time x ∉ Icc T T'
  isAdmissible : C.IsAdmissible P
  isInGeneralPosition : IsInGeneralPosition X.isLocalFrameOn P C
  smul_mem_region (i : ι) (g : Fin 2 → ℤˣ) {x : X} : x ∈ C.region i → g • x ∈ C.region i
  tsupport_subset (i : ι) (k : κ) : tsupport (C.weight i k) ⊆ C.region i
  lt (i : ι) {x : X} : x ∈ C.region i → X.time x < T'

theorem IsTimedPair.mono {ι κ : Type} [Fintype ι] [Fintype κ]
    {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ}
    {B B' T T' : ℝ} (h : IsTimedPair P C B T T') (hB : B ≤ B') : IsTimedPair P C B' T T' :=
  { h with isNearTo := h.isNearTo.mono hB }

/-- In the sets `V i` the functions of the points are near the functions `p i`, and there they have
the same zeros as in the domains. -/
structure Insertions.IsNear {ι κ : Type} (C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ)
    (V : ι → Set X) (p : ι → X → ℂ) (δ : ℝ) : Prop where
  norm_place_sub_lt (i : ι) {x : X} : x ∈ V i → ‖C.place i x - p i x‖ < δ
  mem_iff (i : ι) {x : X} : C.place i x = 0 → (x ∈ V i ↔ x ∈ C.domain i)

variable (X) in
/-- The homotopies `h i` in the sets `D i` end with the products of the functions `p i` and
functions `u i` without zeros, and their own zeros form compact sets. -/
structure IsMotion {ι : Type} (D : ι → Set X) (h : ι → ℝ × X → ℂ) (p u : ι → X → ℂ) : Prop where
  isOpen (i : ι) : IsOpen (D i)
  smul_mem (i : ι) (g : Fin 2 → ℤˣ) {x : X} : x ∈ D i → g • x ∈ D i
  contMDiffOn (i : ι) : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ (h i) (univ ×ˢ D i)
  contMDiffOn_factor (i : ι) : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (u i) (D i)
  apply_one (i : ι) {x : X} : x ∈ D i → u i x ≠ 0 ∧ h i (1, x) = u i x * p i x
  isCompact (i : ι) : IsCompact {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ D i ∧ h i z = 0}

/-- **Comparison of insertions** whose points are joined by homotopies. -/
theorem exists_comparison (hX : X.IsConnected) (B : ℝ) (m : ℕ) : ∃ E₀,
    ∀ {ι : Type} [Fintype ι] {D : ι → Set X} {h : ι → ℝ × X → ℂ} {p u : ι → X → ℂ},
      Fintype.card ι = m → IsMotion X D h p u → ∃ (V L : ι → Set X) (δ : ℝ), 0 < δ ∧
        (∀ i, (IsOpen (V i) ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V i, g • x ∈ V i) ∧
          IsCompact (closure (V i)) ∧ closure (V i) ⊆ D i) ∧ (IsCompact (L i) ∧ L i ⊆ V i) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D i, h i (t, x) = 0 → x ∈ V i) ∧
        ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] {P P' : Perturbation (I := 𝓡 4) X.frame pairTwist}
          {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ} {C' : Insertions X.frame (Fin 2 → ℤˣ) ι κ' ℂ}
          {W : Set X} {M N O : ι → Set X} {E T T' : ℝ} {A₀ : Fin 4 → X → ℍ[ℝ]},
          IsTimedPair P C B T T' → IsTimedPair P' C' B T T' →
          (∃ (r : ℝ) (S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r),
            P.IsSlicedBy S ∧ P'.IsSlicedBy S) →
          C.IsNear V (fun i x => h i (0, x)) δ → C'.IsNear V p δ →
          IsTubeSystem X W M N O E T T' → E₀ ≤ E → (∀ i, L i ⊆ M i) →
          (∀ i, V i ⊆ C.region i ∪ C'.region i ∪ O i) →
          (∀ i, Disjoint (C.region i ∪ C'.region i ∪ O i) (P.support ∪ P'.support)) →
          (∀ x, {i | x ∈ C.region i ∪ C'.region i ∪ O i}.ncard ≤ 3) → IsTrivialFarOut X A₀ →
          (∃ D, IsLinearization X.isLocalFrameOn
            (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧ D.toLinearMap.index = 2 * m) →
          insertionCount P C A₀ X.isTwist X.isComplexField =
            insertionCount P' C' A₀ X.isTwist X.isComplexField := by
  have hloc := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) X
  obtain ⟨E₀, hpath⟩ := exists_insertionCount_eq X hX B m
  refine ⟨E₀, fun {ι} _ {D h p u} hm hh => ?_⟩
  choose V L δ hV hL hδ hzero key using fun i => exists_homotopy_near (I := 𝓡 4)
    X.isTwist.contMDiff_smul (hh.isOpen i) (fun g x => hh.smul_mem i g) (hh.contMDiffOn i)
      (hh.contMDiffOn_factor i) (fun x => hh.apply_one i) (hh.isCompact i)
  obtain ⟨δ', hδ', hδi⟩ : ∃ δ' > 0, ∀ i, δ' < δ i :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (Filter.eventually_all.2 fun i =>
      (eventually_lt_nhds (hδ i)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨V, L, δ', hδ', fun i => ⟨hV i, hL i, hzero i⟩, ?_⟩
  rintro κ κ' _ _ P P' C C' W M N O E T T' A₀ hC hC' ⟨r, S, hS, hS'⟩ hn hn' hO hE hLM hVR hd hcard
    hA₀ hind
  choose φ v hφ hv hv0 hφv hφL using fun i => key i (C.place i) (C'.place i)
    (hC.isAdmissible.contMDiff_place i) (hC'.isAdmissible.contMDiff_place i)
    (fun x hx => (hn.norm_place_sub_lt i hx).trans (hδi i))
    fun x hx => (hn'.norm_place_sub_lt i hx).trans (hδi i)
  have hLO : ∀ i, L i ⊆ O i := fun i => (hLM i).trans (hO.subset i)
  have h0 : ∀ i, ∀ x ∈ C.domain i, C.place i x = 0 → x ∈ L i := fun i x hx hx0 =>
    hφL i 0 (by simp) x ((hn.mem_iff i hx0).2 hx) (((hφv i x).1).trans hx0)
  have h1 : ∀ i, ∀ x ∈ C'.domain i, C'.place i x = 0 → x ∈ L i := fun i x hx hx0 =>
    hφL i 1 (by simp) x ((hn'.mem_iff i hx0).2 hx) (by rw [(hφv i x).2, hx0, mul_zero])
  obtain ⟨J, F, w, hJ, hJV, hJF, ⟨hJ₀, hs₀⟩, hJ₁, hs₁⟩ :=
    Insertions.exists_isFamily_of_homotopy X.isLocalFrameOn X.isTwist hC.isAdmissible
      hC'.isAdmissible (fun i g x => hC.smul_mem_region i g) (fun i g x => hC'.smul_mem_region i g)
      hC.tsupport_subset hC'.tsupport_subset hO.isOpen hO.isConnected
      (fun i g x => hO.smul_mem i g) (fun i => (hd i).mono_right subset_union_left)
      (fun i => (hd i).mono_right subset_union_right) (fun i x hx hx0 => hLO i (h0 i x hx hx0))
      (fun i x hx hx0 => hLO i (h1 i x hx hx0)) (fun i => (hV i).1) hVR
      (φ := fun t i x => φ i (t, x)) hφ (fun i x hx => (hφv i x).1)
      (fun i x hx0 => hn.mem_iff i hx0) (u := v) (fun i x => by
        refine ⟨fun hx => ?_, fun hx => ⟨(hn'.mem_iff i hx.2).2 hx.1, ?_⟩⟩
        · have h2 := (mul_eq_zero.1 ((hφv i x).2.symm.trans hx.2)).resolve_left (hv0 i x hx.1)
          exact ⟨(hn'.mem_iff i h2).1 hx.1, h2⟩
        · exact (hφv i x).2.trans (by rw [hx.2, mul_zero]))
      fun i x hx hx0 => ⟨(hv i).mdifferentiable (by simp) x, hv0 i x ((hn'.mem_iff i hx0).2 hx),
        .of_eq (funext fun y => (hφv i y).2)⟩
  obtain ⟨hgen, hcount⟩ := hs₀.transfer hC.isAdmissible hJ₀ hC.hasCompactDomain
  obtain ⟨hgen', hcount'⟩ := hs₁.transfer hC'.isAdmissible hJ₁ hC'.hasCompactDomain
  rw [← hcount A₀ hA₀.exists_norm_le, ← hcount' A₀ hA₀.exists_norm_le]
  refine hpath hC.hasCompactDomain hC'.hasCompactDomain hC.isNearTo hC'.isNearTo hS hS'
    (fun x hx => hx.elim hC.notMem_Icc hC'.notMem_Icc) hm hJF hJ₀ hJ₁ (fun i => (hJ i).2 ▸ hd i)
    (hgen hC.isInGeneralPosition) (hgen' hC'.isInGeneralPosition) (O := O) (L := L)
    { smul_mem_region := fun i g x hx => ?_
      smul_mem_domain := fun i g x hx => ?_
      ncard_le := fun x => ?_
      lt := fun i x hx => ?_
      isOpen := hO.isOpen
      isConnected := hO.isConnected
      smul_mem := hO.smul_mem
      subset := fun i => ?_
      base_mem := fun i => (hJ i).1
      hasLoops := fun i => (hO.hasLoops i).mono (quietConnections_mono hE le_rfl le_rfl)
      isCompact := fun i => (hL i).1
      subset_inter := fun i x hx => ?_ }
    (fun t ht i x hx => hφL i t ht x ((congrFun hJV i).subset hx)) hA₀ hind
  · rw [(hJ i).2] at hx ⊢
    exact hx.imp (.imp (hC.smul_mem_region i g) (hC'.smul_mem_region i g)) (hO.smul_mem i g)
  · rw [hJV] at hx ⊢
    exact (hV i).2.1 g x hx
  · simp only [(hJ _).2]
    exact hcard x
  · rw [(hJ i).2] at hx
    exact hx.elim (Or.rec (hC.lt i) (hC'.lt i)) (hO.lt i)
  · rw [(hJ i).2]
    exact subset_union_right
  · exact ⟨hLO i hx, (congrFun hJV i).superset ((hL i).2 hx)⟩

end FurtherProofs.PropertyP
