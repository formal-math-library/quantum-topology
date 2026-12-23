/-
Families of equations with insertions whose regions contain loops.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.TermChange
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ValueFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Weights

/-!
# Families on manifolds with torus ends

The equations of a family have perturbations along the slices of necks, and the regions of the
insertions contain enough loops.  Then terms on the ends may be added far out.

## Main definition

* `FurtherProofs.PropertyP.IsLoopFamily`: such families.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.exists_support_subset`: the supports of the terms.
* `FurtherProofs.PropertyP.IsLoopFamily.exists_isPerturbationPath_of_isTermChange`: the families
  with further terms.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {τ : M → ℝ} {σ : Type*} {Ψ : σ → TorusEnd e G} {k : σ} {T₀ : ℝ}

section Support

variable (hτ : IsTorusTime τ Ψ) (hT₀ : 0 < T₀)
include hτ hT₀

/-- **The terms on an end after a given time** vanish before this time and far out. -/
theorem IsTorusTime.exists_support_subset {R : FiniteTerm I e q} (hR : R ∈ (Ψ k).terms q T₀) :
    ∃ B, R.1.support ⊆ {x | τ x ∈ Icc T₀ B} := by
  obtain ⟨a, B, ha, hR⟩ := hR
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hR.support_subset hx
  show τ _ ∈ Icc T₀ B
  rw [hτ.apply_coord k (hT₀.trans_le (ha.trans hy.1))]
  exact ⟨ha.trans hy.1, hy.2⟩

/-- The supports of finitely many terms are bounded. -/
theorem IsTorusTime.exists_forall_support_subset {F : Finset (FiniteTerm I e q)}
    (hF : ↑F ⊆ (Ψ k).terms q T₀) : ∃ B, ∀ R ∈ F, R.1.support ⊆ {x | τ x ≤ B} := by
  choose! B hB using fun R (hR : R ∈ F) => hτ.exists_support_subset hT₀ (hF hR)
  obtain ⟨B', hB'⟩ := (F.finite_toSet.image B).bddAbove
  exact ⟨B', fun R hR x hx => (hB R hR hx).2.trans (hB' (mem_image_of_mem _ hR))⟩

namespace IsTermChange

variable {T : Type*} {ρ : T → ℝ} {K : Set T} {b : ℝ≥0} {P P' : T → Perturbation (I := I) e q}
  (h : IsTermChange ((Ψ k).terms q T₀) P ρ K b P')
include h

/-- The supports of the perturbations with further terms are bounded. -/
theorem exists_forall_support_le {r : ℝ} (hP : ∀ t, (P t).support ⊆ {x | τ x ≤ r}) :
    ∃ B, ∀ t, (P' t).support ⊆ {x | τ x ≤ B} := by
  obtain ⟨F, hF, hF'⟩ := h.exists_support_subset
  obtain ⟨B, hB⟩ := hτ.exists_forall_support_subset hT₀ hF
  exact ⟨max r B, fun t => (hF' t).trans (union_subset
    ((hP t).trans fun x (hx : τ x ≤ r) => hx.trans (le_max_left _ _))
    (iUnion₂_subset fun R hR => (hB R hR).trans fun x (hx : τ x ≤ B) =>
      hx.trans (le_max_right _ _)))⟩

/-- The perturbations with further terms vanish where the given ones vanish before the time `T₀`. -/
theorem notMem_support {t : T} {x : M} (hx : τ x < T₀) (hxP : x ∉ (P t).support) :
    x ∉ (P' t).support := fun hx' => by
  obtain ⟨F, hF, hF'⟩ := h.exists_support_subset
  obtain ⟨R, hR, hxR⟩ := mem_iUnion₂.1 ((hF' t hx').resolve_left hxP)
  obtain ⟨B, hB⟩ := hτ.exists_support_subset hT₀ (hF hR)
  exact hx.not_ge (hB hxR).1

/-- The equations with multiples of finitely many terms have bounded domains and supports. -/
theorem exists_support_termFamily_subset {r : ℝ} (hP : ∀ t, (P t).support ⊆ {x | τ x ≤ r})
    {R : Finset (FiniteTerm I e q)} (hR : ↑R ⊆ (Ψ k).terms q T₀) : ∃ B, ∀ x,
      (termFamily P' (fun m : R => m.1.1) ρ x).HasCompactDomain ∧
        (termFamily P' (fun m : R => m.1.1) ρ x).support ⊆ {x | τ x ≤ B} := by
  obtain ⟨B, hB⟩ := h.exists_forall_support_le hτ hT₀ hP
  obtain ⟨B', hB'⟩ := hτ.exists_forall_support_subset hT₀ hR
  refine ⟨max B B', fun x => ⟨(h.hasCompactDomain x.2).addTerms fun m => ?_,
    Perturbation.support_addTerms_subset.trans (union_subset
      ((hB x.2).trans fun x (hx : τ x ≤ B) => hx.trans (le_max_left _ _)) (iUnion_subset fun m =>
        (hB' _ m.2).trans fun x (hx : τ x ≤ B') => hx.trans (le_max_right _ _)))⟩⟩
  obtain ⟨a, b, -, h⟩ := hR m.2
  exact h.hasCompactDomain

end IsTermChange

end Support

variable (he τ) {ι κ T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (C : Insertions e G ι κ ℂ)
  (F : ι → κ → Set M) (W : T → ι → κ → M → ℝ) (φ : T → ι → M → ℂ) (K : Set T)
  (P : T → Perturbation (I := I) e q) (b : ℝ≥0) (E₀ T₁ T₂ : ℝ) (O : ι → Set M)

/-- **Families of equations with insertions on a manifold with torus ends.**  The norms of the
perturbations with parameters in `K` are less than `b`.  The regions of the insertions lie before
the time `T₂`, and they contain connected sets `O i` with enough loops for the connections with
energy at most `E₀` which are anti-self-dual between the times `T₁` and `T₂`, where the
perturbations vanish. -/
structure IsLoopFamily : Prop where
  exists_isPerturbationPath : ∃ (m : ℕ) (Q : Fin m → Perturbation (I := I) e q)
    (c : Fin m → T → ℝ), IsPerturbationPath P Q c ∧ (∀ i, ContDiff ℝ 2 (c i)) ∧
      ∃ R, ∀ i, (Q i).support ⊆ {x | τ x ≤ R}
  exists_isSlicedBy : ∃ (r : ℝ) (S : Slicing G he τ r), 0 ≤ r ∧ ∀ t, (P t).IsSlicedBy S
  hasCompactDomain (t : T) : (P t).HasCompactDomain
  exists_isBoundedBy : ∃ a < b, ∀ t ∈ K, (P t).IsBoundedBy a
  notMem_support (t : T) {x : M} : τ x ∈ Icc T₁ T₂ → x ∉ (P t).support
  isFamily : C.IsFamily 2 F W φ
  isOpen_domain (i : ι) : IsOpen (C.domain i)
  smul_mem_domain (i : ι) (g : G) {x : M} : x ∈ C.domain i → g • x ∈ C.domain i
  domain_subset (i : ι) : C.domain i ⊆ C.region i
  disjoint_support (i : ι) (t : T) : Disjoint (C.region i) (P t).support
  lt_of_mem_region (i : ι) {x : M} : x ∈ C.region i → τ x < T₂
  ncard_lt (x : M) : {i | ∃ g : G, g • x ∈ C.region i}.ncard < Nat.card G
  exists_isCompact (i : ι) : ∃ L, IsCompact L ∧ L ⊆ C.domain i ∩ O i ∧
    ∀ t ∈ K, ∀ x ∈ C.domain i, φ t i x = 0 → x ∈ L
  isOpen (i : ι) : IsOpen (O i)
  isPreconnected (i : ι) : IsPreconnected (O i)
  smul_mem (i : ι) (g : G) {x : M} : x ∈ O i → g • x ∈ O i
  subset_region (i : ι) : O i ⊆ C.region i
  base_mem (i : ι) : C.base i ∈ O i
  hasLoops (i : ι) : HasLoops e q {A | IsConnection I q A ∧
    Integrable (energyDensity he A) (frameVolume e) ∧
    ∫ x, energyDensity he A x ∂frameVolume e ≤ E₀ ∧
    ∀ x, τ x ∈ Icc T₁ T₂ → ∀ i, selfDualCurvature he A i x = 0} (O i)

variable {he τ C F W φ K P b E₀ T₁ T₂ O}

/-- **The families with further terms** are given by perturbations with bounded supports. -/
theorem IsLoopFamily.exists_isPerturbationPath_of_isTermChange
    (h : IsLoopFamily he τ C F W φ K P b E₀ T₁ T₂ O) (hτ : IsTorusTime τ Ψ) (hT₀ : 0 < T₀)
    {ρ : T → ℝ} (hρ : ContDiff ℝ 2 ρ) {P' : T → Perturbation (I := I) e q}
    (hP' : IsTermChange ((Ψ k).terms q T₀) P ρ K b P') :
    ∃ (m : ℕ) (Q : Fin m → Perturbation (I := I) e q) (c : Fin m → T → ℝ),
      IsPerturbationPath P' Q c ∧ (∀ m, ContDiff ℝ 2 (c m)) ∧
        ∃ B, ∀ m, (Q m).support ⊆ {x | τ x ≤ B} := by
  obtain ⟨m, Q, c, hPQ, hc, B, hB⟩ := h.exists_isPerturbationPath
  obtain ⟨m', Q', c', hPQ', hc', hQ'⟩ := hP'.exists_isPerturbationPath hPQ (n := 2) hc hρ one_le_two
  have h1 : ∀ i, ∃ B, (Q' i).support ⊆ {x | τ x ≤ B} := fun i => by
    rcases hQ' i with ⟨j, hj⟩ | ⟨R, hR, hj⟩
    · exact ⟨B, hj ▸ hB j⟩
    · obtain ⟨B', hB'⟩ := hτ.exists_support_subset hT₀ hR
      exact ⟨B', hj ▸ hB'.trans fun x hx => hx.2⟩
  choose B' hB' using h1
  obtain ⟨B'', hB''⟩ := (finite_range B').bddAbove
  exact ⟨m', Q', c', hPQ', hc', B'', fun i => (hB' i).trans fun x (hx : τ x ≤ B' i) =>
    hx.trans (hB'' ⟨i, rfl⟩)⟩

end FurtherProofs.PropertyP
