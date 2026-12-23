import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.Transport

/-!
# Smooth changes of placements

Placements related by smooth families of collar maps: the relation is local in the parameters,
transitive and compatible with continuous maps of parameters.

## Main results

* `FurtherNotions.LinkBundle.FibreFamily.IsSmoothAlong.trans`: transitivity.
* `FurtherNotions.LinkBundle.FibreFamily.isBundleAt_of_isSmoothAlong`: the laws of a bundle pass between
  placements that are smooth along each other.
-/

open CobordismSingularities CobordismSingularities.StrataSmoothing Filter HigherBord Set

open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.LinkBundle.FibreFamily

variable {n k : ℕ} {X : StructuredShape n (k + 1)} {E : FibreFamily X} {P Q : Type}
  [TopologicalSpace P] [TopologicalSpace Q] {π : P → (topBundle X).Base} {e e' e'' : E.Placement P}
  {p : P} {R R' : ℕ} {U V : Set P} {ε δ : ℝ} {ψ φ : Fin (k + 1) → P → (Fin R → ℝ) → Fin R → ℝ}

namespace IsMove

/-- A move is one over fewer parameters and of smaller width. -/
theorem mono (h : IsMove π e e' U ε ψ) (hV : V ⊆ U) (hδ : δ ≤ ε) : IsMove π e e' V δ ψ :=
  ⟨fun j => (h.smooth j).mono hV, fun j p hp => (h.collar j p (hV hp)).mono hδ,
    fun j p hp => h.map j p (hV hp)⟩

/-- A move is one in more coordinates. -/
theorem pad (h : IsMove π e e' U ε ψ) (hk : k ≤ R) (hR : R ≤ R') :
    IsMove π e e' U ε fun j p => padMap R' R' (ψ j p) := by
  refine ⟨fun j => ?_, fun j p hp => (h.collar j p hp).padMap hk hR, fun j p hp v hv => ?_⟩
  · exact ((h.smooth j).comp
      (IsSmoothFamily.of_contDiff (padTo R' R).contDiff)).comp_left (padTo R R')
  · rw [vectorMap_padMap (((h.smooth j).1 p hp).differentiable (by simp)) hR hR]
    exact h.map j p hp v hv

/-- Moves compose. -/
theorem comp (h : IsMove π e e' U ε ψ) (h' : IsMove π e' e'' U ε φ) :
    IsMove π e e'' U ε fun j p c => φ j p (ψ j p c) := by
  refine ⟨fun j => (h'.smooth j).comp (h.smooth j), fun j p hp =>
    (h'.collar j p hp).comp (h.collar j p hp), fun j p hp v hv => ?_⟩
  have hpad : ∀ c : Fin R → ℝ, padTo R R c = c := fun c => funext fun d => by
    simp [padTo_apply, extendZero]
  rw [← h'.map j p hp v hv, ← h.map j p hp v hv,
    vectorMap_comp (((h.smooth j).1 p hp).differentiable (by simp))
      (((h'.smooth j).1 p hp).differentiable (by simp))]
  simp only [hpad]

/-- A move pulled back along a continuous map of parameters. -/
theorem comp_param (h : IsMove π e e' U ε ψ) {g : Q → P} (hg : Continuous g) :
    IsMove (π ∘ g) (fun j q => e j (g q)) (fun j q => e' j (g q)) (g ⁻¹' U) ε
      fun j q => ψ j (g q) :=
  ⟨fun j => (h.smooth j).comp_param hg.continuousOn fun _ hq => hq,
    fun j q hq => h.collar j (g q) hq, fun j q hq => h.map j (g q) hq⟩

end IsMove

/-- Two changes of placements near one parameter are moves in the same coordinates over one open
set with one width. -/
theorem exists_isMove_isMove {f f' : E.Placement P} (h : IsSmoothAlong π e e' p)
    (h' : IsSmoothAlong π f f' p) :
    ∃ (U : Set P) (R : ℕ) (ε : ℝ) (ψ φ : Fin (k + 1) → P → (Fin R → ℝ) → Fin R → ℝ),
      IsOpen U ∧ p ∈ U ∧ k ≤ R ∧ 0 < ε ∧ IsMove π e e' U ε ψ ∧ IsMove π f f' U ε φ := by
  obtain ⟨U, R, ε, ψ, hU, hp, hR, hε, h⟩ := h
  obtain ⟨U', R', ε', φ, hU', hp', hR', hε', h'⟩ := h'
  exact ⟨U ∩ U', max R R', min ε ε', _, _, hU.inter hU', ⟨hp, hp'⟩, hR.trans (le_max_left _ _),
    lt_min hε hε', (h.pad hR (le_max_left _ _)).mono inter_subset_left (min_le_left _ _),
    (h'.pad hR' (le_max_right _ _)).mono inter_subset_right (min_le_right _ _)⟩

/-- Being smooth along placements is transitive. -/
theorem IsSmoothAlong.trans (h : IsSmoothAlong π e e' p) (h' : IsSmoothAlong π e' e'' p) :
    IsSmoothAlong π e e'' p := by
  obtain ⟨U, R, ε, ψ, φ, hU, hp, hR, hε, h, h'⟩ := exists_isMove_isMove h h'
  exact ⟨U, R, ε, _, hU, hp, hR, hε, h.comp h'⟩

/-- Being smooth along placements is kept by continuous maps of parameters. -/
theorem IsSmoothAlong.comp_param {g : Q → P} (hg : Continuous g) {q : Q}
    (h : IsSmoothAlong π e e' (g q)) :
    IsSmoothAlong (π ∘ g) (fun j q => e j (g q)) (fun j q => e' j (g q)) q := by
  obtain ⟨U, R, ε, ψ, hU, hp, hR, hε, h⟩ := h
  exact ⟨g ⁻¹' U, R, ε, _, hU.preimage hg, hp, hR, hε, h.comp_param hg⟩

/-- Being smooth along placements depends on the placements near the parameter. -/
theorem IsSmoothAlong.congr {f f' : E.Placement P} (h : IsSmoothAlong π e e' p)
    (he : ∀ᶠ p in 𝓝 p, ∀ j, ∀ v ∈ E.vectors j (π p), f j p v = e j p v ∧ f' j p v = e' j p v) :
    IsSmoothAlong π f f' p := by
  obtain ⟨U, R, ε, ψ, hU, hp, hR, hε, h⟩ := h
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 he
  have h1 := h.mono (inter_subset_left (t := V)) le_rfl
  refine ⟨U ∩ V, R, ε, ψ, hU.inter hVo, ⟨hp, hpV⟩, hR, hε, h1.smooth, h1.collar,
    fun j p hp v hv => ?_⟩
  rw [(hV p hp.2 j v hv).1, (hV p hp.2 j v hv).2]
  exact h1.map j p hp v hv

/-- **The laws of a bundle of links** pass between placements that are smooth along each other. -/
theorem isBundleAt_of_isSmoothAlong {e e' : E.Placement (topBundle X).Base}
    {x₀ : (topBundle X).Base} (h : IsSmoothAlong id e e' x₀) (h' : IsSmoothAlong id e' e x₀)
    (hb : ∀ᶠ x in 𝓝 x₀, IsBundleAt (place e) x) (hfit : ∀ᶠ x in 𝓝 x₀, FitsAt id e' x) :
    IsBundleAt (place e') x₀ := by
  obtain ⟨U, R, ε, ψ, φ, hU, hp, hR, hε, h, h'⟩ := exists_isMove_isMove h h'
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 (hb.and hfit)
  exact (h.mono (inter_subset_left (t := V)) le_rfl).isBundleAt
    (h'.mono (inter_subset_left (t := V)) le_rfl) (hU.inter hVo) hR hε
    (fun x hx => (hV x hx.2).1) (fun x hx => (hV x hx.2).2) ⟨hp, hpV⟩

end FurtherNotions.LinkBundle.FibreFamily
