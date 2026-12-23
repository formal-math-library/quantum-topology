/-
Sections over cells of dimension three.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CellBall
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CircleMove
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.PuncturedLink
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SectionDisc
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Tetrahedra

/-!
# Sections over cells of dimension three

Let a map `A → N` of closed four-manifolds be standard over the outer part of a cell of dimension
three.  After a sum of `A` with copies of `S² × S²` over the cell the map has a section over the
whole cell.  In general position the part of `A` over the cell has one component at the outer part,
a closed three-manifold less a point.  It is surgery on a link in the three-sphere, and all new
cores have good tubes.  Surgery on these leaves a ball, which becomes the section.

## Main results

* `HandleCalculus.Gompf.exists_isMoveOver_isCellSection`: the section after a change over the cell.
* `HandleCalculus.Gompf.exists_section_tetrahedra`: a section near all tetrahedra.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall
open FurtherTheorems.StableTheory (FourOver)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {k l : ℕ} {φ : CellModel k l → N.carrier}

/-- The range of a tube is simply connected. -/
theorem IsCellTube.isSimplyConnected_range (hφ : IsCellTube N φ) :
    IsSimplyConnected (range φ) := by
  have h := (hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
    hφ.injective).isEmbedding
  rw [← image_univ, h.isSimplyConnected_image]
  have : ContractibleSpace ↥(univ : Set (CellModel k l)) :=
    convex_univ.contractibleSpace univ_nonempty
  exact SimplyConnectedSpace.ofContractible _

/-- A map to a tube is homotopic to a constant one. -/
theorem IsCellTube.nullhomotopic {X : Type*} [TopologicalSpace X] (hφ : IsCellTube N φ)
    {γ : C(X, N.carrier)} (hγ : ∀ x, γ x ∈ range φ) : γ.Nullhomotopic := by
  let c : C(X, CellModel k l) :=
    ⟨invFun φ ∘ γ, hφ.continuousOn_invFun.comp_continuous γ.continuous hγ⟩
  have h : γ = (⟨φ, hφ.isLocalDiffeomorph.contMDiff.continuous⟩ : C(_, N.carrier)).comp c :=
    ContinuousMap.ext fun x => (invFun_eq (hγ x)).symm
  have h1 : c.Nullhomotopic := by
    have := (id_nullhomotopic (CellModel k l)).comp_left c
    simpa using this
  rw [h]
  exact h1.comp_right _

/-- A map that is standard over a compact part of a cell is standard over a thin tube about it. -/
theorem IsStandardOver.exists_thick {f : C(M.carrier, N.carrier)} (hφ : IsCellTube N φ)
    {C : Set (EuclideanSpace ℝ (Fin k))} (hC : IsCompact C)
    (hs : IsStandardOver f (φ '' {p | p.1 ∈ C ∧ p.2 = 0})) :
    ∃ ε > 0, IsStandardOver f (φ '' {p | p.1 ∈ C ∧ ‖p.2‖ ≤ ε}) := by
  obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma hC (isCompact_singleton (x := 0))
    ((isOpen_setOf_isStandardAt f.continuous).preimage hφ.isLocalDiffeomorph.contMDiff.continuous)
    (by
      rintro ⟨x, v⟩ ⟨hx, hv⟩
      exact hs _ ⟨(x, v), ⟨hx, hv⟩, rfl⟩)
  obtain ⟨ε, hε, hεV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds (h0 rfl))
  refine ⟨ε, hε, ?_⟩
  rintro _ ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
  exact hUV ⟨hU hx, hεV (mem_closedBall_zero_iff.2 hv)⟩

/-- **A section over a thinner tube is extended** over the outer part of the cell, where the map is
standard. -/
theorem IsCellSection.exists_extend {f : C(M.carrier, N.carrier)} (hφ : IsCellTube N φ) {r ε : ℝ}
    (hr : 1 < r) {σ : EuclideanSpace ℝ (Fin k) → M.carrier}
    (h : IsCellSection f (φ ∘ Prod.map (squash r) (squash ε)) σ) {C : Set N.carrier}
    (hC : C ⊆ range (φ ∘ Prod.map (squash r) (squash ε)))
    (hs : IsStandardOver f (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0} \ C)) :
    ∃ σ' : EuclideanSpace ℝ (Fin k) → M.carrier, IsCellSection f φ σ' := by
  classical
  have hr0 : 0 < r := one_pos.trans hr
  have : Nonempty M.carrier := ⟨σ 0⟩
  obtain ⟨G, hfG, hGf, hG⟩ := IsStandardOver.exists_inverse (f := f)
    (A := {q | IsStandardAt f q}) (fun _ hq => hq) (isOpen_setOf_isStandardAt f.continuous)
  let u := (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin k)) r).symm
  have hu : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ < r → squash r (u x) = x := fun x hx => by
    rw [← univBall_eq_squash hr0]
    exact (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin k)) r).right_inv (by
      rw [OpenPartialHomeomorph.univBall_target _ hr0]
      exact mem_ball_zero_iff.2 hx)
  have hσ : ∀ x, ‖x‖ < r → f (σ (u x)) = φ (x, 0) := fun x hx => by
    rw [h.apply_eq]
    show φ (squash r (u x), squash ε 0) = _
    rw [hu x hx, squash_zero]
  have hst : ∀ x, r ≤ ‖x‖ → IsStandardAt f (φ (x, 0)) := fun x hx =>
    hs _ ⟨⟨(x, 0), ⟨hr.le.trans hx, rfl⟩, rfl⟩, fun hc => by
      obtain ⟨p, hp⟩ := hC hc
      have h1 : squash r p.1 = x := (Prod.ext_iff.1 (hφ.injective hp)).1
      exact (h1 ▸ norm_squash_lt hr0 p.1).not_ge hx⟩
  let σ' : EuclideanSpace ℝ (Fin k) → M.carrier := fun x =>
    if ‖x‖ < r then σ (u x) else G (φ (x, 0))
  have hσ' : ∀ x, IsStandardAt f (φ (x, 0)) → σ' x = G (φ (x, 0)) := fun x hx => by
    by_cases hxr : ‖x‖ < r
    · rw [← hσ x hxr] at hx ⊢
      exact (if_pos hxr).trans (hGf _ hx).symm
    · exact if_neg hxr
  have hc : ∀ x, ∀ᶠ y in 𝓝 x, ‖x‖ < r → σ' y = σ (u y) := fun x => by
    by_cases hx : ‖x‖ < r
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy _
      exact if_pos hy
    · exact Eventually.of_forall fun y h => (hx h).elim
  refine ⟨σ', continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · by_cases hx : ‖x‖ < r
    · refine ContinuousAt.congr (h.continuous.continuousAt.comp ?_)
        ((hc x).mono fun y hy => (hy hx).symm)
      exact (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin k)) r).symm.continuousAt
        (by
          rw [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.univBall_target _ hr0]
          exact mem_ball_zero_iff.2 hx)
    · have hφc : Continuous fun x : EuclideanSpace ℝ (Fin k) => φ (x, 0) :=
        hφ.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
      have hx1 := hst x (not_lt.1 hx)
      refine ContinuousAt.congr (ContinuousAt.comp (g := G) (f := fun x => φ (x, 0))
        (hG _ hx1).1.contMDiffAt.continuousAt hφc.continuousAt) ?_
      filter_upwards [hφc.continuousAt.eventually
        ((isOpen_setOf_isStandardAt f.continuous).mem_nhds hx1)] with y hy
      exact (hσ' y hy).symm
  all_goals by_cases hx : ‖x‖ < r
  · rw [(hc x).self_of_nhds hx, hσ x hx]
  · have hx1 := hst x (not_lt.1 hx)
    rw [hσ' x hx1, hfG _ hx1]
  · rw [(hc x).self_of_nhds hx]
    exact h.isLocalDiffeomorphAt _
  · have hx1 := hst x (not_lt.1 hx)
    rw [hσ' x hx1]
    exact IsStandardOver.isLocalDiffeomorphAt (A := {q | IsStandardAt f q}) (fun _ hq => hq)
      (show f (G (φ (x, 0))) ∈ _ from (hfG _ hx1).symm ▸ hx1)
  · rw [(hc x).self_of_nhds hx]
    exact h.preservesAt _
  · have hx1 := hst x (not_lt.1 hx)
    rw [hσ' x hx1]
    exact IsStandardOver.preservesAt (A := {q | IsStandardAt f q}) (fun _ hq => hq)
      (show f (G (φ (x, 0))) ∈ _ from (hfG _ hx1).symm ▸ hx1)

/-- **A section over a cell of dimension three**, after a change over the cell. -/
theorem exists_isMoveOver_isCellSection {A : FourOver N.carrier} (hA : IsAdmissible A)
    {φ : CellModel 3 1 → N.carrier} (hφ : IsCellTube N φ)
    (hs : IsStandardOver A.map (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0})) :
    ∃ (B : FourOver N.carrier) (K : Set N.carrier) (σ : EuclideanSpace ℝ (Fin 3) → B.space.carrier),
      IsCompact K ∧ K ⊆ range φ ∧ IsMoveOver K A B ∧ IsCellSection B.map φ σ := by
  have := hA.connectedSpace
  -- a thin tube over whose outer part the map is standard
  have hC : IsCompact {x : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} :=
    (isCompact_closedBall 0 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx => mem_closedBall_zero_iff.2 hx.2
  obtain ⟨ε, hε, hs'⟩ := IsStandardOver.exists_thick hφ hC
    (hs.mono (image_mono fun p hp => ⟨hp.1.1, hp.2⟩))
  have hφ₁ := hφ.thin two_pos hε
  set φ₁ := φ ∘ Prod.map (squash 2) (squash ε) with hφ₁e
  have hs₁ : IsStandardOver A.map (φ₁ '' {p | 1 ≤ ‖p.1‖}) := hs'.mono (by
    rintro _ ⟨p, hp, rfl⟩
    have hp1 : 1 ≤ ‖p.1‖ := hp
    have h := div_le_norm_squash two_pos two_pos (x := p.1) (by nlinarith)
    rw [div_self two_ne_zero] at h
    exact ⟨(squash 2 p.1, squash ε p.2),
      ⟨⟨h, (norm_squash_lt two_pos p.1).le⟩, (norm_squash_lt hε p.2).le⟩, rfl⟩)
  -- the level over the cell
  obtain ⟨L, b, i, δ, hL, hb, hi, hij, hbφ, hb0, hend⟩ :=
    exists_puncturedCollar hφ₁ (hs₁.mono (image_mono fun p hp => hp.1))
  have hφ₂ := hφ₁.thin three_pos one_pos
  set φ₂ := φ₁ ∘ Prod.map (squash 3) (squash 1) with hφ₂e
  have hbφ₂ : ∀ y, y ≠ i 0 → A.map (b (0, y)) ∈ range φ₂ := fun y hy => by
    obtain ⟨⟨x, v⟩, ⟨hx, hv⟩, h⟩ := hb0 y hy
    obtain ⟨x, rfl⟩ := exists_squash_eq three_pos hx
    obtain ⟨v, rfl⟩ := exists_squash_eq one_pos hv
    exact ⟨(x, v), h⟩
  -- the surgeries
  obtain ⟨m⟩ := this.toNonempty
  obtain ⟨E, τ, ψ, σ, ρ, U, hU, hρ, g, hσ, hgood, hd, hUV, hUb⟩ := hb.exists_link
    (hA.not_turnBounds m) hi hij (fun γ hγ => hA.injectiveOnLoops γ (hφ₁.nullhomotopic fun θ => by
      obtain ⟨p, ⟨hp, hp0⟩, h⟩ := hγ θ
      exact congrArg A.map h ▸ hbφ p hp hp0)) (hφ₂.isOpen_range.preimage A.map.continuous) hbφ₂
  obtain ⟨B, G, K, C, hCc, hCφ, hAB, hK, hBK, hBG⟩ :=
    hA.exists_isMoveOver_circles hd hgood hφ₂.isSimplyConnected_range hUV
  obtain ⟨β, hβ, hβi, hβd, hβφ, R, hR⟩ := hb.exists_ball hi hij g hρ
    (fun j t => hσ j t 0 (by rw [norm_zero]; exact hρ.le)) (fun j a t ha => by
      obtain ⟨s, hs, h⟩ := hUb j a t
      rw [squash, PiLp.smul_apply, ha, smul_zero, abs_zero] at hs
      obtain rfl := abs_nonpos_iff.1 hs
      exact h) hK hφ₂ hbφ₂ (fun a ha ha1 => (hend a ha ha1).trans (by
        rw [hφ₂e, comp_apply, Prod.map_apply, squash_zero])) hUV hBK fun j q hq => hCφ (hBG j q hq)
  -- the ball is standard at its end
  obtain ⟨R', hR'⟩ := hφ₂.exists_norm_le hCc hCφ
  have hsB : IsStandardOver B.map (φ₁ '' {p | 1 ≤ ‖p.1‖} \ C) :=
    hAB.isStandardOver hCc.isClosed disjoint_sdiff_left (hs₁.mono sdiff_subset)
  obtain ⟨f, K', hKc, hKφ, hBf, hfK, hβs⟩ := exists_isCellSection hφ₂ hβ hβi hβd hβφ
    (R := max R (max (R' + 1) 1)) fun x hx => by
      have h1 := hR x ((le_max_left _ _).trans hx)
      have hx1 : 1 ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
      have h2 : B.map (β x) ∈ φ₁ '' {p | 1 ≤ ‖p.1‖} \ C := by
        rw [h1]
        refine ⟨⟨(squash 3 x, squash 1 0), ?_, rfl⟩, fun hc => ?_⟩
        · have h := div_le_norm_squash three_pos three_pos (x := x) (by nlinarith)
          rwa [div_self three_ne_zero] at h
        · have h3 := (norm_fst_le ((x, 0) : CellModel 3 1)).trans (hR' (x, 0) hc)
          have h4 := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
          linarith [show ‖x‖ ≤ R' from h3]
      exact ⟨h1, hsB.isLocalDiffeomorphAt h2, hsB.preservesAt h2⟩
  -- the section over the whole cell
  have hAf : IsMoveOver (C ∪ K') A ⟨B.space, f⟩ := (hAB.mono subset_union_left).trans
    ((isMoveOver_of_homotopic hBf hfK).mono subset_union_right)
  have hCK : C ∪ K' ⊆ range φ₂ := union_subset hCφ hKφ
  have hCK₁ : C ∪ K' ⊆ range φ₁ := hCK.trans (range_comp_subset_range _ _)
  have hcl := (hCc.union hKc).isClosed
  obtain ⟨β₁, hβ₁⟩ := hβs.exists_extend hφ₁ (by norm_num) hCK
    (hAf.isStandardOver hcl disjoint_sdiff_left ((hs₁.mono (image_mono fun p hp => hp.1)).mono
      sdiff_subset))
  obtain ⟨β₂, hβ₂⟩ := hβ₁.exists_extend hφ (by norm_num) hCK₁
    (hAf.isStandardOver hcl disjoint_sdiff_left (hs.mono sdiff_subset))
  exact ⟨⟨B.space, f⟩, C ∪ K', β₂, hCc.union hKc, hCK₁.trans (range_comp_subset_range _ _), hAf,
    hβ₂⟩

/-- **A section near the tetrahedra** of a triangulation, after a change off the triangles. -/
theorem exists_section_tetrahedra {T : TriangulationB N.carrier} (hT : T.IsOfClass (𝓡∂ 4) ∞)
    {A : FourOver N.carrier} (hA : IsAdmissible A) (hs : IsStandardOver A.map (skeleton T 3)) :
    ∃ B, IsMoveOver (skeleton T 3)ᶜ A B ∧ ∃ (O : Set N.carrier) (s : N.carrier → B.space.carrier),
      IsOpen O ∧ skeleton T 4 ⊆ O ∧ ∀ q ∈ O, B.map (s q) = q ∧
        IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ s q ∧
        N.orientation.PreservesAt B.space.orientation s q :=
  exists_section_skeleton hT rfl
    (fun _ _ hφ _ hA _ hs => exists_isMoveOver_isCellSection hA hφ.toIsCellTube hs) hA hs

end HandleCalculus.Gompf
