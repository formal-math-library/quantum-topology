/-
The rest of a twisted space without a neck which does not separate it.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ClosedRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedHalf

/-!
# Necks which do not separate the space

A neck with connected slices is taken out of a twisted space.  If the middle slice of the neck does
not separate the space, then the rest is connected.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isOpen_sides`: the sides of a tube.
* `FurtherProofs.PropertyP.TwistedHalf.IsRest.preconnectedSpace`: the rest is connected.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

section Tube

variable {N Q E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) Q]
  {f₁ : Fin 3 → (y : Q) → TangentSpace J y} {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {e₀ : Fin 3 → (y : N) → TangentSpace J y} {B₀ : N → Matrix (Fin 4) (Fin 4) ℝ} {b₀ : N → ℍ[ℝ]}
  {O : TwistedHalf e₀ B₀ b₀} {R : TwistedHalf (fun i y => -e₀ i y) (fun y => -B₀ y) b₀}
  {φ : ℤˣ → Q → N} {τ : R.toPiece → ℝ} {j : OpenPartialHomeomorph (ℝ × Q) R.toPiece}
  {X : TwistedSpace} {i : OpenPartialHomeomorph O.toPiece X}
  {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

/-- **The sides of a tube.**  If an open and closed part of a half contains one end of the tube, but
not the other one, then the middle slice of the tube separates the union. -/
theorem IsUnion.exists_isOpen_sides (h : O.IsUnion R X i k T) (hR : R.IsTube f₁ A c φ τ j)
    {U : Set O.toPiece} (hU : IsClopen U) (h1 : ∀ y, O.neck (1, φ 1 y) ∈ U)
    (h2 : ∀ y, O.neck (1, φ (-1) y) ∉ U) :
    ∃ W W' : Set X, (IsOpen W ∧ IsOpen W') ∧ Disjoint W W' ∧
      (range fun y => k (j (0, y)))ᶜ ⊆ W ∪ W' ∧
      (∀ y, k (j (-1, y)) ∈ W) ∧ ∀ y, k (j (1, y)) ∈ W' := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  have hτ (p : ℝ × Q) : τ (j p) = p.1 := hR.isProductPart.height p (mem_univ _)
  have hτc : Continuous τ := by
    have h3 : τ = fun x => (j.symm x).1 :=
      funext fun x => (hR.isProductPart.symm_fst (mem_univ _)).symm
    rw [h3]
    refine continuous_fst.comp (continuousOn_univ.1 ?_)
    convert j.continuousOn_symm using 1
    exact (hR.isProductPart.target_eq.trans (by simp)).symm
  have hk (t : ℝ) (y : Q) (ht : |t| < 2 * T + 2) : j (t, y) ∈ k.source := by
    rw [hσ.right.mem_source_iff, hR.neckTime_coord, lineEndTime_lt_iff (by linarith)]
    exact ht
  have ha (t : ℝ) (z : N) (ht : 0 < t) : (O.neck (t, z) ∈ U) = (O.neck (1, z) ∈ U) :=
    propext ⟨fun h3 => hU.connectedComponent_subset h3
        (O.neck_mem_connectedComponent ht one_pos mem_connectedComponent),
      fun h3 => hU.connectedComponent_subset h3
        (O.neck_mem_connectedComponent one_pos ht mem_connectedComponent)⟩
  have hb (t : ℝ) (z : N) (ht : 0 < t) : (τ (R.neck (t, z)) < 0) = (O.neck (1, z) ∈ U) := by
    obtain ⟨s, y, rfl⟩ := hR.exists_end_eq z
    rw [hR.neck_eq s t y ht, hτ]
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact propext (iff_of_true (by norm_num; linarith) (h1 y))
    · exact propext (iff_of_false (by norm_num; linarith) (h2 y))
  -- the function which tells the sides
  have hi {x} (hx : x ∈ i.source) : neckGlue i k σ (· ∈ U) (τ · < 0) (i x) = (x ∈ U) :=
    neckGlue_left (X := X.toPiece) hσ h.apply_neck ha hb hx
  have hk' {w} (hw : w ∈ k.source) : neckGlue i k σ (· ∈ U) (τ · < 0) (k w) = (τ w < 0) :=
    neckGlue_right (X := X.toPiece) hσ h.apply_neck ha hb hw
  refine ⟨i '' (i.source ∩ U) ∪ k '' (k.source ∩ {w | τ w < 0}),
    i '' (i.source ∩ Uᶜ) ∪ k '' (k.source ∩ {w | 0 < τ w}),
    ⟨.union (i.isOpen_image_source_inter hU.isOpen)
        (k.isOpen_image_source_inter (isOpen_lt hτc continuous_const)),
      .union (i.isOpen_image_source_inter hU.compl.isOpen)
        (k.isOpen_image_source_inter (isOpen_lt continuous_const hτc))⟩, ?_, fun z hz => ?_,
    fun y => .inr ⟨_, ⟨hk _ y (by norm_num; linarith), ?_⟩, rfl⟩,
    fun y => .inr ⟨_, ⟨hk _ y (by norm_num; linarith), ?_⟩, rfl⟩⟩
  · refine disjoint_left.2 fun z hz hz' => ?_
    have h3 : neckGlue i k σ (· ∈ U) (τ · < 0) z := by
      rcases hz with ⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩
      · exact (hi hx.1).mpr hx.2
      · exact (hk' hw.1).mpr hw.2
    rcases hz' with ⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩
    · exact hx.2 ((hi hx.1).mp h3)
    · exact lt_asymm hw.2 ((hk' hw.1).mp h3)
  · rcases h.exists_eq_or z with ⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩
    · have hx' := hσ.left.mem_source_iff.2 hx
      exact (em (x ∈ U)).imp (fun h3 => .inl ⟨x, ⟨hx', h3⟩, rfl⟩) fun h3 => .inl ⟨x, ⟨hx', h3⟩, rfl⟩
    · have hw' := hσ.right.mem_source_iff.2 hw
      rcases lt_trichotomy (τ w) 0 with h3 | h3 | h3
      · exact .inl (.inr ⟨w, ⟨hw', h3⟩, rfl⟩)
      · obtain ⟨t, y, rfl⟩ := hR.coord_surjective w
        rw [hτ] at h3
        exact absurd ⟨y, by rw [← show t = 0 from h3]⟩ hz
      · exact .inr (.inr ⟨w, ⟨hw', h3⟩, rfl⟩)
  · exact (hτ _).trans_lt (by norm_num)
  · exact one_pos.trans_eq (hτ (1, _)).symm

end Tube

variable {Q E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q] [ChartedSpace H' Q]
  [MulAction (Fin 2 → ℤˣ) Q] {f₁ : Fin 3 → (y : Q) → TangentSpace J y}
  {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {e₀ : Fin 3 → (y : Sheets ℤˣ Q) → TangentSpace J y}
  {B₀ : Sheets ℤˣ Q → Matrix (Fin 4) (Fin 4) ℝ} {b₀ : Sheets ℤˣ Q → ℍ[ℝ]}
  {O : TwistedHalf e₀ B₀ b₀} {X : TwistedSpace} {Ψ : ℝ × Q → X.toPiece}
  {g : O.toPiece → X.toPiece} {ε : ℤˣ}

/-- **The rest of a neck is connected** if the middle slice of the neck does not separate the
space. -/
theorem IsRest.preconnectedSpace [ConnectedSpace Q]
    (h : O.IsRest f₁ A c Sheets.mk X Ψ g ε) (hX : X.IsConnected)
    (hΨ : ∀ x ∉ Ψ '' {p | p.1 = 0}, ∀ y ∉ Ψ '' {p | p.1 = 0},
      ∃ k : Fin 2 → ℤˣ, JoinedIn (Ψ '' {p | p.1 = 0})ᶜ x (k • y)) :
    PreconnectedSpace O.toPiece ∧ 0 < O.card := by
  obtain ⟨R, τ, j, X', i, k, F, hR, hX', ⟨hF, hFs, -⟩, -, -, hFΨ⟩ := h
  have hXc := (hF.isConnected_iff hFs).2 hX
  obtain ⟨σ, hσ⟩ := hX'.exists_isLongNeck
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Q)
  refine ⟨?_, Nat.pos_of_ne_zero fun hO => ?_⟩
  · have key {U : Set O.toPiece} (hU : IsClopen U) (h1 : O.neck (1, Sheets.mk 1 y₀) ∈ U) :
        U = univ := by
      have h2 (s : ℤˣ) {y y' : Q} (hs : O.neck (1, Sheets.mk s y) ∈ U) :
          O.neck (1, Sheets.mk s y') ∈ U :=
        hU.connectedComponent_subset hs (O.neck_mem_connectedComponent one_pos one_pos
          ((Sheets.isOpenEmbedding_mk s).continuous.mapsTo_connectedComponent y
            (PreconnectedSpace.connectedComponent_eq_univ y ▸ trivial)))
      have h3 : O.neck (1, Sheets.mk (-1) y₀) ∈ U := by
        by_contra h3
        obtain ⟨W, W', ⟨hW, hW'⟩, hd, hc, h4, h5⟩ := hX'.exists_isOpen_sides hR hU
          (fun y => h2 1 h1) fun y h4 => h3 (h2 (-1) h4)
        have h6 (t : ℝ) (ht : |t| < 2) (ht0 : t ≠ 0) : Ψ (t, y₀) ∉ Ψ '' {p | p.1 = 0} := by
          rintro ⟨⟨s, y⟩, hs, h7⟩
          obtain rfl : s = 0 := hs
          rw [← hFΨ 0 y (by norm_num), ← hFΨ t y₀ ht] at h7
          exact ht0 (congrArg Prod.fst (hX'.eq_of_coord_eq hR (by norm_num) (by linarith)
            (hF.injective h7))).symm
        obtain ⟨a, γ, hγ⟩ := hΨ _ (h6 (-1) (by norm_num) (by norm_num)) _
          (h6 1 (by norm_num) one_ne_zero)
        have h7 : range γ ⊆ F '' W ∪ F '' W' := by
          rintro _ ⟨t, rfl⟩
          obtain ⟨z, hz⟩ := hFs (γ t)
          rw [← hz]
          refine (hc ?_).imp (mem_image_of_mem F) (mem_image_of_mem F)
          rintro ⟨y, rfl⟩
          exact hγ t ⟨(0, y), rfl, (hFΨ 0 y (by norm_num)).symm.trans hz⟩
        have h8 : γ 1 ∈ F '' W := (isPreconnected_range γ.continuous).subset_left_of_subset_union
          (hF.isOpenEmbedding.isOpenMap _ hW) (hF.isOpenEmbedding.isOpenMap _ hW')
          ((disjoint_image_iff hF.injective).2 hd) h7
          ⟨_, ⟨0, rfl⟩, _, h4 y₀, by rw [hFΨ _ _ (by norm_num), γ.source]⟩ ⟨1, rfl⟩
        have h9 : γ 1 = F (k (j (1, a • y₀))) := by
          rw [γ.target, hR.isProductPart.smul a 1 y₀ (mem_univ _), hσ.right.map_smul,
            ← hFΨ 1 y₀ (by norm_num)]
          · exact (hF.map_smul a _).symm
          · rw [hR.neckTime_coord, lineEndTime_lt_iff (by norm_num)]
            norm_num
        obtain ⟨z, hz, hz'⟩ := h8
        exact disjoint_left.1 hd hz (hF.injective (hz'.trans h9) ▸ h5 _)
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨z, hz⟩ := hX'.exists_neck_mem hXc x
      have h4 : O.neck (1, Sheets.mk (Sheets.index z) (Sheets.proj z)) ∈ U := by
        rcases Int.units_eq_one_or (Sheets.index z) with h5 | h5
        · exact h5 ▸ h2 1 h1
        · exact h5 ▸ h2 (-1) h3
      exact hU.connectedComponent_subset h4 (connectedComponent_eq hz ▸ mem_connectedComponent)
    exact preconnectedSpace_iff_clopen.2 fun U hU =>
      (em (O.neck (1, Sheets.mk 1 y₀) ∈ U)).symm.imp (fun h1 => compl_univ_iff.1 (key hU.compl h1))
        (key hU)
  · have h1 : IsCompact (i '' {x | O.neckTime x ≤ 1} ∪ k '' {w | R.neckTime w ≤ 3 / 2}) :=
      ((O.isCompact_neckTime_le hO 1).image_of_continuousOn (i.continuousOn.mono fun x hx =>
        hσ.left.mem_source_iff.2 (hx.trans_lt (by norm_num)))).union
      ((R.isCompact_neckTime_le hR.card_eq (3 / 2)).image_of_continuousOn (k.continuousOn.mono
        fun x hx => hσ.right.mem_source_iff.2 (hx.trans_lt (by norm_num))))
    refine X'.card_pos_iff.1 hXc.1 ⟨h1.of_isClosed_subset isClosed_univ fun z _ => ?_⟩
    rcases hX'.exists_eq_or_coord hR one_pos (by norm_num) z with ⟨x, hx, hx'⟩ | ⟨t, y, ht, hy⟩
    · exact .inl ⟨x, hx.le, hx'⟩
    · refine .inr ⟨_, ?_, hy⟩
      show R.neckTime _ ≤ 3 / 2
      rw [hR.neckTime_coord]
      exact ((lineEndTime_lt_iff (by norm_num)).2 (by linarith)).le

end FurtherProofs.PropertyP.TwistedHalf
