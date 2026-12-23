/-
Parts of pieces with another filling.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FilledHalf

/-!
# Parts with another filling

A piece is changed only in a part, where it gets torus ends.  If a half of the piece contains this
part before its neck, then the inside of the neck is a half of the new piece, with the same neck.

## Main definitions

* `FurtherProofs.PropertyP.IsFilledPart`: a piece with another filling of a part.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isRefill_of_isFilledPart`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Function Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {P W : Piece (Fin 2 → ℤˣ) pairTwist} {n : ℕ}

/-- **Another filling**: the piece `W` is the piece `P` with something else in the place of the part
`K`, where it has the torus ends `Φ` and the time `t`.  The map `μ` identifies the open part `O` of
`W` with a part of `P`. -/
structure IsFilledPart (s : P → ℍ[ℝ]) (w : W → ℍ[ℝ]) (O : Opens W)
    (hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O) (μ : W → P) (t : W → ℝ)
    (Φ : Fin n → TorusEnd W.frame (Fin 2 → ℤˣ)) (K : Set P) : Prop where
  isPartOn : Piece.IsPartOn μ O
  isField : Piece.IsField w
  carriesField : Piece.CarriesField (X := W.restrict O hO) (fun x : O => μ x) (fun x : O => w x) s
  isTorusTime : IsTorusTime t Φ
  exists_bound : ∃ C r, ∀ x, r < t x → (∀ i, ‖frameDeriv W.frame i w x‖ ≤ C) ∧
    leftCommutator W.isLocalFrameOn w x = 0
  nonempty : K.Nonempty
  compl_subset : (μ '' O)ᶜ ⊆ interior K
  eventually_mem (x : W) : x ∉ O → ∀ᶠ y in 𝓝 x, y ∈ O → μ y ∈ K
  mem_of_pos (x : W) : x ∈ O → 0 < t x → μ x ∈ K
  exists_joinedIn (x : W) (r : ℝ) : (x ∈ O → μ x ∈ K) →
    ∃ y, r < t y ∧ JoinedIn {x | x ∈ O → μ x ∈ K} x y
  exists_isCompact (r : ℝ) {M : Set P} : IsCompact M →
    ∃ M', IsCompact M' ∧ ∀ x, t x ≤ r → (x ∈ O → μ x ∈ M) → x ∈ M'

/-- The other filling does not change with isomorphisms of the old piece. -/
theorem IsFilledPart.comp {P' : Piece (Fin 2 → ℤˣ) pairTwist} {s : P → ℍ[ℝ]} {s' : P' → ℍ[ℝ]}
    {w : W → ℍ[ℝ]} {O : Opens W} {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O} {μ : W → P}
    {t : W → ℝ} {Φ : Fin n → TorusEnd W.frame (Fin 2 → ℤˣ)} {K : Set P}
    (h : IsFilledPart s w O hO μ t Φ K) {α : P → P'} (hα : Piece.IsPart α)
    (hαs : Piece.CarriesField α s s') (hα' : Surjective α) :
    IsFilledPart s' w O hO (α ∘ μ) t Φ (α '' K) := by
  have hi := hα.injective
  have hK (x : W) : α (μ x) ∈ α '' K ↔ μ x ∈ K := hi.mem_set_image
  refine ⟨(Piece.isPartOn_univ.2 hα).comp h.isPartOn (mapsTo_univ _ _), h.isField,
    hαs.comp h.carriesField hα (Piece.isPartOn_iff_isPart_restrict.1 h.isPartOn), h.isTorusTime,
    h.exists_bound, h.nonempty.image α, fun p hp => ?_, fun x hx => ?_, fun x hx hx' =>
      ⟨_, h.mem_of_pos x hx hx', rfl⟩, fun x r hx => ?_, fun r M hM => ?_⟩
  · obtain ⟨p, rfl⟩ := hα' p
    have h1 : p ∉ μ '' O := fun ⟨x, hx, hxp⟩ => hp ⟨x, hx, congrArg α hxp⟩
    exact interior_mono (image_mono interior_subset) ((hα.isOpenEmbedding.isOpenMap _
      isOpen_interior).interior_eq.superset ⟨p, h.compl_subset h1, rfl⟩)
  · exact (h.eventually_mem x hx).mono fun y hy hyO => ⟨_, hy hyO, rfl⟩
  · simp only [comp_apply, hK] at hx ⊢
    exact h.exists_joinedIn x r hx
  · exact h.exists_isCompact r
      (hα.isOpenEmbedding.isInducing.isCompact_preimage' hM fun p _ => hα' p)

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The part of a connected half before a time on the neck is connected. -/
theorem isPreconnected_lt (R : TwistedHalf f A c) [PreconnectedSpace R.toPiece] {a : ℝ}
    (ha : 0 < a) : IsPreconnected {x | R.neckTime x < a} := by
  classical
  have hR := R.isProductEnd
  have hc : Continuous R.neckTime := R.isNeckTimeFunction.contMDiff.continuous
  let ρ (x : R.toPiece) : R.toPiece := if R.neckTime x ≤ a / 2 then x else
    R.neck (a - a ^ 2 / (4 * R.neckTime x), (R.neck.symm x).2)
  have hpos : ∀ t, a / 2 ≤ t → 0 < a - a ^ 2 / (4 * t) := fun t ht => by
    rw [sub_pos, div_lt_iff₀ (by linarith)]
    nlinarith
  have hsymm : ∀ t y, 0 < t → R.neck.symm (R.neck (t, y)) = (t, y) := fun t y ht =>
    R.neck.left_inv (hR.source_eq ▸ ⟨ht, trivial⟩)
  have hρ : Continuous ρ := by
    refine continuous_if_le hc continuous_const continuousOn_id ?_ fun x hx => ?_
    · refine R.neck.continuousOn.comp ((continuousOn_const.sub (continuousOn_const.div
        (continuousOn_const.mul hc.continuousOn) fun x hx => ?_)).prodMk
          (continuous_snd.comp_continuousOn (R.neck.symm.continuousOn.mono fun x hx => ?_)))
            fun x hx => ?_
      · exact (mul_pos four_pos ((half_pos ha).trans_le hx)).ne'
      · rw [R.neck.symm_source, hR.target_eq]
        exact (half_pos ha).trans_le hx
      · rw [hR.source_eq]
        exact ⟨hpos _ hx, trivial⟩
    · obtain ⟨y, hy⟩ := hR.isNeckEnd.exists_eq x (hx ▸ half_pos ha)
      rw [hx] at hy ⊢
      rw [← hy, hsymm _ _ (half_pos ha)]
      congr 2
      field_simp
      ring
  have h1 : range ρ = {x | R.neckTime x < a} := by
    refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun x (hx : R.neckTime x < a) => ?_
    · show R.neckTime (ρ x) < a
      rcases le_or_gt (R.neckTime x) (a / 2) with h2 | h2
      · rw [show ρ x = x from if_pos h2]
        linarith
      · rw [show ρ x = _ from if_neg h2.not_ge]
        refine (hR.height (_, _) (hpos _ h2.le)).trans_lt (sub_lt_self _ ?_)
        have h3 := (half_pos ha).trans h2
        positivity
    · rcases le_or_gt (R.neckTime x) (a / 2) with h2 | h2
      · exact ⟨x, if_pos h2⟩
      · obtain ⟨y, hy⟩ := hR.isNeckEnd.exists_eq x ((half_pos ha).trans h2)
        have h3 : 0 < a - R.neckTime x := sub_pos.2 hx
        have h4 : a / 2 < a ^ 2 / (4 * (a - R.neckTime x)) := by
          rw [lt_div_iff₀ (by positivity)]
          nlinarith
        have h5 := (half_pos ha).trans h4
        have h6 := hR.height (a ^ 2 / (4 * (a - R.neckTime x)), y) h5
        refine ⟨R.neck (a ^ 2 / (4 * (a - R.neckTime x)), y), (if_neg ?_).trans ?_⟩
        · rw [h6]
          exact h4.not_ge
        · rw [h6, hsymm _ _ h5]
          refine Eq.trans (congrArg (fun t => R.neck (t, y)) ?_) hy
          field_simp
          ring
  exact h1 ▸ isPreconnected_range hρ

/-- **Another half in the place of a half**, if the other filling differs only before the neck. -/
theorem exists_isRefill_of_isFilledPart [Nonempty N] {R : TwistedHalf f A c}
    [PreconnectedSpace R.toPiece] (hR : R.card = 0) {τ : R.toPiece → P} (hτ : Piece.IsPart τ)
    {s : P → ℍ[ℝ]} (hτs : Piece.CarriesField τ R.complexField s)
    (hτc : IsCompact (closure (range τ))) {w : W → ℍ[ℝ]} {O : Opens W}
    {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O} {μ : W → P} {t : W → ℝ}
    {Φ : Fin n → TorusEnd W.frame (Fin 2 → ℤˣ)} {K : Set P}
    (h : IsFilledPart s w O hO μ t Φ K) (hK : K ⊆ τ '' {z | R.neckTime z ≤ 0}) {b : ℝ≥0}
    (hb : 0 < b) :
    ∃ (R' : TwistedHalf f A c) (τ' : R'.toPiece → W) (r : ℝ), R'.card = n ∧
      IsRefill (R := R.later b) s w τ τ' μ ∧ range τ' = {x | x ∈ O → μ x ∈ range τ} ∧
      0 ≤ r ∧ (∀ x, R'.time x = lateTime (t (τ' x) - r)) ∧
      (∀ t y, 0 < t → τ' (R'.neck (t, y)) ∈ O ∧
        μ (τ' (R'.neck (t, y))) = τ ((R.later b).neck (t, y))) ∧
      ∀ k, ∃ l, (R'.ends k).length = (Φ l).length ∧
        ∀ t y, 0 < t → τ' ((R'.ends k).toFun (t, y)) = (Φ l).toFun (t + (r + 2), y) := by
  have hc : Continuous R.neckTime := R.isNeckTimeFunction.contMDiff.continuous
  have ha : (0 : ℝ) < b / 2 := half_pos hb
  set D : Set P := τ '' {z | R.neckTime z < b / 2}
  have hD : IsOpen D := hτ.isOpenEmbedding.isOpenMap _ (isOpen_lt hc continuous_const)
  have hKD : K ⊆ D := hK.trans (image_mono fun z (hz : R.neckTime z ≤ 0) => hz.trans_lt ha)
  have hI : IsOpen {x | x ∈ O → μ x ∈ D} := isOpen_iff_mem_nhds.2 fun x hx => by
    by_cases h1 : x ∈ O
    · filter_upwards [(h.isPartOn.contMDiffOn.continuousOn.isOpen_inter_preimage h.isPartOn.isOpen
        hD).mem_nhds ⟨h1, hx h1⟩] with y hy _ using hy.2
    · exact (h.eventually_mem x h1).mono fun y hy hyO => hKD (hy hyO)
  refine exists_isRefill hR hτ hτs h.isPartOn h.isField h.carriesField h.isTorusTime h.exists_bound
    (fun z hz => ?_) ha hI (fun x hx hx' => hKD (h.mem_of_pos x hx hx')) (fun x hx r => ?_)
    (fun r => h.exists_isCompact r hτc) (half_lt_self (NNReal.coe_pos.2 hb))
  · by_contra h1
    obtain ⟨z', hz', h2⟩ := hK (interior_subset (h.compl_subset h1))
    rw [hτ.injective h2] at hz'
    exact hz.not_ge hz'
  · have : LocallyPathConnectedSpace W :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) W
    set I : Set W := {x | x ∈ O → μ x ∈ D}
    by_contra! h0
    -- the points from which one does not get to the torus ends
    let S : Set W := {x | x ∈ I ∧ ∀ y, r < t y → ¬ JoinedIn I x y}
    have hSK : ∀ x ∈ S, x ∈ O ∧ μ x ∉ K := fun x hx => by
      by_contra! h1
      obtain ⟨y, hy, hxy⟩ := h.exists_joinedIn x r h1
      exact hx.2 y hy (hxy.mono fun z hz hzO => hKD (hz hzO))
    have hnhds : ∀ x ∈ I, {y | JoinedIn I x y} ∈ 𝓝 x := fun x hx =>
      (hI.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx)
    have hS : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx => by
      filter_upwards [hnhds x hx.1] with y (hy : JoinedIn I x y)
      exact ⟨hy.target_mem, fun z hz hyz => hx.2 z hz (hy.trans hyz)⟩
    have hμ' : Piece.IsPart (X := W.restrict O hO) fun x : O => μ x :=
      Piece.isPartOn_iff_isPart_restrict.1 h.isPartOn
    have hμ {V : Set W} (hV : IsOpen V) (hVO : V ⊆ O) : IsOpen (μ '' V) := by
      convert hμ'.isOpenEmbedding.isOpenMap _ (hV.preimage continuous_subtype_val) using 1
      ext p
      exact ⟨fun ⟨x, hx, hxp⟩ => ⟨⟨x, hVO hx⟩, hx, hxp⟩,
        fun ⟨x, hx, hxp⟩ => ⟨(show O from x).1, hx, hxp⟩⟩
    have hT : IsOpen (μ '' S) := hμ hS fun x hx => (hSK x hx).1
    have hT' : IsOpen (D \ μ '' S) := isOpen_iff_mem_nhds.2 fun p ⟨hpD, hpS⟩ => by
      by_cases hp : p ∈ μ '' O
      · obtain ⟨x, hxO, rfl⟩ := hp
        have hxI : x ∈ I := fun _ => hpD
        have hxS : x ∉ S := fun hx => hpS ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hxy⟩ : ∃ y, r < t y ∧ JoinedIn I x y := by
          by_contra! h1
          exact hxS ⟨hxI, h1⟩
        have h2 : (O : Set W) ∩ pathComponentIn I x ⊆ O := inter_subset_left
        filter_upwards [(hμ (O.2.inter (hI.pathComponentIn x)) h2).mem_nhds
          ⟨x, ⟨hxO, mem_pathComponentIn_self hxI⟩, rfl⟩]
        rintro _ ⟨z, ⟨hzO, hz⟩, rfl⟩
        refine ⟨hz.target_mem hzO, ?_⟩
        rintro ⟨z', hz', hzz⟩
        obtain rfl := h.isPartOn.injOn (hSK z' hz').1 hzO hzz
        exact hz'.2 y hy (hz.symm.trans hxy)
      · filter_upwards [hD.mem_nhds hpD, isOpen_interior.mem_nhds (h.compl_subset hp)] with q hq hqK
        refine ⟨hq, ?_⟩
        rintro ⟨x, hx, rfl⟩
        exact (hSK x hx).2 (interior_subset hqK)
    have hDc : IsPreconnected D :=
      (R.isPreconnected_lt ha).image τ hτ.contMDiff.continuous.continuousOn
    have h1 : D ⊆ μ '' S := hDc.subset_left_of_subset_union hT hT' disjoint_sdiff_right
      (fun p hp => (em (p ∈ μ '' S)).imp_right fun h1 => ⟨hp, h1⟩)
      ⟨μ x, hx (hSK x ⟨hx, h0⟩).1, x, ⟨hx, h0⟩, rfl⟩
    obtain ⟨p, hp⟩ := h.nonempty
    obtain ⟨y, hy, rfl⟩ := h1 (hKD hp)
    exact (hSK y hy).2 hp

end TwistedHalf

end FurtherProofs.PropertyP
