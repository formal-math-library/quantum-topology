/-
Isotopies of the attaching maps of 1-handles in the front boundary with fewer 1-handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.StandardFans
import Canon.Lemmas.FurtherNotions.KirbySlide.OneHandle
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Exchange
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.FarHandle
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardBase

/-!
# Moving 1-handles over other 1-handles

An isotopy of relative 2-handlebodies moves the feet of the 1-handles in the front face only.  More
generally the feet of some 1-handles may move in the front boundary after the other 1-handles are
attached, so that they run over these.  This is a 2-deformation, too: every moving 1-handle is
exchanged for one that is so far away that it does not move, and after the isotopy of the framed
link it is exchanged back.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.exists_isExchange`: a 1-handle may be exchanged for any
  other one.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsTransport.twoEquivalent`: isotopies of 1-handles in
  the front boundary with fewer 1-handles are 2-deformations.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t : ℕ} {V V₁ V₂ : OneHandlebody s t}

namespace Handlebody

/-- An isotopy that fixes all 1-handles is an isotopy of the link. -/
theorem IsTransport.isIsotopic_of_fixed {ψ : ℝ → V.region.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ V.region.Front}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ) {W W' : Handlebody s t}
    (h : IsTransport (ψ 1) W W')
    (hf : ∀ u, OneHandlebody.IsTransport (ψ u) W.toOneHandlebody W.toOneHandlebody)
    (hW : W'.toOneHandlebody = W.toOneHandlebody) : W.IsIsotopic W' := by
  obtain ⟨V₁, L⟩ := W
  obtain ⟨V₂, L'⟩ := W'
  obtain rfl : V₂ = V₁ := hW
  refine Or.inr ⟨L', FramedLink.BandIsotopic.isotopic ?_, rfl⟩
  have hm := fun u => (hf u).isMatching
  refine FramedLink.bandIsotopic_of_family (L := L) (fun u => (hm u).map)
    (Region.IsMatching.contMDiff_map_family hψ.1 hm) (fun u _ => (hm u).injective_map.injOn)
    (fun u _ x _ => (hm u).injective_mfderiv_map x)
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) ?_ (congrArg _ h.link_eq)
  have h0 : (hm 0).map = id := by
    ext x
    obtain ⟨p, rfl⟩ := V₂.region.surjective_toFront x
    have hp := (hm 0).outside_le_left p.2
    exact (hm 0).map_toFront ⟨hp, hp, by rw [hψ.2.1]; rfl⟩
  rw [h0, image_id]

/-- A standing 1-handle is exchanged for some 1-handle. -/
theorem exists_isExchange_standing (W : Handlebody s t) {m : ℕ} (hW : W.handles = standingFeet s m)
    (hh : W.height = 3) {φ : AttachingMap} (hφ : φ ∈ W.handles) :
    ∃ (χ : AttachingMap) (V₁ : OneHandlebody s t) (W' : Handlebody s t), χ ∉ W.handles ∧
      V₁.height = W.height ∧ V₁.handles = insert χ W.handles ∧
      W'.toOneHandlebody = V₁.erase {φ} ∧ IsExchange V₁ W W' := by
  classical
  obtain ⟨j, hj, rfl⟩ := hW.le hφ
  obtain ⟨n, b, hb, hbW⟩ := W.link.exists_bands
  obtain ⟨w, g, k, L, hw, -, -, -, hL, hWL, hr⟩ :=
    KirbyFullness.exists_runsStraight_standard hW (by rw [hh]; norm_num) hb hbW
  let k₀ := k (standardFoot (s + j) (1 / 2))
  have hr : KirbyFullness.RunsStraight W.region (standardFoot (s + j) (1 / 2))
      (fun i q => g (thinBand w b i q))
      (if standardFoot (s + j) (1 / 2) ∈ standardFeet t W.height then -1 else 1)
      (fun l : Fin k₀ => 8 / 3 * offset k₀ l) w (7 / 2) := (hr _ (Or.inl (Or.inr hφ))).1
  have hc : standardFoot (s + j) (1 / 2) ∉ standardFeet t W.height := by
    rintro ⟨i, -, e⟩
    have h1 := congrArg (fun f : AttachingMap => f false 0 2) e
    simp only [standardFoot_zero_two, hh] at h1
    norm_num at h1
  rw [if_neg hc] at hr
  have hf : W.region.IsFreeOver (s + j) (1 / 2) 1 := by
    have hv : ∀ v : Space, ‖v‖ < 4 → v 2 < 4 := fun v hv =>
      (abs_lt.1 ((PiLp.norm_apply_le v 2).trans_lt hv)).2
    refine ⟨Or.inl (Or.inr hφ), fun b v h1 h2 => ?_, fun b v h1 h2 ψ hψ c u hu e => ?_⟩
    · have h3 := hv v h2
      have h4 := standardFoot_apply_two (s + j) (1 / 2) b v
      refine ⟨show 0 < standardFoot (s + j) (1 / 2) b v 2 by linarith,
        show standardFoot (s + j) (1 / 2) b v 2 < W.height by linarith⟩
    · obtain ⟨i, z, rfl, hz⟩ := KirbyFullness.exists_eq_standardFoot hW hψ
      obtain ⟨rfl, -⟩ := eq_of_standardFoot_apply_zero ((abs_apply_le hu 0).trans (by norm_num))
        ((PiLp.norm_apply_le v 0).trans_lt h2) (congrArg (fun p : Space => p 0) e)
      obtain ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ := hz
      · omega
      · rfl
      · have h3 := congrArg (fun p : Space => p 2) e
        simp only [standardFoot_apply_two] at h3
        have h4 := abs_le.1 (abs_apply_le hu 2)
        linarith [hv v h2]
  obtain ⟨χ, V₁, L₁, L₂, C, K, hχ, h1, h2, h3, h4, hK, hK₁, hL₂, hCK, hC, -⟩ :=
    (W.withLink L).exists_disjoint_balls (by norm_num) hf hw
      (hL ▸ Region.isFan_of_runsStraight hr hw)
  obtain ⟨L₃, hL₃⟩ := exists_isCancellingPair_left (V₁.erase {standardFoot (s + j) (1 / 2)})
    (W₁ := ⟨V₁, L₂⟩) (fun h => h.2 rfl) rfl
    (insert_sdiff_self_of_mem (h2.ge (mem_insert_of_mem _ hφ))).symm hC hK hK₁ hCK hL₂
  exact ⟨χ, V₁, _, hχ, h1, h2, rfl, L, L₁, L₂, .rel _ _ (Or.inl hWL), h3, h4, hL₃⟩

/-- **Exchanging a 1-handle.**  A 1-handle of a relative 2-handlebody may be exchanged for any
other one. -/
theorem exists_isExchange (W : Handlebody s t) {φ χ : AttachingMap} (hφ : φ ∈ W.handles)
    (hχ : χ ∉ W.handles) (hh : V₁.height = W.height) (hV : V₁.handles = insert χ W.handles) :
    ∃ W' : Handlebody s t, W'.toOneHandlebody = V₁.erase {φ} ∧ IsExchange V₁ W W' := by
  have hfin : W.handles.Finite := W.isFeet.finite.subset fun _ h => Or.inl (Or.inr h)
  have h3 : (2 : ℝ) < 3 := by norm_num
  let V₀ : OneHandlebody s t := standingBase s W.handles.ncard t h3
  have : Finite W.handles := hfin
  have hi : InjOn (fun i => standardFoot (s + i) (1 / 2)) (Iio W.handles.ncard) := by
    intro i _ j _ e
    have h0 := congrArg (fun f : AttachingMap => f false 0 0) e
    simp only [standardFoot] at h0
    simpa using h0
  have hV₀ : V₀.handles = (fun i => standardFoot (s + i) (1 / 2)) '' Iio W.handles.ncard := by
    ext ψ
    exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, e.symm⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, e.symm⟩⟩
  have hfin₀ : Finite V₀.handles := by
    rw [hV₀]
    exact (finite_Iio _).image _
  have hcard : Nat.card W.handles = Nat.card V₀.handles := by
    rw [hV₀, Nat.card_image_of_injOn hi]
    simp [Nat.card_coe_set_eq]
  obtain ⟨e⟩ := Finite.card_eq.1 hcard
  obtain ⟨F, hF, hFe⟩ := OneHandlebody.exists_isFaceIsotopy (V := W.toOneHandlebody) (V' := V₀) e
  have hc : W.toOneHandlebody.IsCarriedTo V₀ (F 1) :=
    ⟨fun ψ hψ => ⟨_, (e ⟨ψ, hψ⟩).2, hFe ⟨ψ, hψ⟩⟩, fun ψ hψ =>
      ⟨_, (e.symm ⟨ψ, hψ⟩).2, by simpa using hFe (e.symm ⟨ψ, hψ⟩)⟩⟩
  obtain ⟨χ₀, V₂, W₁, h1, h2, h4, h5, h6⟩ := (W.carryTo V₀ hF hc).exists_isExchange_standing rfl rfl
    (e ⟨φ, hφ⟩).2
  exact h6.exists_isExchange hF hc (W.trace_carryTo V₀ hF hc) hφ (e ⟨φ, hφ⟩).2 (hFe ⟨φ, hφ⟩) hχ h1
    hh hV h2 h4 h5

/-- A foot all of whose points are fixed. -/
theorem sendsFeet_self {g : V.region.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ V.region.Front} {φ : AttachingMap}
    (h : ∀ b, ∀ v ∈ closedBall (0 : Space) 2, Region.Sends g (φ b v) (φ b v)) :
    Region.SendsFeet g φ φ :=
  ⟨false, LinearIsometryEquiv.refl ℝ Space, fun b v hv => by simpa using h b v hv⟩

/-- A handlebody with 1-handles only is given by its height and its 1-handles. -/
theorem _root_.FurtherNotions.RelativeHandlebody.OneHandlebody.eq_of_handles_eq
    (h1 : V₁.height = V₂.height) (h2 : V₁.handles = V₂.handles) : V₁ = V₂ := by
  cases V₁
  cases V₂
  congr

/-- **Isotopies of the attaching maps of 1-handles** in the front boundary of a handlebody `V` with
fewer 1-handles are 2-deformations: the moving feet may run over the 1-handles of `V`. -/
theorem IsTransport.twoEquivalent {ψ : ℝ → V.region.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ V.region.Front}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ) {W W' : Handlebody s t}
    (h : IsTransport (ψ 1) W W') : W.TwoEquivalent W' := by
  obtain ⟨B, hB⟩ := OneHandlebody.exists_sends_of_isCompactlySupportedIsotopy hψ
  have key : ∀ (n : ℕ) (W W' : Handlebody s t) (X : Set AttachingMap), IsTransport (ψ 1) W W' →
      X ⊆ W.handles \ V.handles → X ⊆ W'.handles →
      (∀ χ ∈ X, ∀ u b, ∀ v ∈ closedBall (0 : Space) 2, Region.Sends (ψ u) (χ b v) (χ b v)) →
      ((W.handles \ V.handles) \ X).ncard = n → W.TwoEquivalent W' := by
    intro n
    induction n with
    | zero =>
      intro W W' X h hX hX' hf hn
      have hfin : ((W.handles \ V.handles) \ X).Finite :=
        W.isFeet.finite.subset fun φ hφ => Or.inl (Or.inr hφ.1.1)
      have hXW : W.handles \ V.handles ⊆ X := sdiff_eq_bot_iff.1 ((ncard_eq_zero hfin).1 hn)
      refine .rel _ _ (Or.inl (h.isIsotopic_of_fixed hψ (fun u => ?_)
        (OneHandlebody.eq_of_handles_eq (h.height_right.trans h.height_left.symm) ?_)))
      · have hs : ∀ φ ∈ W.handles \ V.handles, ∃ φ' ∈ W.handles \ V.handles,
            Region.SendsFeet (ψ u) φ φ' := fun φ hφ => ⟨φ, hφ, sendsFeet_self (hf φ (hXW hφ) u)⟩
        exact ⟨h.height_left, h.height_left, h.subset_left, h.subset_left, hs, fun φ hφ =>
          ⟨φ, hφ, sendsFeet_self (hf φ (hXW hφ) u)⟩⟩
      · refine Subset.antisymm (fun φ' hφ' => ?_) fun φ hφ => ?_
        · by_cases hV : φ' ∈ V.handles
          · exact h.subset_left hV
          · obtain ⟨φ, hφ, hφφ'⟩ := h.exists_left φ' ⟨hφ', hV⟩
            rw [h.eq_right hφφ' (sendsFeet_self (hf φ (hXW hφ) 1)) hφ' (hX' (hXW hφ))]
            exact hφ.1
        · by_cases hV : φ ∈ V.handles
          · exact h.subset_right hV
          · exact hX' (hXW ⟨hφ, hV⟩)
    | succ n ih =>
      intro W W' X h hX hX' hf hn
      obtain ⟨φ, hφ⟩ := nonempty_of_ncard_ne_zero (hn.trans_ne n.succ_ne_zero)
      obtain ⟨φ', hφ', hφφ'⟩ := h.exists_right φ hφ.1
      obtain ⟨B₁, hB₁⟩ := W.isFeet.exists_forall_lt
      obtain ⟨B₂, hB₂⟩ := W'.isFeet.exists_forall_lt
      let N := max B (max B₁ B₂)
      have hN₁ : ∀ φ ∈ W.region.feet, ∀ b, ∀ v ∈ closedBall (0 : Space) 2, φ b v 0 < N :=
        fun φ hφ b v hv => (hB₁ φ hφ b v hv).trans_le (by simp [N])
      have hN₂ : ∀ φ ∈ W'.region.feet, ∀ b, ∀ v ∈ closedBall (0 : Space) 2, φ b v 0 < N :=
        fun φ hφ b v hv => (hB₂ φ hφ b v hv).trans_le (by simp [N])
      let χ := standardFoot N (1 / 2)
      have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
      have hχ₁ : χ ∉ W.handles := fun h => (hN₁ χ (Or.inl (Or.inr h)) false 0 h0).not_gt
        (lt_standardFoot_apply N _ false h0)
      have hχ₂ : χ ∉ W'.handles := fun h => (hN₂ χ (Or.inl (Or.inr h)) false 0 h0).not_gt
        (lt_standardFoot_apply N _ false h0)
      let V₁ := W.addFar N hN₁
      let V₂ := W'.addFar N hN₂
      have hχ : ∀ u b, ∀ v ∈ closedBall (0 : Space) 2, Region.Sends (ψ u) (χ b v) (χ b v) :=
        fun u b v hv => hB _ (h.height_left ▸ V₁.mem_slab χ (mem_insert _ _) b v hv)
          ((by simp [N] : (B : ℝ) ≤ N).trans (lt_standardFoot_apply N _ b hv).le) u
      obtain ⟨W₁, hW₁V, hex⟩ := W.exists_isExchange (V₁ := V₁) hφ.1.1 hχ₁ rfl rfl
      have hW₁ : W₁.height = W.height := by
        rw [hW₁V]
        rfl
      have hW₁' : W₁.handles = V₁.handles \ {φ} := by
        rw [hW₁V]
        rfl
      have h₁ : OneHandlebody.IsTransport (ψ 1) V₁ V₂ := by
        refine ⟨h.height_left, h.height_right, h.subset_left.trans (subset_insert _ _),
          h.subset_right.trans (subset_insert _ _), ?_, ?_⟩
        · rintro φ₁ ⟨rfl | hφ₁, hV⟩
          · exact ⟨χ, ⟨Or.inl rfl, hV⟩, sendsFeet_self (hχ 1)⟩
          · exact (h.exists_right φ₁ ⟨hφ₁, hV⟩).imp fun _ h => ⟨⟨Or.inr h.1.1, h.1.2⟩, h.2⟩
        · rintro φ₁ ⟨rfl | hφ₁, hV⟩
          · exact ⟨χ, ⟨Or.inl rfl, hV⟩, sendsFeet_self (hχ 1)⟩
          · exact (h.exists_left φ₁ ⟨hφ₁, hV⟩).imp fun _ h => ⟨⟨Or.inr h.1.1, h.1.2⟩, h.2⟩
      have hφ₁ : φ ∈ V₁.handles := Or.inr hφ.1.1
      have hφ₂ : φ' ∈ V₂.handles := Or.inr hφ'.1
      have h₂ : OneHandlebody.IsTransport (ψ 1) W₁.toOneHandlebody (V₂.erase {φ'}) := by
        refine ⟨hW₁.trans h.height_left, h.height_right, fun φ₁ hφ₁ => hW₁'.ge ⟨h₁.subset_left hφ₁,
          fun e => hφ.1.2 (e ▸ hφ₁)⟩, fun φ₁ hφ₁ => ⟨h₁.subset_right hφ₁,
          fun e => hφ'.2 (e ▸ hφ₁)⟩, fun φ₁ hφ₁' => ?_, fun φ₁ hφ₁' => ?_⟩
        · have hφ₁'' := hW₁'.le hφ₁'.1
          obtain ⟨φ₂, hφ₂', hs⟩ := h₁.exists_right φ₁ ⟨hφ₁''.1, hφ₁'.2⟩
          refine ⟨φ₂, ⟨⟨hφ₂'.1, ?_⟩, hφ₂'.2⟩, hs⟩
          rintro rfl
          exact hφ₁''.2 (h₁.symm.eq_right hs.symm hφφ'.symm hφ₁''.1 hφ₁)
        · obtain ⟨φ₂, hφ₂', hs⟩ := h₁.exists_left φ₁ ⟨hφ₁'.1.1, hφ₁'.2⟩
          refine ⟨φ₂, ⟨hW₁'.ge ⟨hφ₂'.1, ?_⟩, hφ₂'.2⟩, hs⟩
          rintro rfl
          exact hφ₁'.1.2 (h₁.eq_right hs hφφ' hφ₁'.1.1 hφ₂)
      obtain ⟨W₂, hW₂, hW₁₂, hex'⟩ := hex.exists_transport h h₁ h₂ (subset_insert _ _) sdiff_subset
      refine (hex.twoEquivalent.trans _ _ _ (ih W₁ W₂ (insert χ X) hW₁₂ ?_ ?_ ?_ ?_)).trans _ _ _
        hex'.twoEquivalent.symm
      · refine insert_subset ⟨hW₁'.ge ⟨Or.inl rfl, fun e => hχ₁ (e ▸ hφ.1.1)⟩,
          fun hV => hχ₁ (h.subset_left hV)⟩ fun φ₁ hφ₁ => ⟨hW₁'.ge ⟨Or.inr (hX hφ₁).1,
          fun e => hφ.2 (e ▸ hφ₁)⟩, (hX hφ₁).2⟩
      · rw [hW₂]
        refine insert_subset ⟨Or.inl rfl, fun e => hχ₂ (e ▸ hφ'.1)⟩ fun φ₁ hφ₁ =>
          ⟨Or.inr (hX' hφ₁), ?_⟩
        rintro rfl
        refine hφ.2 ?_
        rw [h.symm.eq_right hφφ'.symm (sendsFeet_self (hf _ hφ₁ 1)).symm hφ.1.1 (hX hφ₁).1]
        exact hφ₁
      · rintro φ₁ (rfl | hφ₁)
        · exact hχ
        · exact hf φ₁ hφ₁
      · have hfin : ((W.handles \ V.handles) \ X).Finite :=
          W.isFeet.finite.subset fun φ hφ => Or.inl (Or.inr hφ.1.1)
        have e : (W₁.handles \ V.handles) \ insert χ X = ((W.handles \ V.handles) \ X) \ {φ} := by
          rw [hW₁']
          ext φ₁
          constructor
          · rintro ⟨⟨⟨rfl | h1, h2⟩, h3⟩, h4⟩
            · exact absurd (Or.inl rfl) h4
            · exact ⟨⟨⟨h1, h3⟩, fun h => h4 (Or.inr h)⟩, h2⟩
          · rintro ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩
            exact ⟨⟨⟨Or.inr h1, h2⟩, h3⟩, fun h => h.elim (fun e => hχ₁ (e ▸ h1)) h4⟩
        rw [e, ncard_sdiff_singleton_of_mem hφ, hn, Nat.add_sub_cancel]
  exact key _ W W' ∅ h (empty_subset _) (empty_subset _) (fun _ h => h.elim) rfl

end Handlebody

end FurtherNotions.RelativeHandlebody

end
