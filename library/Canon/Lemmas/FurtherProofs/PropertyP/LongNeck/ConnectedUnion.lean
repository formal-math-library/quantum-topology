/-
A part of a connected space is replaced by another one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Replacement

/-!
# Replacement in connected spaces

A half is cut out of a connected twisted space and another half is put in its place.  The new space
is connected if both halves have as many components as the slices of the neck allow.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsComplement.isConnected`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A space with an end is not compact. -/
theorem TwistedSpace.not_isCompact_univ {X : TwistedSpace} (hX : 0 < X.card) :
    ¬ IsCompact (univ : Set X) := fun h => by
  obtain ⟨r, hr⟩ := (h.image X.isEndSystem.contMDiff.continuous).bddAbove
  have h1 : 0 < max r 0 + 1 := by positivity
  have h2 := hr ⟨(X.ends ⟨0, hX⟩).toFun (max r 0 + 1, 0), trivial, rfl⟩
  rw [X.isEndSystem.height _ _ _ h1] at h2
  linarith [le_max_left r 0]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R R' : TwistedHalf f' A' c} {X X' : TwistedSpace}
  {l : L.toPiece → X.toPiece} {φ : R.toPiece → X.toPiece}
  {i : OpenPartialHomeomorph L.toPiece X'} {j : OpenPartialHomeomorph R'.toPiece X'} {T : ℝ}

/-- A clopen set contains a slice of the neck at all times or at none. -/
theorem TwistedHalf.IsUnion.neck_mem (h : L.IsUnion R' X' i j T) {W : Set X'} (hW : IsClopen W)
    {t t' : ℝ} (ht : t ∈ Ioo 0 (2 * T)) (ht' : t' ∈ Ioo 0 (2 * T)) {y : N}
    (hy : j (R'.neck (t, y)) ∈ W) : j (R'.neck (t', y)) ∈ W := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have h1 : IsPreconnected ((fun t => j (R'.neck (t, y))) '' Ioo 0 (2 * T)) := by
    refine isPreconnected_Ioo.image _ (j.continuousOn.comp
      (R'.isProductEnd.contMDiffOn.continuousOn.comp (by fun_prop) ?_) ?_)
    · intro t ht
      rw [R'.isProductEnd.source_eq]
      exact ⟨ht.1, trivial⟩
    · intro t ht
      rw [hσ.right.source_eq]
      exact (R'.isProductEnd.height _ ht.1).trans_lt ht.2
  exact h1.subset_isClopen hW ⟨_, ⟨t, ht, rfl⟩, hy⟩ ⟨t', ht', rfl⟩

/-- **Replacement in a connected space**: the new space is connected if the slices meet all
components of the new half, and if the half which is cut out has no fewer components than the
slices. -/
theorem TwistedHalf.IsComplement.isConnected [Nonempty N] (hL : L.IsComplement l φ)
    (hR : R.card = 0) (hφ : Piece.IsPart φ) (h : L.IsUnion R' X' i j T)
    (hN : ∀ V : Set N, IsClopen V → (∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) →
      ∃ S : Set R.toPiece, IsClopen S ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ S, g • x ∈ S) ∧
        ∀ t y, 0 < t → (R.neck (t, y) ∈ S ↔ y ∈ V))
    (hR' : ∀ S : Set R'.toPiece, IsClopen S → (∀ x, 1 / 4 < R'.neckTime x → x ∈ S) → S = univ)
    (hX : X.IsConnected) : X'.IsConnected := by
  obtain ⟨ι, hι, hι1, -, hι2⟩ := hL.exists_isPartOn h
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  have hRc : Continuous R.neckTime := R.isNeckTimeFunction.contMDiff.continuous
  have hRc' : Continuous R'.neckTime := R'.isNeckTimeFunction.contMDiff.continuous
  have h0 {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (1 / 2)) : 0 < t ∧ t ∈ Ioo 0 (2 * T) :=
    ⟨by linarith [ht.1], by linarith [ht.1], by linarith [ht.2]⟩
  have hj : ContinuousOn j {y | R'.neckTime y < 1 / 2} := j.continuousOn.mono fun y hy => by
    have h1 : R'.neckTime y < 1 / 2 := hy
    rw [hσ.right.source_eq]
    exact h1.trans_le (by linarith)
  -- a set in the old space for a set in the new one
  let P (S : Set R.toPiece) (W : Set X'.toPiece) : Prop := IsClopen S ∧ IsClopen W ∧
    ∀ t t' y, 0 < t → t' ∈ Ioo 0 (2 * T) → (R.neck (t, y) ∈ S ↔ j (R'.neck (t', y)) ∈ W)
  let O (S : Set R.toPiece) (W : Set X'.toPiece) : Set X.toPiece :=
    {x | x ∉ φ '' {x | R.neckTime x ≤ 1 / 4} ∧ ι x ∈ W} ∪ φ '' ({x | R.neckTime x < 1 / 2} ∩ S)
  have hO {S W} (h : P S W) : IsOpen (O S W) :=
    (hι.contMDiffOn.continuousOn.isOpen_inter_preimage hι.isOpen h.2.1.isOpen).union
      (hφ.isOpenEmbedding.isOpenMap _ ((isOpen_lt hRc continuous_const).inter h.1.isOpen))
  have hOι {S W} (h : P S W) {x} (hx : x ∉ φ '' {x | R.neckTime x ≤ 1 / 4}) (hxO : x ∈ O S W) :
      ι x ∈ W := by
    obtain ⟨-, h1⟩ | ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hxO
    · exact h1
    · have h1 : 1 / 4 < R.neckTime x := not_le.1 fun h => hx ⟨x, h, rfl⟩
      have h2 := h0 ⟨h1, hx1⟩
      obtain ⟨y, hy⟩ := R.isCylinder.exists_eq x h2.1
      rw [← hy, hι2 _ ⟨h1, hx1⟩]
      exact (h.2.2 _ _ y h2.1 h2.2).1 (hy.symm ▸ hx2)
  have hOu (S W) : O S W ∪ O Sᶜ Wᶜ = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ φ '' {x | R.neckTime x ≤ 1 / 4}
    · obtain ⟨y, hy, rfl⟩ := hx
      have h1 : R.neckTime y < 1 / 2 := lt_of_le_of_lt hy (by norm_num)
      exact (em (y ∈ S)).imp (fun h => .inr ⟨y, ⟨h1, h⟩, rfl⟩) fun h => .inr ⟨y, ⟨h1, h⟩, rfl⟩
    · exact (em (ι x ∈ W)).imp (fun h => .inl ⟨hx, h⟩) fun h => .inl ⟨hx, h⟩
  have hP {S W} (h : P S W) : P Sᶜ Wᶜ :=
    ⟨h.1.compl, h.2.1.compl, fun t t' y ht ht' => not_congr (h.2.2 t t' y ht ht')⟩
  have hOd {S W} (h : P S W) : Disjoint (O S W) (O Sᶜ Wᶜ) := disjoint_left.2 fun x hx hx' => by
    by_cases hxC : x ∈ φ '' {x | R.neckTime x ≤ 1 / 4}
    · obtain ⟨h1, -⟩ | ⟨y, ⟨-, hy⟩, rfl⟩ := hx
      · exact h1 hxC
      obtain ⟨h1, -⟩ | ⟨y', ⟨-, hy'⟩, hyy⟩ := hx'
      · exact h1 hxC
      · exact hy' (hφ.injective hyy ▸ hy)
    · exact hOι (hP h) hxC hx' (hOι h hxC hx)
  have hOn {S W} (h : P S W) (hSW : O S W = univ) : W = univ := by
    have h2 {x} (hx : 1 / 4 < R'.neckTime x) (hx' : R'.neckTime x < 1 / 2) : j x ∈ W := by
      have h3 := h0 ⟨hx, hx'⟩
      obtain ⟨y, hy⟩ := R'.isCylinder.exists_eq x h3.1
      have h2 : (0 : ℝ) < 1 / 8 := by norm_num
      rw [← hy]
      refine (h.2.2 (1 / 8) _ y h2 h3.2).1 ?_
      obtain ⟨h4, -⟩ | ⟨y', ⟨-, hy'⟩, hyy⟩ := hSW.superset (mem_univ (φ (R.neck (1 / 8, y))))
      · exact absurd ⟨_, (R.isProductEnd.height (1 / 8, y) h2).trans_le (by norm_num), rfl⟩ h4
      · exact hφ.injective hyy ▸ hy'
    have h3 {W : Set X'.toPiece} (hW : IsClopen W) :
        IsOpen ({y | R'.neckTime y < 1 / 2} ∩ j ⁻¹' W) :=
      hj.isOpen_inter_preimage (isOpen_lt hRc' continuous_const) hW.isOpen
    have h4 : ({y | 1 / 4 < R'.neckTime y} ∪ {y | R'.neckTime y < 1 / 2} ∩ j ⁻¹' W)ᶜ =
        {y | R'.neckTime y < 1 / 2} ∩ j ⁻¹' Wᶜ := by
      ext y
      rw [mem_compl_iff, mem_union, not_or]
      refine ⟨fun ⟨h5, h6⟩ => ?_, fun ⟨h5, h6⟩ => ⟨fun h7 => h6 (h2 h7 h5), fun h7 => h6 h7.2⟩⟩
      have h7 : R'.neckTime y < 1 / 2 := (not_lt.1 h5).trans_lt (by norm_num)
      exact ⟨h7, fun h8 => h6 ⟨h7, h8⟩⟩
    have h5 := hR' _ ⟨isOpen_compl_iff.1 (h4 ▸ h3 h.2.1.compl),
      (isOpen_lt continuous_const hRc').union (h3 h.2.1)⟩ fun y hy => .inl hy
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ j '' {x | R'.neckTime x ≤ 1 / 4}
    · obtain ⟨y, hy, rfl⟩ := hx
      have h6 : R'.neckTime y ≤ 1 / 4 := hy
      exact ((h5.superset (mem_univ y)).resolve_left fun h7 => h6.not_gt h7).2
    · obtain ⟨x, hx', rfl⟩ := hι1.superset hx
      exact hOι h hx' (hSW ▸ mem_univ x)
  have hjs : {x | R'.neckTime x < 1 / 2} ⊆ j.source := fun y hy => by
    have h1 : R'.neckTime y < 1 / 2 := hy
    rw [hσ.right.source_eq]
    exact h1.trans_le (by linarith)
  refine ⟨?_, fun W hW hWg hWn => ?_⟩
  · by_contra h1
    have h2 : IsCompact (univ : Set X') := by
      refine (X'.isEndSystem.isCompact_le 0).of_isClosed_subset isClosed_univ fun x _ => ?_
      show X'.time x ≤ 0
      by_contra! hx
      obtain ⟨m, -⟩ := X'.isEndSystem.exists_eq x hx
      exact h1 m.pos
    have : Nonempty X.toPiece := ⟨φ (R.neck (1, Classical.arbitrary N))⟩
    obtain ⟨r, hr, hr'⟩ := hι.exists_inverse
    have h3 : IsCompact (j '' {x | R'.neckTime x < 1 / 2})ᶜ := h2.of_isClosed_subset
      (j.isOpen_image_of_subset_source (isOpen_lt hRc' continuous_const) hjs).isClosed_compl
        (subset_univ _)
    refine TwistedSpace.not_isCompact_univ hX.1 (((h3.image_of_continuousOn
      (hr.contMDiffOn.continuousOn.mono ?_)).union ((R.isCompact_neckTime_le hR (1 / 2)).image
        hφ.contMDiff.continuous)).of_isClosed_subset isClosed_univ fun x _ => ?_)
    · rw [hι1]
      refine compl_subset_compl.2 (image_mono fun x (hx : R'.neckTime x ≤ 1 / 4) => ?_)
      exact hx.trans_lt (by norm_num)
    · refine or_iff_not_imp_right.2 fun hx => ?_
      have h4 : x ∉ φ '' {x | R.neckTime x ≤ 1 / 4} := fun h4 =>
        hx (image_mono (fun y (hy : R.neckTime y ≤ 1 / 4) => hy.trans (by norm_num)) h4)
      refine ⟨ι x, ?_, hr' x h4⟩
      rintro ⟨y, hy, hyx⟩
      have h5 : 1 / 4 < R'.neckTime y := not_le.1 fun h5 =>
        hι1.subset (mem_image_of_mem ι h4) ⟨y, h5, hyx⟩
      have h6 := h0 ⟨h5, hy⟩
      obtain ⟨z, hz⟩ := R'.isCylinder.exists_eq y h6.1
      rw [← hz, ← hι2 _ ⟨h5, hy⟩] at hyx
      have h7 := R.isProductEnd.height (R'.neckTime y, z) h6.1
      refine hx ⟨_, h7.trans_le (le_of_lt hy), hι.injOn ?_ h4 hyx⟩
      rintro ⟨w, hw, hwz⟩
      rw [hφ.injective hwz] at hw
      exact (h7.symm.trans_le hw).not_gt h5
  · have h38 : (3 / 8 : ℝ) ∈ Ioo 0 (2 * T) := ⟨by norm_num, by linarith⟩
    have hV : IsClopen {y | j (R'.neck (3 / 8, y)) ∈ W} := by
      refine hW.preimage (j.continuousOn.comp_continuous
        (R'.isProductEnd.contMDiffOn.continuousOn.comp_continuous (by fun_prop) fun y => ?_)
          fun y => ?_)
      · rw [R'.isProductEnd.source_eq]
        exact ⟨h38.1, trivial⟩
      · rw [hσ.right.source_eq]
        exact (R'.isProductEnd.height _ h38.1).trans_lt h38.2
    obtain ⟨S, hS, hSg, hSV⟩ := hN {y | j (R'.neck (3 / 8, y)) ∈ W} hV fun g y hy => by
      show j (R'.neck (3 / 8, g • y)) ∈ W
      rw [R'.isProductEnd.smul g _ y h38.1, hσ.right.map_smul]
      · exact hWg g _ hy
      · exact (R'.isProductEnd.height _ h38.1).trans_lt h38.2
    have h1 : P S W := ⟨hS, hW, fun t t' y ht ht' => (hSV t y ht).trans
      ⟨h.neck_mem hW h38 ht', h.neck_mem hW ht' h38⟩⟩
    have h2 : (O S W)ᶜ = O Sᶜ Wᶜ := IsCompl.compl_eq ⟨hOd h1, codisjoint_iff.2 (hOu S W)⟩
    rcases (O S W).eq_empty_or_nonempty with h3 | h3
    · rw [h3, compl_empty] at h2
      exact absurd (compl_univ_iff.1 (hOn (hP h1) h2.symm)) hWn.ne_empty
    · refine hOn h1 (hX.2 _ ⟨?_, hO h1⟩ ?_ h3)
      · exact isOpen_compl_iff.1 (h2.symm ▸ hO (hP h1))
      · rintro g x (⟨h4, h5⟩ | ⟨y, ⟨hy, hy'⟩, rfl⟩)
        · exact .inl ⟨hι.smul_mem g h4, (hι.map_smul g h4).symm ▸ hWg g _ h5⟩
        · exact .inr ⟨g • y, ⟨(R.isNeckTimeFunction.smul g y).trans_lt hy, hSg g y hy'⟩,
            hφ.map_smul g y⟩

end FurtherProofs.PropertyP
