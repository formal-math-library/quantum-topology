/-
Tubes from which an odd torus is removed.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.LoopAdjustment
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MiddlePart
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Column
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapData

/-!
# Tubes with a hole

A tube is the product of the line with a three-manifold.  An odd torus in one of its slices is
removed.  Off a neighbourhood of the torus the rest is the same as the tube, so connections on it
are described by connections on the whole tube.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube f A c φ τ j K ε H i`: the half `H` is a tube
  without an odd torus.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.exists_identification`: the rest is the same.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.exists_isConnection`: connections.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.isPreconnected_preimage`: connected parts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- **A hole in a connected set.**  A closed part `Z` of the open set `T` is removed.  If the rest
of `T` is connected, then the rest of the larger set `S` is connected. -/
theorem isPreconnected_diff_of_isOpen {X : Type*} [TopologicalSpace X] {S T Z : Set X}
    (hS : IsPreconnected S) (hT : IsOpen T) (hTS : T \ Z ⊆ S) (hZ : IsClosed Z) (hZT : Z ⊆ T)
    (h : IsPreconnected (T \ Z)) : IsPreconnected (S \ Z) := by
  have key : ∀ {u v : Set X}, IsOpen u → IsOpen v → S \ Z ⊆ u ∪ v → (S \ Z ∩ u).Nonempty →
      (S \ Z ∩ v).Nonempty → T \ Z ∩ v = ∅ → (S \ Z ∩ (u ∩ v)).Nonempty :=
    fun {u v} hu hv huv ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩ h0 => by
      obtain ⟨z, hz, hz' | hz', hzv⟩ := hS (u \ Z ∪ T) (v \ Z)
        ((hu.sdiff hZ).union hT) (hv.sdiff hZ) (fun z hz => by
          by_cases h1 : z ∈ Z
          · exact .inl (.inr (hZT h1))
          · exact (huv ⟨hz, h1⟩).imp (fun h2 => .inl ⟨h2, h1⟩) fun h2 => ⟨h2, h1⟩)
        ⟨x, hx.1, .inl ⟨hxu, hx.2⟩⟩ ⟨y, hy.1, hyv, hy.2⟩
      · exact ⟨z, ⟨hz, hzv.2⟩, hz'.1, hzv.1⟩
      · exact (h0.subset ⟨⟨hz', hzv.2⟩, hzv.1⟩).elim
  intro u v hu hv huv hu0 hv0
  rcases (T \ Z ∩ v).eq_empty_or_nonempty with h1 | h1
  · exact key hu hv huv hu0 hv0 h1
  rcases (T \ Z ∩ u).eq_empty_or_nonempty with h2 | h2
  · rw [inter_comm u]
    exact key hv hu (union_comm u v ▸ huv) hv0 hu0 h2
  obtain ⟨x, hx, hx'⟩ := h u v hu hv (fun x hx => huv ⟨hTS hx, hx.2⟩) h2 h1
  exact ⟨x, ⟨hTS hx, hx.2⟩, hx'⟩

variable {N M E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace M]
  [ChartedSpace H' M] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) M] [Nonempty N]
  {g : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}

namespace TwistedHalf

/-- The half `H` is the tube `R` without an odd torus, which lies in the slice at the time zero.  A
neighbourhood of the torus lies over the closed set `K` at the times between `-ε` and `ε`.  The map
`i` is the inclusion. -/
structure IsHoledTube (f : Fin 3 → (y : M) → TangentSpace J y) (A : M → Matrix (Fin 4) (Fin 4) ℝ)
    (c : M → ℍ[ℝ]) (φ : ℤˣ → M → N) {R : TwistedHalf g B b} (τ : R.toPiece → ℝ)
    (j : OpenPartialHomeomorph (ℝ × M) R.toPiece) (K : Set M) (ε : ℝ) (H : TwistedHalf g B b)
    (i : H.toPiece → R.toPiece) : Prop where
  isTube : R.IsTube f A c φ τ j
  isClosed : IsClosed K
  smul_mem (k : Fin 2 → ℤˣ) (y : M) : y ∈ K → k • y ∈ K
  exists_isHoled : ∃ (m : Fin 2 → ℤ) (χ : (torusHalf (.whole 1) m).toPiece → R.toPiece)
    (ψ : (torusHalf .punctured m).toPiece → H.toPiece),
    Piece.IsPart χ ∧ Piece.CarriesField χ (fun _ => unitI) R.complexField ∧
      IsHoled (R.later 0) (torusFill .punctured m) χ H i ψ ∧
        ∀ x, |τ (χ x)| ≤ ε ∧ (j.symm (χ x)).2 ∈ K
  exists_column : ∃ C : TorusColumn J M (Fin 2 → ℤˣ), ∀ p : ℝ × M,
    j p ∉ range i ↔ p.1 = 0 ∧ ∃ y, y 0 = 0 ∧ C.coord y = p.2

variable {f : Fin 3 → (y : M) → TangentSpace J y} {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} {K : Set M} {ε : ℝ} {H : TwistedHalf g B b}
  {i : H.toPiece → R.toPiece}

omit [Nonempty N] in
/-- The group acts on the slices of a tube. -/
theorem IsTube.symm_smul (h : R.IsTube f A c φ τ j) (k : Fin 2 → ℤˣ) (x : R.toPiece) :
    (j.symm (k • x)).2 = k • (j.symm x).2 := by
  have h0 := h.isProductPart
  obtain ⟨y, hy⟩ := h0.exists_eq (mem_univ (τ x))
  rw [← hy, ← h0.smul k _ y (mem_univ _), h0.symm_apply_line, h0.symm_apply_line]

namespace IsHoledTube

variable (h : IsHoledTube f A c φ τ j K ε H i)
include h

theorem isPart : Piece.IsPart i :=
  let ⟨_, _, _, _, _, hH, _⟩ := h.exists_isHoled
  hH.isPart

theorem card_eq : H.card = 1 :=
  let ⟨_, _, _, _, _, hH, _⟩ := h.exists_isHoled
  hH.card_eq

/-- **Off the neighbourhood of the torus** the half is the same as the tube. -/
theorem exists_identification : ∃ a : OpenPartialHomeomorph H.toPiece R.toPiece, ⇑a = i ∧
    a.source = {x | ε < |τ (i x)| ∨ (j.symm (i x)).2 ∉ K} ∧
    a.target = {x | ε < |τ x| ∨ (j.symm x).2 ∉ K} ∧
    IsFrameIdentification H.toPiece.frame R.toPiece.frame a ∧
    ∀ (k : Fin 2 → ℤˣ), ∀ x ∈ a.target, k • x ∈ a.target ∧ a.symm (k • x) = k • a.symm x := by
  obtain ⟨m, χ, ψ, -, -, hH, hK⟩ := h.exists_isHoled
  have h0 := h.isTube.isProductPart
  have h1 : ∀ x : R.toPiece, ε < |τ x| ∨ (j.symm x).2 ∉ K → ∀ S, x ∉ χ '' S := by
    rintro _ hx S ⟨w, -, rfl⟩
    exact hx.elim (fun h1 => (hK w).1.not_gt h1) fun h1 => h1 (hK w).2
  have hO : IsOpen {x : R.toPiece | ε < |τ x| ∨ (j.symm x).2 ∉ K} :=
    (isOpen_lt continuous_const h0.contMDiff_time.continuous.abs).union
      (h.isClosed.isOpen_compl.preimage (continuous_snd.comp h0.continuous_symm_line))
  have : Nonempty H.toPiece := ⟨H.neck (1, Classical.arbitrary N)⟩
  obtain ⟨a, ha, has, hai⟩ := hH.isPart.exists_identification
    (hO.preimage hH.isPart.contMDiff.continuous) fun x hx k => hH.mfderiv_frame k x (h1 _ hx _)
  have hat : a.target = {x | ε < |τ x| ∨ (j.symm x).2 ∉ K} := by
    rw [← a.image_source_eq_target, ha, has]
    refine Subset.antisymm (image_preimage_subset _ _) fun x hx => ?_
    obtain ⟨z, rfl⟩ := hH.range_eq.superset (h1 x hx _)
    exact ⟨z, hx, rfl⟩
  refine ⟨a, ha, has, hat, hai, fun k x hx => ?_⟩
  have h2 : k • x ∈ a.target := by
    rw [hat] at hx ⊢
    rw [mem_ofPred_eq, h0.time_smul_line, h.isTube.symm_smul]
    exact hx.imp_right fun h2 h3 => h2 (by simpa using h.smul_mem k⁻¹ _ h3)
  refine ⟨h2, a.injOn (a.map_target h2) ?_ ?_⟩
  · rw [has, mem_preimage, hH.isPart.map_smul, ← ha, a.right_inv hx]
    exact hat.subset h2
  · rw [a.right_inv h2, ha, hH.isPart.map_smul, ← ha, a.right_inv hx]

/-- Parts of the tube which contain the neighbourhood of the torus stay connected. -/
theorem isPreconnected_preimage {S : Set R.toPiece} (hS : IsPreconnected S)
    (hS' : ∀ x, |τ x| ≤ ε → (j.symm x).2 ∈ K → x ∈ S) : IsPreconnected (i ⁻¹' S) := by
  obtain ⟨m, χ, ψ, hχ, -, hH, hK⟩ := h.exists_isHoled
  have hi := hH.isPart.isOpenEmbedding
  have h1 : range χ \ χ '' (range (torusFill .punctured m))ᶜ = i '' range ψ := by
    ext x
    constructor
    · rintro ⟨⟨w, rfl⟩, hw⟩
      obtain ⟨p, rfl⟩ : w ∈ range (torusFill .punctured m) := by
        by_contra h1
        exact hw ⟨w, h1, rfl⟩
      exact ⟨_, ⟨p, rfl⟩, hH.apply_end p⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      refine ⟨⟨_, (hH.apply_end p).symm⟩, hH.range_eq.subset (mem_range_self _)⟩
  have := preconnectedSpace_torusHalf .punctured m
  have h3 := isPreconnected_diff_of_isOpen hS hχ.isOpenEmbedding.isOpen_range
    (Z := χ '' (range (torusFill .punctured m))ᶜ)
    (fun x ⟨⟨w, hw⟩, _⟩ => hw ▸ hS' _ (hK w).1 (hK w).2) ?_ (image_subset_range _ _)
    (h1 ▸ (isPreconnected_range
      hH.isPart_end.contMDiff.continuous).image _ hi.continuous.continuousOn)
  · have h4 := h3.preimage_of_isOpenMap hi.injective hi.isOpenMap fun x hx =>
      hH.range_eq.superset hx.2
    convert h4 using 1
    ext x
    exact ⟨fun hx => ⟨hx, hH.range_eq.subset (mem_range_self x)⟩, fun hx => hx.1⟩
  · rw [← isOpen_compl_iff, ← hH.range_eq]
    exact hi.isOpen_range

theorem preconnectedSpace [PreconnectedSpace M] : PreconnectedSpace H.toPiece :=
  have := h.isTube.preconnectedSpace
  ⟨h.isPreconnected_preimage isPreconnected_univ fun _ _ _ => trivial⟩

/-- Both sides of the hole are those of the tube. -/
theorem exists_isProductPart [Nonempty M] : ∃ n : OpenPartialHomeomorph (ℝ × M) H.toPiece,
    IsProductPart (Fin 2 → ℤˣ) f H.toPiece.frame {t | ε < |t|} (fun x => τ (i x)) A n ∧
      ∀ p : ℝ × M, ε < |p.1| → i (n p) = j p := by
  have h0 := h.isTube.isProductPart
  obtain ⟨a, ha, has, hat, hai, haG⟩ := h.exists_identification
  have hT : ∀ x : R.toPiece, ε < |τ x| → x ∈ a.target := fun x hx => hat.superset (.inl hx)
  have h1 := (h0.isCylinder.mono (subset_univ {t | ε < |t|})).map hai.symm (s := fun x => τ (i x))
    (fun x hx => ⟨hT x hx, by rw [← ha, a.right_inv (hT x hx)], fun k => (haG k x (hT x hx)).2⟩)
    fun x hx => ⟨i x, hx, by rw [← ha, a.left_inv (has.superset (.inl hx))]⟩
  obtain ⟨n, hn, hn'⟩ := h1.exists_isProductPart (isOpen_lt continuous_const continuous_abs)
    h0.contMDiff_turn h0.turn_mem
  refine ⟨n, hn, fun p hp => ?_⟩
  rw [hn', ← ha, a.right_inv (hT _ _)]
  rwa [h0.height _ (mem_univ _)]

/-- **Connections on the tube**: every connection on the half agrees with one on the whole tube, off
a neighbourhood of the torus. -/
theorem exists_isConnection [CompactSpace M] {V : Set M} (hV : IsOpen V)
    (hVG : ∀ (k : Fin 2 → ℤˣ), ∀ y ∈ V, k • y ∈ V) (hKV : K ⊆ V) {δ : ℝ} (hδ : ε < δ)
    {D : Fin 4 → H.toPiece → ℍ[ℝ]} (hD : IsConnection (𝓡 4) pairTwist D) :
    ∃ X, IsConnection (𝓡 4) pairTwist X ∧ ∀ x, δ ≤ |τ (i x)| ∨ (j.symm (i x)).2 ∉ V →
      ∀ᶠ y in 𝓝 x, ∀ k, X k (i y) = D k y := by
  classical
  have h0 := h.isTube.isProductPart
  obtain ⟨a, ha, has, hat, hai, haG⟩ := h.exists_identification
  have hτ := h0.contMDiff_time.continuous
  have hj := continuous_snd.comp h0.continuous_symm_line
  have hK : IsCompact {x : R.toPiece | |τ x| ≤ ε ∧ (j.symm x).2 ∈ K} := by
    refine (((isCompact_Icc (a := -ε) (b := ε)).prod h.isClosed.isCompact).image
      h0.continuous_line).of_isClosed_subset ((isClosed_le hτ.abs continuous_const).inter
        (h.isClosed.preimage hj)) fun x hx => ⟨(τ x, (j.symm x).2), ⟨abs_le.1 hx.1, hx.2⟩, ?_⟩
    rw [← h0.symm_fst (mem_univ _)]
    exact j.right_inv (h0.target_eq.superset (mem_univ _))
  obtain ⟨β, hβ, -, hβ0, hβG, hβ1⟩ := exists_invariant_bump R.toPiece.isTwist.contMDiff_smul hK
    ((isOpen_lt hτ.abs continuous_const).inter (hV.preimage hj)) (fun x hx =>
      ⟨lt_of_le_of_lt hx.1 hδ, hKV hx.2⟩) fun k x hx => ⟨by
        show |τ (k • x)| < δ
        rw [h0.time_smul_line]
        exact hx.1, by
        show (j.symm (k • x)).2 ∈ V
        rw [h.isTube.symm_smul]
        exact hVG k _ hx.2⟩
  have hnear : ∀ x ∉ a.target, ∀ᶠ y in 𝓝 x, β y = 1 := fun x hx => by
    have h1 : x ∈ {x : R.toPiece | |τ x| ≤ ε ∧ (j.symm x).2 ∈ K} := by
      rw [hat, mem_ofPred_eq, not_or, not_lt, not_not] at hx
      exact hx
    exact hβ1.filter_mono (nhds_le_nhdsSet h1)
  refine ⟨fun k x => if x ∈ a.target then (1 - β x) • D k (a.symm x) else 0, fun k => ⟨fun x => ?_,
    fun x => ?_, fun l x => ?_⟩, fun x hx => ?_⟩
  · by_cases hx : x ∈ a.target
    · have h1 := ((contMDiff_const (c := (1 : ℝ))).sub hβ x).smul ((hD k).1.contMDiffAt.comp x
        (hai.contMDiffOn_symm.contMDiffAt (a.open_target.mem_nhds hx)))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [a.open_target.mem_nhds hx] with y hy
      rw [if_pos hy]
      rfl
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hnear x hx] with y hy
      simp [hy]
  · beta_reduce
    split_ifs
    · simp [(hD k).2.1]
    · rfl
  · beta_reduce
    by_cases hx : x ∈ a.target
    · rw [if_pos hx, if_pos (haG l x hx).1, (haG l x hx).2, hβG, (hD k).2.2 l, mul_smul_comm,
        smul_mul_assoc]
    · rw [if_neg hx, if_neg fun h1 => hx ?_, mul_zero, zero_mul]
      simpa using (haG l⁻¹ _ h1).1
  · have h1 : x ∈ a.source := has.superset (hx.imp hδ.trans_le fun h1 h2 => h1 (hKV h2))
    have h2 : ∀ᶠ y in 𝓝 (i x), β y = 0 := notMem_tsupport_iff_eventuallyEq.1 fun h2 =>
      hx.elim (hβ0 h2).1.not_ge fun h3 => h3 (hβ0 h2).2
    filter_upwards [a.open_source.mem_nhds h1,
      h.isPart.contMDiff.continuous.continuousAt.eventually h2] with y hy hy' k
    have h3 := a.map_source hy
    rw [ha] at h3
    rw [if_pos h3, hy', sub_zero, one_smul, ← ha, a.left_inv hy]

end IsHoledTube

end TwistedHalf

end FurtherProofs.PropertyP
