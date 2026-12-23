/-
Unions with a half without an odd torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.FilledEdge

/-!
# Unions with halves without an odd torus

A half without an odd torus is a part of the whole half.  So its unions are parts of unions with the
whole half, and the numbers agree up to a sign.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_number_withoutTorus`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold Function TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E H N E' H' N' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [MulAction (Fin 2 → ℤˣ) N]
  {f g : Fin 3 → (y : N) → TangentSpace J y} {A B : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N'] [ChartedSpace H' N'] [MulAction (Fin 2 → ℤˣ) N'] [Nonempty N']
  {f' g' : Fin 3 → (y : N') → TangentSpace J' y} {A' B' : N' → Matrix (Fin 4) (Fin 4) ℝ}
  {c' : N' → ℍ[ℝ]} {L : TwistedHalf f A c} {M : TwistedHalf g B c} {L' : TwistedHalf f' A' c'}
  {R : TwistedHalf g' B' c'} {X X' : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
  {k : OpenPartialHomeomorph M.toPiece X} {i' : OpenPartialHomeomorph L'.toPiece X'} {b : ℝ≥0}
  {k' : OpenPartialHomeomorph (R.later b).toPiece X'} {T d : ℝ} {p : L.toPiece → L'.toPiece}
  {q : M.toPiece → R.toPiece} {σ : N → N'}

/-- **A union with a half without an odd torus** is a part of the union with the whole half, and the
numbers agree up to a sign, if the surfaces lie in the other half or in the neck. -/
theorem IsUnion.exists_number_withoutTorus [Nonempty N] (h : L.IsUnion M X i k T)
    (hX : X.IsConnected) (h' : L'.IsUnion (R.later b) X' i' k' T) (hX' : X'.IsConnected)
    (hp : Piece.IsPart p) (hps : Surjective p) (hpm : IsIsometricFar p)
    (hM : R.IsWithoutTorus M d q) (hσ : Surjective σ)
    (hpn : ∀ t y, 0 < t → p (L.neck (t, y)) = L'.neck (t, σ y))
    (hqn : ∀ t y, 0 < t → q (M.neck (t, y)) = (R.later b).neck (t, σ y)) :
    ∃ (F : X.toPiece → X'.toPiece) (ε : ℤˣ), Piece.IsPart F ∧
      (∀ x, L.neckTime x < 2 * T → F (i x) = i' (p x)) ∧
      (∀ x, M.neckTime x < 2 * T → F (k x) = k' (q x)) ∧
      ∀ a a', IsSeparated a → List.Forall₂ (Place.IsImage F) a a' →
        (∀ s ∈ a, s.zeros ⊆ i '' {x | L.neckTime x < 2 * T}) → number X' a' = ε * number X a := by
  obtain ⟨F, hF, h1, h2⟩ := h.exists_isPart_both h' hp hM.isPart hσ hpn hqn
  obtain ⟨m, φ, Z, ψ, hφ, hφR, hφt, hqr, hψ, hqψ, ⟨r, hr⟩, -⟩ := hM.exists_torus
  obtain ⟨τ, hτ⟩ := h.exists_isLongNeck
  obtain ⟨τ', hτ'⟩ := h'.exists_isLongNeck
  obtain ⟨r', hr'⟩ := hpm
  have hT := h.one_le
  have hT' : 0 < 2 * T := by linarith
  have hTT : T < 2 * T := by linarith
  have hi := h.isInside
  have hk := h.symm.isInside
  have hk' := h'.symm.isInside
  have hk'c := hk'.isPartOn.contMDiffOn.continuousOn
  have hLt := L.isNeckTimeFunction.contMDiff.continuous
  have hpt {x : L.toPiece} : L'.neckTime (p x) < 2 * T ↔ L.neckTime x < 2 * T :=
    neckTime_lt_iff_of_neck hp.injective hσ hpn hT'
  have hqt {x : M.toPiece} {s : ℝ} (hs : 0 < s) :
      (R.later b).neckTime (q x) < s ↔ M.neckTime x < s :=
    neckTime_lt_iff_of_neck (L' := R.later b) hM.isPart.injective hσ hqn hs
  have hφt' (x) : (R.later b).neckTime (φ x) < 0 := by
    show lateTime (R.neckTime (φ x) - b) < 0
    rw [hφt, lateTime_of_nonpos (by linarith [b.2])]
    norm_num
  have hφB (x) : (R.later b).neckTime (φ x) < 2 * T := (hφt' x).trans hT'
  have hψB (x) : M.neckTime (ψ x) < 2 * T := (hqt hT').1 (by rw [hqψ]; exact hφB _)
  -- the odd torus in both spaces
  let V : Opens (R.later b).toPiece := ⟨{x | (R.later b).neckTime x < 2 * T}, hk'.isPartOn.isOpen⟩
  have hV (a : Fin 2 → ℤˣ) : ∀ x ∈ V, a • x ∈ V := fun x hx => hk'.isPartOn.smul_mem a hx
  obtain ⟨hφ', hφw⟩ := hφ.codRestrict hφR V hV hφB
  have hφ₁ : Piece.IsPart (X := (torusHalf (.whole 1) m).toPiece) (Y := X'.toPiece)
      fun x => k' (φ x) := Piece.isPartOn_univ.1
    (hk'.isPartOn.comp (Piece.isPartOn_univ.2 hφ) fun x _ => hφB x)
  have hφ₂ : Piece.CarriesField (X := (torusHalf (.whole 1) m).toPiece) (Y := X'.toPiece)
      (fun x => k' (φ x)) (fun _ => unitI) X'.complexField :=
    (hk'.carriesField V hV fun x hx => hx).comp hφw
      (Piece.isPartOn_iff_isPart_restrict.1 hk'.isPartOn) hφ'
  have hψ₁ : Piece.IsPart (X := (torusHalf Z m).toPiece) (Y := X.toPiece) fun x => k (ψ x) :=
    Piece.isPartOn_univ.1 (hk.isPartOn.comp (Piece.isPartOn_univ.2 hψ) fun x _ => hψB x)
  have hKc (s : ℝ) : IsCompact {x | (R.later b).neckTime x ≤ s} :=
    (R.later b).isCompact_neckTime_le hM.card_eq s
  have hK₀ : IsCompact (k' '' {x | (R.later b).neckTime x ≤ 0}) :=
    (hKc 0).image_of_continuousOn (hk'c.mono fun x hx => lt_of_le_of_lt hx hT')
  have hφK : closure (range fun x => k' (φ x)) ⊆ k' '' {x | (R.later b).neckTime x ≤ 0} :=
    closure_minimal (range_subset_iff.2 fun x => ⟨φ x, (hφt' x).le, rfl⟩) hK₀.isClosed
  have hdisj {x : L'.toPiece} (hx : L'.neckTime x < 2 * T) :
      i' x ∉ k' '' {x | (R.later b).neckTime x ≤ 0} := by
    rintro ⟨w, hw, hwx⟩
    obtain ⟨t, ht, y, -, rfl⟩ := h'.exists_neck_eq hx (lt_of_le_of_lt hw hT') hwx.symm
    have h3 := (R.later b).isProductEnd.height (2 * T - t, y) (sub_pos.2 ht.2)
    exact (h3.symm.trans_le hw).not_gt (sub_pos.2 ht.2)
  have hrange : range F = ((fun x => k' (φ x)) '' (range (torusFill Z m))ᶜ)ᶜ := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, rfl⟩ ⟨w, hw, hwz⟩
      rcases h.exists_eq_or z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [h1 x hx] at hwz
        exact hdisj (hpt.2 hx) ⟨φ w, (hφt' w).le, hwz⟩
      · rw [h2 x hx] at hwz
        exact hqr.subset ⟨x, rfl⟩ ⟨w, hw, hk'.isPartOn.injOn (hφB w) ((hqt hT').2 hx) hwz⟩
    · rcases h'.exists_eq_or z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨x, rfl⟩ := hps x
        exact ⟨i x, h1 x (hpt.1 hx)⟩
      · obtain ⟨x, rfl⟩ := hqr.superset fun ⟨w, hw, hwx⟩ => hz ⟨w, hw, congrArg k' hwx⟩
        exact ⟨k x, h2 x ((hqt hT').1 hx)⟩
  -- the frames far out
  have hC₁ : IsCompact (i '' {x | L.time x ≤ r' ∧ L.neckTime x ≤ T}) :=
    ((L.isCompact_le (max r' T)).of_isClosed_subset
      ((isClosed_le L.contMDiff_time.continuous continuous_const).inter
        (isClosed_le hLt continuous_const)) fun x hx =>
          ⟨hx.1.trans (le_max_left _ _), hx.2.trans (le_max_right _ _)⟩).image_of_continuousOn
      (hi.isPartOn.contMDiffOn.continuousOn.mono fun x hx => lt_of_le_of_lt hx.2 hTT)
  have hC₂ : IsCompact (k '' (q ⁻¹' ({x | (R.later b).neckTime x ≤ T} \ range φ))) := by
    refine ((hM.isPart.isOpenEmbedding.isInducing.isCompact_preimage_iff fun x hx => ?_).2
      ((hKc T).diff hφ.isOpenEmbedding.isOpen_range)).image_of_continuousOn
        (hk.isPartOn.contMDiffOn.continuousOn.mono fun x hx => ?_)
    · exact hqr.superset fun ⟨w, _, hw⟩ => hx.2 ⟨w, hw⟩
    · exact (hqt hT').1 (lt_of_le_of_lt hx.1 hTT)
  obtain ⟨ε, hε⟩ := exists_number_eq_of_range_eq hX hX' hF hφ₁ hφ₂
    (hK₀.of_isClosed_subset isClosed_closure hφK) hψ₁
    (fun x => (h2 _ (hψB x)).trans (congrArg k' (hqψ x))) hrange (hC₁.union hC₂) (r := r)
    (fun z hz hz' => by
      rcases hτ.exists_apply_eq (by linarith) z with ⟨x, hx, hxT, rfl⟩ | ⟨x, hx, hxT, rfl⟩
      · have hx' : L.neckTime x < 2 * T := hxT.trans_lt hTT
        obtain ⟨A, hA, hA'⟩ := hr' x (not_le.1 fun h3 => hz (.inl ⟨x, ⟨h3, hxT⟩, rfl⟩))
        refine ⟨A, hA, mfderiv_frame_of_identification hτ.left.identification
          hτ'.left.identification hF hp hx (hτ'.left.mem_source_iff.2 (hpt.2 hx')) ?_ hA'⟩
        filter_upwards [(isOpen_lt hLt continuous_const).mem_nhds hx'] with y hy using h1 y hy
      · have hx' : M.neckTime x < 2 * T := hxT.trans_lt hTT
        refine (hz (.inr ⟨x, ⟨?_, fun ⟨w, hw⟩ => hz' (subset_closure ⟨w, ?_⟩)⟩, rfl⟩)).elim
        · exact le_of_forall_gt fun s hs => (hqt (by linarith)).2 (hxT.trans_lt hs)
        · exact (congrArg k' hw).trans (h2 x hx').symm) fun x hx =>
      Piece.IsRotationAt.comp_of_mdifferentiableAt (Y := M.toPiece) (Z := X.toPiece)
        ((hk.isPartOn.contMDiffAt (hψB x)).mdifferentiableAt (by simp))
        ((hψ.contMDiff x).mdifferentiableAt (by simp))
        (Piece.isRotationAt_of_eventuallyEq (Y := X.toPiece) (.refl _ _)
          (hτ.right.identification.mfderiv_eq _ (hτ.right.mem_source_iff.2 (hψB x)))) (hr x hx)
  refine ⟨F, ε, hF, h1, h2, fun a a' ha haa haL => ?_⟩
  rw [hε a a' ha haa fun s hs => ?_, ← mul_assoc, Int.units_coe_mul_self, one_mul]
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hs
  have h3 := haa.get (haa.length_eq.symm ▸ j.2) j.2
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨x, hx, rfl⟩ := h3.zeros_eq.subset hy
  obtain ⟨x, hxT, rfl⟩ := haL _ (List.get_mem ..) hx
  exact hdisj (hpt.2 hxT) (h1 x hxT ▸ hφK hy')

end FurtherProofs.PropertyP.TwistedHalf
