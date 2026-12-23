/-
Halves of twisted spaces with torus ends and a turned neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FilledPart
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfField
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionBoth

/-!
# Turned necks and torus ends

The frame on the neck of a connected half with torus ends may be changed by any rotations
`x ↦ u * x * star v`: the torus ends absorb the change.  At the same time the slices may be carried
to another three-manifold by a diffeomorphism.

## Main definitions

* `FurtherProofs.PropertyP.IsSliceUnit u`: invariant functions on the slice whose values are unit
  quaternions.
* `FurtherProofs.PropertyP.IsNeckTurn f' A' c' f A c ρ u v`: the diffeomorphism `ρ` carries the
  frames and complex structures of two necks to each other, up to the rotations.
* `FurtherProofs.PropertyP.TwistedHalf.IsTurned M L ρ b ι`: the half `M` is the half `L` with a
  turned neck.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.exists_isTurned`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix NNReal
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N'] [MulAction (Fin 2 → ℤˣ) N']
  {f' : Fin 3 → (y : N') → TangentSpace J' y} {A' : N' → Matrix (Fin 4) (Fin 4) ℝ} {c' : N' → ℍ[ℝ]}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {ρ : N' ≃ₘ^∞⟮J', J⟯ N} {u v : N' → ℍ[ℝ]}

variable (J) in
/-- The values of the invariant function `u` on the slice are unit quaternions. -/
structure IsSliceUnit (u : N → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ u
  norm_eq (y : N) : ‖u y‖ = 1
  smul_eq (g : Fin 2 → ℤˣ) (y : N) : u (g • y) = u y

variable (f' A' c' f A c ρ u v) in
/-- The diffeomorphism `ρ` carries the frame and the complex structure of a neck with the slices
`N'` to those of a neck with the slices `N`, up to the rotations `x ↦ u * x * star v`. -/
structure IsNeckTurn : Prop where
  left : IsSliceUnit J' u
  right : IsSliceUnit J' v
  map_smul (g : Fin 2 → ℤˣ) (y : N') : ρ (g • y) = g • ρ y
  contMDiff_turn (i k : Fin 4) : ContMDiff J' 𝓘(ℝ) ∞ fun y => A' y i k
  turn_mem (y : N') : A' y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ
  frame_eq (i : Fin 4) (y : N') : ((sliceFrame f' A' i y).1,
    (mfderiv J' J ρ y (sliceFrame f' A' i y).2 : E)) =
      ∑ k, pairTurn (u y) (v y) i k • sliceFrame f A k (ρ y)
  field_eq (y : N') : c' y = u y * c (ρ y) * star (u y)

namespace TwistedHalf

variable {L : TwistedHalf f A c}

/-- From everywhere before the neck of a connected half one gets to the torus ends. -/
theorem exists_joinedIn_lt [PreconnectedSpace L.toPiece] (hL : 0 < L.card) {a : ℝ} (ha : 0 < a)
    {x : L.toPiece} (hx : L.neckTime x < a) (r : ℝ) :
    ∃ y, r < L.time y ∧ JoinedIn {x | L.neckTime x < a} x y := by
  have : LocallyPathConnectedSpace L.toPiece :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) L.toPiece
  have h1 : IsPathConnected {x | L.neckTime x < a} := (isOpen_lt
    L.isNeckTimeFunction.contMDiff.continuous continuous_const).isConnected_iff_isPathConnected.1
      ⟨⟨x, hx⟩, L.isPreconnected_lt ha⟩
  have h2 : 0 < max r 0 + 1 := by positivity
  refine ⟨(L.ends ⟨0, hL⟩).toFun (max r 0 + 1, 0), ?_, h1.joinedIn x hx _ ?_⟩
  · rw [L.time_toFun _ _ _ h2]
    linarith [le_max_left r 0]
  · show L.neckTime _ < a
    rw [L.neckTime_toFun _ h2]
    linarith

/-- **Any rotations of the frame on the neck continue** to the half if there are torus ends. -/
theorem exists_spinTurn_neck [PreconnectedSpace L.toPiece] (hL : 0 < L.card) {b : ℝ} (hb : 0 < b)
    {u v : N → ℍ[ℝ]} (hu : IsSliceUnit J u) (hv : IsSliceUnit J v) :
    ∃ (S : SpinTurn L.toPiece) (r : ℝ), (∀ t y, b ≤ t →
        S.matrix (L.neck (t, y)) = pairTurn (u y) (v y) ∧ S.left (L.neck (t, y)) = u y) ∧
      (∀ x, r < L.time x → ∀ t, S.path (t, x) = 1) ∧ ∀ k t t' y, r < t → r < t' →
        S.left ((L.ends k).toFun (t, y)) = S.left ((L.ends k).toFun (t', y)) ∧
        S.right ((L.ends k).toFun (t, y)) = S.right ((L.ends k).toFun (t', y)) := by
  have hσ := L.isNeckTimeFunction.contMDiff
  have hσc : Continuous L.neckTime := hσ.continuous
  have hσG := L.isNeckTimeFunction.smul
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have hba : 0 < b - a := sub_pos.2 hab
  let V : Opens L.toPiece := ⟨{x | 0 < L.neckTime x}, isOpen_lt continuous_const hσc⟩
  have hV (g : Fin 2 → ℤˣ) : ∀ x ∈ V, g • x ∈ V := fun x hx => lt_of_lt_of_eq hx (hσG g x).symm
  have hVs : ContMDiff (𝓡 4) J ∞ fun x : V => (L.neck.symm x).2 := fun x =>
    (contMDiffAt_snd.comp x.1 (L.isProductEnd.contMDiffOn_symm.contMDiffAt
      (L.neck.open_target.mem_nhds (L.isProductEnd.target_eq.superset x.2)))).comp x
        (contMDiff_subtype_val x)
  have hVG (g : Fin 2 → ℤˣ) (x : V) : (L.neck.symm (g • x.1)).2 = g • (L.neck.symm x).2 :=
    congrArg Prod.snd (L.isProductEnd.symm_smul g x.2).1
  let T : SpinTurn (L.toPiece.restrict V hV) :=
    { left := fun x : V => star (u (L.neck.symm x).2)
      right := fun x : V => star (v (L.neck.symm x).2)
      path := fun _ => 1
      contMDiff_left := conjugation.contDiff.comp_contMDiff (hu.contMDiff.comp hVs)
      contMDiff_right := conjugation.contDiff.comp_contMDiff (hv.contMDiff.comp hVs)
      contMDiff_path := fun _ _ => contMDiff_const
      norm_left := fun x => by rw [norm_star, hu.norm_eq]
      norm_right := fun x => by rw [norm_star, hv.norm_eq]
      det_ne_zero := fun _ => by simp
      left_smul := fun g x => congrArg star ((congrArg u (hVG g x)).trans (hu.smul_eq g _))
      right_smul := fun g x => congrArg star ((congrArg v (hVG g x)).trans (hv.smul_eq g _))
      path_smul := fun _ _ _ => rfl
      path_zero := fun _ => rfl }
  have himg (s : Set L.toPiece) : Subtype.val '' {x : V | a ≤ L.neckTime x ∧ x.1 ∈ s} =
      {x | a ≤ L.neckTime x} ∩ s :=
    Set.ext fun x => ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, ha.trans_le hx.1⟩, hx, rfl⟩⟩
  have hC : Subtype.val '' {x : V | a ≤ L.neckTime x} = {x | a ≤ L.neckTime x} := by
    simpa using himg univ
  have hK : Subtype.val '' {x : V | a ≤ L.neckTime x ∧ L.neckTime x ≤ b} =
      {x | a ≤ L.neckTime x} ∩ {x | L.neckTime x ≤ b} := himg {x | L.neckTime x ≤ b}
  have hCK : IsOpen ({x : V | a ≤ L.neckTime x} \
      {x : V | a ≤ L.neckTime x ∧ L.neckTime x ≤ b}) := by
    convert (isOpen_lt continuous_const hσc).preimage (continuous_subtype_val (p := (· ∈ V)))
      using 1
    ext x
    exact ⟨fun hx => not_le.1 fun h1 => hx.2 ⟨hx.1, h1⟩, fun hx => ⟨(hab.trans hx).le,
      fun h1 => h1.2.not_gt hx⟩⟩
  obtain ⟨S, r, hST, hSp, hSt⟩ := (Piece.isEmbedding_val V hV).isPart.exists_turn T L.isTorusTime
    (C := {x : V | a ≤ L.neckTime x}) (K := {x : V | a ≤ L.neckTime x ∧ L.neckTime x ≤ b})
    (hC ▸ isClosed_le continuous_const hσc) (fun g x hx => hx.trans_eq (hσG g x.1).symm) ⟨-1, by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (L.time_eq_of_neckTime x.1 x.2).le⟩ (by
      refine Topology.IsInducing.subtypeVal.isCompact_iff.2 (hK ▸
        (L.isCompact_le (max b 0)).of_isClosed_subset ((isClosed_le continuous_const hσc).inter
          (isClosed_le hσc continuous_const)) fun x hx => ⟨?_, hx.2.trans (le_max_left _ _)⟩)
      rw [L.time_eq_of_neckTime x (ha.trans_le hx.1)]
      linarith [le_max_right b 0])
    (fun g x hx => ⟨hx.1.trans_eq (hσG g x.1).symm, (hσG g x.1).trans_le hx.2⟩)
    (fun x hx => hx.1) hCK (fun z hz ρ => by
      obtain ⟨y, hy, hzy⟩ := exists_joinedIn_lt hL ha (not_le.1 fun h => hz (hC.superset h)) ρ
      exact ⟨y, hy, hzy.mono fun x (hx : L.neckTime x < a) h => hx.not_ge (hK.subset h).1⟩)
    (χ := fun x : V => Real.smoothTransition ((L.neckTime x - a) / (b - a)))
    (Real.smoothTransition.contDiff.comp_contMDiff (((hσ.comp contMDiff_subtype_val).sub
      contMDiff_const).div_const _)) (fun g x =>
      congrArg (fun s => Real.smoothTransition ((s - a) / (b - a))) (hσG g x.1))
    fun x hx => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (not_le.1 hx).le) hba.le)
  · refine ⟨S, r, fun t y ht => ?_, hSp, hSt⟩
    have h0 : 0 < t := by linarith
    have h1 := L.isProductEnd.height (t, y) h0
    have h2 := hST (⟨L.neck (t, y), h0.trans_eq h1.symm⟩ : V) (by
      refine Real.smoothTransition.one_of_one_le ((one_le_div hba).2 ?_)
      rw [h1]
      exact sub_le_sub_right ht a)
    have h3 : L.neck.symm (L.neck (t, y)) = (t, y) := L.neck.left_inv (L.isProductEnd.mem_source h0)
    have h4 : T.matrix ⟨L.neck (t, y), h0.trans_eq h1.symm⟩ =
        pairTurn (star (u y)) (star (v y)) := by
      show 1 * pairTurn (star (u (L.neck.symm (L.neck (t, y))).2))
        (star (v (L.neck.symm (L.neck (t, y))).2)) = _
      rw [h3, one_mul]
    refine ⟨h2.1.trans ?_, h2.2.trans ?_⟩
    · rw [h4]
      exact Matrix.inv_eq_right_inv (pairTurn_star_mul (hu.norm_eq y) (hv.norm_eq y))
    · show star (star (u (L.neck.symm (L.neck (t, y))).2)) = _
      rw [h3, star_star]

variable (L) in
/-- **The half `M` is the half `L` with a turned neck**, whose slices are carried to the old ones by
the map `ρ`.  The new neck starts later than the old one. -/
structure IsTurned [Nonempty N] (M : TwistedHalf f' A' c') (ρ : N' → N) (b : ℝ≥0)
    (ι : M.toPiece → L.toPiece) : Prop where
  isPart : Piece.IsPart ι
  surjective : Function.Surjective ι
  carriesField : Piece.CarriesField ι M.complexField L.complexField
  isIsometricFar : IsIsometricFar ι
  apply_neck (t : ℝ) (y : N') : 0 < t → ι (M.neck (t, y)) = (L.later b).neck (t, ρ y)
  card_eq : M.card = L.card
  exists_time_eq : ∃ r, 0 ≤ r ∧ (∀ x, M.time x = lateTime (L.time (ι x) - r)) ∧
    ∀ k, ∃ l, ∀ t y, ι ((M.ends k).toFun (t, y)) = (L.ends l).toFun (t + (r + 2), y)

/-- The half with the turned neck is connected. -/
theorem IsTurned.preconnectedSpace [Nonempty N] [PreconnectedSpace L.toPiece]
    {M : TwistedHalf f' A' c'} {ρ : N' → N} {b : ℝ≥0} {ι : M.toPiece → L.toPiece}
    (h : L.IsTurned M ρ b ι) : PreconnectedSpace M.toPiece :=
  ⟨h.isPart.isOpenEmbedding.isInducing.isPreconnected_image.1 <| by
    rw [image_univ, h.surjective.range_eq]
    exact isPreconnected_univ⟩

/-- **A turned neck**: the torus ends absorb any rotations of the frame on the neck. -/
theorem exists_isTurned [Nonempty N'] [Nonempty N] [PreconnectedSpace L.toPiece] (hL : 0 < L.card)
    {b : ℝ≥0} (hb : 0 < b) (h : IsNeckTurn f' A' c' f A c ρ u v) :
    ∃ (M : TwistedHalf f' A' c') (ι : M.toPiece → L.toPiece), L.IsTurned M ρ b ι := by
  have hρ' (g : Fin 2 → ℤˣ) (y : N) : ρ.symm (g • y) = g • ρ.symm y :=
    ρ.injective <| show ρ (ρ.symm (g • y)) = ρ (g • ρ.symm y) by
      rw [h.map_smul, ρ.apply_symm_apply, ρ.apply_symm_apply]
  have hunit {u : N' → ℍ[ℝ]} (hu : IsSliceUnit J' u) : IsSliceUnit J fun y => star (u (ρ.symm y)) :=
    ⟨conjugation.contDiff.comp_contMDiff (hu.contMDiff.comp ρ.symm.contMDiff), fun y => by
      rw [norm_star, hu.norm_eq], fun g y => by rw [hρ', hu.smul_eq]⟩
  obtain ⟨S, r, hS, hSp, hSt⟩ := exists_spinTurn_neck hL (NNReal.coe_pos.2 hb) (hunit h.left)
    (hunit h.right)
  set r₀ : ℝ := max r 0
  have hr₀ : 0 ≤ r₀ := le_max_right _ _
  have hrr : r ≤ r₀ := le_max_left _ _
  have hb : (0 : ℝ) < b := NNReal.coe_pos.2 hb
  have hLf : Piece.IsEndField L.complexField L.time := ⟨L.contMDiff_complexField,
    L.complexField_mul_self, L.complexField_smul, L.exists_bound, L.exists_leftCommutator_eq_zero⟩
  let s (z : L.toPiece) : ℍ[ℝ] := star (S.left z) * L.complexField z * S.left z
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ s :=
    contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
      ((conjugation.contDiff.comp_contMDiff S.contMDiff_left).prodMk_space
        L.contMDiff_complexField)).prodMk_space S.contMDiff_left)
  have hsG (g : Fin 2 → ℤˣ) (z : L.toPiece) : s (g • z) = s z := by
    simp only [s, S.left_smul, L.complexField_smul]
  have hι : Piece.IsPart (X := L.toPiece) (Y := S.target) (id : L.toPiece → L.toPiece) :=
    S.isTurn_target.isPart Function.injective_id contMDiff_id fun _ _ => rfl
  have hg : Piece.IsPart (X := S.target) (Y := L.toPiece) (id : L.toPiece → L.toPiece) :=
    (S.isTurn_target.symm (g := (id : L.toPiece → L.toPiece)) contMDiff_id (fun _ _ => rfl)
      contMDiff_id (fun _ => rfl) fun _ => rfl).isPart Function.injective_id contMDiff_id
        fun _ _ => rfl
  obtain ⟨C, r', hr'⟩ := hLf.exists_far L.isTorusTime hι S.isTurn_target
    (fun x hx => hSp x (hrr.trans_lt hx)) hr₀
    (fun k t t' y ht ht' => hSt k t t' y (hrr.trans_lt ht) (hrr.trans_lt ht')) (J := s) hs
    fun x => rfl
  obtain ⟨Ψ, hΨ, hΨL, -⟩ := S.exists_isTorusTime L.isTorusTime hr₀
    (fun x hx => hSp x (hrr.trans_lt hx)) fun k t t' y ht ht' =>
      hSt k t t' y (hrr.trans_lt ht) (hrr.trans_lt ht')
  have hcyl : IsCylinder J' Eq (fun (g : Fin 2 → ℤˣ) (y : N') => g • y) (sliceFrame f' A')
      (M := S.target) S.target.frame L.neckTime (fun q => L.neck (q.1, ρ q.2)) (Ioi b) := by
    have h0 := L.isCylinder.mono (Ioi_subset_Ioi hb.le)
    refine ⟨fun t y ht => ?_, fun t y ht => h0.height t _ ht, fun x hx => ?_, fun t y y' ht => ?_,
      fun g t y ht => ?_, fun i t y ht => ?_⟩
    · exact (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap
        (ρ.isLocalDiffeomorph y)).comp _ _ (h0.isLocalDiffeomorphAt t (ρ y) ht)
    · obtain ⟨y, hy⟩ := h0.exists_eq x hx
      exact ⟨ρ.symm y, by rwa [ρ.apply_symm_apply]⟩
    · exact (h0.eq_iff t (ρ y) (ρ y') ht).trans ρ.injective.eq_iff
    · rw [h.map_smul]
      exact h0.smul g t (ρ y) ht
    · have h1 := (h0.isLocalDiffeomorphAt t (ρ y) ht).mdifferentiableAt (by simp)
      have h2 := (mdifferentiable_id (I := 𝓘(ℝ, ℝ)) (M := ℝ) t).prodMap
        (ρ.contMDiff.mdifferentiable (by simp) y)
      refine (mfderiv_comp_apply (t, y) (f := Prod.map id ρ) h1 h2 (sliceFrame f' A' i y)).trans ?_
      rw [mfderiv_prodMap (p := (t, y)) (mdifferentiable_id _)
        (ρ.contMDiff.mdifferentiable (by simp) _), mfderiv_id]
      have h5 (B : ℝ × E →L[ℝ] EuclideanSpace ℝ (Fin 4)) (a : Fin 4 → ℝ) (w : Fin 4 → ℝ × E) :
          B (∑ k, a k • w k) = ∑ k, a k • B (w k) := by simp only [map_sum, map_smul]
      refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) L.neck (t, ρ y)) (h.frame_eq i y)).trans
        ((h5 _ _ _).trans ?_)
      have h3 := (hS t (ρ y) ht.le).1
      rw [ρ.symm_apply_apply] at h3
      have h4 : (S.matrix (L.neck (t, ρ y)))⁻¹ = pairTurn (u y) (v y) := by
        rw [h3]
        exact Matrix.inv_eq_right_inv (pairTurn_star_mul (h.left.norm_eq y) (h.right.norm_eq y))
      show _ = ∑ k, (S.matrix (L.neck (t, ρ y)))⁻¹ i k • L.toPiece.frame k (L.neck (t, ρ y))
      rw [h4]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (h0.mfderiv_eq k t (ρ y) ht)
  have hσ := L.isNeckTimeFunction.contMDiff
  have hσc : Continuous L.neckTime := hσ.continuous
  have h1 := hcyl.shift (-(b : ℝ))
  rw [show (· - -(b : ℝ)) ⁻¹' Ioi (b : ℝ) = Ioi 0 by ext t; simp] at h1
  have h2 := h1.late zero_le_two
  obtain ⟨n, hn, hn'⟩ := h2.exists_isProductPart isOpen_Ioi h.contMDiff_turn h.turn_mem
  have hnt (t : ℝ) (y : N') : n (t, y) = L.neck (t + 2 + b, ρ y) := by
    rw [hn']
    exact congrArg (fun s => L.neck (s, ρ y)) (sub_neg_eq_add _ _)
  have hpos {x : L.toPiece} (hx : 0 < lateTime (L.neckTime x + -b)) : b + 2 < L.neckTime x := by
    linarith [lateTime_pos_iff.1 hx]
  have hνf : IsNeckTimeFunction (Fin 2 → ℤˣ) (M := S.target) S.target.frame
      fun x => lateTime (L.neckTime x + -b) := by
    refine ⟨contDiff_lateTime.comp_contMDiff (hσ.add contMDiff_const), fun g x =>
      congrArg (fun s => lateTime (s + -b)) (L.isNeckTimeFunction.smul g x), fun i x => ?_⟩
    have h3 : HasDerivAt (fun t => lateTime (t + -b)) (Real.smoothTransition
        ((L.neckTime x + -b) / 2)) (L.neckTime x) :=
      (hasDerivAt_lateTime (L.neckTime x + -b)).comp_add_const _ _
    have h4 : ContMDiff (M := S.target) (𝓡 4) 𝓘(ℝ) ∞ L.neckTime := hσ
    rw [frameDeriv_comp_real h3.differentiableAt (h4.mdifferentiableAt (by simp)),
      h3.deriv, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    rcases le_or_gt (L.neckTime x) b with hx | hx
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      exact zero_le_one
    · obtain ⟨y, hy⟩ := hcyl.exists_eq x hx
      refine mul_le_one₀ (Real.smoothTransition.le_one _) (abs_nonneg _) ?_
      rw [← hy, hcyl.frameDeriv_time isOpen_Ioi hσ hx y i]
      exact entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1
        (h.turn_mem y)).1 0 i
  have hfar {x : L.toPiece} (hx : max r' 0 < lateTime (L.time x - r₀)) : r' < L.time x := by
    have h3 : 2 < L.time x - r₀ := lateTime_pos_iff.1 ((le_max_right r' 0).trans_lt hx)
    have h4 : max r' 0 < L.time x - r₀ - 2 := hx.trans_eq (lateTime_of_ge h3.le)
    linarith [le_max_left r' 0]
  have htime {x : L.toPiece} (hx : 0 < lateTime (L.neckTime x + -b)) :
      lateTime (L.time x - r₀) = -1 := lateTime_of_nonpos (by
    rw [L.time_eq_of_neckTime x (by linarith [hpos hx])]
    linarith)
  have hcomp (r : ℝ) : IsCompact {x | lateTime (L.time x - r₀) ≤ r ∧
      lateTime (L.neckTime x + -b) ≤ r} := by
    refine (L.isCompact_le (|r| + 3 + r₀ + b)).of_isClosed_subset ((isClosed_le
      hΨ.contMDiff.continuous continuous_const).inter (isClosed_le hνf.contMDiff.continuous
        continuous_const)) fun x hx => ?_
    have h3 {t : ℝ} (ht : lateTime t ≤ r) : t < |r| + 3 := by
      have h4 := (lateTime_lt_iff (by positivity)).1 (ht.trans_lt ((le_abs_self r).trans_lt
        (lt_add_one _)))
      linarith
    exact ⟨by linarith [h3 hx.1], by linarith [h3 hx.2]⟩
  have hneck (t : ℝ) (y : N') (ht : 0 < t) : s (n (t, y)) = c' y := by
    have h3 := (hS (t + 2 + b) (ρ y) (by linarith)).2
    show star (S.left _) * L.complexField _ * S.left _ = _
    rw [hnt, h3, ρ.symm_apply_apply, L.complexField_neck _ _ (by linarith), h.field_eq, star_star]
  refine ⟨{
    toPiece := S.target
    time := fun x => lateTime (L.time x - r₀)
    card := L.card
    ends := Ψ
    neckTime := fun x => lateTime (L.neckTime x + -b)
    neck := n
    complexField := s
    isProductEnd := hn.isProductEnd
    isNeckTimeFunction := hνf
    contMDiff_time := hΨ.contMDiff
    time_smul := hΨ.smul
    time_toFun := hΨ.height
    exists_toFun_eq := hΨ.exists_eq
    eq_of_toFun_eq := hΨ.disjoint
    time_eq_of_neckTime := fun _ => htime
    neckTime_eq_of_time := fun x hx => lateTime_of_nonpos (by
      rw [L.neckTime_eq_of_time x (by linarith [lateTime_pos_iff.1 hx])]
      linarith)
    isCompact_le := hcomp
    contMDiff_complexField := hs
    complexField_mul_self := fun x => conj_mul_self (S.norm_left x) (L.complexField_mul_self x)
    complexField_smul := hsG
    complexField_neck := hneck
    exists_bound := by
      choose D hD using fun i => (hcomp (max r' 0 + 1)).exists_bound_of_continuousOn
        (contMDiff_frameDeriv (contMDiffOn_univ.1 (S.target.isLocalFrameOn.contMDiffOn i))
          hs).continuous.continuousOn
      refine ⟨max C (∑ i, |D i|), fun i x => ?_⟩
      have h3 : D i ≤ max C (∑ i, |D i|) := (le_abs_self _).trans ((Finset.single_le_sum
        (f := fun i => |D i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
          (le_max_right _ _))
      have h4 := le_max_right r' 0
      rcases le_or_gt (lateTime (L.neckTime x + -b)) 1 with hx | hx
      · rcases le_or_gt (lateTime (L.time x - r₀)) (max r' 0 + 1) with ht | ht
        · exact (hD i x ⟨ht, by linarith⟩).trans h3
        · exact ((hr' x (hfar (by linarith))).1 i).trans (le_max_left _ _)
      · have h5 := hn.isCylinder
        have h6 : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.2 one_pos
        obtain ⟨y, hy⟩ := h5.exists_eq x (one_pos.trans hx)
        have h7 := h5.frameDeriv_eq isOpen_Ioi (hs.mdifferentiable (by simp)) (c := c')
          (fun t ht y => hneck t y ht) (one_pos.trans hx) h6 y i
        rw [hy] at h7
        rw [h7]
        have h8 := h5.height 1 y h6
        exact (hD i _ ⟨(htime (one_pos.trans_eq h8.symm)).trans_le (by linarith),
          h8.trans_le (by linarith)⟩).trans h3
    exists_leftCommutator_eq_zero := ⟨max r' 0, fun x hx => (hr' x (hfar hx)).2⟩ }, id, hg,
      Function.surjective_id, ?_, ⟨r₀, fun x hx => ?_⟩, fun t y _ => (hnt t y).trans
        (L.later_neck b t (ρ y)).symm, rfl, r₀, hr₀, fun _ => rfl, fun k => ⟨k, hΨL k⟩⟩
  · exact Piece.CarriesField.symm (X := L.toPiece) (Y := S.target)
      ⟨S, S.isTurn_target, fun _ => rfl⟩ hι hg (fun _ => rfl) fun _ => rfl
  · have h3 := lateTime_pos_iff.1 (hr₀.trans_lt hx)
    refine ⟨pairTurn (star (S.left x)) (star (S.right x)), pairTurn_mem ((norm_star _).trans
      (S.norm_left x)) ((norm_star _).trans (S.norm_right x)), fun m => ?_⟩
    have h4 : S.matrix x = pairTurn (S.left x) (S.right x) :=
      (congrArg (· * _) (hSp x (by linarith) 1)).trans (one_mul _)
    have h5 : (S.matrix x)⁻¹ = pairTurn (star (S.left x)) (star (S.right x)) := by
      rw [h4]
      exact Matrix.inv_eq_left_inv (pairTurn_star_mul (S.norm_left x) (S.norm_right x))
    rw [← h5]
    exact congrArg (fun B => B (S.target.frame m x)) (mfderiv_id (I := 𝓡 4) (M := L.toPiece))

end TwistedHalf

end FurtherProofs.PropertyP
