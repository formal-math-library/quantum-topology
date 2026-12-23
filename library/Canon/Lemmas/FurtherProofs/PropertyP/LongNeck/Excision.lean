/-
A part of a twisted space is cut out along its neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Cut
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CarriedField
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.GluedFrame

/-!
# Excision

A half `R` without torus ends is a part of a twisted space `X`, as the neighbourhood of a torus is.
Then the rest of `X` is a half, too, and `X` is the union of both, up to the frame near the neck.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsComplement L l φ`: the half `L` is the rest of the space.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_isComplement`: excision.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

namespace TwistedHalf

variable (R : TwistedHalf f A c)

/-- A half without torus ends is compact up to the neck. -/
theorem isCompact_neckTime_le (hR : R.card = 0) (b : ℝ) : IsCompact {x | R.neckTime x ≤ b} := by
  have h1 : ∀ x, R.time x ≤ 0 := fun x => by
    by_contra! h2
    obtain ⟨k, -⟩ := R.exists_toFun_eq x h2
    exact (Fin.cast hR k).elim0
  refine (R.isCompact_le (max b 0)).of_isClosed_subset
    (isClosed_le R.isNeckTimeFunction.contMDiff.continuous continuous_const) fun x hx =>
      ⟨(h1 x).trans (le_max_right _ _), le_trans hx (le_max_left _ _)⟩

/-- The neck is a cylinder. -/
theorem isCylinder : IsCylinder J Eq (fun (g : Fin 2 → ℤˣ) (y : N) => g • y) (sliceFrame f A)
    R.toPiece.frame R.neckTime R.neck (Ioi 0) :=
  R.isProductEnd.isProductPart.isCylinder

end TwistedHalf

/-- The start of the neck of a part without torus ends is a neck in the whole space. -/
theorem Piece.IsPart.exists_isCylinder {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
    [Nonempty R.toPiece] {X : Piece (Fin 2 → ℤˣ) pairTwist} {φ : R.toPiece → X} (hφ : IsPart φ)
    (hR : R.card = 0) (hframe : ∀ x, R.neckTime x < 5 → ∀ i,
      mfderiv (𝓡 4) (𝓡 4) φ x (R.toPiece.frame i x) = X.frame i (φ x)) :
    ∃ σ : X → ℝ, IsNeckTimeFunction (Fin 2 → ℤˣ) X.frame σ ∧
      IsCylinder J Eq (fun (g : Fin 2 → ℤˣ) (y : N) => g • y) (sliceFrame f A) X.frame σ
        (fun q => φ (R.neck (1 - q.1, q.2))) (Ioo (-1) 1) ∧
      (∀ x, R.neckTime x ≤ 2 → σ (φ x) = 1 - R.neckTime x) ∧
      (∀ y, -1 < σ y → ∃ x, R.neckTime x < 2 ∧ φ x = y) ∧ ∀ y ∉ range φ, σ y = -2 := by
  have hτ := R.isNeckTimeFunction.neg.late 4 1
  have hτc : Continuous R.neckTime := R.isNeckTimeFunction.contMDiff.continuous
  obtain ⟨j, hj, hjs, hji⟩ := hφ.exists_identification
    (isOpen_lt hτc (continuous_const (y := (5 : ℝ)))) hframe
  have hjm : ∀ x, R.neckTime x < 5 → x ∈ j.source := fun x hx => hjs.superset hx
  let σ : X → ℝ := Function.extend φ (fun x => lateTime (-R.neckTime x + 4) - 1) fun _ => -2
  have h1 : ∀ x, σ (φ x) = lateTime (-R.neckTime x + 4) - 1 := fun x =>
    hφ.injective.extend_apply _ _ x
  have h2 : ∀ y ∉ range φ, σ y = -2 := fun y hy => Function.extend_apply' _ _ _ hy
  have h3 : ∀ x, R.neckTime x ≤ 2 → σ (φ x) = 1 - R.neckTime x := fun x hx => by
    rw [h1, lateTime_of_ge (by linarith)]
    ring
  have h4 : ∀ y, -1 < σ y → ∃ x, R.neckTime x < 2 ∧ φ x = y := fun y hy => by
    by_cases h : y ∈ range φ
    · obtain ⟨x, rfl⟩ := h
      refine ⟨x, ?_, rfl⟩
      by_contra! h5
      rw [h1] at hy
      linarith [lateTime_nonpos (t := -R.neckTime x + 4) (by linarith)]
    · rw [h2 y h] at hy
      linarith
  have h5 : ∀ x, 4 ≤ R.neckTime x → lateTime (-R.neckTime x + 4) - 1 = -2 := fun x hx => by
    rw [lateTime_of_nonpos (by linarith)]
    norm_num
  have hK := R.isCompact_neckTime_le hR 4
  have hσ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ σ := hφ.contMDiff_extend hτ.contMDiff contMDiff_const hK
    fun x hx => h5 x (not_le.1 hx).le
  refine ⟨σ, ⟨hσ, fun g y => ?_, fun i y => ?_⟩, ?_, h3, h4, h2⟩
  · by_cases h : y ∈ range φ
    · obtain ⟨x, rfl⟩ := h
      rw [← hφ.map_smul, h1, h1, R.isNeckTimeFunction.smul]
    · refine (h2 _ fun ⟨x, hx⟩ => h ⟨g⁻¹ • x, ?_⟩).trans (h2 y h).symm
      rw [hφ.map_smul, hx, inv_smul_smul]
  · by_cases h : y ∈ φ '' {x | R.neckTime x ≤ 4}
    · obtain ⟨x, hx, rfl⟩ := h
      have h6 := hji.frameDeriv_comp (hjm x (lt_of_le_of_lt hx (by norm_num))) i
        (hσ.mdifferentiableAt (x := j x) (by simp))
      rw [hj] at h6
      rw [← h6, show σ ∘ φ = _ from funext h1]
      exact hτ.abs_frameDeriv_le i x
    · have h6 : σ =ᶠ[𝓝 y] fun _ => -2 := by
        filter_upwards [(hK.image hφ.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds h]
          with z hz
        by_cases h7 : z ∈ range φ
        · obtain ⟨x, rfl⟩ := h7
          exact (h1 x).trans (h5 x (not_le.1 fun h8 => hz ⟨x, h8, rfl⟩).le)
        · exact h2 z h7
      rw [frameDeriv, h6.mfderiv_eq, mfderiv_const]
      exact abs_zero.trans_le zero_le_one
  · have h6 := (((R.isCylinder.mono (S' := Ioo 0 2) fun t ht => ht.1).map hji
      (s := fun y => 1 - σ y) (fun x hx => ⟨hjm x (by linarith [hx.2]),
        by rw [hj, h3 x hx.2.le, sub_sub_cancel], fun g => by rw [hj, hφ.map_smul]⟩) fun y hy => by
          obtain ⟨x, hx, rfl⟩ := h4 y (by linarith [hy.2])
          rw [h3 x hx.le, sub_sub_cancel] at hy
          exact ⟨x, hy, congrFun hj x⟩).neg.shift 1)
    rw [hj, Set.neg_Ioo] at h6
    convert h6 using 1
    · funext k y
      rw [sliceFrame_neg, neg_neg]
    · funext y
      ring
    · funext q
      rw [neg_sub]
    · ext t
      rw [mem_preimage, mem_Ioo, mem_Ioo]
      constructor <;> rintro ⟨h7, h8⟩ <;> constructor <;> linarith

/-- A part without torus ends is a half if the start of its neck is made longer. -/
theorem Piece.IsPart.exists_isNeckHalf
    {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c} [Nonempty R.toPiece]
    {X : Piece (Fin 2 → ℤˣ) pairTwist} {φ : R.toPiece → X} (hφ : IsPart φ)
    (hframe : ∀ x, R.neckTime x < 5 → ∀ i,
      mfderiv (𝓡 4) (𝓡 4) φ x (R.toPiece.frame i x) = X.frame i (φ x)) {σ : X → ℝ}
    (hσ : IsNeckTimeFunction (Fin 2 → ℤˣ) X.frame σ)
    (h : IsCylinder J Eq (fun (g : Fin 2 → ℤˣ) (y : N) => g • y) (sliceFrame f A) X.frame σ
        (fun q => φ (R.neck (1 - q.1, q.2))) (Ioo (-1) 1))
    (h1 : ∀ x, R.neckTime x ≤ 2 → σ (φ x) = 1 - R.neckTime x)
    (h2 : ∀ y, -1 < σ y → ∃ x, R.neckTime x < 2 ∧ φ x = y) {S T : ℝ} (hT : 1 ≤ T)
    (hTS : T + 3 / 4 = S) :
    ∃ k : OpenPartialHomeomorph R.toPiece X,
      IsNeckHalf (Fin 2 → ℤˣ) R.toPiece.frame (neckFrame X.frame σ S) k R.neckTime
        (fun y => -(lateTime (neckTime S (σ y) + S) - T)) T ∧
      (∀ x, R.neckTime x < 1 / 2 → k x = φ x) ∧
      ∀ u ∈ Ioo (-1 : ℝ) 1, ∀ t, t < 2 * T → neckTime S u + S + t = 2 * T + 2 →
        ∀ y, k (R.neck (t, y)) = φ (R.neck (1 - u, y)) := by
  have hS : 1 / 2 ≤ S := by linarith
  have : Nonempty X := ⟨φ (Classical.arbitrary _)⟩
  obtain ⟨γ, hγ, h3⟩ := h.neg_slice.exists_isCylinder_neck hσ.neg.contMDiff
    (sum_sliceFrame R.isProductEnd.turn_mem) hS
  rw [neckFrame_neg X.frame hσ.contMDiff] at h3
  obtain ⟨j, hj, hjs, hji⟩ := hφ.exists_identification (isOpen_lt
    R.isNeckTimeFunction.contMDiff.continuous (continuous_const (y := (1 / 2 : ℝ))))
      fun x hx => hframe x (lt_trans hx (by norm_num))
  have h4 : IsCylinder J Eq (fun (g : Fin 2 → ℤˣ) (y : N) => g • y)
      (sliceFrame (fun i y => -f i y) fun y => -A y) R.toPiece.frame
      (fun x => R.neckTime x + -1 / 2) (fun q => R.neck (q.1 + 1 / 2, q.2)) (Ioi (-1 / 2)) := by
    convert R.isCylinder.shift (-1 / 2) using 1
    · funext q
      congr 2
      ring
    · ext t
      rw [mem_preimage, mem_Ioi, mem_Ioi]
      constructor <;> intro <;> linarith
  have hσj : ∀ x, R.neckTime x < 1 / 2 → σ (j x) = 1 - R.neckTime x := fun x hx => by
    rw [hj, h1 x (by linarith)]
  have hjn : IsFrameIdentification R.toPiece.frame (neckFrame X.frame σ S) j :=
    ⟨hji.contMDiffOn, hji.contMDiffOn_symm, fun x hx i => (hji.mfderiv_eq x hx i).trans
      (neckFrame_eq_self X.frame S (by
        have h5 : R.neckTime x < 1 / 2 := hjs.subset hx
        rw [hσj x h5]
        exact lt_abs.2 (Or.inl (by linarith))) i).symm⟩
  have hjt : j.target = {y | neckTime S (-σ y) < -S} := by
    rw [← j.image_source_eq_target, hjs, hj]
    ext y
    refine Iff.trans ⟨?_, fun hy => ?_⟩ (neckTime_lt_neg_iff hS).symm
    · rintro ⟨x, hx, rfl⟩
      have h5 : R.neckTime x < 1 / 2 := hx
      rw [h1 x (by linarith)]
      linarith
    · obtain ⟨x, hx, rfl⟩ := h2 y (by linarith)
      rw [h1 x hx.le] at hy
      exact ⟨x, show R.neckTime x < 1 / 2 by linarith, rfl⟩
  obtain ⟨k, hk, hks, hkt, hkt', hkg, hk1, hk2⟩ := IsCylinder.exists_extension (b := -1 / 2)
    (c := 2 * T - 1 / 2 - S) (d := S) (l := j) (by norm_num) (by linarith)
    (h3.mono (Ioo_subset_Ioo_right (by linarith))) h4
    (fun g x => by rw [R.isNeckTimeFunction.smul]) hjn
    (by
      rw [hjs]
      ext x
      exact ⟨fun h5 : R.neckTime x < 1 / 2 => show R.neckTime x + -1 / 2 < 0 by linarith,
        fun h5 : R.neckTime x + -1 / 2 < 0 => show R.neckTime x < 1 / 2 by linarith⟩) hjt
    (fun x hx => by
      rw [hσj x (by linarith), neckTime_of_le (by linarith)]
      ring) (fun g x _ => by rw [hj, hφ.map_smul]) fun t ht y => by
      have h5 := hγ (t - 1 / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [neckTime_of_le (by linarith [ht.2]), sub_add_cancel] at h5
      show j (R.neck (t + 1 / 2, y)) = φ (R.neck (1 - -γ (t - S), y))
      rw [hj, h5]
      congr 3
      ring
  rw [sub_add_cancel] at hks hkt' hkg hk2
  have hR : ∀ x, R.neckTime x + -1 / 2 < 2 * T - 1 / 2 ↔ R.neckTime x < 2 * T := fun x => by
    constructor <;> intro <;> linarith
  refine ⟨k, ⟨hk, ?_, ?_, fun x hx => ?_, fun g x hx => hkg g x ((hR x).2 hx)⟩,
    fun x hx => (hk1 x (by linarith)).trans (congrFun hj x), fun u hu t ht hut y => ?_⟩
  · simp only [hks, hR]
  · rw [hkt]
    ext y
    show neckTime S (-σ y) < _ ↔ -(lateTime (neckTime S (σ y) + S) - T) < T
    rw [neckTime_neg, neg_sub, sub_lt_self_iff, lateTime_pos_iff]
    constructor <;> intro <;> linarith
  · have h5 := hkt' x ((hR x).2 hx)
    rw [neckTime_neg] at h5
    show -(lateTime (neckTime S (σ (k x)) + S) - T) = _
    rw [lateTime_of_ge (by linarith)]
    linarith
  · have h5 := hγ (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h6 := strictMono_neckTime hS hu.2
    rw [neckTime_of_ge (t := 1) (by norm_num)] at h6
    have h7 := hk2 (t - 1 / 2) ⟨by linarith, by linarith⟩ y
    rw [neckTime_neg, show -neckTime S u = t - 1 / 2 - S by linarith] at h5
    simp only [sub_add_cancel] at h7
    rw [h7, h5, neg_neg]

/-- The half `L` is the rest of the twisted space `X` when the part `φ`, which is the half `R`, is
cut out: up to the frame near the neck, `X` is the union of both along a neck of any length. -/
structure TwistedHalf.IsComplement (L : TwistedHalf f A c) {f' : Fin 3 → (y : N) → TangentSpace J y}
    {A' : N → Matrix (Fin 4) (Fin 4) ℝ} {R : TwistedHalf f' A' c} {X : TwistedSpace}
    (l : L.toPiece → X.toPiece) (φ : R.toPiece → X.toPiece) : Prop where
  isPart : Piece.IsPart l
  compl_subset : (range φ)ᶜ ⊆ range l
  neckTime_eq (x : L.toPiece) : l x ∉ range φ → L.neckTime x = -1
  mfderiv_frame (i : Fin 4) (x : L.toPiece) : l x ∉ range φ →
    mfderiv (𝓡 4) (𝓡 4) l x (L.toPiece.frame i x) = X.frame i (l x)
  complexField_eq (x : L.toPiece) : l x ∉ range φ → X.complexField (l x) = L.complexField x
  exists_isUnion (T : ℝ) : 1 ≤ T → ∃ (X' : TwistedSpace) (F : X'.toPiece → X.toPiece)
    (i : OpenPartialHomeomorph L.toPiece X') (k : OpenPartialHomeomorph R.toPiece X'),
    L.IsUnion R X' i k T ∧ (Piece.IsPart F ∧ Function.Surjective F ∧
      Piece.CarriesField F X'.complexField X.complexField ∧ ∃ K, IsCompact K ∧
        ∀ x ∉ K, ∀ i, mfderiv (𝓡 4) (𝓡 4) F x (X'.frame i x) = X.frame i (F x)) ∧
    (∀ x, l x ∉ range φ → F (i x) = l x) ∧ ∀ x, R.neckTime x < 1 / 2 → F (k x) = φ x

/-- Excision, if the frame of `X` is that of `R` on the part. -/
theorem TwistedSpace.exists_isComplement_of_frame [CompactSpace N] [Nonempty N] (X : TwistedSpace)
    (R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c) (hR : R.card = 0)
    {φ : R.toPiece → X.toPiece} (hφ : Piece.IsPart φ)
    (hframe : ∀ x, R.neckTime x < 5 → ∀ i,
      mfderiv (𝓡 4) (𝓡 4) φ x (R.toPiece.frame i x) = X.frame i (φ x))
    (hc : ∀ x, R.neckTime x < 5 → X.complexField (φ x) = R.complexField x) :
    ∃ (L : TwistedHalf f A c) (l : L.toPiece → X.toPiece), L.IsComplement l φ := by
  have : Nonempty R.toPiece := ⟨R.neck (1, Classical.arbitrary N)⟩
  have hA : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := fun y => by
    simpa using neg_mem_specialOrthogonalGroup (R.isProductEnd.turn_mem y)
  have hA' : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k := fun i k => by
    simpa using (R.isProductEnd.contMDiff_turn i k).neg
  obtain ⟨σ, hσ, h, h1, h2, h3⟩ := hφ.exists_isCylinder hR hframe
  obtain ⟨L, l, hl', hl⟩ := X.exists_half hσ hA' hA h fun t ht y => by
    have h4 : 0 < 1 - t := by linarith [ht.2]
    refine (hc _ ?_).trans (R.complexField_neck _ y h4)
    rw [R.isProductEnd.height (1 - t, y) h4]
    linarith [ht.1]
  refine ⟨L, l, hl'.isPart, fun x hx => hl'.range_eq.superset ?_, fun x hx => hl'.neckTime_eq x ?_,
    fun i x hx => hl'.mfderiv_frame i x ?_, fun x _ => hl'.complexField_eq x, fun T hT => ?_⟩
  · show σ x < 1 / 2
    rw [h3 x hx]
    norm_num
  · rw [h3 _ hx]
    norm_num
  · rw [h3 _ hx]
    norm_num
  obtain ⟨i, hi, hi1, hi2, hi3⟩ := hl T (T + 3 / 4) (by linarith) le_rfl
  obtain ⟨k, hk, hk1, hk2⟩ := hφ.exists_isNeckHalf hframe hσ h h1 h2 hT rfl
  have hS : 1 / 2 ≤ T + 3 / 4 := by linarith
  have hu : ∀ t, 0 < t → t < 2 * T + 2 → ∃ u ∈ Ioo (-1 : ℝ) 1,
      neckTime (T + 3 / 4) u + (T + 3 / 4) = t := fun t ht ht' => by
    obtain ⟨u, hu, hu'⟩ : t - (T + 3 / 4) ∈ neckTime (T + 3 / 4) '' Ioo (-1) 1 := by
      rw [image_neckTime hS]
      exact ⟨by linarith, by linarith⟩
    exact ⟨u, hu, by rw [hu', sub_add_cancel]⟩
  have hkc : ∀ x ∈ k.source, X.complexField (k x) = R.complexField x := fun x hx => by
    rw [hk.source_eq] at hx
    have hx' : R.neckTime x < 2 * T := hx
    rcases lt_or_ge (R.neckTime x) (1 / 2) with h4 | h4
    · exact (congrArg X.complexField (hk1 x h4)).trans (hc x (by linarith))
    · obtain ⟨y, hy⟩ := R.isCylinder.exists_eq x (show 0 < R.neckTime x by linarith)
      obtain ⟨u, hu, hu'⟩ := hu (2 * T + 2 - R.neckTime x) (by linarith) (by linarith)
      have h5 := hk2 u hu _ hx' (by linarith) y
      have h6 : 0 < 1 - u := by linarith [hu.2]
      rw [hy] at h5
      rw [← hy, R.complexField_neck _ y (by linarith), hy]
      refine (congrArg X.complexField h5).trans ((hc _ ?_).trans (R.complexField_neck _ y h6))
      rw [R.isProductEnd.height (1 - u, y) h6]
      linarith [hu.1]
  obtain ⟨X', F, i', k', h4, h5, h6, h7⟩ := X.exists_isUnion hσ hA h hS hT
    ⟨hi, hk, (h.isNeckTimeFunction_neck hσ (sum_sliceFrame hA) hS).late _ _, L.isNeckTimeFunction,
      R.isNeckTimeFunction⟩ (fun t y ht ht' => by
      obtain ⟨u, hu, hu'⟩ := hu (t + 2) (by linarith) (by linarith)
      exact (hi3 u hu t ht' hu' y).trans (hk2 u hu (2 * T - t) (by linarith) (by linarith) y).symm)
      hi1 hkc
  exact ⟨X', F, i', k', h4, h5, fun x hx => (h6 x).trans (hi2 x (by rw [h3 _ hx]; norm_num)),
    fun x hx => (h7 x).trans (hk1 x hx)⟩

/-- **A change of the frame of a part without torus ends**, cut off on the neck, if its unit
functions are homotopic to one. -/
theorem Piece.IsPart.exists_spinTurn_neck {R : TwistedHalf f A c}
    {X : Piece (Fin 2 → ℤˣ) pairTwist} {φ : R.toPiece → X} (hφ : IsPart φ) (hR : R.card = 0)
    {U : SpinTurn R.toPiece} {H K : ℝ × R.toPiece → ℍ[ℝ]} (hH : IsUnitHomotopy H U.left)
    (hK : IsUnitHomotopy K U.right) :
    ∃ S : SpinTurn X, (∀ x, R.neckTime x < 5 → S.left (φ x) = U.left x ∧
        S.right (φ x) = U.right x ∧ ∀ t, S.path (t, φ x) = U.path (t, x)) ∧
      ∀ x ∉ φ '' {x | R.neckTime x ≤ 6}, S.IsReflAt x := by
  obtain ⟨S, hS, hSX⟩ := hφ.exists_spinTurn U hH hK
    (χ := fun x => Real.smoothTransition (6 - R.neckTime x))
    (Real.smoothTransition.contDiff.comp_contMDiff
      (contMDiff_const.sub R.isNeckTimeFunction.contMDiff))
    (fun g x => by simp only [R.isNeckTimeFunction.smul]) (R.isCompact_neckTime_le hR 6)
    fun x hx => Real.smoothTransition.zero_of_nonpos
      (by linarith [show 6 < R.neckTime x from not_le.1 hx])
  exact ⟨S, fun x hx => hS x (Real.smoothTransition.one_of_one_le (by linarith)), hSX⟩

/-- **Excision**: let a half `R` without torus ends be a part of the twisted space `X`, on which the
frames and the complex structures are homotopic.  Then the rest of `X` is a half, too. -/
theorem TwistedSpace.exists_isComplement [CompactSpace N] [Nonempty N] (X : TwistedSpace)
    (R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c) (hR : R.card = 0)
    {φ : R.toPiece → X.toPiece} (hφ : Piece.IsPart φ) {U : SpinTurn R.toPiece} (hU : U.IsTurn φ)
    {H K : ℝ × R.toPiece → ℍ[ℝ]} (hH : IsUnitHomotopy H U.left) (hK : IsUnitHomotopy K U.right)
    (hc : ∀ x, X.complexField (φ x) = star (U.left x) * R.complexField x * U.left x) :
    ∃ (L : TwistedHalf f A c) (l : L.toPiece → X.toPiece), L.IsComplement l φ := by
  have hC' := (R.isCompact_neckTime_le hR 6).image hφ.contMDiff.continuous
  obtain ⟨S, hS, hSX⟩ := hφ.exists_spinTurn_neck hR hH hK
  -- the frame
  obtain ⟨b, hb⟩ := (hC'.image X.isEndSystem.contMDiff.continuous).bddAbove
  let X₁ : TwistedSpace := X.reframe S.isLocalFrameOn_frame S.isTwist_frame (le_max_right b 0)
    fun x hx i => ((hSX x fun h =>
      ((le_max_left _ _).trans_lt hx).not_ge (hb ⟨x, h, rfl⟩)).frame_eq i).symm
  have h1 : Piece.IsPart (X := X₁.toPiece) (Y := X.toPiece) (id : X → X) :=
    X.toPiece.isPart_reframe _ _ fun x => ⟨S.matrix x, S.det_matrix_pos x, fun _ => rfl⟩
  have h2 : Piece.IsPart (Y := X₁.toPiece) φ := (X.toPiece.isPart_reframe_symm _ _ fun x =>
    ⟨S.matrix x, S.det_matrix_pos x, fun _ => rfl⟩).comp hφ
  -- the complex structure
  let s (x : X.toPiece) : ℍ[ℝ] := S.left x * X.complexField x * star (S.left x)
  have h3 : Piece.CarriesField (X := X₁.toPiece) (Y := X.toPiece) (id : X → X) s
      X.complexField := S.carriesField_frame X.complexField
  have hs := h3.isField h1 ⟨X.isComplexField.contMDiff, X.isComplexField.mul_self,
    X.isComplexField.smul⟩
  have hsX : ∀ x ∉ φ '' {x | R.neckTime x ≤ 6}, s x = X.complexField x := fun x hx => by
    simp only [s, (hSX x hx).1, star_one, one_mul, mul_one]
  let X₂ : TwistedSpace := X₁.refield
    (X₁.isComplexField.congr hs.contMDiff hs.mul_self hs.smul hC' hsX)
  obtain ⟨L, l, hl⟩ := X₂.exists_isComplement_of_frame R hR h2 (fun x hx i =>
    (hU i x).trans (congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ =>
      ∑ j, B i j • X.toPiece.frame j (φ x)) (SpinTurn.matrix_congr (hS x hx)).symm)) fun x hx => by
      have h4 := self_mul_star_of_norm_eq_one (U.norm_left x)
      have h5 : s (φ x) = R.complexField x := by
        simp only [s, (hS x hx).1, hc]
        rw [← mul_assoc, ← mul_assoc, h4, one_mul, mul_assoc, h4, mul_one]
      exact h5
  refine ⟨L, l, h1.comp hl.isPart, hl.compl_subset, hl.neckTime_eq, fun i x hx => ?_,
    fun x hx => ?_, fun T hT => ?_⟩
  · have h3 : l x ∉ φ '' {x | R.neckTime x ≤ 6} := fun h => hx (image_subset_range _ _ h)
    exact (hl.mfderiv_frame i x hx).trans ((hSX _ h3).frame_eq i)
  · have h3 : l x ∉ φ '' {x | R.neckTime x ≤ 6} := fun h => hx (image_subset_range _ _ h)
    exact (hsX _ h3).symm.trans (hl.complexField_eq x hx)
  obtain ⟨X', F, i, k, h4, ⟨h5, h6, h7, K, h8, h9⟩, h10, h11⟩ := hl.exists_isUnion T hT
  refine ⟨X', F, i, k, h4, ⟨h1.comp h5, h6, h3.comp h7 h1 h5,
    K ∪ F ⁻¹' (φ '' {x | R.neckTime x ≤ 6}), h8.union ?_, fun x hx i => ?_⟩, h10, h11⟩
  · exact (h5.isOpenEmbedding.isInducing.isCompact_preimage_iff fun y _ => h6 y).2 hC'
  · rw [mem_union, not_or] at hx
    exact (h9 x hx.1 i).trans ((hSX _ hx.2).frame_eq i)

end FurtherProofs.PropertyP
