/-
Halves of twisted spaces from which an odd torus is removed.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.PuncturedTube
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.OpenCover

/-!
# Halves without an odd torus

A half without torus ends contains the product of an odd torus and the plane in front of its neck.
The torus is removed, or several parallel tori.  The rest is a half over the same neck with as many
torus ends, and its frame changes only near the tori.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsNeckPart g`: parts which contain the neck.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoled R g φ L j ψ`: the half `L` is the half `R` with a
  hole.
* `FurtherProofs.PropertyP.torusFill Z m`: the product of a torus and the plane without some
  points in the product of the torus and the plane.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.exists_patch`: a new frame on a part of a piece.
* `FurtherProofs.PropertyP.TwistedHalf.exists_isHoled`: odd tori are removed from halves.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- **A new frame on a part of a piece.**  The piece is covered by the open subset `V` and the part
`φ`, and the new frame is that of `V` there and that of the part on the open subset `O`. -/
theorem Piece.IsPart.exists_patch {G : Type} [Group G] {q : G → ℍ[ℝ]} {Y P : Piece G q} {φ : P → Y}
    (hφ : IsPart φ) {V : Opens Y} (hV : ∀ (a : G), ∀ x ∈ V, a • x ∈ V) {O : Opens P}
    (hO : ∀ (a : G), ∀ x ∈ O, a • x ∈ O) (hOV : ∀ x ∉ O, φ x ∈ V) (h : ∀ x ∈ O, φ x ∈ V → ∀ i,
      mfderiv (𝓡 4) (𝓡 4) φ x (P.frame i x) = Y.frame i (φ x)) :
    ∃ (X : Piece G q) (j : X → Y) (ψ : P → X), IsPart j ∧ range j = (V : Set Y) ∪ range φ ∧
      IsPart ψ ∧ (∀ x, j (ψ x) = φ x) ∧
      (∀ z, j z ∈ V → ∀ i, mfderiv (𝓡 4) (𝓡 4) j z (X.frame i z) = Y.frame i (j z)) ∧
      ∀ x ∈ O, ∀ i, mfderiv (𝓡 4) (𝓡 4) ψ x (P.frame i x) = X.frame i (ψ x) := by
  let U : Opens Y := ⟨(V : Set Y) ∪ range φ, V.2.union hφ.isOpenEmbedding.isOpen_range⟩
  have hU (a : G) : ∀ x ∈ U, a • x ∈ U := fun x hx => hx.imp (hV a x) fun ⟨y, hyx⟩ =>
    ⟨a • y, by rw [hφ.map_smul, hyx]⟩
  have hl := isEmbedding_codRestrict (isEmbedding_val V hV) U hU fun x => Or.inl x.2
  have hψ := hφ.isPart_codRestrict U hU fun x => Or.inr ⟨x, rfl⟩
  have hr := hψ.comp (isEmbedding_val O hO).isPart
  have hX (z : Y.restrict U hU) : z ∈ range (fun x : V => (⟨x, Or.inl x.2⟩ : U)) ∨
      z ∈ range (fun x : O => (⟨φ x, Or.inr ⟨x.1, rfl⟩⟩ : U)) := by
    obtain hz | ⟨y, hyz⟩ := z.2
    · exact Or.inl ⟨⟨z.1, hz⟩, rfl⟩
    · by_cases hy : y ∈ O
      · exact Or.inr ⟨⟨y, hy⟩, Subtype.ext hyz⟩
      · exact Or.inl ⟨⟨z.1, hyz ▸ hOV y hy⟩, rfl⟩
  obtain ⟨e, he, ht, hM, hl', hr'⟩ := Piece.exists_reframe hl.isPart hr hX fun x y hxy i => by
    have h1 : x.1 = φ y.1 := congrArg Subtype.val hxy
    have h2 := hl.mfderiv_frame i x
    have h3 : (mfderiv (𝓡 4) (𝓡 4) (fun x : O => (⟨φ x, Or.inr ⟨x.1, rfl⟩⟩ : U)) y
      (P.frame i y.1) : EuclideanSpace ℝ (Fin 4)) = mfderiv (𝓡 4) (𝓡 4) φ y.1 (P.frame i y.1) :=
        mfderiv_codRestrict (fun x hx => Or.inr ⟨x, rfl⟩) hφ.contMDiff.contMDiffOn y _
    have h4 := h y.1 y.2 (h1 ▸ x.2) i
    refine h2.trans (Eq.trans ?_ (h3.trans h4).symm)
    exact congrArg (fun z => (Y.frame i z : EuclideanSpace ℝ (Fin 4))) h1
  have hj := (isEmbedding_val U hU).isPart.comp ((Y.restrict U hU).isPart_reframe he ht hM)
  have hψ' := ((Y.restrict U hU).isPart_reframe_symm he ht hM).comp hψ
  refine ⟨_, _, _, hj, Subtype.range_coe, hψ', fun x => rfl, fun z hz i => ?_, fun x hx i => ?_⟩
  · have h1 := (hl'.mfderiv_frame i (⟨z.1, hz⟩ : V)).symm.trans (hl.mfderiv_frame i (⟨z.1, hz⟩ : V))
    exact (congrArg (fun B => B (e i z)) (mfderiv_opens_subtype_val (I := 𝓡 4) (U := U) z)).trans h1
  · exact (congrArg (fun B => B (P.frame i x)) (mfderiv_restrict (U := O) (x := ⟨x, hx⟩)
      ((hψ'.contMDiff x).mdifferentiableAt (by simp)))).symm.trans
        (hr'.mfderiv_frame i (⟨x, hx⟩ : O))

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H'' N'] [MulAction (Fin 2 → ℤˣ) N']
  {f' : Fin 3 → (y : N') → TangentSpace J' y} {A' : N' → Matrix (Fin 4) (Fin 4) ℝ} {c' : N' → ℍ[ℝ]}
  {P W : TwistedHalf f' A' c'}

/-- A map which preserves the coordinates of the neck preserves the frame there. -/
theorem mfderiv_frame_of_apply_neck {g : P.toPiece → W.toPiece} (hg : ContMDiff (𝓡 4) (𝓡 4) ∞ g)
    (h : ∀ t y, 0 < t → g (P.neck (t, y)) = W.neck (t, y)) {x : P.toPiece} (hx : 0 < P.neckTime x)
    (i : Fin 4) : mfderiv (𝓡 4) (𝓡 4) g x (P.toPiece.frame i x) = W.toPiece.frame i (g x) := by
  obtain ⟨y, hy⟩ := P.isCylinder.exists_eq x hx
  set t := P.neckTime x
  have h1 := (P.isCylinder.isLocalDiffeomorphAt t y hx).mdifferentiableAt (by simp)
  rw [← hy, h t y hx, ← P.isCylinder.mfderiv_eq i t y hx, ← W.isCylinder.mfderiv_eq i t y hx]
  refine (mfderiv_comp_apply (t, y) ((hg _).mdifferentiableAt (by simp)) h1 _).symm.trans ?_
  refine congrArg (fun B : ℝ × E'' →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
    B (sliceFrame _ _ i y)) (Filter.EventuallyEq.mfderiv_eq ?_)
  filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hx] with q hq
  exact h q.1 q.2 hq

/-- The half `P` is a part of the half `W` which contains the neck. -/
structure IsNeckPart (g : P.toPiece → W.toPiece) : Prop where
  isPart : Piece.IsPart g
  exists_matrix (x : P.toPiece) : ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
    (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + t • M).det ≠ 0) ∧
      ∀ i, mfderiv (𝓡 4) (𝓡 4) g x (P.toPiece.frame i x) = ∑ j, M i j • W.toPiece.frame j (g x)
  neckTime_eq (x : P.toPiece) : W.neckTime (g x) = P.neckTime x
  apply_neck (t : ℝ) (y : N') : 0 < t → g (P.neck (t, y)) = W.neck (t, y)
  complexField_eq (x : P.toPiece) : W.complexField (g x) = P.complexField x

namespace IsNeckPart

variable {g : P.toPiece → W.toPiece} (hg : IsNeckPart g)
include hg

theorem mem_range {x : W.toPiece} (hx : 0 < W.neckTime x) : x ∈ range g := by
  obtain ⟨y, hy⟩ := W.isCylinder.exists_eq x hx
  exact ⟨_, (hg.apply_neck _ y hx).trans hy⟩

/-- The frames agree on the neck. -/
theorem mfderiv_frame {x : P.toPiece} (hx : 0 < P.neckTime x) (i : Fin 4) :
    mfderiv (𝓡 4) (𝓡 4) g x (P.toPiece.frame i x) = W.toPiece.frame i (g x) :=
  mfderiv_frame_of_apply_neck hg.isPart.contMDiff hg.apply_neck hx i

/-- **A part of a piece is replaced by a smaller one** with the same neck, up to the frame. -/
theorem exists_piece (hW : W.card = 0) {R : Piece (Fin 2 → ℤˣ) pairTwist} {φ : W.toPiece → R}
    (hφ : Piece.IsPart φ) {s : R → ℍ[ℝ]} {S : SpinTurn R} (hS : ∀ x, W.neckTime x < 5 →
      (∀ i, mfderiv (𝓡 4) (𝓡 4) φ x (W.toPiece.frame i x) = S.frame i (φ x)) ∧
      S.left (φ x) * s (φ x) * star (S.left (φ x)) = W.complexField x)
    (hS' : ∀ y ∉ φ '' {x | W.neckTime x ≤ 6}, S.IsReflAt y) :
    ∃ (X : Piece (Fin 2 → ℤˣ) pairTwist) (j : X → R) (ψ : P.toPiece → X) (v : X → ℍ[ℝ]),
      Piece.IsPart j ∧ Piece.CarriesField j v s ∧ range j = (φ '' (range g)ᶜ)ᶜ ∧
      Piece.IsPart ψ ∧ (∀ x, j (ψ x) = φ (g x)) ∧
      (∀ z, j z ∉ φ '' {x | W.neckTime x ≤ 6} →
        (∀ i, mfderiv (𝓡 4) (𝓡 4) j z (X.frame i z) = R.frame i (j z)) ∧ v z = s (j z)) ∧
      ∀ x, P.neckTime x < 5 →
        (∀ i, mfderiv (𝓡 4) (𝓡 4) ψ x (P.toPiece.frame i x) = X.frame i (ψ x)) ∧
        v (ψ x) = P.complexField x := by
  let Y : Piece (Fin 2 → ℤˣ) pairTwist := R.reframe S.isLocalFrameOn_frame S.isTwist_frame
  have hM (x : R) : ∃ M : Matrix (Fin 4) (Fin 4) ℝ, 0 < M.det ∧
      ∀ i, S.frame i x = ∑ j, M i j • R.frame j x := ⟨S.matrix x, S.det_matrix_pos x, fun _ => rfl⟩
  have hYR : Piece.IsPart (X := Y) (Y := R) (id : R → R) := R.isPart_reframe _ _ hM
  have hφY : Piece.IsPart (X := W.toPiece) (Y := Y) φ := (R.isPart_reframe_symm _ _ hM).comp hφ
  have hkY : Piece.IsPart (X := P.toPiece) (Y := Y) fun x => φ (g x) := hφY.comp hg.isPart
  let V : Opens Y := ⟨(φ '' {x | W.neckTime x ≤ 1})ᶜ, ((W.isCompact_neckTime_le hW 1).image
    hφ.contMDiff.continuous).isClosed.isOpen_compl⟩
  have hV (a : Fin 2 → ℤˣ) : ∀ x ∈ V, a • x ∈ V := fun x hx ⟨w, hw, hwx⟩ => hx ⟨a⁻¹ • w,
    (W.isNeckTimeFunction.smul a⁻¹ w).trans_le hw,
      (hφ.map_smul _ _).trans (hwx ▸ inv_smul_smul a x)⟩
  have hφV (w : W.toPiece) : φ w ∈ V ↔ 1 < W.neckTime w :=
    ⟨fun h => not_le.1 fun hw => h ⟨w, hw, rfl⟩, fun h ⟨w', hw', hww'⟩ =>
      (hφ.injective hww' ▸ hw').not_gt h⟩
  let O : Opens P.toPiece := ⟨{x | P.neckTime x < 5}, isOpen_lt
    P.isNeckTimeFunction.contMDiff.continuous continuous_const⟩
  have hO (a : Fin 2 → ℤˣ) : ∀ x ∈ O, a • x ∈ O := fun x hx =>
    (P.isNeckTimeFunction.smul a x).trans_lt hx
  have hO' (x) : x ∈ O ↔ P.neckTime x < 5 := Iff.rfl
  have hkf (x : P.toPiece) (hx : P.neckTime x < 5) {M : Matrix (Fin 4) (Fin 4) ℝ}
      {i : Fin 4} (h : mfderiv (𝓡 4) (𝓡 4) g x (P.toPiece.frame i x) =
        ∑ j, M i j • W.toPiece.frame j (g x)) :
      mfderiv (𝓡 4) (𝓡 4) (fun x => φ (g x)) x (P.toPiece.frame i x) =
        ∑ j, M i j • S.frame j (φ (g x)) := by
    refine (mfderiv_comp_apply x ((hφ.contMDiff _).mdifferentiableAt (by simp))
      ((hg.isPart.contMDiff x).mdifferentiableAt (by simp)) _).trans ?_
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, (hS (g x) (by rwa [hg.neckTime_eq])).1 j]
  obtain ⟨X, j, ψ, hj, hjr, hψ, hjψ, hjf, hψf⟩ := hkY.exists_patch hV hO (fun x hx =>
    (hφV (g x)).2 (by
      rw [hg.neckTime_eq]
      linarith [not_lt.1 (show ¬P.neckTime x < 5 from hx)])) fun x hx hx' i => by
      have h1 : 0 < P.neckTime x := by
        have := (hφV (g x)).1 hx'
        rw [hg.neckTime_eq] at this
        linarith
      refine (hkf x hx (M := 1) (i := i) ?_).trans ?_
      · rw [hg.mfderiv_frame h1]
        simp [Matrix.one_apply]
      · simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
        rfl
  have hψx (z : X) (hz : ¬j z ∈ V) : ∃ x, ψ x = z ∧ P.neckTime x ≤ 1 := by
    obtain h | ⟨x, hx⟩ := hjr.subset (mem_range_self z)
    · exact absurd h hz
    · refine ⟨x, hj.injective ((hjψ x).trans hx), ?_⟩
      rw [← hg.neckTime_eq]
      exact not_lt.1 fun h => hz (hx ▸ (hφV (g x)).2 h)
  have hjY : Piece.CarriesField (X := X) (Y := Y) j
      (fun z => S.left (j z) * s (j z) * star (S.left (j z)))
      (fun y => S.left y * s y * star (S.left y)) :=
    hj.carriesField_of_segment (fun z => by
      by_cases hz : j z ∈ V
      · refine ⟨1, fun t _ => ?_, fun i => (hjf z hz i).trans ?_⟩
        · rw [← add_smul, sub_add_cancel, one_smul, Matrix.det_one]
          exact one_ne_zero
        · simp [Matrix.one_apply]
      · obtain ⟨x, rfl, hx⟩ := hψx z hz
        obtain ⟨M, hM, hM'⟩ := hg.exists_matrix x
        refine ⟨M, hM, fun i => ?_⟩
        rw [← hψf x (show P.neckTime x < 5 by linarith)]
        refine (mfderiv_comp_apply x ((hj.contMDiff _).mdifferentiableAt (by simp))
          ((hψ.contMDiff x).mdifferentiableAt (by simp)) _).symm.trans ?_
        rw [show j ∘ ψ = fun x => φ (g x) from funext hjψ]
        refine (hkf x (by linarith) (hM' i)).trans ?_
        rw [hjψ]
        rfl) fun _ => rfl
  refine ⟨X, j, ψ, fun z => S.left (j z) * s (j z) * star (S.left (j z)), hYR.comp hj,
    (S.carriesField_frame s).comp hjY hYR hj, ?_, hψ, hjψ, fun z hz => ?_, fun x hx =>
      ⟨hψf x hx, ?_⟩⟩
  · refine hjr.trans ?_
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro (hx | ⟨x, rfl⟩) ⟨w, hw, hwx⟩
      · refine hx ⟨w, ?_, hwx⟩
        by_contra h
        exact hw (hg.mem_range (one_pos.trans (not_le.1 h)))
      · exact hw ⟨x, (hφ.injective hwx).symm⟩
    · by_cases h : x ∈ V
      · exact .inl h
      · obtain ⟨w, -, hwx⟩ := not_not.1 h
        obtain ⟨p, rfl⟩ : w ∈ range g := by
          by_contra hw
          exact hx ⟨w, hw, hwx⟩
        exact .inr ⟨p, hwx⟩
  · have h1 := hS' _ hz
    refine ⟨fun i => (hjf z (fun ⟨w, hw, hwz⟩ => hz ⟨w, ?_, hwz⟩) i).trans (h1.frame_eq i), ?_⟩
    · exact le_trans (show W.neckTime w ≤ 1 from hw) (by norm_num)
    · show S.left (j z) * s (j z) * star (S.left (j z)) = s (j z)
      rw [h1.1, star_one, one_mul, mul_one]
  · exact (congrArg (fun y : R => S.left y * s y * star (S.left y)) (hjψ x)).trans
      ((hS (g x) (by rwa [hg.neckTime_eq])).2.trans (hg.complexField_eq x))

end IsNeckPart

/-- **The half `L` is the half `R` with a hole**: the part `φ`, which is the half `W`, is replaced
by the part `g` of `W`.  The map `j` is the inclusion, and `ψ` is the new part.  Far out on the neck
of `W` the frame and the complex structure are those of `R`, and in front of it they are those of
the new part. -/
structure IsHoled (R : TwistedHalf f A c) (g : P.toPiece → W.toPiece) (φ : W.toPiece → R.toPiece)
    (L : TwistedHalf f A c) (j : L.toPiece → R.toPiece) (ψ : P.toPiece → L.toPiece) : Prop where
  isPart : Piece.IsPart j
  carriesField : Piece.CarriesField j L.complexField R.complexField
  range_eq : range j = (φ '' (range g)ᶜ)ᶜ
  neckTime_eq (x : L.toPiece) : L.neckTime x = R.neckTime (j x)
  apply_neck (t : ℝ) (y : N) : 0 < t → j (L.neck (t, y)) = R.neck (t, y)
  mfderiv_frame (i : Fin 4) (x : L.toPiece) : j x ∉ φ '' {z | W.neckTime z ≤ 6} →
    mfderiv (𝓡 4) (𝓡 4) j x (L.toPiece.frame i x) = R.toPiece.frame i (j x)
  complexField_eq (x : L.toPiece) : j x ∉ φ '' {z | W.neckTime z ≤ 6} →
    L.complexField x = R.complexField (j x)
  card_eq : L.card = P.card
  isPart_end : Piece.IsPart ψ
  apply_end (x : P.toPiece) : j (ψ x) = φ (g x)
  time_end (x : P.toPiece) : L.time (ψ x) = P.time x
  mfderiv_frame_end (i : Fin 4) (x : P.toPiece) : P.neckTime x < 5 →
    mfderiv (𝓡 4) (𝓡 4) ψ x (P.toPiece.frame i x) = L.toPiece.frame i (ψ x)
  complexField_end (x : P.toPiece) : P.neckTime x < 5 → L.complexField (ψ x) = P.complexField x
  mem_range_end (x : L.toPiece) : 0 < L.time x → x ∈ range ψ

/-- The points of the part `φ` which remain belong to the new part. -/
theorem IsHoled.mem_range {R L : TwistedHalf f A c} {g : P.toPiece → W.toPiece}
    {φ : W.toPiece → R.toPiece} {j : L.toPiece → R.toPiece} {ψ : P.toPiece → L.toPiece}
    (h : IsHoled R g φ L j ψ) {x : L.toPiece} (hx : j x ∈ range φ) : x ∈ range ψ := by
  obtain ⟨w, hw⟩ := hx
  obtain ⟨p, rfl⟩ : w ∈ range g := by
    by_contra h1
    exact h.range_eq.subset ⟨x, rfl⟩ ⟨w, h1, hw⟩
  exact ⟨p, h.isPart.injective ((h.apply_end p).trans hw)⟩

/-- **Holes in halves**, if the frame of the part and that of the half are joined by a change of the
frame. -/
theorem IsNeckPart.exists_isHoled [Nonempty N] [Nonempty N'] {R : TwistedHalf f A c}
    (hR : R.card = 0) (hW : W.card = 0) {g : P.toPiece → W.toPiece} (hg : IsNeckPart g)
    {φ : W.toPiece → R.toPiece} (hφ : Piece.IsPart φ) (hφR : ∀ x, R.neckTime (φ x) = -1)
    {S : SpinTurn R.toPiece} (hS : ∀ x, W.neckTime x < 5 →
      (∀ i, mfderiv (𝓡 4) (𝓡 4) φ x (W.toPiece.frame i x) = S.frame i (φ x)) ∧
      S.left (φ x) * R.complexField (φ x) * star (S.left (φ x)) = W.complexField x)
    (hS' : ∀ y ∉ φ '' {x | W.neckTime x ≤ 6}, S.IsReflAt y) : ∃ L j ψ, IsHoled R g φ L j ψ := by
  obtain ⟨X, j, ψ, v, hj, hjv, hjr, hψ, hjψ, hjf, hψf⟩ := hg.exists_piece hW hφ hS hS'
  have hv := hjv.isField hj ⟨R.contMDiff_complexField, R.complexField_mul_self,
    R.complexField_smul⟩
  have hjc := hj.contMDiff.continuous
  have hPc : Continuous P.neckTime := P.isNeckTimeFunction.contMDiff.continuous
  have hWc : Continuous W.neckTime := W.isNeckTimeFunction.contMDiff.continuous
  have hRc : Continuous R.neckTime := R.isNeckTimeFunction.contMDiff.continuous
  have hφc (b : ℝ) : IsClosed (φ '' {x | W.neckTime x ≤ b}) :=
    ((W.isCompact_neckTime_le hW b).image hφ.contMDiff.continuous).isClosed
  have hψR (x : P.toPiece) : R.neckTime (j (ψ x)) = -1 := by rw [hjψ, hφR]
  have hfar {x : R.toPiece} (hx : 0 < R.neckTime x) (D : Set W.toPiece) : x ∉ φ '' D := by
    rintro ⟨w, -, rfl⟩
    linarith [hφR w]
  have hjR {x : R.toPiece} (hx : 0 < R.neckTime x) : x ∈ range j := hjr.superset (hfar hx _)
  have hjg {z : X} {w : W.toPiece} (h : j z = φ w) : ∃ x, g x = w ∧ ψ x = z := by
    obtain ⟨x, rfl⟩ : w ∈ range g := by
      by_contra hw
      exact hjr.subset (mem_range_self z) ⟨w, hw, h.symm⟩
    exact ⟨x, rfl, hj.injective ((hjψ x).trans h.symm)⟩
  -- the identifications
  have : Nonempty P.toPiece := ⟨P.neck (1, Classical.arbitrary N')⟩
  obtain ⟨z₀, hz₀⟩ := hjR (x := R.neck (1, Classical.arbitrary N)) (by
    rw [R.isProductEnd.height (1, _) one_pos]
    exact one_pos)
  have : Nonempty X := ⟨z₀⟩
  obtain ⟨a, ha, has, hai⟩ := hj.exists_identification ((hφc 6).isOpen_compl.preimage hjc)
    fun z hz => (hjf z hz).1
  obtain ⟨b, hb, hbs, hbi⟩ := hψ.exists_identification (isOpen_lt hPc continuous_const)
    fun x hx => (hψf x hx).1
  -- the time on the ends
  let τ : X → ℝ := Function.extend ψ P.time fun _ => -1
  have hτ (x : P.toPiece) : τ (ψ x) = P.time x := hψ.injective.extend_apply _ _ _
  have hτ' (z : X) (hz : z ∉ range ψ) : τ z = -1 := Function.extend_apply' _ _ _ hz
  have hτs : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ τ := by
    refine hψ.contMDiff_extend_of_isClosed P.contMDiff_time contMDiff_const
      (K := {x | P.neckTime x ≤ 1}) ?_ fun x hx =>
        P.time_eq_of_neckTime x (one_pos.trans (not_le.1 hx))
    convert (hφc 1).preimage hjc using 1
    ext z
    refine ⟨?_, fun ⟨w, hw, hwz⟩ => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g x, (hg.neckTime_eq x).trans_le hx, (hjψ x).symm⟩
    · obtain ⟨x, rfl, hxz⟩ := hjg hwz.symm
      exact ⟨x, (hg.neckTime_eq x).symm.trans_le hw, hxz⟩
  have hτR (z : X) (hz : 0 < τ z) : ∃ x, ψ x = z ∧ 0 < P.time x := by
    obtain ⟨x, rfl⟩ : z ∈ range ψ := by
      by_contra h
      linarith [hτ' z h]
    exact ⟨x, rfl, hτ x ▸ hz⟩
  have hPO (x : P.toPiece) (hx : 0 < P.time x) : x ∈ b.source := hbs.superset (by
    show P.neckTime x < 5
    rw [P.neckTime_eq_of_time x hx]
    norm_num)
  -- the neck
  have haR {x : R.toPiece} (hx : 0 < R.neckTime x) : x ∈ a.target := by
    obtain ⟨z, rfl⟩ := hjR hx
    have h1 : z ∈ a.source := has.superset (hfar hx _)
    simpa [ha] using a.map_source h1
  have hja {x : R.toPiece} (hx : 0 < R.neckTime x) : j (a.symm x) = x :=
    (congrFun ha _).symm.trans (a.right_inv (haR hx))
  have h0 : IsCylinder J Eq (fun (g : Fin 2 → ℤˣ) (y : N) => g • y) (sliceFrame f A) X.frame
      (fun z => R.neckTime (j z)) (fun q => a.symm (R.neck q)) (Ioi 0) := by
    refine R.isCylinder.map hai.symm (fun x hx => ⟨haR hx, ?_, fun k => ?_⟩) fun z hz =>
      ⟨j z, hz, ?_⟩
    · rw [hja hx]
    · refine hj.injective ?_
      rw [hj.map_smul, hja hx, hja ((R.isNeckTimeFunction.smul k x).symm ▸ hx)]
    · exact hj.injective (hja hz)
  obtain ⟨n, hn, hn'⟩ := h0.exists_isProductPart isOpen_Ioi R.isProductEnd.contMDiff_turn
    R.isProductEnd.turn_mem
  have hnj (t : ℝ) (y : N) (ht : 0 < t) : j (n (t, y)) = R.neck (t, y) := by
    rw [hn']
    exact hja (by rwa [R.isProductEnd.height (t, y) ht])
  -- the time on the neck
  have hσ : IsNeckTimeFunction (Fin 2 → ℤˣ) X.frame fun z => R.neckTime (j z) := by
    refine ⟨R.isNeckTimeFunction.contMDiff.comp hj.contMDiff, fun k z => ?_, fun i z => ?_⟩
    · rw [hj.map_smul, R.isNeckTimeFunction.smul]
    · by_cases hz : j z ∈ φ '' {x | W.neckTime x ≤ 6}
      · obtain ⟨w, -, hw⟩ := hz
        obtain ⟨x, -, rfl⟩ := hjg hw.symm
        have h1 : (fun z => R.neckTime (j z)) =ᶠ[𝓝 (ψ x)] fun _ => -1 := by
          filter_upwards [hψ.isOpenEmbedding.isOpen_range.mem_nhds ⟨x, rfl⟩]
          rintro _ ⟨y, rfl⟩
          exact hψR y
        have h2 : frameDeriv X.frame i (fun z => R.neckTime (j z)) (ψ x) =
            frameDeriv X.frame i (fun _ => (-1 : ℝ)) (ψ x) :=
          congrArg (fun B : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => B (X.frame i (ψ x))) h1.mfderiv_eq
        rw [h2, frameDeriv_fun_const, abs_zero]
        exact zero_le_one
      · rw [frameDeriv_eq_of_identification hai a.open_source subset_rfl
          R.isNeckTimeFunction.contMDiff (fun z _ => by rw [ha]) (has.superset hz)]
        exact R.isNeckTimeFunction.abs_frameDeriv_le i _
  have hcomp (r : ℝ) : IsCompact {z | τ z ≤ r ∧ R.neckTime (j z) ≤ r} := by
    have h1 : IsCompact (j ⁻¹' ({x | R.neckTime x ≤ r} ∩ (φ '' {x | W.neckTime x < 2})ᶜ)) := by
      refine (hj.isOpenEmbedding.isInducing.isCompact_preimage_iff fun x hx =>
        hjr.superset fun ⟨w, hw, hwx⟩ => hx.2 ⟨w, ?_, hwx⟩).2
          ((R.isCompact_neckTime_le hR r).inter_right (hφ.isOpenEmbedding.isOpenMap _
            (isOpen_lt hWc continuous_const)).isClosed_compl)
      by_contra h
      exact hw (hg.mem_range (two_pos.trans_le (not_lt.1 h)))
    have h2 : IsCompact (ψ '' {x | P.time x ≤ max r 2 ∧ P.neckTime x ≤ max r 2}) :=
      (P.isCompact_le _).image hψ.contMDiff.continuous
    refine (h1.union h2).of_isClosed_subset ((isClosed_le hτs.continuous continuous_const).inter
      (isClosed_le (hRc.comp hjc) continuous_const)) fun z hz => ?_
    by_cases h : j z ∈ φ '' {x | W.neckTime x < 2}
    · obtain ⟨w, hw, hwz⟩ := h
      obtain ⟨x, rfl, rfl⟩ := hjg hwz.symm
      exact .inr ⟨x, ⟨((hτ x).symm.trans_le hz.1).trans (le_max_left _ _),
        ((hg.neckTime_eq x).symm.trans_lt hw).le.trans (le_max_right _ _)⟩, rfl⟩
    · exact .inl ⟨hz.2, h⟩
  have hvR (z : X) (hz : 0 < R.neckTime (j z)) (i : Fin 4) :
      frameDeriv X.frame i v z = frameDeriv R.toPiece.frame i R.complexField (j z) := by
    rw [frameDeriv_eq_of_identification hai a.open_source subset_rfl R.contMDiff_complexField
      (fun z hz => ?_) (has.superset (hfar hz _)), ha]
    rw [ha]
    exact (hjf z (has.subset hz)).2
  have hvP (x : P.toPiece) (hx : 0 < P.time x) (i : Fin 4) :
      frameDeriv X.frame i v (ψ x) = frameDeriv P.toPiece.frame i P.complexField x := by
    rw [frameDeriv_eq_of_identification hbi b.open_source subset_rfl hv.contMDiff
      (fun x hx => ?_) (hPO x hx), hb]
    rw [hb]
    exact (hψf x (hbs.subset hx)).2.symm
  have hbound : ∃ C, ∀ i z, ‖frameDeriv X.frame i v z‖ ≤ C := by
    choose C hC using fun i => (hcomp 0).exists_bound_of_continuousOn (contMDiff_frameDeriv
      (contMDiffOn_univ.1 (X.isLocalFrameOn.contMDiffOn i)) hv.contMDiff).continuous.continuousOn
    obtain ⟨C₁, h1⟩ := R.exists_bound
    obtain ⟨C₂, h2⟩ := P.exists_bound
    refine ⟨max (∑ i, |C i|) (max C₁ C₂), fun i z => ?_⟩
    by_cases hz : 0 < R.neckTime (j z)
    · rw [hvR z hz]
      exact (h1 i _).trans ((le_max_left _ _).trans (le_max_right _ _))
    by_cases hz' : 0 < τ z
    · obtain ⟨x, rfl, hx⟩ := hτR z hz'
      rw [hvP x hx]
      exact (h2 i x).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hC i z ⟨not_lt.1 hz', not_lt.1 hz⟩).trans ((le_abs_self _).trans
        ((Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ i)).trans (le_max_left _ _)))
  have hleft : ∃ r, ∀ z, r < τ z → leftCommutator X.isLocalFrameOn v z = 0 := by
    obtain ⟨r, hr⟩ := P.exists_leftCommutator_eq_zero
    refine ⟨max r 0, fun z hz => ?_⟩
    obtain ⟨x, rfl, hx⟩ := hτR z ((le_max_right _ _).trans_lt hz)
    have h1 := leftCommutator_comp (he := X.isLocalFrameOn) (he' := P.toPiece.isLocalFrameOn) hbi
      hv.contMDiff (s' := P.complexField) (fun x hx => by
        rw [hb]
        exact (hψf x (hbs.subset hx)).2) (hPO x hx)
    rw [hb, hr x (hτ x ▸ (le_max_left _ _).trans_lt hz)] at h1
    exact h1
  let L : TwistedHalf f A c :=
    { toPiece := X
      time := τ
      card := P.card
      ends := fun k => (P.ends k).map hbi (fun k x _ => by
        rw [hb]
        exact hψ.map_smul k x) fun t x ht => hPO _ (by rwa [P.time_toFun k t x ht])
      neckTime := fun z => R.neckTime (j z)
      neck := n
      complexField := v
      isProductEnd := hn.isProductEnd
      isNeckTimeFunction := hσ
      contMDiff_time := hτs
      time_smul := fun k z => by
        by_cases hz : z ∈ range ψ
        · obtain ⟨x, rfl⟩ := hz
          rw [← hψ.map_smul, hτ, hτ, P.time_smul]
        · rw [hτ' z hz, hτ' _ fun ⟨x, hx⟩ => hz ⟨k⁻¹ • x, by rw [hψ.map_smul, hx, inv_smul_smul]⟩]
      time_toFun := fun k t x ht => (congrArg τ (congrFun hb _)).trans
        ((hτ _).trans (P.time_toFun k t x ht))
      exists_toFun_eq := fun z hz => by
        obtain ⟨x, rfl, hx⟩ := hτR z hz
        obtain ⟨k, y, hy⟩ := P.exists_toFun_eq x hx
        rw [hτ]
        exact ⟨k, y, (congrFun hb _).trans (congrArg ψ hy)⟩
      eq_of_toFun_eq := fun k l t x y ht h => P.eq_of_toFun_eq k l t x y ht (hψ.injective
        ((congrFun hb _).symm.trans (h.trans (congrFun hb _))))
      time_eq_of_neckTime := fun z hz => hτ' z fun ⟨x, hx⟩ => by
        rw [← hx, hψR] at hz
        linarith
      neckTime_eq_of_time := fun z hz => by
        obtain ⟨x, rfl, -⟩ := hτR z hz
        exact hψR x
      isCompact_le := hcomp
      contMDiff_complexField := hv.contMDiff
      complexField_mul_self := hv.mul_self
      complexField_smul := hv.smul
      complexField_neck := fun t y ht => by
        have h1 : 0 < R.neckTime (j (n (t, y))) := by
          rwa [hnj t y ht, R.isProductEnd.height (t, y) ht]
        rw [(hjf _ (hfar h1 _)).2, hnj t y ht, R.complexField_neck t y ht]
      exists_bound := hbound
      exists_leftCommutator_eq_zero := hleft }
  exact ⟨L, j, ψ, hj, hjv, hjr, fun _ => rfl, hnj, fun i z hz => (hjf z hz).1 i, fun z hz =>
    (hjf z hz).2, rfl, hψ, hjψ, hτ, fun i x hx => (hψf x hx).1 i, fun x hx => (hψf x hx).2,
      fun z hz => (hτR z hz).imp fun _ h => h.1⟩

end TwistedHalf

/-- The product of a torus and the plane without some points in the product of the torus and the
plane. -/
def torusFill (Z : PuncturedPlane 1) (m : Fin 2 → ℤ) :
    (torusHalf Z m).toPiece → (torusHalf (.whole 1) m).toPiece :=
  (exists_isPart_torusHalf_whole Z m).choose

theorem isNeckPart_torusFill (Z : PuncturedPlane 1) (m : Fin 2 → ℤ) :
    TwistedHalf.IsNeckPart (torusFill Z m) :=
  have h := (exists_isPart_torusHalf_whole Z m).choose_spec
  ⟨h.1, h.2.2.2.1, h.2.1, h.2.2.1, fun _ => rfl⟩

/-- The frames correspond up to bounded factors. -/
theorem exists_mfderiv_torusFill (Z : PuncturedPlane 1) (m : Fin 2 → ℤ) : ∃ C : ℝ, ∀ i x, ∃ t,
    |t| ≤ C ∧ mfderiv (𝓡 4) (𝓡 4) (torusFill Z m) x ((torusHalf Z m).toPiece.frame i x) =
      t • (torusHalf (.whole 1) m).toPiece.frame i (torusFill Z m x) :=
  (exists_isPart_torusHalf_whole Z m).choose_spec.2.2.2.2.2

/-- The frame of a piece is made the frame of a neighbourhood of a torus. -/
theorem Piece.IsPart.exists_spinTurn_torus {m : Fin 2 → ℤ} {Y : Piece (Fin 2 → ℤˣ) pairTwist}
    {φ : (torusHalf (.whole 1) m).toPiece → Y} (hφ : Piece.IsPart φ) {s : Y → ℍ[ℝ]}
    (hφs : Piece.CarriesField φ (fun _ => unitI) s) :
    ∃ S : SpinTurn Y, (∀ x, (torusHalf (.whole 1) m).neckTime x < 5 →
        (∀ i, mfderiv (𝓡 4) (𝓡 4) φ x ((torusHalf (.whole 1) m).toPiece.frame i x) =
          S.frame i (φ x)) ∧ S.left (φ x) * s (φ x) * star (S.left (φ x)) = unitI) ∧
      ∀ y ∉ φ '' {x | (torusHalf (.whole 1) m).neckTime x ≤ 6}, S.IsReflAt y := by
  obtain ⟨U, hU, hUs⟩ := hφs
  have hA := isTorusAtlas_sheetCoordinates (k := 1) m
  obtain ⟨H, hH⟩ := hA.exists_isUnitHomotopy U.contMDiff_left U.norm_left U.left_smul
  obtain ⟨K, hK⟩ := hA.exists_isUnitHomotopy U.contMDiff_right U.norm_right U.right_smul
  obtain ⟨S, hS, hS'⟩ := hφ.exists_spinTurn_neck rfl hH hK
  refine ⟨S, fun x hx => ⟨fun i => (hU i x).trans ?_, ?_⟩, hS'⟩
  · rw [SpinTurn.frame, SpinTurn.matrix_congr (hS x hx)]
  · rw [(hS x hx).1, hUs]
    have h := self_mul_star_of_norm_eq_one (U.norm_left x)
    rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]

/-- **Odd tori are removed from halves.** -/
theorem TwistedHalf.exists_isHoled {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N] [Nonempty N]
    {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
    {R : TwistedHalf f A c} (hR : R.card = 0) {m : Fin 2 → ℤ} (Z : PuncturedPlane 1)
    {φ : (torusHalf (.whole 1) m).toPiece → R.toPiece} (hφ : Piece.IsPart φ)
    (hφc : Piece.CarriesField φ (fun _ => unitI) R.complexField)
    (hφR : ∀ x, R.neckTime (φ x) = -1) : ∃ L j ψ, IsHoled R (torusFill Z m) φ L j ψ := by
  obtain ⟨S, hS, hS'⟩ := hφ.exists_spinTurn_torus hφc
  exact (isNeckPart_torusFill Z m).exists_isHoled hR rfl hφ hφR hS hS'

end FurtherProofs.PropertyP
