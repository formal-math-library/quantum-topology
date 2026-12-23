/-
A half of a twisted space is exchanged for another one, with a frame which is the same for all
spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Replacement

/-!
# Exchanges with a fixed frame

A part of a twisted space is a neck `P` in which a half `R` is exchanged for another half `R'`.  The
neck becomes a piece `P'` of the new space.  The frame and the complex structure of `P'` may be
chosen once for all spaces which contain `P`: the frame of the new space is that of the old one off
the half, and on the half it is that of `R'`.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsComplement.exists_reframe`: the new space.
* `FurtherProofs.PropertyP.exists_uniform_exchange`: the new space and the new neck.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold TopologicalSpace Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-! ### Frames and complex structures -/

section Reframe

variable {R R' : TwistedHalf f A c} {Q Q' : Piece (Fin 2 → ℤˣ) pairTwist} {ψ : R.toPiece → Q}
  {ψ' : R'.toPiece → Q'} {h : Q → Q'}

/-- **Another half in the place of a part**: the frame and the complex structure are carried along
off the part. -/
theorem TwistedHalf.exists_reframe (hψ : Piece.IsPart ψ)
    (hψf : ∀ x, R.neckTime x < 1 / 2 → ∀ i,
      mfderiv (𝓡 4) (𝓡 4) ψ x (R.toPiece.frame i x) = Q.frame i (ψ x))
    {s : Q → ℍ[ℝ]} (hs : Piece.IsField s)
    (hψs : ∀ x, R.neckTime x < 1 / 2 → s (ψ x) = R.complexField x)
    (hψ' : Piece.IsPartOn ψ' {x | R'.neckTime x < 1 / 2})
    (hh : Piece.IsPartOn h (ψ '' {x | R.neckTime x ≤ 1 / 4})ᶜ)
    (hh1 : h '' (ψ '' {x | R.neckTime x ≤ 1 / 4})ᶜ = (ψ' '' {x | R'.neckTime x ≤ 1 / 4})ᶜ)
    (hh2 : ∀ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∀ y, h (ψ (R.neck (t, y))) = ψ' (R'.neck (t, y))) :
    ∃ (e : Fin 4 → (z : Q') → TangentSpace (𝓡 4) z)
      (he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ) (ht : IsTwist e pairTwist)
      (s' : Q' → ℍ[ℝ]),
      (∀ z, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i, e i z = ∑ j, A i j • Q'.frame j z) ∧
      Piece.IsField (X := Q'.reframe he ht) s' ∧
      (∀ x ∉ ψ '' {x | R.neckTime x ≤ 1 / 4},
        (∀ i, mfderiv (𝓡 4) (𝓡 4) h x (Q.frame i x) = e i (h x)) ∧ s' (h x) = s x) ∧
      ∀ x, R'.neckTime x < 1 / 2 →
        (∀ i, mfderiv (𝓡 4) (𝓡 4) ψ' x (R'.toPiece.frame i x) = e i (ψ' x)) ∧
          s' (ψ' x) = R'.complexField x := by
  have hle {x : R'.toPiece} (hx : R'.neckTime x ≤ 1 / 4) : R'.neckTime x < 1 / 2 :=
    hx.trans_lt (by norm_num)
  -- the points which are in both parts
  have key {x : Q} (hx : x ∉ ψ '' {x | R.neckTime x ≤ 1 / 4}) {x' : R'.toPiece}
      (hx' : R'.neckTime x' < 1 / 2) (hxx : h x = ψ' x') :
      ∃ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∃ y, ψ (R.neck (t, y)) = x ∧ R'.neck (t, y) = x' := by
    have h1 : 1 / 4 < R'.neckTime x' := by
      by_contra! h1
      exact hh1.subset (mem_image_of_mem h hx) (hxx ▸ mem_image_of_mem ψ' h1)
    have h2 : 0 < R'.neckTime x' := by linarith
    obtain ⟨y, hy⟩ := R'.isCylinder.exists_eq x' h2
    refine ⟨_, ⟨h1, hx'⟩, y, hh.injOn ?_ hx ?_, hy⟩
    · rintro ⟨z, hz, hzy⟩
      have h3 := R.isProductEnd.height (R'.neckTime x', y) h2
      rw [← hψ.injective hzy] at h3
      exact h1.not_ge (h3.symm.trans_le hz)
    · rw [hh2 _ ⟨h1, hx'⟩, hy, hxx]
  -- the frames agree there
  have hfr {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (y : N) (i : Fin 4) :
      (mfderiv (𝓡 4) (𝓡 4) h (ψ (R.neck (t, y))) (Q.frame i (ψ (R.neck (t, y)))) :
        EuclideanSpace ℝ (Fin 4)) =
      mfderiv (𝓡 4) (𝓡 4) ψ' (R'.neck (t, y)) (R'.toPiece.frame i (R'.neck (t, y))) := by
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    have h1 := R.isProductEnd.height (t, y) ht0
    have h2 := R'.isProductEnd.height (t, y) ht0
    have h3 : ψ (R.neck (t, y)) ∉ ψ '' {x | R.neckTime x ≤ 1 / 4} := fun h3 =>
      ht.1.not_ge (h1.symm.trans_le (hψ.injective.mem_set_image.1 h3))
    have h4 := (R.isCylinder.isLocalDiffeomorphAt t y ht0).mdifferentiableAt (by simp)
    have h5 := (R'.isCylinder.isLocalDiffeomorphAt t y ht0).mdifferentiableAt (by simp)
    have h6 : (h ∘ ψ) ∘ R.neck =ᶠ[𝓝 (t, y)] ψ' ∘ R'.neck := by
      filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)] with p hp
        using hh2 p.1 hp p.2
    have h7 := (hψ.contMDiff (R.neck (t, y))).mdifferentiableAt (by simp)
    have h8 := (hh.contMDiffAt h3).mdifferentiableAt (by simp)
    have h9 := mfderiv_comp_apply (t, y) (h8.comp _ h7) h4 (sliceFrame f A i y)
    rw [R.isCylinder.mfderiv_eq i t y ht0, mfderiv_comp_apply _ h8 h7,
      hψf _ (h1.trans_lt ht.2)] at h9
    have h10 := mfderiv_comp_apply (t, y) ((hψ'.contMDiffAt (h2.trans_lt ht.2)).mdifferentiableAt
      (by simp)) h5 (sliceFrame f A i y)
    rw [R'.isCylinder.mfderiv_eq i t y ht0] at h10
    rw [h6.mfderiv_eq] at h9
    exact h9.symm.trans h10
  let O : Opens Q := ⟨_, hh.isOpen⟩
  let O' : Opens R'.toPiece := ⟨_, hψ'.isOpen⟩
  have hcover (z : Q') : z ∈ range (fun x : O => h x) ∨ z ∈ range fun x : O' => ψ' x := by
    by_cases hz : z ∈ ψ' '' {x | R'.neckTime x ≤ 1 / 4}
    · obtain ⟨x, hx, rfl⟩ := hz
      exact .inr ⟨⟨x, hle hx⟩, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hh1.superset hz
      exact .inl ⟨⟨x, hx⟩, rfl⟩
  have hd (x : O) := Piece.mfderiv_restrict (U := O) (x := x)
    ((hh.contMDiffAt x.2).mdifferentiableAt (by simp))
  have hd' (x : O') := Piece.mfderiv_restrict (U := O') (x := x)
    ((hψ'.contMDiffAt x.2).mdifferentiableAt (by simp))
  obtain ⟨e, he, ht, hA, h1, h2⟩ := Piece.exists_reframe hh.isPart_restrict hψ'.isPart_restrict
    hcover fun (x : O) (x' : O') hxx i => by
      obtain ⟨t, ht, y, hy, hy'⟩ := key x.2 x'.2 hxx
      have h1 := hfr ht y i
      rw [hy, hy'] at h1
      refine (congrArg (fun B => B (Q.frame i x.1)) (hd x)).trans (h1.trans ?_)
      exact (congrArg (fun B => B (R'.toPiece.frame i x'.1)) (hd' x')).symm
  obtain ⟨s', h3, h4, hs'⟩ := Piece.exists_function (J := 𝓘(ℝ, ℍ[ℝ])) h1.injective
    h1.isLocalDiffeomorph h2.injective h2.isLocalDiffeomorph hcover (f := fun x : O => s x)
    (g := fun x : O' => R'.complexField x) (fun (x : O) (x' : O') hxx => by
      obtain ⟨t, ht, y, hy, hy'⟩ := key x.2 x'.2 hxx
      have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      rw [← hy, ← hy', hψs _ ((R.isProductEnd.height (t, y) ht0).trans_lt ht.2),
        R.complexField_neck t y ht0, R'.complexField_neck t y ht0])
    (hs.contMDiff.comp contMDiff_subtype_val)
    (R'.contMDiff_complexField.comp contMDiff_subtype_val)
  refine ⟨e, he, ht, s', hA, ⟨hs', fun z => ?_, fun g z => ?_⟩, fun x hx => ⟨fun i => ?_,
    h3 ⟨x, hx⟩⟩, fun x hx => ⟨fun i => ?_, h4 ⟨x, hx⟩⟩⟩
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hcover z
    · exact (congrArg (fun v => v * v) (h3 x)).trans (hs.mul_self _)
    · exact (congrArg (fun v => v * v) (h4 x)).trans (R'.complexField_mul_self _)
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hcover z
    · exact (congrArg s' (h1.map_smul g x)).symm.trans
        ((h3 _).trans ((hs.smul g _).trans (h3 x).symm))
    · exact (congrArg s' (h2.map_smul g x)).symm.trans
        ((h4 _).trans ((R'.complexField_smul g _).trans (h4 x).symm))
  · exact (congrArg (fun B => B (Q.frame i x)) (hd ⟨x, hx⟩)).symm.trans (h1.mfderiv_frame i ⟨x, hx⟩)
  · exact (congrArg (fun B => B (R'.toPiece.frame i x)) (hd' ⟨x, hx⟩)).symm.trans
      (h2.mfderiv_frame i ⟨x, hx⟩)

end Reframe

/-! ### The new neck -/

section Exchange

variable {R R' : TwistedHalf f A c} {P P' X Y : Piece (Fin 2 → ℤˣ) pairTwist} {φ : R.toPiece → P}
  {φ' : R'.toPiece → P'} {g : P' → P} {κ : P → X} {ι : X → Y} {j : R'.toPiece → Y}

/-- **The new neck**: the maps `κ` of the old neck `P` and `j` of the new half give a map of the new
neck `P'`.  It changes the frame as `κ` does off the half. -/
theorem exists_isTurn_union [Nonempty R'.toPiece] (hφ' : Piece.IsPart φ')
    (hφf' : ∀ x, R'.neckTime x < 1 / 2 → ∀ i,
      mfderiv (𝓡 4) (𝓡 4) φ' x (R'.toPiece.frame i x) = P'.frame i (φ' x))
    (hg : Piece.IsPartOn g (φ' '' {x | R'.neckTime x ≤ 1 / 4})ᶜ)
    (hg1 : g '' (φ' '' {x | R'.neckTime x ≤ 1 / 4})ᶜ = (φ '' {x | R.neckTime x ≤ 1 / 4})ᶜ)
    (hg2 : ∀ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∀ y, g (φ' (R'.neck (t, y))) = φ (R.neck (t, y)))
    (hgf : ∀ y ∉ φ' '' {x | R'.neckTime x ≤ 1 / 4}, ∀ i,
      mfderiv (𝓡 4) (𝓡 4) g y (P'.frame i y) = P.frame i (g y))
    (hκ : Piece.IsPart κ) {T : SpinTurn P} (hT : T.IsTurn κ) {S : SpinTurn X}
    (hST : ∀ x, R.neckTime x < 1 / 2 → S.left (κ (φ x)) = T.left (φ x) ∧
      S.right (κ (φ x)) = T.right (φ x) ∧ ∀ t, S.path (t, κ (φ x)) = T.path (t, φ x))
    (hι : Piece.IsPartOn ι (κ ∘ φ '' {x | R.neckTime x ≤ 1 / 4})ᶜ)
    (hι1 : ι '' (κ ∘ φ '' {x | R.neckTime x ≤ 1 / 4})ᶜ = (j '' {x | R'.neckTime x ≤ 1 / 4})ᶜ)
    (hι2 : ∀ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∀ y, ι (κ (φ (R.neck (t, y)))) = j (R'.neck (t, y)))
    (hιf : ∀ x ∉ κ ∘ φ '' {x | R.neckTime x ≤ 1 / 4}, ∀ i,
      mfderiv (𝓡 4) (𝓡 4) ι x (S.frame i x) = Y.frame i (ι x))
    (hj : Piece.IsPartOn j {x | R'.neckTime x < 1 / 2})
    (hjf : ∀ x, R'.neckTime x < 1 / 2 → ∀ i,
      mfderiv (𝓡 4) (𝓡 4) j x (R'.toPiece.frame i x) = Y.frame i (j x)) :
    ∃ κ' : P' → Y, Piece.IsPart κ' ∧ (∀ x, R'.neckTime x < 1 / 2 → κ' (φ' x) = j x ∧ ∀ i,
        mfderiv (𝓡 4) (𝓡 4) κ' (φ' x) (P'.frame i (φ' x)) = Y.frame i (κ' (φ' x))) ∧
      (∀ y ∉ φ' '' {x | R'.neckTime x ≤ 1 / 4}, κ' y = ι (κ (g y))) ∧
      ∃ U : SpinTurn P', U.IsTurn κ' ∧
        (∀ y ∉ φ' '' {x | R'.neckTime x ≤ 1 / 4},
          U.left y = T.left (g y) * star (S.left (κ (g y)))) ∧
        ∀ x, R'.neckTime x < 1 / 2 → U.left (φ' x) = 1 := by
  have hgm : MapsTo (κ ∘ g) (φ' '' {x | R'.neckTime x ≤ 1 / 4})ᶜ
      (κ ∘ φ '' {x | R.neckTime x ≤ 1 / 4})ᶜ := by
    rintro y hy ⟨x, hx, hxy⟩
    exact hg1.subset (mem_image_of_mem g hy) ⟨x, hx, hκ.injective hxy⟩
  have hneck (x : R'.toPiece) (hx : R'.neckTime x < 1 / 2) (hx' : ¬R'.neckTime x ≤ 1 / 4) :
      ∃ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∃ y, R'.neck (t, y) = x := by
    rw [not_le] at hx'
    obtain ⟨y, hy⟩ := R'.isCylinder.exists_eq x (show 0 < R'.neckTime x by linarith)
    exact ⟨_, ⟨hx', hx⟩, y, hy⟩
  have hF := hι.comp ((Piece.isPartOn_univ.2 hκ).comp hg fun _ _ => trivial) hgm
  obtain ⟨κ', hκ', h1, h2⟩ := hφ'.exists_union
    (fun x (hx : R'.neckTime x ≤ 1 / 4) => hx.trans_lt (by norm_num)) hj hF
    (fun x hx hx' => by
      obtain ⟨t, ht, y, rfl⟩ := hneck x hx hx'
      exact (congrArg (fun z => ι (κ z)) (hg2 t ht y)).trans (hι2 t ht y))
    fun y hy => hι1.subset (mem_image_of_mem ι (hgm hy))
  -- the frames
  have h3 (x : R'.toPiece) (hx : R'.neckTime x < 1 / 2) (i : Fin 4) :
      mfderiv (𝓡 4) (𝓡 4) κ' (φ' x) (P'.frame i (φ' x)) = Y.frame i (κ' (φ' x)) := by
    have h4 : κ' ∘ φ' =ᶠ[𝓝 x] j := by
      filter_upwards [hj.isOpen.mem_nhds hx] with z hz using h1 z hz
    have h5 := mfderiv_comp_apply x ((hκ'.contMDiff _).mdifferentiableAt (by simp))
      ((hφ'.contMDiff x).mdifferentiableAt (by simp)) (R'.toPiece.frame i x)
    rw [hφf' x hx, h4.mfderiv_eq] at h5
    exact h5.symm.trans ((hjf x hx i).trans
      (congrArg (fun z => (Y.frame i z : EuclideanSpace ℝ (Fin 4))) (h1 x hx).symm))
  let W := (S.symm (g := (id : X → X)) contMDiff_id fun _ _ => rfl).comp hκ.contMDiff hκ.map_smul T
  obtain ⟨U, hU, hU1⟩ := W.exists_pullback hg.isOpen (fun a y hy => hg.smul_mem a hy)
    hg.contMDiffOn (fun a y hy => hg.map_smul a hy)
    (D := φ' '' {x | R'.neckTime x < 1 / 2}) (hφ'.isOpenEmbedding.isOpenMap _ hj.isOpen)
    (by
      rw [compl_compl]
      exact image_mono fun x (hx : R'.neckTime x ≤ 1 / 4) => hx.trans_lt (by norm_num)) (by
      rintro _ hy ⟨x, hx, rfl⟩
      obtain ⟨t, ht, y, rfl⟩ := hneck x hx fun hx' => hy ⟨x, hx', rfl⟩
      rw [hg2 t ht y]
      exact SpinTurn.isReflAt_comp_symm _ _ (hST _
        ((R.isProductEnd.height (t, y) (show 0 < t by linarith [ht.1])).trans_lt ht.2)))
  refine ⟨κ', hκ', fun x hx => ⟨h1 x hx, h3 x hx⟩, h2, U, fun i y => ?_, fun y hy => (hU y hy).1,
    fun x hx => (hU1 _ ⟨x, hx, rfl⟩).1⟩
  by_cases hy : y ∈ φ' '' {x | R'.neckTime x ≤ 1 / 4}
  · obtain ⟨x, hx, rfl⟩ := hy
    have hx' : R'.neckTime x < 1 / 2 := lt_of_le_of_lt hx (by norm_num)
    rw [h3 x hx', (hU1 _ ⟨x, hx', rfl⟩).matrix_eq_one]
    simp [Matrix.one_apply]
  · have h4 : κ' =ᶠ[𝓝 y] ι ∘ κ ∘ g := by
      filter_upwards [hg.isOpen.mem_nhds hy] with z hz using h2 z hz
    have h5 := (hg.contMDiffAt hy).mdifferentiableAt (n := ∞) (by simp)
    have h6 := (hκ.contMDiff (g y)).mdifferentiableAt (n := ∞) (by simp)
    have h7 := mfderiv_comp_apply y ((hι.contMDiffAt (hgm hy)).mdifferentiableAt (by simp))
      (h6.comp y h5) (P'.frame i y)
    rw [mfderiv_comp_apply y h6 h5, hgf y hy, hT] at h7
    have h8 : U.matrix y = T.matrix (g y) * (S.matrix (κ (g y)))⁻¹ :=
      (hU y hy).2.trans ((SpinTurn.matrix_comp _ _ _ _ _).trans
        (congrArg _ (S.matrix_symm _ _ _)))
    have h9 : ∑ j, T.matrix (g y) i j • X.frame j (κ (g y)) =
        ∑ j, U.matrix y i j • S.frame j (κ (g y)) := by
      refine Eq.trans ?_ (sum_smul_sum_smul _ _ _ _).symm
      rw [h8, mul_assoc, Matrix.nonsing_inv_mul _ (S.det_matrix_ne_zero _).isUnit, mul_one]
    rw [h9, map_sum] at h7
    rw [h4.mfderiv_eq]
    refine h7.trans (Finset.sum_congr rfl fun k _ => ?_)
    refine (_root_.map_smul _ _ _).trans (congrArg (U.matrix y i k • ·) ?_)
    exact (hιf _ (hgm hy) k).trans (congrArg (fun z => (Y.frame k z : EuclideanSpace ℝ (Fin 4)))
      (h2 y hy).symm)

end Exchange

/-! ### The new space -/

/-- **The new space with the old frame.**  The union of the rest `L` of the space `X` and the half
`R'` has the frame of `X`, changed by `S`, off the half. -/
theorem TwistedHalf.IsComplement.exists_reframe [Nonempty N] {L : TwistedHalf f A c}
    {R R' : TwistedHalf f' A' c} {X X' : TwistedSpace} {l : L.toPiece → X.toPiece}
    {ψ : R.toPiece → X.toPiece} (hL : L.IsComplement l ψ) (hψ : Piece.IsPart ψ)
    {i : OpenPartialHomeomorph L.toPiece X'} {j : OpenPartialHomeomorph R'.toPiece X'}
    (h : L.IsUnion R' X' i j 1) {S : SpinTurn X.toPiece}
    (hSf : ∀ x, R.neckTime x < 1 / 2 → ∀ a,
      mfderiv (𝓡 4) (𝓡 4) ψ x (R.toPiece.frame a x) = S.frame a (ψ x))
    (hSc : ∀ x, R.neckTime x < 1 / 2 →
      S.left (ψ x) * X.complexField (ψ x) * star (S.left (ψ x)) = R.complexField x)
    {C : Set X.toPiece} (hC : IsCompact C) (hψC : range ψ ⊆ C) (hSC : ∀ x ∉ C, S.IsReflAt x) :
    ∃ (Y : TwistedSpace) (ν : X'.toPiece → Y.toPiece) (ι : X.toPiece → Y.toPiece),
      (Piece.IsPart ν ∧ Function.Surjective ν ∧ ∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ a,
        mfderiv (𝓡 4) (𝓡 4) ν x (X'.toPiece.frame a x) = Y.toPiece.frame a (ν x)) ∧
      (Piece.IsPartOn ι (ψ '' {x | R.neckTime x ≤ 1 / 4})ᶜ ∧
        ι '' (ψ '' {x | R.neckTime x ≤ 1 / 4})ᶜ =
          ((fun x => ν (j x)) '' {x | R'.neckTime x ≤ 1 / 4})ᶜ ∧
        (∀ x, l x ∉ range ψ → ι (l x) = ν (i x)) ∧
        ∀ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∀ y, ι (ψ (R.neck (t, y))) = ν (j (R'.neck (t, y)))) ∧
      (∀ x ∉ ψ '' {x | R.neckTime x ≤ 1 / 4},
        (∀ a, mfderiv (𝓡 4) (𝓡 4) ι x (S.frame a x) = Y.toPiece.frame a (ι x)) ∧
          Y.complexField (ι x) = S.left x * X.complexField x * star (S.left x)) ∧
      Piece.IsPartOn (fun x => ν (j x)) {x | R'.neckTime x < 1 / 2} ∧
      ∀ x, R'.neckTime x < 1 / 2 →
        (∀ a, mfderiv (𝓡 4) (𝓡 4) (fun x => ν (j x)) x (R'.toPiece.frame a x) =
          Y.toPiece.frame a (ν (j x))) ∧ Y.complexField (ν (j x)) = R'.complexField x := by
  have hX₁ := X.toPiece.isPart_reframe S.isLocalFrameOn_frame S.isTwist_frame fun x =>
    ⟨S.matrix x, S.det_matrix_pos x, fun _ => rfl⟩
  have hX₁' := X.toPiece.isPart_reframe_symm S.isLocalFrameOn_frame S.isTwist_frame fun x =>
    ⟨S.matrix x, S.det_matrix_pos x, fun _ => rfl⟩
  have hs := (S.carriesField_frame X.complexField).isField hX₁
    ⟨X.isComplexField.contMDiff, X.isComplexField.mul_self, X.isComplexField.smul⟩
  obtain ⟨ι, hι, hι1, hιl, hι2⟩ := hL.exists_isPartOn h
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hjs {x : R'.toPiece} (hx : R'.neckTime x < 1 / 2) : x ∈ j.source :=
    hσ.right.source_eq.superset (hx.trans (by norm_num))
  have hj : Piece.IsPartOn (Y := X'.toPiece) j {x | R'.neckTime x < 1 / 2} :=
    Piece.isPartOn_of_identification (Y := X'.toPiece) hσ.right.identification
      (isOpen_lt hσ.time_right.contMDiff.continuous continuous_const) (fun x hx => hjs hx)
      (fun a x hx => (hσ.time_right.smul a x).trans_lt hx)
      fun a x hx => hσ.right.map_smul a x (lt_trans hx (by norm_num))
  obtain ⟨e, he, ht, s, hA, hse, h1, h2⟩ := TwistedHalf.exists_reframe (R := R) (R' := R')
    (Q' := X'.toPiece) (hX₁'.comp hψ) hSf hs hSc hj
    (hι.comp ((Piece.isPartOn_univ.2 hX₁).mono hι.isOpen (fun g _ => hι.smul_mem g)
      (subset_univ _)) fun _ => id) hι1 hι2
  -- off a compact set the frame is that of the union
  let C' : Set X.toPiece := ⋃ g : Fin 2 → ℤˣ, (fun x => g • x) '' C
  have hC' : IsCompact C' := isCompact_iUnion fun g =>
    hC.image (X.toPiece.isTwist.contMDiff_smul g).continuous
  have hCC' : C ⊆ C' := fun x hx => mem_iUnion.2 ⟨1, x, hx, one_smul _ x⟩
  let V : Opens X.toPiece := ⟨C'ᶜ, hC'.isClosed.isOpen_compl⟩
  have hV (g : Fin 2 → ℤˣ) (x) (hx : x ∈ V) : g • x ∈ V := fun hx' => by
    obtain ⟨k, y, hy, hyx⟩ := mem_iUnion.1 hx'
    refine hx (mem_iUnion.2 ⟨g⁻¹ * k, y, hy, ?_⟩)
    show (g⁻¹ * k) • y = x
    rw [mul_smul, show k • y = g • x from hyx, inv_smul_smul]
  have hVψ : Disjoint (V : Set X.toPiece) (range ψ) :=
    disjoint_left.2 fun x hx hx' => hx (hCC' (hψC hx'))
  obtain ⟨h3, h4⟩ := hL.isEmbedding_restrict h (hι.mono V.2 hV fun x hx hx' =>
    disjoint_left.1 hVψ hx (image_subset_range _ _ hx')) hιl hVψ
  have hK : IsCompact (ι '' (C' \ ψ '' {x | R.neckTime x < 3 / 8})) := by
    refine (hC'.diff (hψ.isOpenEmbedding.isOpenMap _ (isOpen_lt
      R.isNeckTimeFunction.contMDiff.continuous continuous_const))).image_of_continuousOn
        (hι.contMDiffOn.continuousOn.mono ?_)
    rintro x ⟨-, hx⟩ ⟨y, hy, hyx⟩
    exact hx ⟨y, show R.neckTime y < 3 / 8 from lt_of_le_of_lt hy (by norm_num), hyx⟩
  have hj1 {x} (hx : R'.neckTime x < 1 / 2) :
      (∀ a, e a (j x) = X'.frame a (j x)) ∧ s (j x) = X'.complexField (j x) :=
    ⟨fun a => ((h2 x hx).1 a).symm.trans (hσ.right.identification.mfderiv_eq x (hjs hx) a),
      (h2 x hx).2.trans (h.complexField_right x (hjs hx)).symm⟩
  have hK1 (z : X') (hz : z ∉ ι '' (C' \ ψ '' {x | R.neckTime x < 3 / 8})) :
      (∀ a, e a z = X'.frame a z) ∧ s z = X'.complexField z := by
    by_cases hz' : z ∈ j '' {x | R'.neckTime x ≤ 1 / 4}
    · obtain ⟨x, hx, rfl⟩ := hz'
      exact hj1 (lt_of_le_of_lt hx (by norm_num))
    obtain ⟨x, hx, rfl⟩ := hι1.superset hz'
    by_cases hx' : x ∈ C'
    · have h5 : x ∈ ψ '' {x | R.neckTime x < 3 / 8} := by_contra fun h5 => hz ⟨x, ⟨hx', h5⟩, rfl⟩
      obtain ⟨y, hy, rfl⟩ := h5
      have hy0 : R.neckTime y < 3 / 8 := hy
      have h6 : 1 / 4 < R.neckTime y := not_le.1 fun h6 => hx ⟨y, h6, rfl⟩
      obtain ⟨y', hy'⟩ := R.isCylinder.exists_eq y (show 0 < R.neckTime y by linarith)
      have h7 := hι2 _ ⟨h6, by linarith⟩ y'
      rw [hy'] at h7
      rw [h7]
      refine hj1 ((R'.isProductEnd.height (_, y') (show 0 < R.neckTime y by linarith)).trans_lt ?_)
      show R.neckTime y < 1 / 2
      linarith
    · have h5 := hSC x fun h => hx' (hCC' h)
      refine ⟨fun a => ?_, (h1 x hx).2.trans ?_⟩
      · have h6 := (h1 x hx).1 a
        refine h6.symm.trans ((congrArg (mfderiv (𝓡 4) (𝓡 4) ι x) (h5.frame_eq a)).trans ?_)
        exact (congrArg (fun B => B (X.frame a x)) (Piece.mfderiv_restrict (U := V) (x := ⟨x, hx'⟩)
          ((hι.contMDiffAt hx).mdifferentiableAt (by simp)))).symm.trans
            (h3.mfderiv_frame a ⟨x, hx'⟩)
      · rw [h5.1, one_mul, star_one, mul_one]
        exact (h4 x hx').symm
  -- the new space
  obtain ⟨b, hb⟩ := (hK.image X'.isEndSystem.contMDiff.continuous).bddAbove
  let Y₁ : TwistedSpace := X'.reframe he ht (le_max_right b 0) fun x hx a => ((hK1 x fun h =>
    ((le_max_left _ _).trans_lt hx).not_ge (hb ⟨x, h, rfl⟩)).1 a).symm
  let Y : TwistedSpace := Y₁.refield (Y₁.isComplexField.congr hse.contMDiff hse.mul_self hse.smul hK
    fun x hx => (hK1 x hx).2)
  have hν : Piece.IsPart (Y := Y.toPiece) (id : X'.toPiece → X'.toPiece) :=
    X'.toPiece.isPart_reframe_symm he ht hA
  refine ⟨Y, id, ι, ⟨hν, Function.surjective_id, _, hK, fun x hx a => ?_⟩,
    ⟨(Piece.isPartOn_univ.2 hν).comp hι fun _ _ => trivial, hι1, hιl, hι2⟩, h1,
    (Piece.isPartOn_univ.2 hν).comp hj fun _ _ => trivial, h2⟩
  exact (congrArg (fun B => B (X'.frame a x)) (mfderiv_id (M := X'))).trans ((hK1 x hx).1 a).symm

/-- **The exchange of a half for another one**, with a frame of the new part which does not depend
on the space. -/
theorem exists_uniform_exchange [Nonempty N] {R R' : TwistedHalf f' A' c} (hR : R.card = 0)
    (hR1 : ∀ u : R.toPiece → ℍ[ℝ], ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u → (∀ x, ‖u x‖ = 1) →
      (∀ (g : Fin 2 → ℤˣ) x, u (g • x) = u x) → ∃ H, IsUnitHomotopy H u)
    {P P' : Piece (Fin 2 → ℤˣ) pairTwist} {u : P → ℍ[ℝ]} {φ : R.toPiece → P} (hφ : Piece.IsPart φ)
    (hφu : Piece.CarriesField φ R.complexField u) {C : Set P} (hC : IsCompact C)
    (hφC : range φ ⊆ C) {φ' : R'.toPiece → P'} (hφ' : Piece.IsPart φ')
    {g : P' → P} (hg : Piece.IsPartOn g (φ' '' {x | R'.neckTime x ≤ 1 / 4})ᶜ)
    (hg1 : g '' (φ' '' {x | R'.neckTime x ≤ 1 / 4})ᶜ = (φ '' {x | R.neckTime x ≤ 1 / 4})ᶜ)
    (hg2 : ∀ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∀ y, g (φ' (R'.neck (t, y))) = φ (R.neck (t, y))) :
    ∃ (F : Fin 4 → (y : P') → TangentSpace (𝓡 4) y)
      (hF : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ F univ) (hFt : IsTwist F pairTwist)
      (w : P' → ℍ[ℝ]), ∀ ⦃X : TwistedSpace⦄ ⦃κ : P → X.toPiece⦄, Piece.IsPart κ →
        Piece.CarriesField κ u X.complexField → ∀ ⦃L : TwistedHalf f A c⦄
        ⦃l : L.toPiece → X.toPiece⦄, L.IsComplement l (κ ∘ φ) → ∀ ⦃X' : TwistedSpace⦄
        ⦃i : OpenPartialHomeomorph L.toPiece X'⦄ ⦃j : OpenPartialHomeomorph R'.toPiece X'⦄,
        L.IsUnion R' X' i j 1 → ∃ (Y : TwistedSpace) (ν : X'.toPiece → Y.toPiece)
          (κ' : P' → Y.toPiece) (ι : X.toPiece → Y.toPiece),
          (Piece.IsPart ν ∧ Function.Surjective ν ∧ ∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ a,
            mfderiv (𝓡 4) (𝓡 4) ν x (X'.toPiece.frame a x) = Y.toPiece.frame a (ν x)) ∧
          Piece.IsPart κ' ∧ Piece.CarriesField (X := P'.reframe hF hFt) κ' w Y.complexField ∧
          (∀ x, R'.neckTime x < 1 / 2 → κ' (φ' x) = ν (j x) ∧ ∀ a,
            mfderiv (𝓡 4) (𝓡 4) κ' (φ' x) (F a (φ' x)) = Y.toPiece.frame a (κ' (φ' x))) ∧
          Piece.IsPartOn ι (κ '' (φ '' {x | R.neckTime x ≤ 1 / 4}))ᶜ ∧
          ι '' (κ '' (φ '' {x | R.neckTime x ≤ 1 / 4}))ᶜ =
            (κ' '' (φ' '' {x | R'.neckTime x ≤ 1 / 4}))ᶜ ∧
          (∀ y ∉ φ' '' {x | R'.neckTime x ≤ 1 / 4}, κ' y = ι (κ (g y))) ∧
          (∀ x, l x ∉ range (κ ∘ φ) → ι (l x) = ν (i x)) ∧
          ∀ (V : Opens X.toPiece) (hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V),
            Disjoint (V : Set X.toPiece) (κ '' C) →
            Piece.IsEmbedding (X := X.toPiece.restrict V hV) (Y := Y.toPiece) (fun x : V => ι x) ∧
              ∀ x ∈ V, Y.complexField (ι x) = X.complexField x := by
  have : Nonempty R'.toPiece := ⟨R'.neck (1, Classical.arbitrary N)⟩
  have : Nonempty P' := ⟨φ' (Classical.arbitrary _)⟩
  by_cases hu : Piece.IsField u
  swap
  · exact ⟨P'.frame, P'.isLocalFrameOn, P'.isTwist, 0, fun X κ hκ hκu => (hu (hκu.isField hκ
      ⟨X.isComplexField.contMDiff, X.isComplexField.mul_self, X.isComplexField.smul⟩)).elim⟩
  -- the frame of the old part becomes that of the half
  obtain ⟨U, hU, hUu⟩ := hφu
  obtain ⟨H, hH⟩ := hR1 U.left U.contMDiff_left U.norm_left U.left_smul
  obtain ⟨K, hK⟩ := hR1 U.right U.contMDiff_right U.norm_right U.right_smul
  obtain ⟨S₀, hS₀, -⟩ := hφ.exists_spinTurn_neck hR hH hK
  let P₁ := P.reframe S₀.isLocalFrameOn_frame S₀.isTwist_frame
  have hP₁ := P.isPart_reframe S₀.isLocalFrameOn_frame S₀.isTwist_frame fun x =>
    ⟨S₀.matrix x, S₀.det_matrix_pos x, fun _ => rfl⟩
  have hP₁' := P.isPart_reframe_symm S₀.isLocalFrameOn_frame S₀.isTwist_frame fun x =>
    ⟨S₀.matrix x, S₀.det_matrix_pos x, fun _ => rfl⟩
  have hφ₁ : Piece.IsPart (Y := P₁) φ := hP₁'.comp hφ
  have hu₁ := S₀.carriesField_frame u
  have hφf (x) (hx : R.neckTime x < 1 / 2) (i) :
      mfderiv (𝓡 4) (𝓡 4) φ x (R.toPiece.frame i x) = P₁.frame i (φ x) :=
    (hU i x).trans (congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => ∑ j, B i j • P.frame j (φ x))
      (SpinTurn.matrix_congr (hS₀ x (by linarith))).symm)
  have hφu₁ (x) (hx : R.neckTime x < 1 / 2) :
      S₀.left (φ x) * u (φ x) * star (S₀.left (φ x)) = R.complexField x := by
    have h1 := self_mul_star_of_norm_eq_one (U.norm_left x)
    rw [(hS₀ x (by linarith)).1, hUu, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
  -- the frame of the new part
  obtain ⟨h, hh, hhg⟩ := hg.exists_inverse
  have hh1 : h '' (φ '' {x | R.neckTime x ≤ 1 / 4})ᶜ = (φ' '' {x | R'.neckTime x ≤ 1 / 4})ᶜ := by
    rw [← hg1]
    exact LeftInvOn.image_image hhg
  rw [hg1] at hh
  have hφ'o : Piece.IsPartOn φ' {x | R'.neckTime x < 1 / 2} := (Piece.isPartOn_univ.2 hφ').mono
    (isOpen_lt R'.isNeckTimeFunction.contMDiff.continuous continuous_const)
    (fun a x hx => (R'.isNeckTimeFunction.smul a x).trans_lt hx) (subset_univ _)
  have hφ'n {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (y) :
      φ' (R'.neck (t, y)) ∉ φ' '' {x | R'.neckTime x ≤ 1 / 4} := fun h1 =>
    ht.1.not_ge ((R'.isProductEnd.height (t, y) (show 0 < t by linarith [ht.1])).symm.trans_le
      (hφ'.injective.mem_set_image.1 h1))
  obtain ⟨F, hF, hFt, w, hA, -, h1, h2⟩ := TwistedHalf.exists_reframe (R := R) (R' := R')
    (Q := P₁) hφ₁ hφf (hu₁.isField hP₁ hu) hφu₁ hφ'o
    (hh.comp ((Piece.isPartOn_univ.2 hP₁).mono hh.isOpen (fun g _ => hh.smul_mem g)
      (subset_univ _)) fun _ => id) hh1 fun t ht y => by
        rw [← hg2 t ht y]
        exact hhg _ (hφ'n ht y)
  let P₂ := P'.reframe hF hFt
  have hP₂ : Piece.IsPart (Y := P₂) (id : P' → P') := P'.isPart_reframe_symm hF hFt hA
  have hP₂' : Piece.IsPart (X := P₂) (id : P' → P') := P'.isPart_reframe hF hFt hA
  have hg₁ : Piece.IsPartOn (X := P₂) (Y := P₁) g (φ' '' {x | R'.neckTime x ≤ 1 / 4})ᶜ :=
    (Piece.isPartOn_univ.2 hP₁').comp (hg.comp ((Piece.isPartOn_univ.2 hP₂').mono hg.isOpen
      (fun g _ => hg.smul_mem g) (subset_univ _)) fun _ => id) fun _ _ => trivial
  have hgO {y} (hy : y ∉ φ' '' {x | R'.neckTime x ≤ 1 / 4}) :
      g y ∉ φ '' {x | R.neckTime x ≤ 1 / 4} := hg1.subset (mem_image_of_mem g hy)
  have hgf (y) (hy : y ∉ φ' '' {x | R'.neckTime x ≤ 1 / 4}) (i) :
      mfderiv (𝓡 4) (𝓡 4) g y (F i y) = P₁.frame i (g y) := by
    refine ((hh.isLocalDiffeomorphAt (hgO hy)).mfderivToContinuousLinearEquiv
      (by simp)).injective ?_
    have h3 : h ∘ g =ᶠ[𝓝 y] id := by
      filter_upwards [hg.isOpen.mem_nhds hy] with z hz using hhg z hz
    have h4 := mfderiv_comp_apply y ((hh.contMDiffAt (hgO hy)).mdifferentiableAt (by simp))
      ((hg.contMDiffAt hy).mdifferentiableAt (by simp)) (F i y)
    rw [h3.mfderiv_eq, mfderiv_id] at h4
    refine h4.symm.trans (Eq.trans ?_ ((h1 (g y) (hgO hy)).1 i).symm)
    exact congrArg (fun z => (F i z : EuclideanSpace ℝ (Fin 4))) (hhg y hy).symm
  refine ⟨F, hF, hFt, w, fun X κ hκ hκu L l hL X' i j h' => ?_⟩
  -- the change of the frame of the old space
  obtain ⟨T, hT, hTu⟩ := hκu.comp hu₁ hκ hP₁
  replace hTu (y : P) : X.complexField (κ y) =
    star (T.left y) * (S₀.left y * u y * star (S₀.left y)) * T.left y := hTu y
  let V := T.comp (f := φ) hφ.contMDiff hφ.map_smul (SpinTurn.refl R.toPiece)
  obtain ⟨H, hH⟩ := hR1 V.left V.contMDiff_left V.norm_left V.left_smul
  obtain ⟨K, hK⟩ := hR1 V.right V.contMDiff_right V.norm_right V.right_smul
  obtain ⟨S, hS, hSX⟩ := (hκ.comp hφ).exists_spinTurn_neck hR hH hK
  have hST (x) (hx : R.neckTime x < 1 / 2) : S.left (κ (φ x)) = T.left (φ x) ∧
      S.right (κ (φ x)) = T.right (φ x) ∧ ∀ t, S.path (t, κ (φ x)) = T.path (t, φ x) := by
    obtain ⟨h3, h4, h5⟩ := hS x (by linarith)
    exact ⟨h3.trans (one_mul _), h4.trans (one_mul _), fun t => (h5 t).trans (by
      simp [V, SpinTurn.comp, SpinTurn.refl])⟩
  have hSC (x) (hx : x ∉ κ '' C) : S.IsReflAt x := hSX x fun ⟨y, _, hy⟩ =>
    hx (hy ▸ mem_image_of_mem κ (hφC ⟨y, rfl⟩))
  have hSf (x) (hx : R.neckTime x < 1 / 2) (a) :
      mfderiv (𝓡 4) (𝓡 4) (κ ∘ φ) x (R.toPiece.frame a x) = S.frame a (κ (φ x)) := by
    have h3 := mfderiv_comp_apply x ((hκ.contMDiff _).mdifferentiableAt (by simp))
      ((hφ.contMDiff x).mdifferentiableAt (by simp)) (R.toPiece.frame a x)
    rw [hφf x hx] at h3
    exact h3.trans ((hT a (φ x)).trans (congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ =>
      ∑ j, B a j • X.toPiece.frame j (κ (φ x))) (SpinTurn.matrix_congr (hST x hx)).symm))
  have hSc (x) (hx : R.neckTime x < 1 / 2) :
      S.left (κ (φ x)) * X.complexField (κ (φ x)) * star (S.left (κ (φ x))) = R.complexField x := by
    have h3 := self_mul_star_of_norm_eq_one (T.norm_left (φ x))
    rw [(hST x hx).1, hTu, hφu₁ x hx, ← mul_assoc, ← mul_assoc, h3, one_mul, mul_assoc, h3, mul_one]
  obtain ⟨Y, ν, ι, hν, ⟨hι, hι1, hιl, hι2⟩, hιf, hj, hjf⟩ := hL.exists_reframe (hκ.comp hφ) h' hSf
    hSc (hC.image hκ.contMDiff.continuous) (by
      rw [range_comp]
      exact image_mono hφC) hSC
  obtain ⟨κ', hκ', h3, h4, U', hU', hU1, hU2⟩ := exists_isTurn_union (R := R) (R' := R') (P := P₁)
    (P' := P₂) (X := X.toPiece) (Y := Y.toPiece) (φ := φ) (hP₂.comp hφ') (fun x hx => (h2 x hx).1)
    hg₁ hg1 hg2 hgf (hκ.comp hP₁) hT hST hι hι1 hι2 (fun x hx => (hιf x hx).1) hj
    fun x hx => (hjf x hx).1
  have h5 : (fun x => ν (j x)) '' {x | R'.neckTime x ≤ 1 / 4} =
      κ' '' (φ' '' {x | R'.neckTime x ≤ 1 / 4}) :=
    (image_congr fun x (hx : R'.neckTime x ≤ 1 / 4) => (h3 x (by linarith)).1.symm).trans
      (image_image _ _ _).symm
  rw [image_comp] at hι hι1
  refine ⟨Y, ν, κ', ι, hν, hκ'.comp hP₂, ⟨U', hU', fun y => ?_⟩, h3, hι, h5 ▸ hι1, h4, hιl,
    fun V hV hVC => ?_⟩
  · by_cases hy : y ∈ φ' '' {x | R'.neckTime x ≤ 1 / 4}
    · obtain ⟨x, hx, rfl⟩ := hy
      have hx' : R'.neckTime x < 1 / 2 := lt_of_le_of_lt hx (by norm_num)
      have h6 : U'.left (φ' x) = 1 := hU2 x hx'
      have h7 : κ' (φ' x) = ν (j x) := (h3 x hx').1
      rw [h6, h7, (hjf x hx').2, (h2 x hx').2, star_one, one_mul, mul_one]
    · have h6 : κ (g y) ∉ κ ∘ φ '' {x | R.neckTime x ≤ 1 / 4} := fun ⟨x, hx, hxy⟩ =>
        hgO hy ⟨x, hx, hκ.injective hxy⟩
      have h7 : κ' y = ι (κ (g y)) := h4 y hy
      have h8 : U'.left y = T.left (g y) * star (S.left (κ (g y))) := hU1 y hy
      have h9 : w (h (g y)) = _ := (h1 (g y) (hgO hy)).2
      rw [hhg y hy] at h9
      rw [h7, (hιf _ h6).2, h8, h9, hTu, star_mul, star_star]
      simp only [mul_assoc]
  · have h6 {x} (hx : x ∈ V) : x ∉ κ ∘ φ '' {x | R.neckTime x ≤ 1 / 4} := by
      rintro ⟨y, -, rfl⟩
      exact disjoint_left.1 hVC hx (mem_image_of_mem κ (hφC ⟨y, rfl⟩))
    have h7 := (hι.mono V.2 hV fun x hx => by
      rw [← image_comp]
      exact h6 hx).isPart_restrict
    have h8 {x} (hx : x ∈ V) := hSC x (disjoint_left.1 hVC hx)
    refine ⟨⟨h7.injective, h7.contMDiff, h7.map_smul, fun a x => ?_⟩, fun x hx => ?_⟩
    · have h9 := (hιf x.1 (h6 x.2)).1 a
      rw [(h8 x.2).frame_eq] at h9
      exact (congrArg (fun B => B (X.toPiece.frame a x.1)) (Piece.mfderiv_restrict (U := V) (x := x)
        ((hι.contMDiffAt (image_comp κ φ _ ▸ h6 x.2)).mdifferentiableAt (by simp)))).trans h9
    · rw [(hιf x (h6 hx)).2, (h8 hx).1, star_one, one_mul, mul_one]

end FurtherProofs.PropertyP
