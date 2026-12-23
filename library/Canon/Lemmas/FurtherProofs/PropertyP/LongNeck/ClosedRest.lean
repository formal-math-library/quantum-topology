/-
Halves whose ends are closed up by tubes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfMap
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Refill
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SheetsMap

/-!
# Halves which are closed up by tubes

The ends of a half of a twisted space are joined by tubes.  Then the half is the rest of the new
space without the tubes, and these are necks of the space.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.isConnected_of_isTube`: the space is connected if
  the half and the tubes hang together.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isRest`: the half is the rest of the space.
* `FurtherProofs.PropertyP.TwistedHalf.exists_isUnion_tubes`: the space exists.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_necks`: the tubes are necks.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function SmoothReparam

noncomputable section

namespace FurtherProofs.PropertyP

/-- Times which are not too large are values of the bounded time. -/
theorem exists_tubeTime_eq {t : ℝ} (ht : |t| ≤ 7 / 2) : ∃ s, tubeTime s = t := by
  have h1 : 7 / 2 ≤ shrink 1 2 + 11 / 4 := by
    have h2 : Real.exp (-2) ≤ 2⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 2])
    rw [shrink_of_ge one_pos (by norm_num)]
    linarith
  have h2 : 7 / 2 ≤ tubeTime (19 / 4) := by
    rw [tubeTime, show (19 / 4 : ℝ) - 11 / 4 = 2 by norm_num,
      shrink_of_le (t := -(shrink 1 2 + 11 / 4) - 11 / 4) one_pos (by linarith)]
    linarith
  have h3 : tubeTime (-(19 / 4)) ≤ -(7 / 2) := by
    rw [tubeTime, shrink_of_le (t := -(19 / 4) - 11 / 4) one_pos (by norm_num),
      show -(-(19 / 4) - 11 / 4 + 11 / 4) - 11 / 4 = (2 : ℝ) by norm_num]
    linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by norm_num)
    contDiff_tubeTime.continuous.continuousOn ⟨h3.trans (abs_le.1 ht).1, (abs_le.1 ht).2.trans h2⟩
  exact ⟨s, hs⟩

variable {N Q E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) Q]
  {f₁ : Fin 3 → (y : Q) → TangentSpace J y} {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {e₀ : Fin 3 → (y : N) → TangentSpace J y} {B₀ : N → Matrix (Fin 4) (Fin 4) ℝ} {b₀ : N → ℍ[ℝ]}
  {O : TwistedHalf e₀ B₀ b₀} {R : TwistedHalf (fun i y => -e₀ i y) (fun y => -B₀ y) b₀}
  {φ : ℤˣ → Q → N} {τ : R.toPiece → ℝ} {j : OpenPartialHomeomorph (ℝ × Q) R.toPiece}
  {X : TwistedSpace} {i : OpenPartialHomeomorph O.toPiece X}
  {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

namespace TwistedHalf.IsUnion

/-- The end of the half is the end of a tube. -/
theorem apply_neck_eq (h : O.IsUnion R X i k T) (hR : R.IsTube f₁ A c φ τ j) {t : ℝ} (ht : 0 < t)
    (htT : t < 2 * T) (s : ℤˣ) (y : Q) :
    i (O.neck (t, φ s y)) = k (j (-((s : ℤ) : ℝ) * (2 * T + 2 - t), y)) := by
  rw [h.apply_neck t _ ht htT, hR.neck_eq s _ y (by linarith),
    show 2 * T - t + 2 = 2 * T + 2 - t by ring]

/-- Every point of the union is a point of the half off its neck or a point of a tube. -/
theorem exists_eq_or_coord (h : O.IsUnion R X i k T) (hR : R.IsTube f₁ A c φ τ j) {r : ℝ}
    (hr : 0 < r) (hrT : r < 2 * T) (z : X) : (∃ x, O.neckTime x < r ∧ i x = z) ∨
      ∃ t y, |t| ≤ 2 * T + 2 - r ∧ k (j (t, y)) = z := by
  rcases h.exists_eq_or z with ⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩
  · rcases lt_or_ge (O.neckTime x) r with h1 | h1
    · exact .inl ⟨x, h1, rfl⟩
    have h2 : 0 < O.neckTime x := hr.trans_le h1
    obtain ⟨y', hy'⟩ := O.isProductEnd.isNeckEnd.exists_eq x h2
    obtain ⟨s, y, rfl⟩ := hR.exists_end_eq y'
    refine .inr ⟨_, y, ?_, (h.apply_neck_eq hR h2 hx s y).symm.trans (congrArg i hy')⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [abs_le]
      constructor <;> push_cast <;> linarith
    · rw [abs_le]
      constructor <;> push_cast <;> linarith
  · obtain ⟨t, y, rfl⟩ := hR.coord_surjective w
    rcases le_or_gt |t| (2 * T + 2 - r) with h1 | h1
    · exact .inr ⟨t, y, h1, rfl⟩
    rw [hR.neckTime_coord, lineEndTime_lt_iff (by linarith)] at hw
    obtain ⟨s, hs⟩ : ∃ s : ℤˣ, t = -((s : ℤ) : ℝ) * |t| := by
      rcases le_total 0 t with h2 | h2
      · exact ⟨-1, by rw [abs_of_nonneg h2]; simp⟩
      · exact ⟨1, by rw [abs_of_nonpos h2]; simp⟩
    have h2 : 0 < 2 * T + 2 - |t| := by linarith
    refine .inl ⟨O.neck (2 * T + 2 - |t|, φ s y), ?_, ?_⟩
    · exact (O.isProductEnd.height _ h2).trans_lt (by linarith)
    · rw [h.apply_neck_eq hR h2 (by linarith) s y, sub_sub_cancel, ← hs]

/-- The points of the tubes in the union. -/
theorem eq_of_coord_eq (h : O.IsUnion R X i k T) (hR : R.IsTube f₁ A c φ τ j) {t t' : ℝ} {y y' : Q}
    (ht : |t| < 2 * T + 2) (ht' : |t'| < 2 * T + 2) (hk : k (j (t, y)) = k (j (t', y'))) :
    (t, y) = (t', y') := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  have h1 {t : ℝ} {y : Q} (ht : |t| < 2 * T + 2) : j (t, y) ∈ k.source := by
    rw [hσ.right.mem_source_iff, hR.neckTime_coord, lineEndTime_lt_iff (by linarith)]
    exact ht
  have h2 := congrArg j.symm (k.injOn (h1 ht) (h1 ht') hk)
  rwa [hR.symm_coord, hR.symm_coord] at h2

/-- **A union with tubes hangs together**, also without the middle slices of the tubes over `D`, if
the half and the other tubes do: an open and closed subset of the half is everything, if it contains
the ends of a tube only together. -/
theorem eq_empty_of_isTube (h : O.IsUnion R X i k 1) (hR : R.IsTube f₁ A c φ τ j) {D : Set Q}
    (hU : ∀ U : Set O.toPiece, IsClopen U → (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) →
      U.Nonempty → (∀ y ∉ D, O.neck (1, φ 1 y) ∈ U ↔ O.neck (1, φ (-1) y) ∈ U) → U = univ)
    {W W' : Set X} (hW : IsOpen W) (hW' : IsOpen W') (hWW' : Disjoint W W')
    (hD : W ∪ W' = (k ∘ j '' ({0} ×ˢ D))ᶜ) (hWg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W)
    (hne : W.Nonempty) : W' = ∅ := by
  obtain ⟨F, hF, hFg, hFi, hFn⟩ := h.exists_halfMap
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hk {t : ℝ} {y : Q} (ht : |t| < 4) : j (t, y) ∈ k.source := by
    rw [hσ.right.mem_source_iff, hR.neckTime_coord, lineEndTime_lt_iff (by norm_num)]
    exact ht.trans_eq (by norm_num)
  -- the tubes are connected
  have h0 {t t' : ℝ} {y : Q} (ht : |t| < 4) (ht' : |t'| < 4) (hy : y ∈ D → 0 < t * t')
      (h1 : k (j (t, y)) ∈ W) : k (j (t', y)) ∈ W := by
    have h2 {s : ℝ} (hs : s ∈ uIcc t t') : |s| < 4 := by
      rw [abs_lt] at *
      rcases mem_uIcc.1 hs with h2 | h2 <;> constructor <;> linarith
    have h3 : ContinuousOn (fun s : ℝ => k (j (s, y))) (uIcc t t') :=
      k.continuousOn.comp (j.continuousOn.comp (by fun_prop)
        fun s _ => hR.isProductPart.mem_source (mem_univ _)) fun s hs => hk (h2 hs)
    suffices h4 : (fun s : ℝ => k (j (s, y))) '' uIcc t t' ⊆ W from h4 ⟨t', right_mem_uIcc, rfl⟩
    refine (isPreconnected_uIcc.image _ h3).subset_left_of_subset_union hW hW' hWW' ?_
      ⟨_, ⟨t, left_mem_uIcc, rfl⟩, h1⟩
    rw [hD]
    rintro _ ⟨s, hs, rfl⟩ ⟨⟨s', y'⟩, ⟨hs', hy'⟩, h5⟩
    obtain rfl : s' = 0 := hs'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (h.eq_of_coord_eq hR (by norm_num)
      ((h2 hs).trans_eq (by norm_num)) h5)
    have h6 := hy hy'
    rcases mem_uIcc.1 hs with h7 | h7
    · exact h6.not_ge (mul_nonpos_of_nonpos_of_nonneg h7.1 h7.2)
    · exact h6.not_ge (mul_nonpos_of_nonneg_of_nonpos h7.2 h7.1)
  -- the half
  have h1 (x : O.toPiece) : F x ∈ W ∪ W' := by
    have h2 (y : Q) : ¬ 0 < R.neckTime (j (0, y)) := by
      rw [hR.neckTime_coord, lineEndTime_pos_iff]
      norm_num
    rw [hD]
    rintro ⟨⟨s, y⟩, ⟨hs, -⟩, h3⟩
    obtain rfl : s = 0 := hs
    rcases le_or_gt (O.neckTime x) (13 / 8) with h4 | h4
    · rw [hFi x (h4.trans (by norm_num))] at h3
      obtain ⟨t, ht, y', -, h5⟩ := h.exists_neck_eq (by linarith)
        ((not_lt.1 (h2 y)).trans_lt (by norm_num)) h3.symm
      exact h2 y (h5 ▸ (R.isProductEnd.height (2 * 1 - t, y') (by linarith [ht.2])).symm ▸
        by linarith [ht.2])
    · obtain ⟨y', hy'⟩ := O.isProductEnd.isNeckEnd.exists_eq x (by linarith)
      obtain ⟨s, hs, -, h5⟩ := hFn (O.neckTime x) y' (by linarith)
      have hs0 : 0 < s := by linarith [hs.1]
      have h6 : R.neckTime (R.neck (s, y')) = s := R.isProductEnd.height _ hs0
      have h7 : R.neck (s, y') ∈ k.source := hσ.right.mem_source_iff.2 (by linarith [hs.2])
      have h8 := k.injOn (hk (by norm_num)) h7 (h3.trans ((congrArg F hy'.symm).trans h5))
      exact h2 y (h8 ▸ h6.symm ▸ hs0)
  have h2 (s : ℤˣ) (y : Q) : F (O.neck (1, φ s y)) = k (j (-((s : ℤ) : ℝ) * 3, y)) := by
    rw [hFi _ ((O.isProductEnd.height _ one_pos).trans_le (by norm_num)),
      h.apply_neck_eq hR one_pos (by norm_num)]
    norm_num
  have hs3 (s : ℤˣ) : |-((s : ℤ) : ℝ) * 3| < 4 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
  have h3 (z : X) (hz : z ∈ W ∪ W') : ∃ x, F x ∈ W ↔ z ∈ W := by
    rcases h.exists_eq_or_coord hR one_pos (by norm_num) z with ⟨x, hx, rfl⟩ | ⟨t, y, ht, rfl⟩
    · exact ⟨x, by rw [hFi x (by linarith)]⟩
    obtain ⟨s, hs⟩ : ∃ s : ℤˣ, y ∈ D → 0 < t * (-((s : ℤ) : ℝ) * 3) := by
      rcases lt_trichotomy t 0 with h4 | rfl | h4
      · exact ⟨1, fun _ => by norm_num; linarith⟩
      · rw [hD] at hz
        exact ⟨1, fun hy => absurd ⟨(0, y), ⟨rfl, hy⟩, rfl⟩ hz⟩
      · exact ⟨-1, fun _ => by norm_num; linarith⟩
    have ht4 : |t| < 4 := by linarith
    refine ⟨O.neck (1, φ s y), ?_⟩
    rw [h2]
    exact ⟨h0 (hs3 s) ht4 fun hy => mul_comm t _ ▸ hs hy, h0 ht4 (hs3 s) hs⟩
  have h4 : F ⁻¹' W = univ := by
    refine hU _ ⟨⟨?_⟩, hW.preimage hF.continuous⟩ (fun g x hx => ?_) ?_ fun y hy => ?_
    · convert hW'.preimage hF.continuous using 1
      ext x
      exact ⟨(h1 x).resolve_left, fun h5 h6 => disjoint_left.1 hWW' h6 h5⟩
    · exact (congrArg (· ∈ W) (hFg g x)).mpr (hWg g _ hx)
    · obtain ⟨z, hz⟩ := hne
      obtain ⟨x, hx⟩ := h3 z (.inl hz)
      exact ⟨x, hx.2 hz⟩
    · rw [mem_preimage, mem_preimage, h2, h2]
      exact ⟨h0 (hs3 1) (hs3 _) fun h5 => absurd h5 hy, h0 (hs3 _) (hs3 1) fun h5 => absurd h5 hy⟩
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨x, hx⟩ := h3 z (.inr hz)
  exact disjoint_left.1 hWW' (hx.1 (h4.superset (mem_univ x))) hz

/-- **A union with tubes is connected** if the half and the tubes hang together. -/
theorem isConnected_of_isTube (h : O.IsUnion R X i k 1) (hR : R.IsTube f₁ A c φ τ j)
    (hO : 0 < O.card) (hU : ∀ U : Set O.toPiece, IsClopen U →
      (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) → U.Nonempty →
      (∀ y, O.neck (1, φ 1 y) ∈ U ↔ O.neck (1, φ (-1) y) ∈ U) → U = univ) : X.IsConnected := by
  obtain ⟨r, hr⟩ := h.symm.exists_lt_time 0
  have h1 := O.time_toFun ⟨0, hO⟩ (max r 0 + 1) 0 (by positivity)
  obtain ⟨l, -⟩ := X.isEndSystem.exists_eq _
    (hr _ (h1.symm ▸ (le_max_left r 0).trans_lt (lt_add_one _)))
  exact ⟨l.pos, fun W hW hWg hne => compl_empty_iff.1 (h.eq_empty_of_isTube hR (D := ∅)
    (fun U h2 h3 h4 h5 => hU U h2 h3 h4 fun y => h5 y (notMem_empty y)) hW.isOpen
    hW.compl.isOpen disjoint_compl_right (by simp) hWg hne)⟩

/-- **A half which is closed up by tubes** is the rest of the new space. -/
theorem exists_isRest (h : O.IsUnion R X i k 1) (hR : R.IsTube f₁ A c φ τ j) (hX : X.IsConnected) :
    ∃ ε : ℤˣ, O.IsRest f₁ A c φ X (fun p => k (j (tubeTime p.1, p.2))) i ε := by
  obtain ⟨ε, hε⟩ := isInvariant_number.part hX (Piece.IsPart.id (X := X.toPiece)) surjective_id
    ⟨∅, isCompact_empty, fun x _ => ⟨1, one_mem _, fun i => by simp [Matrix.one_apply]⟩⟩
  refine ⟨ε, R, τ, j, X, i, k, id, hR, h, ⟨.id, surjective_id, hε⟩, fun z hz => ?_,
    fun _ _ => rfl, fun t y ht => ?_⟩
  · rcases h.exists_eq_or_coord hR (r := 1 / 2) (by norm_num) (by norm_num) z with
      ⟨x, hx, rfl⟩ | ⟨t, y, ht, rfl⟩
    · exact ⟨x, hx, rfl⟩
    · obtain ⟨s, rfl⟩ := exists_tubeTime_eq (ht.trans (by norm_num))
      exact absurd ⟨(s, y), rfl⟩ hz
  · show k (j (t, y)) = k (j (tubeTime t, y))
    rw [tubeTime_eq_self (by linarith)]

end TwistedHalf.IsUnion

section Necks

variable {ι M : Type} [TopologicalSpace M] [ChartedSpace H' M] [MulAction (Fin 2 → ℤˣ) M]
  [IsManifold J ∞ M] [FiniteDimensional ℝ E'] [J.Boundaryless] [CompactSpace M] [T2Space M]
  [Nonempty M] {f : Fin 3 → (y : M) → TangentSpace J y} {A : M → Matrix (Fin 4) (Fin 4) ℝ}
  {c : M → ℍ[ℝ]} {φ : ℤˣ → Sheets ι M → N}
  {j : OpenPartialHomeomorph (ℝ × Sheets ι M) R.toPiece} {P : Piece (Fin 2 → ℤˣ) pairTwist}
  {Φ : ℝ × M → P} {u : P → ℍ[ℝ]}

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [CompactSpace M] [T2Space M] [Nonempty M] in
/-- A copy of a framed three-manifold. -/
private theorem isFrameEmbedding_sheetsMk_one (a : ι) : IsFrameEmbedding J J (Fin 2 → ℤˣ) f
    (sheetsFrame (fun _ => 1) f) (Sheets.mk a : M → Sheets ι M) := by
  simpa using isFrameEmbedding_sheetsMk (f := f) (J := J) (G := Fin 2 → ℤˣ) (fun _ : ι => 1) a

/-- **The ends of a half are joined by tubes**: the tube `a` joins `χ (a, 1)` and `χ (a, -1)`. -/
theorem TwistedHalf.exists_isUnion_tubes [Finite ι] [Nonempty ι] (hE : Module.finrank ℝ E' = 3)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist)
    (hA : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y)
    (O : TwistedHalf e₀ B₀ b₀) {χ : ι × ℤˣ → M → N}
    (hχ : ∀ k, IsFrameEmbedding J J (Fin 2 → ℤˣ) (fun i y => ((k.2 : ℤ) : ℝ) • f i y) e₀ (χ k))
    (hχb : Bijective fun p : (ι × ℤˣ) × M => χ p.1 p.2)
    (hB : ∀ k y, B₀ (χ k y) = ((k.2 : ℤ) : ℝ) • A y) (hb : ∀ k y, b₀ (χ k y) = c y) :
    ∃ (R : TwistedHalf (fun i y => -e₀ i y) (fun y => -B₀ y) b₀) (τ : R.toPiece → ℝ)
      (j : OpenPartialHomeomorph (ℝ × Sheets ι M) R.toPiece) (X : TwistedSpace)
      (i : OpenPartialHomeomorph O.toPiece X) (k : OpenPartialHomeomorph R.toPiece X),
      R.IsTube (sheetsFrame (fun _ => 1) f) (fun y => A (Sheets.proj y))
        (fun y => c (Sheets.proj y)) (fun s y => χ (Sheets.index y, s) (Sheets.proj y)) τ j ∧
      O.IsUnion R X i k 1 := by
  have hN : Nonempty N := ⟨χ (Classical.arbitrary _) (Classical.arbitrary _)⟩
  have hp : ContMDiff J J ∞ (Sheets.proj : Sheets ι M → M) :=
    Sheets.isLocalDiffeomorph_proj.contMDiff
  have h1 (s : ℤˣ) : IsFrameEmbedding J J (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • sheetsFrame (fun _ => 1) f i y) (fun i y => -e₀ i y)
      fun y : Sheets ι M => χ (Sheets.index y, s) (Sheets.proj y) := by
    refine .of_comp (ι := ι) (g := fun _ i y => -((s : ℤ) : ℝ) • f i y) (χ := Sheets.mk)
      (ψ := fun a => χ (a, s)) (fun a => ?_) (fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩)
      (fun a => ?_) (fun p p' hp => ?_) fun _ _ => rfl
    · have h2 := isFrameEmbedding_sheetsMk_one (ι := ι) (f := f) (J := J) a
      exact ⟨h2.isLocalDiffeomorph, h2.injective, h2.map_smul, fun i y =>
        (map_smul _ _ _).trans (congrArg _ (h2.mfderiv_eq i y))⟩
    · have h2 := hχ (a, s)
      exact ⟨h2.isLocalDiffeomorph, h2.injective, h2.map_smul, fun i y => by
        rw [neg_smul]
        exact (map_neg _ _).trans (congrArg _ (h2.mfderiv_eq i y))⟩
    · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hχb.1 (a₁ := ((p.1, s), p.2)) (a₂ := ((p'.1, s), p'.2)) hp)
      exact Prod.ext (Prod.ext_iff.1 h2).1 h3
  have h2 : Bijective fun p : ℤˣ × Sheets ι M =>
      χ (Sheets.index p.2, p.1) (Sheets.proj p.2) := by
    refine ⟨fun p p' hp => ?_, fun y => ?_⟩
    · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hχb.1 (a₁ := ((Sheets.index p.2, p.1), Sheets.proj p.2))
        (a₂ := ((Sheets.index p'.2, p'.1), Sheets.proj p'.2)) hp)
      exact Prod.ext (Prod.ext_iff.1 h2).2 (Sigma.ext (Prod.ext_iff.1 h2).1 (heq_of_eq h3))
    · obtain ⟨⟨⟨a, s⟩, y⟩, rfl⟩ := hχb.2 y
      exact ⟨(s, Sheets.mk a y), rfl⟩
  obtain ⟨R, τ, j, hR⟩ := exists_isTube (A := fun y : Sheets ι M => A (Sheets.proj y))
    (c := fun y => c (Sheets.proj y)) (B := fun y => -B₀ y) (b := b₀) hE
    (isLocalFrameOn_sheetsFrame hf) (isTwist_sheetsFrame ht) (fun i k => (hA i k).comp hp)
    (fun y => hA' _) (fun g y => hAg g _) (hc.comp hp) (fun y => hc' _) (fun g y => hcg g _) h1 h2
    (fun s y => by rw [hB, neg_smul]) fun s y => hb _ _
  obtain ⟨X, i, k, h⟩ := O.exists_isUnion R le_rfl
  exact ⟨R, τ, j, X, i, k, hR, h⟩

/-- **The tubes are necks** of the new space.  The map `Φ` gives the coordinates of a neck. -/
theorem TwistedHalf.IsUnion.exists_necks (hE : Module.finrank ℝ E' = 3)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist)
    (hA : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y)
    (h : O.IsUnion R X i k 1) (hR : R.IsTube (sheetsFrame (fun _ => 1) f)
      (fun y => A (Sheets.proj y)) (fun y => c (Sheets.proj y)) φ τ j) (hΦ : Surjective Φ)
    (hΦA : ∀ ⦃R : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : R → ℝ⦄
      ⦃k : OpenPartialHomeomorph (ℝ × M) R⦄, IsProductPart (Fin 2 → ℤˣ) f R.frame univ τ A k →
        Piece.IsPart (fun x => Φ (k.symm x)) ∧
          Piece.CarriesField (fun x => Φ (k.symm x)) (fun x => c (k.symm x).2) u) :
    ∃ e : ι → P → X.toPiece, (∀ a, Piece.IsPart (e a) ∧ Piece.CarriesField (e a) u X.complexField) ∧
      Pairwise (Disjoint on fun a => range (e a)) ∧
      ∀ a t y, e a (Φ (t, y)) = k (j (tubeTime t, Sheets.mk a y)) := by
  obtain ⟨R₀, τ₀, w, h₀⟩ := TwistedHalf.exists_isLine hE hf ht hA hA' hAg hc hc' hcg
  have hw : R₀.IsTube f A c Sheets.mk τ₀ w := ⟨h₀.isProductPart, h₀.card_eq, h₀.neckTime_eq,
    fun s t y _ => h₀.neck_mk s t y, h₀.complexField_eq⟩
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hθ4 (t : ℝ) : |tubeTime t| < 2 * 1 + 2 := (abs_tubeTime_lt t).trans_eq (by norm_num)
  have hk (t : ℝ) (y) : j (tubeTime t, y) ∈ k.source := by
    rw [hσ.right.mem_source_iff, hR.neckTime_coord, lineEndTime_lt_iff (by norm_num)]
    exact hθ4 t
  have hθ (t : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ tubeTime t := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall contDiff_tubeTime.contMDiff) ?_
    rw [mfderiv_eq_fderiv,
      (contDiff_tubeTime.differentiable (by simp) t).hasDerivAt.hasFDerivAt.fderiv]
    exact mulRight_bijective₀ _ (deriv_tubeTime_pos t).ne'
  let E (a : ι) (x : R₀.toPiece) : X.toPiece :=
    k (j (tubeTime (w.symm x).1, Sheets.mk a (w.symm x).2))
  have hEw (a t y) : E a (w (t, y)) = k (j (tubeTime t, Sheets.mk a y)) := by
    simp only [E, hw.symm_coord]
    rfl
  have hm (a : ι) (x : R₀.toPiece) :
      ∃ P, P.PosDef ∧ HasFrameMatrixAt R₀.toPiece.frame X.toPiece.frame (E a) P x := by
    obtain ⟨t, y, rfl⟩ := hw.coord_surjective x
    have h1 := hR.isProductPart.hasFrameMatrixAt (p := (tubeTime t, Sheets.mk a y)) (mem_univ _)
    have h2 := Piece.hasFrameMatrixAt_of_identification (L := R.toPiece) (X := X.toPiece)
      hσ.right.identification (hk t (Sheets.mk a y))
    have h3 := h2.comp h1
    rw [mul_one] at h3
    exact IsTube.exists_hasFrameMatrixAt (A := fun y => A (Sheets.proj y)) (π := Sheets.mk a) hw
      (isFrameEmbedding_sheetsMk_one a) h3 (hθ t) (deriv_tubeTime_pos t)
  have hEp (a : ι) : Piece.IsPart (E a) :=
    { injective := fun x x' hx => by
        obtain ⟨t, y, rfl⟩ := hw.coord_surjective x
        obtain ⟨t', y', rfl⟩ := hw.coord_surjective x'
        rw [hEw, hEw] at hx
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.eq_of_coord_eq hR (hθ4 t) (hθ4 t') hx)
        rw [strictMono_tubeTime.injective h1, show y = y' from congrArg Sheets.proj h2]
      contMDiff := fun x => (hm a x).choose_spec.2.isLocalDiffeomorphAt.contMDiffAt
      map_smul := fun g x => by
        obtain ⟨t, y, rfl⟩ := hw.coord_surjective x
        rw [← hw.isProductPart.smul g t y (mem_univ _), hEw, hEw]
        exact (congrArg k (hR.isProductPart.smul g (tubeTime t) (Sheets.mk a y)
          (mem_univ _))).trans (hσ.right.map_smul g _ (hσ.right.mem_source_iff.1 (hk t _)))
      exists_matrix := fun x => by
        obtain ⟨P, hP, hP'⟩ := hm a x
        exact ⟨P, hP.det_pos, hP'.mfderiv_eq⟩ }
  have hEc (a : ι) : Piece.CarriesField (E a) (fun x => c (w.symm x).2) X.complexField := by
    refine (hEp a).carriesField_of_segment (fun x => ?_) fun x => ?_
    · obtain ⟨P, hP, hP'⟩ := hm a x
      refine ⟨P, fun t ht => ?_, hP'.mfderiv_eq⟩
      rcases ht.1.eq_or_lt with rfl | h0
      · simp
      · exact ((hP.smul h0).posSemidef_add
          (Matrix.PosSemidef.one.smul (sub_nonneg.2 ht.2))).det_pos.ne'
    · obtain ⟨t, y, rfl⟩ := hw.coord_surjective x
      rw [hEw, hw.symm_coord, h.complexField_right _ (hk t _), hR.complexField_eq]
      rfl
  -- the coordinates of the neck
  obtain ⟨hG, hGc⟩ := hΦA h₀.isProductPart
  obtain ⟨G, hG', hGl, hGr⟩ := hG.exists_symm fun p => by
    obtain ⟨q, rfl⟩ := hΦ p
    exact ⟨w q, congrArg Φ (hw.symm_coord q)⟩
  have hGΦ (p) : G (Φ p) = w p := by
    simpa only [hw.symm_coord] using hGl (w p)
  have he (a t y) : (E a ∘ G) (Φ (t, y)) = k (j (tubeTime t, Sheets.mk a y)) := by
    rw [comp_apply, hGΦ, hEw]
  refine ⟨fun a => E a ∘ G, fun a => ⟨(hEp a).comp hG',
    (hEc a).comp (hGc.symm hG hG' hGl hGr) (hEp a) hG'⟩, fun a a' haa' => ?_, he⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨p', hp⟩
  obtain ⟨⟨t, y⟩, rfl⟩ := hΦ p
  obtain ⟨⟨t', y'⟩, rfl⟩ := hΦ p'
  dsimp only at hp
  rw [he, he] at hp
  exact haa' (congrArg (fun p : ℝ × Sheets ι M => Sheets.index p.2)
     (h.eq_of_coord_eq hR (hθ4 t') (hθ4 t) hp)).symm

end Necks

end FurtherProofs.PropertyP
