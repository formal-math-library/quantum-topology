/-
Sweeps which begin at a slice without flat connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Lines
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PlaneNumbers

/-!
# Sweeps which begin at a slice without flat connections

The part between two walls is cut along two walls which follow each other, and there are no flat
connections on the second one.  Then there are no solutions near a long neck at this wall.  So a
sweep which begins there has the same numbers of solutions as one which begins at the first wall.

## Main results

* `FurtherProofs.Orbifold.Family.HasDimensionsAlong.of_isEmpty`: slices without flat connections.
* `FurtherProofs.Orbifold.Passage.exists_sub_eq_of_isEmpty`: **sweeps which begin there**.
-/

open scoped Manifold ContDiff
open Set Manifold Filter Module
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube (faceTime)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism QuaternionBundle.Ends

/-- The positive part of a number, made smooth. -/
private def ramp (s : ℝ) : ℝ := s * Real.smoothTransition s

private theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  contDiff_id.mul Real.smoothTransition.contDiff

private theorem ramp_of_nonpos {s : ℝ} (h : s ≤ 0) : ramp s = 0 := by
  rw [ramp, Real.smoothTransition.zero_of_nonpos h, mul_zero]

private theorem ramp_of_one_le {s : ℝ} (h : 1 ≤ s) : ramp s = s := by
  rw [ramp, Real.smoothTransition.one_of_one_le h, mul_one]

private theorem ramp_nonneg (s : ℝ) : 0 ≤ ramp s := by
  rcases le_total s 0 with h | h
  exacts [(ramp_of_nonpos h).ge, mul_nonneg h (Real.smoothTransition.nonneg s)]

private theorem ramp_le {s : ℝ} (h : 0 ≤ s) : ramp s ≤ s :=
  mul_le_of_le_one_right h (Real.smoothTransition.le_one s)

private theorem sub_one_le_ramp (s : ℝ) : s - 1 ≤ ramp s := by
  rcases le_total 1 s with h | h
  · rw [ramp_of_one_le h]
    linarith
  · linarith [ramp_nonneg s]

/-- The coordinates for data which are joined at the first wall. -/
private def side₁ : ((Unit × ℝ) × ℝ) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun q := (q.2, -q.1.2)
      invFun l := (((), -l.2), l.1)
      map_add' _ _ := Prod.ext rfl (neg_add _ _)
      map_smul' _ _ := Prod.ext rfl (mul_neg _ _).symm
      left_inv _ := Prod.ext (Prod.ext rfl (neg_neg _)) rfl
      right_inv _ := Prod.ext rfl (neg_neg _) }

/-- The coordinates for data which are joined at the wall without flat connections. -/
private def side₂ : ((ℝ × Unit) × ℝ) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun q := (q.1.1, -q.2)
      invFun l := ((l.1, ()), -l.2)
      map_add' _ _ := Prod.ext rfl (neg_add _ _)
      map_smul' _ _ := Prod.ext rfl (mul_neg _ _).symm
      left_inv _ := Prod.ext rfl (neg_neg _)
      right_inv _ := Prod.ext rfl (neg_neg _) }

/-- The coordinates for data which are joined at the last wall. -/
private def side₃ : ((Unit × ℝ) × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.uniqueProd ℝ ℝ Unit).prodCongr (.refl ℝ ℝ)

/-- The coordinates for both sweeps. -/
private def constant (b : Bool) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv <| b.rec
    { toFun q := (-q.2, -q.1)
      invFun l := (-l.2, -l.1)
      map_add' _ _ := Prod.ext (neg_add _ _) (neg_add _ _)
      map_smul' _ _ := Prod.ext (mul_neg _ _).symm (mul_neg _ _).symm
      left_inv _ := Prod.ext (neg_neg _) (neg_neg _)
      right_inv _ := Prod.ext (neg_neg _) (neg_neg _) }
    { toFun q := (q.1 + q.2, q.2)
      invFun l := (l.1 - l.2, l.2)
      map_add' _ _ := Prod.ext (add_add_add_comm _ _ _ _) rfl
      map_smul' _ _ := Prod.ext (mul_add _ _ _).symm rfl
      left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv _ := Prod.ext (sub_add_cancel _ _) rfl }

/-- The distances of both sweeps from infinity. -/
private def shift (b : Bool) (s : ℝ) : ℝ := cond b (ramp (-s)) 0

private theorem contDiff_shift (b : Bool) : ContDiff ℝ ∞ (shift b) := by
  cases b
  exacts [contDiff_const, contDiff_ramp.comp contDiff_neg]

private theorem faceTime_true (l : ℝ × ℝ) :
    faceTime (constant true) (shift true) l = l.2 - ramp (l.2 - l.1) :=
  congrArg (fun s => l.2 - ramp s) (neg_sub _ _)

private theorem faceTime_false (l : ℝ × ℝ) : faceTime (constant false) (shift false) l = -l.1 :=
  sub_zero _

private theorem faceTime_side₁ (l : ℝ × ℝ) :
    faceTime side₁ (fun q => ramp (-q.2)) l = l.1 - ramp l.2 :=
  congrArg (fun s => l.1 - ramp s) (neg_neg _)

private theorem faceTime_side₂ (l : ℝ × ℝ) : faceTime side₂ 0 l = -l.2 := sub_zero _

private theorem faceTime_side₃ (l : ℝ × ℝ) :
    faceTime side₃ (fun q => ramp q.2) l = l.2 - ramp l.1 := rfl

private theorem det_constant (b : Bool) :
    LinearMap.det (constant b : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = cond b 1 (-1) := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  cases b <;> simp [LinearMap.toMatrix_apply, constant]

private theorem not_sameRay_constant (b : Bool) :
    ¬SameRay ℝ (constant b (0, 1)) (constant (!b) (0, 1)) := fun h => by
  have h1 : (constant (!b) (0, 1)).1 = -(constant b (0, 1)).1 := by cases b <;> simp [constant]
  have h2 := h.map (LinearMap.fst ℝ ℝ ℝ)
  rw [LinearMap.fst_apply, LinearMap.fst_apply, h1] at h2
  have h3 := eq_zero_of_sameRay_self_neg h2
  cases b <;> simp [constant] at h3

/-- The five sides of the plane. -/
private def time : Bool ⊕ Option Bool → ℝ × ℝ → ℝ := Sum.elim
  (fun b => faceTime (constant b) (shift b)) fun
    | some true => faceTime side₁ fun q => ramp (-q.2)
    | none => faceTime side₂ 0
    | some false => faceTime side₃ fun q => ramp q.2

private theorem cocompact_le_time : cocompact (ℝ × ℝ) ≤ ⨆ b, comap (time b) atTop := by
  intro s hs
  rw [mem_iSup] at hs
  choose t ht hts using hs
  choose a ha using fun b => mem_atTop_sets.1 (ht b)
  obtain ⟨c, hc⟩ := (Set.finite_range a).bddAbove
  have hc' (b) (l) (h : max c 0 ≤ time b l) : l ∈ s :=
    hts b (ha b _ ((hc (mem_range_self b)).trans ((le_max_left c 0).trans h)))
  refine mem_of_superset ((isCompact_Icc (a := ((-max c 0, -max c 0) : ℝ × ℝ))
    (b := (2 * max c 0, 2 * max c 0))).compl_mem_cocompact) fun l hl => ?_
  by_contra hls
  have h1 (b) : time b l < max c 0 := lt_of_not_ge fun h => hls (hc' b l h)
  have h2 := (faceTime_true l).symm.trans_lt (h1 (.inl true))
  have h3 := (faceTime_false l).symm.trans_lt (h1 (.inl false))
  have h4 := (faceTime_side₁ l).symm.trans_lt (h1 (.inr (some true)))
  have h5 := (faceTime_side₂ l).symm.trans_lt (h1 (.inr none))
  have h6 := (faceTime_side₃ l).symm.trans_lt (h1 (.inr (some false)))
  have h0 := le_max_right c 0
  refine hl ⟨⟨by linarith, by linarith⟩, ?_⟩
  have h7 : l.1 ≤ 2 * max c 0 ∧ l.2 ≤ 2 * max c 0 := by
    rcases le_total l.1 l.2 with h | h
    · have h7 := ramp_le (sub_nonneg.2 h)
      have h8 : ramp l.1 ≤ max c 0 := by
        rcases le_total l.1 0 with h' | h'
        · rw [ramp_of_nonpos h']
          exact h0
        · linarith [ramp_le h']
      constructor <;> linarith
    · rw [ramp_of_nonpos (sub_nonpos.2 h)] at h2
      have h8 : ramp l.2 ≤ max c 0 := by
        rcases le_total l.2 0 with h' | h'
        · rw [ramp_of_nonpos h']
          exact h0
        · linarith [ramp_le h']
      constructor <;> linarith
  exact h7

section Empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {ℱ : Filter Λ} {n : ℤ}

/-- **Slices without flat connections**: there are no solutions, so they have all dimensions. -/
theorem Family.HasDimensionsAlong.of_isEmpty (h : P.HasDimensionsAlong W ℱ n) {k : κ}
    [IsEmpty (N k).CriticalClass] (n' : ℤ) : P.HasDimensionsAlong W ℱ n' := fun _ l _ hz =>
  ⟨(h l hz).exists_energy_le, (h l hz).eventually_innerPart_le, fun {_ _ u} => isEmptyElim (u k)⟩

end Empty

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c : ℝ} {S : Slab r} {N N' : FloerSlice}
  {w : Wall F N.datum r} {w' : Wall F N'.datum r} {p : Passage w w'}
  {κ₁ κ₂ κ₃ κ₁₂ κ₂₃ κ₄ κ₅ : Type} [Finite κ₁] [Finite κ₂] [Finite κ₃] [Finite κ₁₂] [Finite κ₂₃]
  [Finite κ₄] [Finite κ₅]
  {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)} {N₃ : κ₃ → SliceDatum (𝓡 3)}
  {N₁₂ : κ₁₂ → SliceDatum (𝓡 3)} {N₂₃ : κ₂₃ → SliceDatum (𝓡 3)} {N₄ : κ₄ → SliceDatum (𝓡 3)}
  {N₅ : κ₅ → SliceDatum (𝓡 3)} {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r}
  {w₃ : ∀ k, Wall F (N₃ k) r} {w₁₂ : ∀ k, Wall F (N₁₂ k) r} {w₂₃ : ∀ k, Wall F (N₂₃ k) r}
  {w₄ : ∀ k, Wall F (N₄ k) r} {w₅ : ∀ k, Wall F (N₅ k) r} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {ε₃ : κ₃ → ℝ}
  {ε₁₂ : κ₁₂ → ℝ} {ε₂₃ : κ₂₃ → ℝ} {ε₄ : κ₄ → ℝ} {ε₅ : κ₅ → ℝ} {X₁ : WallPart w₁ ε₁}
  {X₂ : WallPart w₂ ε₂} {X₃ : WallPart w₃ ε₃} {X₁₂ : WallPart w₁₂ ε₁₂} {X₂₃ : WallPart w₂₃ ε₂₃}
  {X₄ : WallPart w₄ ε₄} {X₅ : WallPart w₅ ε₅} {K K' K'' : SliceDatum (𝓡 3)} {u : Wall F K r}
  {v : Wall F K' r} {v' : Wall F K'' r}
  {η₁ η₂ η₃ η₄ η₅ η₆ η₇ η₈ η₉ η₁₀ : Type} {L₁ : η₁ → SliceDatum (𝓡 3)} {L₂ : η₂ → SliceDatum (𝓡 3)}
  {L₃ : η₃ → SliceDatum (𝓡 3)} {L₄ : η₄ → SliceDatum (𝓡 3)} {L₅ : η₅ → SliceDatum (𝓡 3)}
  {L₆ : η₆ → SliceDatum (𝓡 3)} {L₇ : η₇ → SliceDatum (𝓡 3)} {L₈ : η₈ → SliceDatum (𝓡 3)}
  {L₉ : η₉ → SliceDatum (𝓡 3)} {L₁₀ : η₁₀ → SliceDatum (𝓡 3)}
  {δ₁ : η₁ → ℝ} {δ₂ : η₂ → ℝ} {δ₃ : η₃ → ℝ} {δ₄ : η₄ → ℝ} {δ₅ : η₅ → ℝ} {δ₆ : η₆ → ℝ} {δ₇ : η₇ → ℝ}
  {δ₈ : η₈ → ℝ} {δ₉ : η₉ → ℝ} {δ₁₀ : η₁₀ → ℝ} {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ e₁ e₂ e₃}
  {V : Family X₁.bundle Unit} {V₀ : Family X₁₂.bundle Unit} {V' : Family X₄.bundle Unit}
  {P P' : Family p.bundle ℝ}

/-- **Sweeps which begin at a slice without flat connections.**  The wall `v` of this slice lies
after the wall `u`.  Then a sweep which begins at `v` has the same numbers of solutions as one which
begins at `u`, with any data before `u`. -/
theorem Passage.exists_sub_eq_of_isEmpty (A : p.toWallPart.Neck X₁₂ X₃ v L₁ L₂ δ₁ δ₂ a₁ a₂ a₃)
    (B : X₁₂.Neck X₁ X₂ u L₃ L₄ δ₃ δ₄ b₁ b₂ b₃)
    (C : p.toWallPart.Neck X₁ X₂₃ u L₅ L₆ δ₅ δ₆ c₁ c₂ c₃)
    (D : X₂₃.Neck X₂ X₃ v L₇ L₈ δ₇ δ₈ d₁ d₂ d₃)
    (n : p.toWallPart.Neck X₄ X₅ v' L₉ L₁₀ δ₉ δ₁₀ e₁ e₂ e₃)
    (huv : u.AreApart v 1 1) [hv : IsEmpty K'.CriticalClass]
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hK : K.IsMorse) (hK' : K'.IsMorse)
    (hK'' : K''.IsMorse) (hN₂ : ∀ k, (N₂ k).IsMorse) (hN₃ : ∀ k, (N₃ k).IsMorse)
    (hN₁₂ : ∀ k, (N₁₂ k).IsMorse) (hN₂₃ : ∀ k, (N₂₃ k).IsMorse) (hN₅ : ∀ k, (N₅ k).IsMorse)
    (h𝓣₂ : ∀ k, ∃ 𝓣 : Set (SliceTerm (N₂ k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (h𝓣₁₂ : ∀ k, ∃ 𝓣 : Set (SliceTerm (N₁₂ k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (h𝓣₂₃ : ∀ k, ∃ 𝓣 : Set (SliceTerm (N₂₃ k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (h𝓣₅ : ∀ k, ∃ 𝓣 : Set (SliceTerm (N₅ k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (hc : 4 ≤ c) (hr : c + 9 ≤ r) (hS : c + 7 ≤ S.lower) (hS' : S.upper + (c + 7) ≤ 2 * r)
    (hV : X₁.IsComplete V c) (hVd : V.HasDimensionsAlong X₁.ends ⊤ 1) (hV₀ : X₁₂.IsComplete V₀ c)
    (hV' : X₄.IsComplete V' c) (hVd' : V'.HasDimensionsAlong X₄.ends ⊤ 1)
    (h : WallPart.IsSweep C n S V V' P c) (h' : WallPart.IsSweep A n S V₀ V' P' c) :
    ∃ m : N.Generator → N'.Generator → ℤ, ∀ x y,
      p.signs.number h.isAlmostComplete.isIn.toIsOver univ (limits (fun _ => x) fun _ => y) -
        p.signs.number h'.isAlmostComplete.isIn.toIsOver univ (limits (fun _ => x) fun _ => y) =
          ∑ s, N.differential x s * m s y - ∑ s, m x s * N'.differential s y := by
  have hN : ∀ k, (slice (fun _ : Unit => N) (fun _ : Unit => N') k).IsMorse :=
    Sum.rec (fun _ => N.isMorse) fun _ => N'.isMorse
  have h₃ : IsEmpty (N₃ (d₃ (.inl ()))).CriticalClass :=
    D.isReindexed_rightEnds.slice_eq (.inl ()) ▸ hv
  have h₁₂ : IsEmpty (N₁₂ (a₂ (.inl ()))).CriticalClass :=
    A.isReindexed_leftEnds.slice_eq (.inl ()) ▸ hv
  -- the data on the smaller parts
  obtain ⟨Q, hQ, hPQ⟩ := h.exists_joins
  obtain ⟨Q₀, hQ₀, hPQ₀⟩ := h'.exists_joins
  obtain ⟨B₁, hB₁, hPB₁⟩ := h.exists_joins_neg
  obtain ⟨B₀, hB₀, hPB₀⟩ := h'.exists_joins_neg
  replace hQ₀ : X₃.IsComplete Q₀ c := ⟨hQ₀.isIn, hQ₀.isCylindricalAfter,
    fun x => isEmptyElim (x (d₃ (.inl ()))), hQ₀.isAlmostComplete.hasDimensionsAlong⟩
  obtain ⟨V₂, hV₂, -⟩ := WallPart.exists_isComplete_of_hasFace (X := X₂) (Λ := Unit) (β := Empty)
    hN₂ h𝓣₂ le_rfl (f := fun b => b.elim) (p := fun b => b.elim) (fun b => b.elim)
    (by rw [cocompact_eq_bot]; exact bot_le) fun b => b.elim
  replace hV₂ := hV₂.mono (show 2 + 2 ≤ c by linarith)
  have : Unique (Unit × Unit) := ⟨⟨((), ())⟩, fun _ => rfl⟩
  obtain ⟨Z, hZ, hDZ, a, hZQ⟩ := D.exists_isComplete_line (S := S) hM hK' hN₂₃ h𝓣₂₃ (by linarith)
    (by linarith) (by linarith) (by linarith) hV₂ hQ₀ hQ 0
  obtain ⟨U, hU, hBU, a', hUV⟩ := B.exists_isComplete_line (S := S) hM hK hN₁₂ h𝓣₁₂ (by linarith)
    (by linarith) (by linarith) (by linarith) hV hV₂ hV₀.isAlmostComplete 0
  obtain ⟨G, hG, ⟨b, hGB₁⟩, b', hGB₀⟩ := WallPart.exists_isComplete_line hM hN₅ h𝓣₅ (by linarith)
    hB₁ hB₀
  have hV₁ := hV.mono (show c ≤ c + 7 by linarith)
  have hV₁' := hV'.mono (show c ≤ c + 7 by linarith)
  have hQ₁ := hQ₀.mono (show c ≤ c + 7 by linarith)
  have hG₁ := hG.mono (show c + 2 ≤ c + 7 by linarith)
  -- a family over the plane which is given near its five sides
  let q : Bool ⊕ Option Bool → Family p.bundle (ℝ × ℝ) → Prop := Sum.elim
    (fun b R => ∃ a, ∀ l, a ≤ faceTime (constant b) (shift b) l →
      R.CoincidesAt l (cond b P P') ((constant b).symm l).1) fun
    | some true => fun R => C.IsJoinedAlong S R V Z side₁ fun q => ramp (-q.2)
    | none => fun R => A.IsJoinedAlong S R U Q₀ side₂ 0
    | some false => fun R => n.IsJoinedAlong S R V' G side₃ fun q => ramp q.2
  have hP (b : Bool) : p.toWallPart.IsAlmostComplete (cond b P P') c := by
    cases b
    exacts [h'.isAlmostComplete, h.isAlmostComplete]
  have h1 (b) : p.HasFace (c + 7 + 5) (time b) (q b) := by
    rcases b with b | _ | _ | _
    · exact ((hP b).mono (by linarith)).hasFace hM hN (constant b) (contDiff_shift b)
    · exact A.hasFace hM hK' hN (by linarith) (by linarith) hS hS' hU hQ₁ side₂ contDiff_const
    · exact n.hasFace hM hK'' hN (by linarith) (by linarith) hS hS' hV₁' hG₁ side₃
        (contDiff_ramp.comp contDiff_snd)
    · exact C.hasFace hM hK hN (by linarith) (by linarith) hS hS' hV₁ hZ side₁
        (contDiff_ramp.comp contDiff_snd.neg)
  -- the corners
  let good (b b' : Bool ⊕ Option Bool) : Prop := ∀ R R', q b R → q b' R' →
    ∃ a, ∀ l, a ≤ time b l → a ≤ time b' l → R.CoincidesAt l R' l
  have hs {b b'} (h : good b b') : good b' b := fun R R' hR hR' =>
    (h R' R hR' hR).imp fun a ha l hl hl' => (ha l hl' hl).symm
  have hd {b b'} (h : ∀ l, 2 ≤ time b l → 2 ≤ time b' l → False) : good b b' :=
    fun _ _ _ _ => ⟨2, fun l hl hl' => (h l hl hl').elim⟩
  have d1 : good (.inl true) (.inl false) := hd fun l h h' => by
    linarith [h.trans_eq (faceTime_true l), h'.trans_eq (faceTime_false l),
      sub_one_le_ramp (l.2 - l.1)]
  have d2 : good (.inl true) (.inr none) := hd fun l h h' => by
    linarith [h.trans_eq (faceTime_true l), h'.trans_eq (faceTime_side₂ l),
      ramp_nonneg (l.2 - l.1)]
  have d3 : good (.inr (some true)) (.inl false) := hd fun l h h' => by
    linarith [h.trans_eq (faceTime_side₁ l), h'.trans_eq (faceTime_false l), ramp_nonneg l.2]
  have d4 : good (.inr (some true)) (.inr (some false)) := hd fun l h h' => by
    linarith [h.trans_eq (faceTime_side₁ l), h'.trans_eq (faceTime_side₃ l), sub_one_le_ramp l.1,
      sub_one_le_ramp l.2]
  have d5 : good (.inr none) (.inr (some false)) := hd fun l h h' => by
    linarith [h.trans_eq (faceTime_side₂ l), h'.trans_eq (faceTime_side₃ l), ramp_nonneg l.1]
  have c1 : good (.inr (some true)) (.inl true) := fun R R' hR hR' =>
    WallPart.Neck.exists_coincidesAt_constant hR hR' (s := id) hPQ ⟨max 1 (-a), fun l hl => by
      replace hl := max_le_iff.1 (hl.trans_eq (faceTime_true l))
      have h2 := ramp_nonneg (l.2 - l.1)
      exact ⟨(faceTime_side₁ l).trans (congrArg (l.1 - ·) (ramp_of_one_le (by linarith))),
        hZQ (-l.2) (by linarith)⟩⟩
  have c2 : good (.inr none) (.inl false) := fun R R' hR hR' =>
    WallPart.Neck.exists_coincidesAt_joined hR hR' (s := id) hPQ₀ ⟨-a', fun l hl =>
      ⟨faceTime_side₂ l, hUV l.1 (neg_le_neg_iff.1 (hl.trans_eq (faceTime_false l))), rfl,
        fun _ _ => rfl⟩⟩
  have c3 : good (.inr (some false)) (.inl false) := fun R R' hR hR' =>
    WallPart.Neck.exists_coincidesAt_constant hR hR' (s := Neg.neg) hPB₀
      ⟨max 0 (-b'), fun l hl => by
        replace hl := max_le_iff.1 (hl.trans_eq (faceTime_false l))
        exact ⟨congrArg Neg.neg ((faceTime_side₃ l).trans ((congrArg (l.2 - ·)
          (ramp_of_nonpos (by linarith))).trans (sub_zero _))), hGB₀ l.1 (by linarith)⟩⟩
  have c4 : good (.inr (some false)) (.inl true) := fun R R' hR hR' =>
    WallPart.Neck.exists_coincidesAt_constant hR hR' (s := Neg.neg) hPB₁
      ⟨max 2 (b + 1), fun l hl => by
        replace hl := max_le_iff.1 (hl.trans_eq (faceTime_true l))
        have h2 := sub_one_le_ramp (l.2 - l.1)
        exact ⟨(congrArg Neg.neg ((faceTime_side₃ l).trans (congrArg (l.2 - ·)
          (ramp_of_one_le (by linarith))))).trans (neg_sub _ _), hGB₁ l.1 (by linarith)⟩⟩
  have c5 : good (.inr (some true)) (.inr none) := fun R R' hR hR' =>
    WallPart.Neck.exists_coincidesAt_of_row huv hR hDZ hR' hBU (c := c) (by linarith) (by linarith)
      hV₂.isCylindricalAfter (a := 0) fun l hl hl' => by
        have h2 : l.2 ≤ 0 := neg_nonneg.1 (hl'.trans_eq (faceTime_side₂ l))
        have h3 := (faceTime_side₁ l).trans ((congrArg (l.1 - ·) (ramp_of_nonpos h2)).trans
          (sub_zero _))
        exact ⟨(), (faceTime_side₂ l).symm.trans (add_zero _).symm, h3.symm.trans (add_zero _).symm⟩
  have h2 : ∀ b b', b ≠ b' → good b b' := by
    rintro ((_ | _) | _ | _ | _) ((_ | _) | _ | _ | _) hb
    exacts [(hb rfl).elim, hs d1, hs c2, hs c3, hs d3, d1, (hb rfl).elim, d2, hs c4, hs c1, c2,
      hs d2, (hb rfl).elim, d5, hs c5, c3, c4, hs d5, (hb rfl).elim, hs d4, d3, c1, c5, d4,
      (hb rfl).elim]
  obtain ⟨R, hR, hR'⟩ := WallPart.exists_isComplete_of_hasFace hN
    (Sum.rec (fun _ => N.exists_detects) fun _ => N'.exists_detects) (by linarith) h1
    cocompact_le_time fun b b' R R' hb => h2 b b' hb R R'
  -- there are no solutions of dimension one near the three necks
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) X₁₂.part
  have h3 (i : Option Bool) : R.HasDimensionsAlong p.ends (comap (time (.inr i)) atTop) 2 := by
    rcases i with _ | _ | _
    · exact WallPart.Neck.IsJoinedAlong.hasDimensionsAlong_comap (hR' (.inr none)) hM hK' hN hN₃
        (by linarith) (by linarith) hS hS' contDiff_const hR.isIn.toIsOver hU
        ((hU.isComplete.hasDimensionsAlong_top (hM.hasIndexStep.openPart _) hN₁₂
          hU.isIn.toIsCylindrical X₁₂.exists_time_pos).of_isEmpty (k := a₂ (.inl ())) 1) hQ₁
    · exact WallPart.Neck.IsJoinedAlong.hasDimensionsAlong_comap (hR' (.inr (some false))) hM hK''
        hN hN₅ (by linarith) (by linarith) hS hS' (contDiff_ramp.comp contDiff_snd) hR.isIn.toIsOver
        hV₁' hVd' hG₁
    · exact WallPart.Neck.IsJoinedAlong.hasDimensionsAlong_comap (hR' (.inr (some true))) hM hK
        hN hN₂₃ (by linarith) (by linarith) hS hS' (contDiff_ramp.comp contDiff_snd.neg)
        hR.isIn.toIsOver hV₁ hVd hZ
  exact exists_sub_eq_of_isComplete hM (by linarith) hR hP (e := constant) (g := shift)
    (by simp [det_constant]) (by simp [det_constant]) not_sameRay_constant contDiff_shift
    (fun b => hR' (.inl b)) (.iSup h3) (cocompact_le_time.trans iSup_sum.le)

end FurtherProofs.Orbifold
