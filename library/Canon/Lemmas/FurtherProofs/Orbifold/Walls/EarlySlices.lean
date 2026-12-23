/-
The terms of the families of a cube on early ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TimeTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.WallSlices

/-!
# The terms of a cube on early ends

Near the walls the terms of the families of a cube only depend on the slices, and there they are
slice terms, which change with the place.  So they are slice terms on early ends, too.

## Main results

* `FurtherProofs.Orbifold.TermSpace.exists_toFun_eq_value`: the elements of a space of
  perturbations of a slice are slice terms.
* `FurtherProofs.Orbifold.Passage.HasCubeTerms.exists_sliceTerm`: the terms near a wall.
* `FurtherProofs.Orbifold.Passage.HasCubeTerms.hasSliceTerms`: the terms on early ends.
-/

open scoped Manifold NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube

/-- **The elements of a space of perturbations** of a slice are slice terms of bounded size. -/
theorem TermSpace.exists_toFun_eq_value {N : SliceDatum (𝓡 3)} (V : TermSpace N) (C : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ (a : ℝ) (x : SumSpace), ‖a‖₊ ≤ C → ‖x‖₊ ≤ C → ∃ S : SliceTerm N.bundle,
      S.majorant.bound ≤ D ∧ ∀ B, N.bundle.IsConnection B → ∀ y, S.toFun B y = V.value a x B y := by
  obtain ⟨D, hD⟩ := V.exists_hasSum C
  refine ⟨(1 + C) * N.term.majorant.bound + D, fun a x ha hx => ?_⟩
  obtain ⟨S, hS, h⟩ := hD x hx
  exact ⟨a • N.term + S, add_le_add (mul_le_mul_left (add_le_add_right ha 1) _) hS, fun B hB y =>
    congrArg (a • N.term.toFun B y + ·) (h B hB y).tsum_eq.symm⟩

variable {n m : ℕ} {R R' : ℝ} {d : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n}

/-- The factors of the perturbations of the links are continuous in the place. -/
private theorem continuous_vertexOnset (v s u : Fin n → Fin 2) (τ : Fin n → ℝ) (c : ℝ) :
    Continuous fun q : ℝ => vertexOnset R v s u τ (c + q) (c - q) := by
  have h (A : Finset (Fin n)) (τ : Fin n → ℝ) : Continuous (onset A τ) :=
    (contDiff_onset (A := A)).continuous.comp (f := fun t : ℝ => (τ, t))
      (continuous_const.prodMk continuous_id)
  exact continuous_const.mul (((h _ _).comp (continuous_const.add continuous_id)).mul
    ((h _ _).comp (continuous_const.sub continuous_id)))

/-- The perturbations of pairs are continuous in the place. -/
private theorem continuous_pairSum (hd : ∀ s r, r < s → (d s r).IsFor R' s r)
    (v s u : Fin n → Fin 2) (τ : Fin n → ℝ) (c : ℝ) :
    Continuous fun q : ℝ => pairSum d R v s u τ (c + q) (c - q) := by
  refine continuous_finsetSum _ fun r _ => Continuous.fun_const_smul ?_ _
  unfold pairPath
  split_ifs with h1 h2
  · exact ((hd s r h1).contDiff_before.continuous.comp
      (continuous_const.sub continuous_id)).fun_const_smul _
  · exact ((hd r s h2).contDiff_after.continuous.comp
      (continuous_const.add continuous_id)).fun_const_smul _
  · exact continuous_const

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {S : (Fin n → Fin (m + 2)) → FloerSlice}
  {B : Set (Fin n → Fin (m + 2))} {K : ∀ v : B, Wall F (S v).datum r} {t : M → ℝ} {g : ℝ × ℝ → ℝ}
  {q : (Fin n → Fin (m + 2)) → M → ℝ} {v u s : B} {l : Times (changes v.1 u.1)}
  {V : ∀ s : B, TermSpace (S s).datum} {p : Passage (K v) (K u)}
  {P : Family p.bundle (Times (changes v.1 u.1))}

/-- **The terms near a wall** are slice terms of bounded size, which change with the place. -/
theorem Passage.HasCubeTerms.exists_sliceTerm (h : IsClockCube t g q K) (hr : 0 < r) (hu : u ≤ s)
    (hv : s ≤ v) (hd : ∀ s r, r < s → (d s r).IsFor R' s r) (hP : p.HasCubeTerms R V d P)
    (hl : cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1)
      (lastPieces l.1) ≠ 0) :
    ∃ C : ℝ≥0, ∀ a, |a| < r + 4 → ∃ Q : SliceTerm (S s).datum.bundle, Q.majorant.bound ≤ C ∧
      ∀ A, p.bundle.IsConnection A → ∀ y (hy : (K s).map (a, y) ∈ p.part),
        P.term l A ⟨(K s).map (a, y), hy⟩ = liftForm (Q.toFun (p.wallSlice s A a) y) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(r + 4)) (b := r + 4)).exists_bound_of_continuousOn
    ((continuous_vertexOnset (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1)
      (r + 33 / 8)).prodMk (continuous_pairSum hd (resolution v.1) (resolution s.1)
        (resolution u.1) (lastPieces l.1) (r + 33 / 8))).continuousOn
  obtain ⟨D, hD⟩ := (V s).exists_toFun_eq_value C.toNNReal
  refine ⟨D, fun a ha => ?_⟩
  have h2 := norm_prod_le_iff.1 (hC a (abs_le.1 ha.le))
  obtain ⟨Q, hQ, hQ'⟩ :=
    hD _ _ (NNReal.le_toNNReal_of_coe_le h2.1) (NNReal.le_toNNReal_of_coe_le h2.2)
  exact ⟨Q, hQ, fun A hA y hy => (hP.term_eq hu hv hl hA hy ha).trans
    (congrArg liftForm (hQ' _ (p.isConnection_wallSlice h hr hu hv hA hy ha) y).symm)⟩

/-- The terms at one of the early ends. -/
private theorem exists_endTerm (h : IsClockCube t g q K) (hr : 0 < r) (hu : u ≤ s) (hv : s ≤ v)
    (hd : ∀ s r, r < s → (d s r).IsFor R' s r) (hP : p.HasCubeTerms R V d P) (hs : s = v ∨ s = u)
    {ε : ℝ} (hε : ε * ε = 1) {j : ℝ × (S s).Space → p.part} (hj : ∀ t y, 0 < t →
      (j (ε * t, y) : M) = (K s).map (ε * endPlace r (t - 15 / 16), y)) :
    ∃ C : ℝ≥0, ∀ t, 1 / 16 < ε * t → ∃ Q : SliceTerm (S s).datum.bundle, Q.majorant.bound ≤ C ∧
      ∀ A, p.bundle.IsConnection A → ∀ y, P.term l A (j (t, y)) =
        liftForm (Q.toFun (fun y => WithLp.toLp 2 fun i => A (j (t, y)) i.succ) y) := by
  obtain ⟨C, hC⟩ := hP.exists_sliceTerm (l := l) h hr hu hv hd <| by
    rcases hs with rfl | rfl <;> simp [cylinderWeight, SingularInstanton.differing]
  refine ⟨C, fun t ht => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = ε * endPlace r (ε * t - 15 / 16) := ⟨_, rfl⟩
  have h1 (y) : (j (t, y) : M) = (K s).map (a, y) := by
    rw [ha, ← hj (ε * t) y (by linarith), ← mul_assoc, hε, one_mul]
  have h2 (y) : (K s).map (a, y) ∈ p.part := h1 y ▸ (j (t, y)).2
  have h3 (y) : ⟨_, h2 y⟩ = j (t, y) := Subtype.ext (h1 y).symm
  obtain ⟨Q, hQ, h4⟩ := hC a <| by
    have h4 := endPlace_mem hr.le (show -1 < ε * t - 15 / 16 by linarith)
    rcases mul_self_eq_one_iff.1 hε with h5 | h5 <;> rw [ha, h5, abs_lt] <;> rw [h5] at h4 <;>
      constructor <;> linarith [h4.1, h4.2]
  refine ⟨Q, hQ, fun A hA y => (congrArg (P.term l A) (h3 y).symm).trans ((h4 A hA y (h2 y)).trans
    (congrArg (fun b => liftForm (Q.toFun b y)) (funext fun y => ?_)))⟩
  rw [Passage.wallSlice, dif_pos (h2 y), if_pos hs, h3]
  simp [Matrix.one_apply]

/-- **The terms on early ends** are slice terms. -/
theorem Passage.HasCubeTerms.hasSliceTerms (h : IsClockCube t g q K) (hr : 0 < r) (huv : u < v)
    (hd : ∀ s r, r < s → (d s r).IsFor R' s r) (hP : p.HasCubeTerms R V d P) {W}
    (hW : p.AreEarlyEnds (15 / 16) W) (l) : P.HasSliceTerms l W (1 / 16) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part
  refine Family.hasSliceTerms_of_exists_eq (by norm_num) ?_
  rintro (k | k)
  · exact exists_endTerm h hr huv.le le_rfl hd hP (.inl rfl) (ε := -1) (by norm_num)
      fun t y => hW.2 (.inl k) t y
  · exact exists_endTerm h hr le_rfl huv.le hd hP (.inr rfl) (ε := 1) (by norm_num)
      fun t y => hW.2 (.inr k) t y

end FurtherProofs.Orbifold
