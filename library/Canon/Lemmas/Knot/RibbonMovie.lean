/-
The movie of a ribbon concordance.
-/
import Canon.Knot.RibbonDistance
import Canon.Lemmas.Knot.Concordance.Movie

/-!
# The movie of a ribbon concordance

A ribbon concordance in the 3-sphere misses a point and so comes from one in `ℝ³` with the same
height.  Separating its critical values keeps the critical points and their second derivatives,
so the movie of its slabs has no death and no more saddles than the concordance.

## Main results

* `Knot.IsConcordance.exists_planeMovie_of_forall_not_isMaxAt`: the movie of a concordance in
  `ℝ³` whose height is Morse without maxima.
* `Knot.IsRibbonConcordanceWith.exists_planeMovie`: the movie of a ribbon concordance in the
  3-sphere with at most `k` saddles.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot

variable {K₀ K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}

/-- A deck translate of a saddle point of the height of a concordance is a saddle point. -/
theorem IsConcordance.isSaddleAt_add_deck (hF : IsConcordance K₀ K₁ F) {p : ℝ × ℝ}
    (hp : IsSaddleAt (fun q => (F q).2) p) (m : ℤ) :
    IsSaddleAt (fun q => (F q).2) (p + deck m) := by
  obtain ⟨h1, h2⟩ := hp
  refine ⟨(hF.isAnnulusHeight.fderiv_add_deck p m).trans h1, ?_⟩
  rwa [fderiv_add_deck_of_forall (fun q => hF.isAnnulusHeight.fderiv_add_deck q 1) p m]

open Classical in
/-- **The movie of a concordance without maxima.**  A concordance between knots of `ℝ³` with
Morse height without maxima and with at most `k` saddles in a period gives a connected movie of
Euler characteristic zero between diagrams of the knots, in which every component of a level
continues to the next level and at most `k` steps are saddles. -/
theorem IsConcordance.exists_planeMovie_of_forall_not_isMaxAt (hF : IsConcordance K₀ K₁ F)
    (hM : IsMorseHeight fun p => (F p).2) (hmax : ∀ p, ¬ IsMaxAt (fun p => (F p).2) p) {k : ℕ}
    (hk : {r : ℝ × ℝ | r.1 ∈ Ico 0 (2 * Real.pi) ∧
      IsSaddleAt (fun q => (F q).2) r}.encard ≤ k) :
    ∃ (M : Diagram.PlaneMovie) (D₀ D₁ : Diagram.PlaneDiagram 1),
      M.level 0 = ⟨1, D₀⟩ ∧ M.level (Fin.last M.length) = ⟨1, D₁⟩ ∧ D₀.IsDiagramOf K₀ ∧
      D₁.IsDiagramOf K₁ ∧ M.euler = 0 ∧ M.IsConnected ∧
      (∀ i a, ∃ b, (M.step i).Rel a b) ∧ Nat.card {i // (M.step i).euler = -1} ≤ k := by
  obtain ⟨N, t, c, hmono, ht0, htN, -, hcrit, hcount, hG⟩ := hF.exists_slicing hM
  obtain ⟨D₀, hD₀⟩ := K₀.exists_isDiagramOf
  -- the step of every slab
  have hstep : ∀ (i : Fin N) (X : LevelDiagram F (t i.castSucc)),
      ∃ (Y : LevelDiagram F (t i.succ))
        (st : Diagram.PlaneStep ⟨X.n, X.diagram⟩ ⟨Y.n, Y.diagram⟩),
        st.euler = (if IsSaddleAt (fun p => (F p).2) (c i) then -1
          else if IsMinAt (fun p => (F p).2) (c i) ∨ IsMaxAt (fun p => (F p).2) (c i) then 1
          else 0) ∧
        (∀ a b, st.Rel a b → SlabJoined (fun p => (F p).2) (t i.castSucc) (t i.succ)
          (X.lift a 0) (Y.lift b 0)) ∧
        (∀ a, (∃ b, st.Rel a b) ∨ (IsMaxAt (fun p => (F p).2) (c i) ∧
          SlabJoined (fun p => (F p).2) (t i.castSucc) (t i.succ) (c i) (X.lift a 0))) ∧
        ∀ b, (∃ a, st.Rel a b) ∨ (IsMinAt (fun p => (F p).2) (c i) ∧
          SlabJoined (fun p => (F p).2) (t i.castSucc) (t i.succ) (c i) (Y.lift b 0)) := by
    intro i X
    refine hF.exists_planeStep hM (hmono (Fin.castSucc_lt_succ (i := i))) (c i) ?_ X
    rcases hcrit with h | ⟨-, h⟩
    · exact Or.inl (h i)
    · exact Or.inr h
  choose next stp hstp using hstep
  -- the levels, by recursion
  let base : LevelDiagram F (t 0) :=
    ⟨1, K₀, fun _ s => (s, 0), D₀, ht0 ▸ hF.isLevelLink_zero, hD₀⟩
  let seq : ∀ i : Fin (N + 1), LevelDiagram F (t i) :=
    Fin.induction (motive := fun i => LevelDiagram F (t i)) base next
  let M : Diagram.PlaneMovie :=
    ⟨N, fun i => ⟨(seq i).n, (seq i).diagram⟩, fun i => stp i (seq i.castSucc)⟩
  obtain ⟨D₁, hD₁, hD₁K⟩ := hF.exists_diagram_top htN (seq (Fin.last N))
  have he : ∀ i, (M.step i).euler = (if IsSaddleAt (fun p => (F p).2) (c i) then -1
      else if IsMinAt (fun p => (F p).2) (c i) ∨ IsMaxAt (fun p => (F p).2) (c i) then 1
      else 0) := fun i => (hstp i (seq i.castSucc)).1
  refine ⟨M, D₀, D₁, rfl, hD₁, hD₀, hD₁K, ?_, ?_, fun i a => ?_, ?_⟩
  · -- the Euler characteristic
    rw [Diagram.PlaneMovie.euler]
    simp only [he]
    exact sum_euler_eq_zero (fun i h => h.not_isMaxAt) (fun i h => h.not_isMinAt)
      (fun i h => h.not_isMaxAt) hcount
  · -- connectedness
    refine Diagram.PlaneMovie.isConnected_of_level_zero rfl fun S hS h0 => ?_
    exact hG (fun i => (seq i).n) (fun i => (seq i).link) (fun i => (seq i).lift)
      (fun i => (seq i).isLevelLink) (fun i => (M.step i).Rel)
      (fun i a b hab => (hstp i (seq i.castSucc)).2.1 a b hab)
      (fun i a => (hstp i (seq i.castSucc)).2.2.1 a)
      (fun i b => (hstp i (seq i.castSucc)).2.2.2 b) S hS h0
  · -- without maxima every component continues
    exact ((hstp i (seq i.castSucc)).2.2.1 a).resolve_right fun h => hmax _ h.1
  · -- the saddles
    have hsad : ∀ i, (M.step i).euler = -1 → IsSaddleAt (fun p => (F p).2) (c i) := fun i hi => by
      by_contra h
      rw [he, if_neg h] at hi
      split_ifs at hi
    rcases hcrit with hci | ⟨-, hreg⟩
    · choose m hm using fun i => exists_add_deck_mem_Ico (c i)
      obtain ⟨hfin, hle⟩ := encard_le_coe_iff_finite_ncard_le.1 hk
      have := hfin.to_subtype
      refine le_trans ?_ hle
      rw [← Nat.card_coe_set_eq]
      refine Nat.card_le_card_of_injective
        (fun i => ⟨c i.1 + deck (m i.1), hm i.1, hF.isSaddleAt_add_deck (hsad i.1 i.2) _⟩) ?_
      rintro ⟨i, _⟩ ⟨j, _⟩ hij
      have hv : (F (c i)).2 = (F (c j)).2 := by
        have h := congrArg (fun z => (F z.1).2) hij
        simpa only [hF.apply_add_deck] using h
      refine Subtype.ext (le_antisymm ?_ ?_) <;> by_contra hne
      · have h := hmono.monotone (show j.succ ≤ i.castSucc from Fin.succ_le_castSucc_iff.2
          (lt_of_not_ge hne))
        linarith [(hci j).2.1.2, (hci i).2.1.1]
      · have h := hmono.monotone (show i.succ ≤ j.castSucc from Fin.succ_le_castSucc_iff.2
          (lt_of_not_ge hne))
        linarith [(hci i).2.1.2, (hci j).2.1.1]
    · have : IsEmpty {i // (M.step i).euler = -1} := ⟨fun i => hreg _ (hsad i.1 i.2).1⟩
      simp

/-- **The movie of a ribbon concordance.**  If `F` is a ribbon concordance with `k`
saddles from `J` to `J'` in the 3-sphere, then `J` and `J'` are isotopic to the images of knots
of `ℝ³` with diagrams joined by a connected movie of Euler characteristic zero in which every
component of a level continues to the next level, so that there is no death, and at most `k`
steps are saddles. -/
theorem IsRibbonConcordanceWith.exists_planeMovie
    {J J' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G : ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ} {k : ℕ}
    (h : IsRibbonConcordanceWith J J' G k) :
    ∃ (j j' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (M : Diagram.PlaneMovie) (D₀ D₁ : Diagram.PlaneDiagram 1),
      J.IsotopicB j.toSphere ∧ J'.IsotopicB j'.toSphere ∧ M.level 0 = ⟨1, D₀⟩ ∧
      M.level (Fin.last M.length) = ⟨1, D₁⟩ ∧ D₀.IsDiagramOf j ∧ D₁.IsDiagramOf j' ∧
      M.euler = 0 ∧ M.IsConnected ∧
      (∀ i a, ∃ b, (M.step i).Rel a b) ∧ Nat.card {i // (M.step i).euler = -1} ≤ k := by
  obtain ⟨hG, hcrit, hk⟩ := h
  obtain ⟨j, j', F, hj, hj', hF, hsnd⟩ := hG.exists_isConcordance_toSphere
  have hg : (fun q => (F q).2) = fun q => (G q).2 := funext hsnd
  rw [← hg] at hcrit hk
  obtain ⟨F', hF', hM, hsub⟩ :=
    hF.exists_isMorseHeight_of_nondegenerate fun p hp => (hcrit p hp).1
  have hk' : {r : ℝ × ℝ | r.1 ∈ Ico 0 (2 * Real.pi) ∧
      IsSaddleAt (fun q => (F' q).2) r}.encard ≤ k := by
    refine le_trans (encard_le_encard ?_) hk.le
    rintro r ⟨hr, hr0, hr2⟩
    exact ⟨hr, (hsub r hr0).1, (hsub r hr0).2 ▸ hr2⟩
  have hmax : ∀ p, ¬ IsMaxAt (fun q => (F' q).2) p := fun p hp => by
    obtain ⟨h1, h2⟩ := hsub p hp.1
    exact (hcrit p h1).2 ⟨h1, h2 ▸ hp.2⟩
  obtain ⟨M, D₀, D₁, hM0, hM1, hD₀, hD₁, hrest⟩ :=
    hF'.exists_planeMovie_of_forall_not_isMaxAt hM hmax hk'
  exact ⟨j, j', M, D₀, D₁, hj, hj', hM0, hM1, hD₀, hD₁, hrest⟩

end Knot
