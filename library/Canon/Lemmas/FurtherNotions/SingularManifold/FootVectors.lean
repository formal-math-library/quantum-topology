import Canon.Lemmas.FurtherNotions.SingularManifold.WallVectors

/-!
# The vectors beneath those of a cut-open stratum

Near a wall the point and vector of the cut-open stratum, in the coordinates of the deeper stratum,
are those of the vector beneath.
-/

open Bundle HigherBord Set Function Filter

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable {C : S.CollarSystem} {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ}

/-- A vector of the cut-open stratum has only the coordinates of the stratum. -/
theorem IsBody.cut_eq_zero (B : C.IsBody r β) {j : Fin (k + 1)} {p : ℕ} (hp : p ∉ stratumCoords k j)
    (w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)) :
    (C.cut β r j w).1 p = 0 ∧ (C.cut β r j w).2 p = 0 := by
  refine ⟨(if_neg fun h => hp (Or.inl h)).trans (B.profile_eq_zero hp), ?_⟩
  show extendZero r _ p = 0
  unfold extendZero
  split_ifs with hr
  · have e : (fun y => C.coords β r j y ⟨p, hr⟩) = fun _ => 0 :=
      funext fun y => B.profile_eq_zero hp
    refine (mfderiv_coord (((B.isProfile j).smooth w.1).mdifferentiableAt (by simp)) w.2 _).trans ?_
    have e' : (fun y => (fun y (p : Fin r) => C.profile β j y p) y ⟨p, hr⟩) = fun _ => (0 : ℝ) := e
    rw [e', mfderiv_const]
    rfl
  · rfl

/-- Near a wall the coordinates of the deeper stratum are those of the vector beneath. -/
theorem IsBody.indicator_cut (B : C.IsBody r β) {i : Fin k} {j : Fin (k + 1)} (h : (j : ℕ) ≤ i)
    (hne : Nonempty (S.Stratum i.succ)) {w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)}
    (hw : C.height i j w.1 < C.a) :
    (stratumCoords k ((i : ℕ) + 1)).indicator (C.cut β r j w).1 =
      (C.cut β r i.succ (tangentMap _ _ (C.foot i j hne) w)).1 ∧
    (stratumCoords k ((i : ℕ) + 1)).indicator (C.cut β r j w).2 =
      (C.cut β r i.succ (tangentMap _ _ (C.foot i j hne) w)).2 := by
  classical
  have ha := C.pos
  constructor
  · funext p
    by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
    · rw [indicator_of_mem hp]
      show mapFirst (stretch C.a) (k - j) (C.profile β j w.1) p =
        mapFirst (stretch C.a) (k - i.succ) (C.profile β i.succ (C.foot i j hne w.1)) p
      have hi : (i.succ : ℕ) = i + 1 := rfl
      unfold mapFirst
      rw [B.profile_foot h hne hw.le hp]
      rcases hp with hp | hp
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]
    · rw [indicator_of_notMem hp]
      exact (B.cut_eq_zero (j := i.succ) hp _).1.symm
  · funext p
    by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
    · rw [indicator_of_mem hp]
      show extendZero r _ p = extendZero r _ p
      unfold extendZero
      split_ifs with hr
      · have P := B.isProfile j
        have P' := B.isProfile i.succ
        refine (mfderiv_coord ((P.smooth w.1).mdifferentiableAt (by simp)) w.2 _).trans ?_
        refine Eq.trans ?_ (mfderiv_coord ((P'.smooth _).mdifferentiableAt (by simp)) _ _).symm
        have hopen : IsOpen {y : S.Stratum j | C.height i j y < C.a} :=
          isOpen_lt (C.continuous_height i j h) continuous_const
        have e : (fun y : S.Stratum j => C.profile β j y p) =ᶠ[𝓝 w.1]
            (fun y => C.profile β i.succ y p) ∘ C.foot i j hne := by
          filter_upwards [hopen.mem_nhds hw] with y hy
          exact B.profile_foot h hne (le_of_lt hy) hp
        have hfoot : MDifferentiableAt (𝓡 (n - (j : ℕ))) (𝓡 (n - (i.succ : ℕ)))
            (C.foot i j hne) w.1 :=
          (((C.smooth_foot i j hne h).mono fun y (hy : C.height i j y < C.a) =>
            show C.height i j y < 4 * C.a by linarith).contMDiffAt
              (hopen.mem_nhds hw)).mdifferentiableAt (by simp)
        rw [e.mfderiv_eq]
        exact mfderiv_comp_apply w.1 ((B.contMDiff_profile (j := i.succ) p _).mdifferentiableAt
          (by simp)) hfoot w.2
      · rfl
    · rw [indicator_of_notMem hp]
      exact (B.cut_eq_zero (j := i.succ) hp _).2.symm

end ConeMaps.CollarSystem

end CobordismSingularities
