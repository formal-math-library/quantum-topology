/-
The sweeps of a cube of links.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.RealizationComplex
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Proofs.CubeSweeps

/-!
# The sweeps of a cube

The orbifold of all changes of a cube has walls along the links and round each two successive
changes in one ball.  There are data inside of the latter, such that all sweeps between them are
isomorphisms of the homology of the links.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_isSweep_of_areWalls`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.SingularCube

open SkeinTriangle Orbifold OrbifoldSpace Bordism

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N : ℕ} {X : SaddleCube N}
  {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}

set_option maxHeartbeats 900000 in -- the statement is long
/-- **The sweeps of a cube.**  Each ball has a place, such that walls in these places, which go
round two successive changes, bound data between which the sweeps are isomorphisms. -/
theorem SaddleCube.Realization.exists_isSweep_of_areWalls
    (R : X.Realization 5) (hR : IsAngular h U f R.saddles)
    (c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)))
    [i : MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
    [j : BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))] :
    ∃ (ε m : Fin N → ℝ) (Ψ : Fin N → Circle × ℂ → S3) (ρ : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ k, 0 < ε k) ∧ (∀ k, 1 ≤ m k) ∧ (∀ k v, IsHost (R.slice v).bundle sphereFrame
        (R.equations.cone v) (R.homeo v) (ε k) (m k) (Ψ k)) ∧
      (∀ k, IsTongueEnd (X.ball k ∘ Knot.saddleTurn 0) (ε k) (m k) (Ψ k) (ρ k)) ∧
      (∀ k, ∀ l ≠ k, Disjoint (range (Ψ k)) (X.ball l '' closedBall 0 (3 / 2))) ∧
      -- the walls
      ∀ {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : X.AreSteps s}
        {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
          (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4}
        {F : QuaternionBundle T}
        {V : Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
        {r : ℝ} {K : ∀ v : Fin N → Fin 6, Wall F (R.slice (pictures v)).datum r}
        {G : Fin N × Fin 4 → T.Stretch} {C : Fin N × Fin 4 → Set (ℝ × S3)}
        {f : Fin N × Fin 4 → ℝ × S3 → ℝ},
        R.AreWalls hs (fun k => Ψ k '' innerPlace (ε k)) V K G C f → 23 ≤ r →
        ∀ {L : Slab r} {c : ℝ}, 21 ≤ L.lower → L.upper + 21 ≤ 2 * r → 19 ≤ c →
          -- the data and the sweeps
          ∃ (H : Fin N × Fin 4 → FloerSlice) (J : ∀ z, Wall F (H z).datum r) (Y : CubeParts K J)
            (W : ∀ z, Family (Y.inside z).bundle Unit),
            (∀ z, (Y.inside z).IsComplete (W z) 7) ∧
            (∀ z, (W z).HasDimensionsAlong (Y.inside z).ends ⊤ 1) ∧
            ∀ ⦃z z' v w w' u⦄ (h : IsTriple z z' v w w' u), ∃ (P : Family (Y.passage h.lt).bundle ℝ)
              (hP : WallPart.IsSweep (Y.pairNeck h.happenBetween_first)
                (Y.pairNeck h.happenBetween_last) L (W z) (W z') P c),
              IsHomologyIso (R.slice (pictures v)).boundary (R.slice (pictures u)).boundary
                (ofMatrix fun x y => (Y.passage h.lt).signs.number hP.isAlmostComplete.isIn.toIsOver
                  univ (limits (fun _ => x) fun _ => y)) := by
  obtain ⟨τ, hτ⟩ := R.exists_isRing
  choose m₀ hm₀ H using fun k b => exists_isIsoSweep_cube (c₀ := c₀) hR k b
  have hmax (k) : ∃ m, ∀ b, m₀ k b ≤ m :=
    (finite_range (m₀ k)).bddAbove.imp fun m hm b => hm (mem_range_self b)
  choose m hm using hmax
  have hm5 (k) : 5 ≤ m k := (hm₀ k 0).trans (hm k 0)
  choose ε₀ hε₀ H using fun k b => H k b (m k) (hm k b)
  choose ε₁ hε₁ H₁ using fun k => R.exists_isHost hτ k 0 (hm5 k)
  have hmin (k) : ∃ ε > 0, ε ≤ ε₁ k ∧ ∀ b, ε ≤ ε₀ k b := by
    obtain ⟨b₀, hb₀⟩ := Finite.exists_min (ε₀ k)
    exact ⟨min (ε₁ k) (ε₀ k b₀), lt_min (hε₁ k) (hε₀ k b₀), min_le_left _ _,
      fun b => (min_le_right _ _).trans (hb₀ b)⟩
  choose ε hε hε₁' hε₀' using hmin
  choose Ψ ρ hΨ _ hρ hd using fun k => H₁ k (ε k) (hε k) (hε₁' k)
  refine ⟨ε, m, Ψ, ρ, hε, fun k => by linarith [hm5 k], hΨ, hρ, hd,
    fun {s hs T F V r K G C f} hK hr L c hL hL' hc => ?_⟩
  -- the size of the perturbations
  choose η₀ hη₀ H using fun k b =>
    H k b (ε k) (hε k) (hε₀' k b) (hΨ k) (hρ k) (hd k) hK rfl hr hL hL'
  obtain ⟨η, hη', h3⟩ : ∃ η > 0, ∀ k b, η ≤ η₀ k b := by
    have h3 : ∀ᶠ η in 𝓝[>] (0 : NNReal), ∀ k b, η ≤ η₀ k b :=
      Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun b =>
        nhdsWithin_le_nhds ((eventually_lt_nhds (hη₀ k b)).mono fun _ => le_of_lt)
    obtain ⟨η, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨η, h5, h4⟩
  obtain ⟨H', J, hH, hJ, hJK, hJK', hI⟩ := hK.exists_wall η hη'
  obtain ⟨Y⟩ : Nonempty (CubeParts K J) := by
    obtain ⟨Y, -⟩ := @SaddleCube.Realization.exists_cubeParts N X 4 (R.withSteps hs) c₀ i j T F r K
      H' J (by linarith) hK.place_eq hK.areApart (fun z v _ => hJK z v) hJK'
      fun z => Classical.choice (hI z)
    exact ⟨Y⟩
  -- the data
  choose W hW hWd HW using fun k b => H k b (hH (k, b.castSucc)).1
    ((hH (k, b.castSucc)).2.trans (h3 k b)) (hJ _).1 (hJ _).2.1 (hJ _).2.2
    (I' := Y.inside (k, b.castSucc))
  choose W₀ hW₀ _ using fun k => (Y.inside (k, Fin.last 3)).exists_isComplete_of_hasFace (Λ := Unit)
    (β := Empty) (fun _ => (H' _).isMorse) (fun _ => FloerSlice.exists_detects _) le_rfl
    (f := isEmptyElim) (p := isEmptyElim) isEmptyElim (by simp) isEmptyElim
  obtain ⟨W', hW', hWW⟩ : ∃ W' : ∀ z, Family (Y.inside z).bundle Unit,
      (∀ z, (Y.inside z).IsComplete (W' z) 7) ∧ ∀ k b, W' (k, b.castSucc) = W k b := by
    refine ⟨fun z => Fin.lastCases (motive := fun j => Family (Y.inside (z.1, j)).bundle Unit)
      (W₀ z.1) (W z.1) z.2, fun ⟨k, j⟩ => ?_, fun k b => Fin.lastCases_castSucc b⟩
    induction j using Fin.lastCases with
    | last =>
      dsimp only
      rw [Fin.lastCases_last]
      exact (hW₀ k).mono (by norm_num)
    | cast b =>
      dsimp only
      rw [Fin.lastCases_castSucc]
      exact hW k b
  refine ⟨H', J, Y, W', hW', fun ⟨k, j⟩ => ?_, fun z z' v w w' u hz => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact (HW k 2 (hH _).1 (hJ (k, Fin.last 3)).2.1 (hJ (k, Fin.last 3)).2.2 (hW' _)).1
    | cast b => exact hWW k b ▸ hWd k b
  obtain ⟨k, b, rfl, rfl, hv, hu, hvu, hut⟩ := hz.exists_eq
  have key : ∀ {q : Fin N → Fin 3} (hq : pictures v = q) {K' : Wall F (R.slice q).datum r},
      HEq K' (K u) → ∀ (p : Passage (K v) K') (e : p.toWallPart.Inner (Y.inside (k, b.succ)))
        (e' : p.toWallPart.Inner (Y.inside (k, b.castSucc))), ∃ (P : Family p.bundle ℝ)
          (hP : p.IsSweep e.neck e'.neck L (W' (k, b.succ)) (W' (k, b.castSucc)) P c),
            IsHomologyIso (R.slice (pictures v)).boundary (R.slice q).boundary (ofMatrix fun x y =>
              p.signs.number hP.isAlmostComplete.isIn.toIsOver univ
                (limits (fun _ => x) fun _ => y)) := by
    rintro _ rfl K' hK' p e e'
    rw [hWW k b]
    obtain ⟨P, hP, hPi⟩ := (HW k b (hH _).1 (hJ (k, b.succ)).2.1 (hJ (k, b.succ)).2.2 (hW' _)).2 hv
      hu hvu hut hK' p e e'
    exact ⟨P, hP.mono hc, hPi⟩
  exact key (pictures_eq_of_add_three (hv.trans (by rw [hu])) hvu) HEq.rfl (Y.passage hz.lt)
    ⟨_, Y.pairNeck hz.happenBetween_first⟩ ⟨_, Y.pairNeck hz.happenBetween_last⟩

end FurtherProofs.SingularCube
