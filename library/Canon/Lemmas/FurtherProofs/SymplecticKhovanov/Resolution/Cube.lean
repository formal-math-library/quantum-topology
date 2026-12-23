/-
Resolutions with their parts over the edges of the cube.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Edges
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Step

/-!
# Cubes of resolutions

Each of `N` crossings can be kept or resolved in two ways.  A resolution of the submanifold with all
crossings has those without crossings as its ends, and its parts over the edges of the cube are
resolutions of those with one crossing.  Small arcs and crossings can be added.

## Main definitions

* `SymplecticKhovanov.IsResolvedCube G V θ r`

## Main results

* `SymplecticKhovanov.IsResolvedCube.exists_arc`: one more arc.
* `SymplecticKhovanov.IsResolvedCube.exists_crossing`: one more crossing.
-/

open EmbeddedKahler Function SeidelSmith Set

noncomputable section

namespace SymplecticKhovanov

variable {n N : ℕ}

/-- The submanifolds `G σ` belong to the ways to keep (`none`) or to resolve each of `N` crossings.
The set `V` is a resolution of the one with all crossings, with the ones without crossings as ends,
and its parts over the edges are resolutions of those with one crossing. -/
structure IsResolvedCube (G : (Fin N → Option Bool) → GradedSubmanifold n)
    (V : Set (PlaneSpace (Slice n) N)) (θ : PlaneSpace (Slice n) N → ℝ) (r : ℝ) : Prop where
  isResolution : IsResolution (fibre n fun l => (symmetricPoints n l : ℂ)) (fibreVolume n)
    (G fun _ => none).carrier (G fun _ => none).grading (fun S => (G fun l => some (S l)).carrier)
    (fun S => (G fun l => some (S l)).grading) V θ r
  hasEvenFunction : HasEvenFunction V
  hasResolution_edge : ∀ S k, HasResolution (G (update (fun l => some (S l)) k none))
    (fun T => G fun l => some (update S k (T 0) l)) (edgeSet r V S k)

namespace IsResolvedCube

variable {G : (Fin N → Option Bool) → GradedSubmanifold n} {V : Set (PlaneSpace (Slice n) N)}
  {θ : PlaneSpace (Slice n) N → ℝ} {r : ℝ}

/-- No crossings. -/
theorem zero (A : GradedSubmanifold n) : IsResolvedCube (N := 0) (fun _ => A)
    (withLines 0 A.carrier) (fun p => A.grading p.fst) 1 :=
  ⟨isResolution_zero A, A.isSpherePower.hasEvenFunction_withLines 0, fun _ k => k.elim0⟩

/-- The resolutions of a cube. -/
def family (h : IsResolvedCube G V θ r) :
    Option ((Fin N → Bool) × Fin N) ⊕ (Fin N → Option Bool) → FamilyResolution G
  | .inl none => ⟨N, fun _ => none, fun S l => some (S l), V, h.hasEvenFunction, θ, r,
      h.isResolution⟩
  | .inl (some (S, k)) => ⟨1, update (fun l => some (S l)) k none,
    fun T l => some (update S k (T 0) l), edgeSet r V S k, h.hasResolution_edge S k⟩
  | .inr σ => ⟨0, σ, fun _ => σ, withLines 0 (G σ).carrier,
    (G σ).isSpherePower.hasEvenFunction_withLines 0, _, _, isResolution_zero (G σ)⟩

/-- The parts over the edges may be taken far out. -/
theorem of_hasResolution (h : HasResolution (G fun _ => none) (fun S => G fun l => some (S l)) V)
    (he : ∀ S k, ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → HasResolution (G (update (fun l => some (S l)) k none))
      (fun T => G fun l => some (update S k (T 0) l)) (edgeSet ρ V S k)) :
    ∃ θ r, IsResolvedCube G V θ r := by
  obtain ⟨h', θ, r, h⟩ := h
  refine ⟨θ, r, h, h', fun S k => ?_⟩
  obtain ⟨ρ₀, H⟩ := he S k
  rw [← h.edgeSet_eq (le_max_left r ρ₀)]
  exact H _ (le_max_right r ρ₀)

/-- **One more arc** in every member. -/
theorem exists_arc (hn : 1 ≤ n) (h : IsResolvedCube G V θ r) {i : ℕ} (hi : i ≤ 2 * n) :
    ∃ (G' : (Fin N → Option Bool) → GradedSubmanifold (n + 1)) (V' : _) (θ' : _) (r' : ℝ),
      IsResolvedCube G' V' θ' r' ∧ ∀ σ, IsArc i (G σ) (G' σ) := by
  obtain ⟨b, k, rfl⟩ : ∃ (b : Bool) (k : Fin (2 * n)), (if b then k.val + 1 else k.val) = i := by
    rcases hi.lt_or_eq with hi | rfl
    · exact ⟨false, ⟨i, hi⟩, rfl⟩
    · exact ⟨true, ⟨2 * n - 1, by omega⟩, by simp; omega⟩
  obtain ⟨η, H, φ, s, f, g, ⟨hη, hH, hs⟩, hf, -, hr⟩ := exists_step hn k true h.family
    fun σ => ⟨.inr σ, rfl⟩
  have he : ∀ S k', ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → HasResolution (f b (update (fun l => some (S l)) k' none))
      (fun T => f b fun l => some (update S k' (T 0) l)) (edgeSet ρ (planesImage φ s
        (arcPlanes (seenFrom k) k (-η ^ 2) 0 (sideArc b η) V)) S k') := fun S k' => by
    refine ⟨s * r, fun ρ hρ => ?_⟩
    rw [← mul_div_cancel₀ ρ hs.ne', edgeSet_planesImage φ hs.ne', edgeSet_arcPlanes,
      h.isResolution.edgeSet_eq ((le_div_iff₀' hs).2 hρ)]
    exact (hr (.inl (some (S, k')))).1 b
  obtain ⟨θ', r', h'⟩ := of_hasResolution ((hr (.inl none)).1 b) he
  exact ⟨_, _, θ', r', h', fun σ => hf b σ⟩

/-- **One more crossing.**  The point `k` crosses a new arc on its left. -/
theorem exists_crossing (hn : 1 ≤ n) (h : IsResolvedCube G V θ r) (k : Fin (2 * n)) (ε : Bool) :
    ∃ (G' : (Fin (N + 1) → Option Bool) → GradedSubmanifold (n + 1)) (V' : _) (θ' : _) (r' : ℝ),
      IsResolvedCube G' V' θ' r' ∧ ∀ σ : Fin N → Option Bool,
        (∃ C, IsArc k (G σ) C ∧ Carries (halfTwist (n + 1) (k + 1) ε) C
          (G' (Fin.snoc (α := fun _ => Option Bool) σ none))) ∧
        ∀ t : Bool, IsArc (if t == ε then k + 1 else k) (G σ)
          (G' (Fin.snoc (α := fun _ => Option Bool) σ (some t))) := by
  obtain ⟨η, H, φ, s, f, g, ⟨hη, hH, hs⟩, hf, hg, hr⟩ := exists_step hn k ε h.family
    fun σ => ⟨.inr σ, rfl⟩
  let G' (σ : Fin (N + 1) → Option Bool) : GradedSubmanifold (n + 1) :=
    (σ (Fin.last N)).elim (g fun l => σ l.castSucc) fun t => f (t == ε) fun l => σ l.castSucc
  obtain ⟨ρ₀, hρ₀⟩ := hH.exists_edgeSet_handleSet hη hn injective_seenFrom (seenFrom_self (k := k))
  have he : ∀ S k', ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → HasResolution (G' (update (fun l => some (S l)) k' none))
      (fun T => G' fun l => some (update S k' (T 0) l)) (edgeSet ρ (planesImage φ s
        (crossingSet k ε η H V)) S k') := fun S k' => by
    refine ⟨s * max r ρ₀, fun ρ hρ => ?_⟩
    have hρ' := (le_div_iff₀' hs).2 hρ
    rw [← mul_div_cancel₀ ρ hs.ne', edgeSet_planesImage φ hs.ne', crossingSet]
    refine Fin.lastCases ?_ (fun k' => ?_) k'
    · rw [h.isResolution.edgeSet_handleSet_last ((le_max_left _ _).trans hρ')]
      have e1 : G' (update (fun l => some (S l)) (Fin.last N) none) =
          g fun l => some (S l.castSucc) := by
        simp [G', (Fin.castSucc_lt_last _).ne]
      have e2 (T : Fin 1 → Bool) : G' (fun l => some (update S (Fin.last N) (T 0) l)) =
          f (T 0 == ε) fun l => some (S l.castSucc) := by
        simp [G', (Fin.castSucc_lt_last _).ne]
      simp only [e1, e2]
      exact (hr (.inr fun l => some (S l.castSucc))).2
    · rw [hρ₀ (by rw [fibre_seenFrom hn]; exact h.isResolution.isGradedLagrangian.1)
        ((le_max_right _ _).trans hρ'),
        h.isResolution.edgeSet_eq ((le_max_left _ _).trans hρ')]
      have e1 : G' (update (fun l => some (S l)) k'.castSucc none) =
          f (S (Fin.last N) == ε) (update (fun l => some (S l.castSucc)) k' none) := by
        have h1 := update_comp_eq_of_injective (fun l => some (S l)) (Fin.castSucc_injective N) k'
          none
        simp only [G', update_of_ne (Fin.castSucc_lt_last k').ne', Option.elim_some]
        exact congrArg _ h1
      have e2 (T : Fin 1 → Bool) : G' (fun l => some (update S k'.castSucc (T 0) l)) =
          f (S (Fin.last N) == ε) fun l => some (update (fun l => S l.castSucc) k' (T 0) l) := by
        have h1 := update_comp_eq_of_injective S (Fin.castSucc_injective N) k' (T 0)
        simp only [G', update_of_ne (Fin.castSucc_lt_last k').ne', Option.elim_some]
        exact congrArg _ (funext fun l => congrArg some (congrFun h1 l))
      simp only [e1, e2]
      exact (hr (.inl (some (fun l => S l.castSucc, k')))).1 (S (Fin.last N) == ε)
  obtain ⟨θ', r', h'⟩ := of_hasResolution (G := G') (hr (.inl none)).2 he
  refine ⟨_, _, θ', r', h', fun σ => ⟨⟨_, hf false σ, ?_⟩, fun t => ?_⟩⟩
  · simpa [G'] using hg σ
  · simpa [G'] using hf (t == ε) σ

end IsResolvedCube

end SymplecticKhovanov
