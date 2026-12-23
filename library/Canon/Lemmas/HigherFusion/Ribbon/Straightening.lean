import Canon.Lemmas.HigherFusion.Ribbon.PathEnds
import Canon.Lemmas.HigherFusion.Ribbon.CurveClass

/-!
# Straightenings of configurations

A straightening moves a configuration, while a variable falls from one to zero, to points of the
middle line with the standard framing.  Read along heights it gives the collars at the two faces,
and the word of signs on the line is the word of the straightened end.

## Main definitions

* `HigherFusion.Ribbon.EndMoves.comap`: moving points read along a function of the heights.
* `HigherFusion.Ribbon.Straightening P`: straightenings, with their words and collars.

## Main results

* `HigherFusion.Ribbon.PointConfig.exists_straightening`.
* `HigherFusion.Ribbon.Straightening.faceSigns_graph`: the word read off a collar.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

variable {m : ℕ}

/-- Moving points read along a function of the height and the parameter. -/
def EndMoves.comap (Γ : EndMoves m) (τ : ℝ × ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ) : EndMoves m where
  point i q := Γ.point i (τ q, q.2)
  frame i q := Γ.frame i (τ q, q.2)
  speed := Γ.speed
  point_contDiff i := (Γ.point_contDiff i).comp (hτ.prodMk contDiff_snd)
  frame_continuous i := (Γ.frame_continuous i).comp (hτ.continuous.prodMk continuous_snd)
  speed_continuous := Γ.speed_continuous
  frame_ne i _ := Γ.frame_ne i _
  speed_ne := Γ.speed_ne
  point_injective _ := Γ.point_injective _
  point_mem i _ := Γ.point_mem i _

/-- A motion of a configuration to points of the middle line with the standard framing, which it
has reached at the values below zero, as it is at rest above one. -/
structure Straightening (P : PointConfig m) where
  /-- The moving points. -/
  moves : EndMoves m
  /-- Their places on the line. -/
  base : Fin m → ℝ
  speed_eq : ∀ i u, moves.speed i u = P.speed i
  still : ∀ i s u u', moves.point i (s, u) = moves.point i (s, u') ∧
    moves.frame i (s, u) = moves.frame i (s, u')
  fixed : ∀ i s u, 1 ≤ s → moves.point i (s, u) = P.point i ∧ moves.frame i (s, u) = P.frame i
  standard : ∀ i s u, s ≤ 0 → moves.point i (s, u) = (base i, 0) ∧ moves.frame i (s, u) = (0, -1)

/-- Every configuration has a straightening. -/
theorem PointConfig.exists_straightening (P : PointConfig m) : Nonempty (Straightening P) := by
  obtain ⟨Γ, hs, hu, h0, h1⟩ := P.line.exists_endMoves P (zero_lt_one' ℝ)
  exact ⟨⟨Γ, fun i => (P.line.point i).1, hs, hu, fun i s u h => h1 i s u h, fun i s u h => h0 i s u
      h⟩⟩

namespace Straightening

variable {P : PointConfig m} (S : Straightening P)

/-- The word of signs of a straightened configuration; downwards is `true`. -/
def word : List Bool :=
  (((Finset.univ : Finset (Fin m)).image fun i => toLex
    (S.base i, decide (P.speed i < 0))).sort).map
    fun p => (ofLex p).2

/-- The collar at the bottom: it has reached the line at the face and the configuration at the
height `1/9`. -/
def bottom : EndMoves m :=
  S.moves.comap (fun q => 18 * q.1 - 1) ((contDiff_const.mul contDiff_fst).sub contDiff_const)

/-- The collar at the top. -/
def top : EndMoves m :=
  S.moves.comap (fun q => 18 * (1 - q.1) - 1)
    ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).sub contDiff_const)

/-- Where the variable is at most zero the collars stand on the line with the standard framing. -/
theorem comap_standard {τ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (i : Fin m) {q : ℝ × ℝ}
    (h : τ q ≤ 0) : (S.moves.comap τ hτ).point i q = (S.base i, 0) ∧
      (S.moves.comap τ hτ).frame i q = (0, -1) :=
  S.standard i _ _ h

/-- Where the variable is at least one the collars are at the configuration. -/
theorem comap_fixed {τ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (i : Fin m) {q : ℝ × ℝ}
    (h : 1 ≤ τ q) : (S.moves.comap τ hτ).point i q = P.point i ∧
      (S.moves.comap τ hτ).frame i q = P.frame i :=
  S.fixed i _ _ h

/-- The height of a velocity of a collar is the speed. -/
theorem height_velocity {τ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (i : Fin m) (q : ℝ × ℝ) :
    height ((S.moves.comap τ hτ).velocity i q) = P.speed i := by
  simp [EndMoves.velocity, EndMoves.comap, ← toBox_snd_snd, S.speed_eq]

/-- Two collars along functions that agree over a parameter each agree there. -/
theorem comap_congr {τ τ' : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ' : ContDiff ℝ ∞ τ') {u u' : ℝ}
    (hu : ∀ h, τ (h, u) = τ' (h, u')) (i : Fin m) (h : ℝ) :
    (S.moves.comap τ hτ).point i (h, u) = (S.moves.comap τ' hτ').point i (h, u') ∧
      (S.moves.comap τ hτ).velocity i (h, u) = (S.moves.comap τ' hτ').velocity i (h, u') ∧
      (S.moves.comap τ hτ).normalVector i (h, u) =
        (S.moves.comap τ' hτ').normalVector i (h, u') := by
  have hp : ∀ h, (S.moves.comap τ hτ).point i (h, u) = (S.moves.comap τ' hτ').point i (h, u') :=
    fun h => by
      show S.moves.point i (τ (h, u), u) = S.moves.point i (τ' (h, u'), u')
      rw [hu h]
      exact (S.still i _ u u').1
  have key : ∀ {ρ : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (v : ℝ),
      HasDerivAt (fun t => (S.moves.comap ρ hρ).point i (t, v))
        (fderiv ℝ ((S.moves.comap ρ hρ).point i) (h, v) (1, 0)) h := fun {ρ} hρ v =>
    (((S.moves.comap ρ hρ).point_contDiff i).differentiable (by simp) (h, v)).hasFDerivAt
      |>.comp_hasDerivAt h ((hasDerivAt_id h).prodMk (hasDerivAt_const h v))
  have hd := (key hτ u).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hp t).symm)
  refine ⟨hp h, ?_, ?_⟩
  · simp only [EndMoves.velocity]
    rw [hd.unique (key hτ' u'), show (S.moves.comap τ hτ).speed = S.moves.speed from rfl,
      show (S.moves.comap τ' hτ').speed = S.moves.speed from rfl, S.speed_eq, S.speed_eq]
  · simp only [EndMoves.normalVector]
    rw [show (S.moves.comap τ hτ).frame i (h, u) = (S.moves.comap τ' hτ').frame i (h, u') from by
      show S.moves.frame i (τ (h, u), u) = S.moves.frame i (τ' (h, u'), u')
      rw [hu h]
      exact (S.still i _ u u').2]

/-- On the line a collar carries the word of the straightening. -/
theorem faceSigns_graph {τ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) {C : Set EuclideanThree}
    {v : EuclideanThree → EuclideanThree} {h₀ u : ℝ} (hτ₀ : τ (h₀, u) ≤ 0)
    (hC : ∀ x, height x = h₀ → (x ∈ C ↔ ∃ i, (x, u) = (S.moves.comap τ hτ).lift i (h₀, u)))
    (hv : ∀ i, v ((S.moves.comap τ hτ).lift i (h₀, u)).1 =
      (S.moves.comap τ hτ).velocity i (h₀, u)) :
    faceSigns C v h₀ = S.word := by
  classical
  let x : Fin m → EuclideanThree := fun i => ((S.moves.comap τ hτ).lift i (h₀, u)).1
  have hx : ∀ i, height (x i) = h₀ := fun i => EndMoves.height_lift _ i _
  have hx1 : ∀ i, (toBox (x i)).1 = S.base i := fun i => by
    simp [x, EndMoves.lift, (S.comap_standard hτ i hτ₀).1]
  have hset : C ∩ {y | height y = h₀} = range x := by
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := (hC y hy.2).1 hy.1
      exact ⟨i, (congrArg Prod.fst hi).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(hC _ (hx i)).2 ⟨i, Prod.ext rfl rfl⟩, hx i⟩
  have hfin : (C ∩ {y | height y = h₀}).Finite := hset ▸ finite_range x
  rw [faceSigns, dif_pos hfin, word]
  refine congrArg (fun s : Finset (Lex (ℝ × Bool)) => s.sort.map fun p => (ofLex p).2) ?_
  ext p
  simp only [Finset.mem_image, Set.Finite.mem_toFinset, Finset.mem_univ, true_and, hset]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by rw [hx1, show v (x i) = _ from hv i, S.height_velocity hτ]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨x i, ⟨i, rfl⟩, by rw [hx1, show v (x i) = _ from hv i, S.height_velocity hτ]⟩

end Straightening

end HigherFusion.Ribbon
