/-
Turning the circles of a band by any angle function, and official Dehn twists.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistPaths
import Canon.Lemmas.Links2.Proofs.DehnTwist.HeegaardBand

/-!
# Turning the circles of a band

For a band `b` in a space and any function `θ`, the map `FiniteTypeFoundations.BandTwist.turn b θ`
of the proofs turns the circle at height `t` of the band by the angle `θ t` and fixes the points off
the band.  An official Dehn twist by `n` turns turns it by `2π n f(t)`, where the angle function `f`
rises from `0` to `1`.  So `turn b θ` is this Dehn twist exactly when `θ` is `2π n f` up to whole
turns.

## Main results

* `Published2.Links.BandTurn.turn_eq_twist_iff`: annular bands in smooth surfaces.
* `Published2.Links.BandTurn.turn_eq_extend_iff`: all embedded bands, as images of the annulus.
-/

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.BandTurn

open FiniteTypeFoundations.BandTwist (turn)
open Published2.DehnTwist (AnnularBand Profile)
open Published2.Links.HeegaardBand (annulusBand)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S X : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- Let `b` be an annular band in a smooth surface and `e` an injective map of the surface to a
space. Turning the circles of the image of `b` by the angles `θ` is the official Dehn twist along
`b`, carried over by `e` and extended by the identity, exactly when `θ` is `2π n f` up to whole
turns. -/
theorem turn_comp_eq_iff {e : S → X} (he : Injective e) (b : AnnularBand I S) (f : Profile) (n : ℤ)
    (θ : ℝ → ℝ) : turn (e ∘ b) θ = extend e (e ∘ b.twist f n) id ↔
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, θ t = 2 * Real.pi * n * f t + k * (2 * Real.pi) := by
  have hb : ∀ p, turn (e ∘ b) θ (e (b p)) = e (b (p.1 * Circle.exp (θ p.2), p.2)) :=
    (he.comp b.isEmbedding.injective).extend_apply _ _
  have hf : ∀ t, f.turn t ^ n = Circle.exp (2 * Real.pi * n * f t) := fun t => by
    rw [Profile.turn, ← Circle.exp_intCast_mul]
    congr 1
    ring
  have ht : ∀ p, extend e (e ∘ b.twist f n) id (e (b p)) =
      e (b (p.1 * Circle.exp (2 * Real.pi * n * f p.2), p.2)) := fun p => by
    rw [he.extend_apply, comp_apply, b.twist_apply, ← hf]
    rfl
  constructor
  · intro h t h01
    have h1 := congrFun h (e (b (1, ⟨t, h01⟩)))
    rw [hb, ht] at h1
    have h2 := congrArg Prod.fst (b.isEmbedding.injective (he h1))
    exact Circle.exp_eq_exp.1 (by simpa using h2)
  · intro h
    funext x
    by_cases hx : x ∈ range (e ∘ b)
    · obtain ⟨p, rfl⟩ := hx
      rw [comp_apply, hb, ht, Circle.exp_eq_exp.2 (h p.2 p.2.2)]
    · rw [FiniteTypeFoundations.BandTwist.turn_of_notMem θ hx]
      by_cases hxe : x ∈ range e
      · obtain ⟨y, rfl⟩ := hxe
        rw [he.extend_apply, comp_apply, b.twist_apply_of_notMem f n]
        rintro ⟨p, rfl⟩
        exact hx ⟨p, rfl⟩
      · exact (extend_apply' _ id _ hxe).symm

/-- **Turns of a smooth band.**  Turning the circles of an annular band in a smooth surface by the
angles `θ` is the official Dehn twist by `n` turns with angle function `f` exactly when `θ` is
`2π n f` up to whole turns. -/
theorem turn_eq_twist_iff (b : AnnularBand I S) (f : Profile) (n : ℤ) (θ : ℝ → ℝ) :
    turn b θ = b.twist f n ↔
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, θ t = 2 * Real.pi * n * f t + k * (2 * Real.pi) := by
  rw [← turn_comp_eq_iff injective_id b f n θ, id_comp, id_comp]
  exact iff_of_eq (congrArg _ (funext fun x => (injective_id.extend_apply _ _ x).symm))

/-- **Turns of any embedded band.**  Turning the circles of a band by the angles `θ` is the official
Dehn twist of the annulus, carried over by the band and extended by the identity, exactly when `θ`
is `2π n f` up to whole turns. -/
theorem turn_eq_extend_iff {b : Circle × Icc (0 : ℝ) 1 → X} (hb : Injective b) (f : Profile) (n : ℤ)
    (θ : ℝ → ℝ) : turn b θ = extend b (b ∘ annulusBand.twist f n) id ↔
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, θ t = 2 * Real.pi * n * f t + k * (2 * Real.pi) :=
  turn_comp_eq_iff hb annulusBand f n θ

end Published2.Links.BandTurn
