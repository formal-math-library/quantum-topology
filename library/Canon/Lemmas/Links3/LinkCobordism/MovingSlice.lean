/-
Link cobordisms whose time slices are a moving link, and the slices at a cusp, a tangency or a
triple point of its projection.
-/
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.StrandProfile
import Canon.Lemmas.Knot.Cobordism.KinkRegular
import Canon.Lemmas.Knot.Cobordism.Trace
import Canon.Lemmas.Links3.LinkCobordism.LinkSlice
import Canon.Lemmas.Reidemeister.Stability

/-!
# Slices that are a moving link

A moving link that is slowed down near its ends sweeps out a link cobordism, whose slices are the
moving link.  At a time at which a moving link passes through a cusp, a tangency or a triple point
of its projection, the slice of a link cobordism that is this link has no regular projection, but it
has one over the complement of a single point of the plane.

## Main results

* `Published3.LinkCobordism.exists_timeSlice_eq`: the surface of a moving link.
* `Published3.LinkCobordism.hasRegularProjectionOver_univ_iff_isGeneric`: regular projections in
  terms of `Reidemeister.IsGeneric`.
* `Published3.LinkCobordism.exists_irregular_point_of_isCuspTime`, and likewise for tangencies and
  triple points.
-/

namespace Published3.LinkCobordism

open scoped Manifold ContDiff
open Set Diagram

variable {n₀ n₁ n : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {S : Knot.LinkCobordism L₀ L₁} {t : ℝ}

/-- A slice that is a link has a regular projection exactly if the projected link is in general
position. -/
theorem hasRegularProjectionOver_univ_iff_isGeneric (h : timeSlice S t = L.carrier)
    (hS : ∀ x ∈ L.carrier, ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0) :
    HasRegularProjectionOver S t univ ↔
      Reidemeister.IsGeneric (2 * Real.pi) fun i s => vertProj (L i s) := by
  rw [hasRegularProjectionOver_link_iff h hS]
  simp only [mem_univ, forall_const]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Real.two_pi_pos, fun i => (vertProjL.contDiff.comp (L.contDiff i)).of_le (by simp),
      fun i s => congrArg vertProj (L.periodic i s), h1,
      fun i j s u hsu => h2 i j s u hsu.1 hsu.2, h3⟩
  · intro hg
    exact ⟨hg.deriv_ne_zero, fun i j s u hp hne => hg.transversal i j s u ⟨hp, hne⟩, hg.no_triple⟩

variable {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ}

/-- At a cusp the slice is irregular over one point of the plane only. -/
theorem exists_irregular_point_of_isCuspTime (h : timeSlice S t = L.carrier)
    (hS : ∀ x ∈ L.carrier, ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0)
    (hc : c e = fun i s => vertProj (L i s)) {i : Fin n} {s : ℝ} (hs : IsCuspTime c e i s) :
    ∃ p, HasRegularProjectionOver S t {p}ᶜ ∧ ¬ HasRegularProjectionOver S t univ := by
  have hp : ∀ {j k : Fin n} {s r : ℝ}, SameParam j k s r → vertProj (L j s) = vertProj (L k r) :=
    fun h => congrArg vertProj (PlaneDiagram.link_apply_eq_of_sameParam L h)
  obtain ⟨h1, -, -, h2, h3, h4⟩ := hs
  simp only [hc] at h1 h2 h3 h4
  refine ⟨vertProj (L i s), (hasRegularProjectionOver_link_iff h hS).2 ⟨fun j r hU h0 => ?_,
    fun j k r r' he _ hne => h3 j k r r' he hne, fun j k l r r' r'' he he' _ =>
      h4 j k l r r' r'' he he'⟩, fun hr => ?_⟩
  · exact hU (hp (h2 j r h0)).symm
  · exact ((hasRegularProjectionOver_link_iff h hS).1 hr).1 i s (mem_univ _) h1

/-- At a tangency the slice is irregular over one point of the plane only. -/
theorem exists_irregular_point_of_isTangencyTime (h : timeSlice S t = L.carrier)
    (hS : ∀ x ∈ L.carrier, ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0)
    (hc : c e = fun i s => vertProj (L i s)) {i j : Fin n} {s r : ℝ}
    (hs : IsTangencyTime c e i j s r) :
    ∃ p, HasRegularProjectionOver S t {p}ᶜ ∧ ¬ HasRegularProjectionOver S t univ := by
  have hp : ∀ {j k : Fin n} {s r : ℝ}, SameParam j k s r → vertProj (L j s) = vertProj (L k r) :=
    fun h => congrArg vertProj (PlaneDiagram.link_apply_eq_of_sameParam L h)
  obtain ⟨h1, h2, h3, -, h4, h5, h6⟩ := hs
  simp only [hc] at h2 h3 h4 h5 h6
  refine ⟨vertProj (L i s), (hasRegularProjectionOver_link_iff h hS).2 ⟨fun j r _ => h4 j r,
    fun k l q q' he hU hne h0 => ?_, fun j k l r r' r'' he he' _ => h6 j k l r r' r'' he he'⟩,
    fun hr => ?_⟩
  · rcases h5 k l q q' he hne h0 with h7 | h7
    · exact hU (hp h7.1).symm
    · exact hU (he.trans (hp h7.2).symm)
  · exact ((hasRegularProjectionOver_link_iff h hS).1 hr).2.1 i j s r h2 (mem_univ _) h1 h3

/-- At a triple point the slice is irregular over one point of the plane only. -/
theorem exists_irregular_point_of_isTripleTime (h : timeSlice S t = L.carrier)
    (hS : ∀ x ∈ L.carrier, ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0)
    (hc : c e = fun i s => vertProj (L i s)) {i j k : Fin n} {s r q : ℝ}
    (hs : IsTripleTime c e i j k s r q) :
    ∃ p, HasRegularProjectionOver S t {p}ᶜ ∧ ¬ HasRegularProjectionOver S t univ := by
  obtain ⟨h12, h13, h23, he, he', -, h1, h2, -, h3⟩ := hs
  simp only [hc] at he he' h1 h2 h3
  refine ⟨vertProj (L i s), (hasRegularProjectionOver_link_iff h hS).2 ⟨fun j r _ => h1 j r,
    fun k l q q' he _ hne => h2 k l q q' he hne, fun l m o q q' q'' he he' hU => ?_⟩, fun hr => ?_⟩
  · by_contra! hcon
    exact hU (h3 l m o q q' q'' he he' hcon.1 hcon.2.1 hcon.2.2)
  · rcases ((hasRegularProjectionOver_link_iff h hS).1 hr).2.2 i j k s r q he he' (mem_univ _) with
      h4 | h4 | h4
    exacts [h12 h4, h23 h4, h13 h4]

/-! ### The surface of a moving link -/

/-- A clock that rests at `0` up to the time `1 / 3` and at `1` from the time `2 / 3` on. -/
noncomputable abbrev clock : ℝ → ℝ := Knot.smoothStep (1 / 3) (2 / 3)

/-- The clock shows times between `0` and `1`. -/
theorem clock_mem (u : ℝ) : clock u ∈ Icc (0 : ℝ) 1 :=
  ⟨Knot.smoothStep_nonneg _ _ u, Knot.smoothStep_le_one _ _ u⟩

/-- Halfway the clock is right. -/
theorem clock_half : clock (1 / 2) = 1 / 2 := Knot.smoothStep_third_eq_half_iff.2 rfl

/-- The clock moves except at the beginning and at the end. -/
theorem deriv_clock_ne_zero {u : ℝ} (hu : clock u ∈ Ioo (0 : ℝ) 1) :
    u ∈ Ioo (0 : ℝ) 1 ∧ deriv clock u ≠ 0 := by
  have h0 : 1 / 3 < u := by
    by_contra! h
    exact hu.1.ne' (Knot.smoothStep_of_le (by norm_num) h)
  have h1 : u < 2 / 3 := by
    by_contra! h
    exact hu.2.ne (Knot.smoothStep_of_ge (by norm_num) h)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have h2 : HasDerivAt (fun t : ℝ => (t - 1 / 3) / (2 / 3 - 1 / 3)) (1 / (2 / 3 - 1 / 3)) u :=
    ((hasDerivAt_id u).sub_const _).div_const _
  have h3 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    ((u - 1 / 3) / (2 / 3 - 1 / 3))).hasDerivAt.comp u h2
  have h4 := FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos
    (t := (u - 1 / 3) / (2 / 3 - 1 / 3)) (by norm_num; linarith) (by norm_num; linarith)
  rw [show clock = Real.smoothTransition ∘ fun t : ℝ => (t - 1 / 3) / (2 / 3 - 1 / 3) from rfl,
    h3.deriv]
  exact mul_ne_zero h4.ne' (by norm_num)

/-- A moving link with this clock sweeps out a link cobordism. -/
theorem exists_timeSlice_eq
    (G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) :
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G (clock p.1) i p.2) ∧
      ∃ S : Knot.LinkCobordism (G 0) (G 1), ∀ t, timeSlice S t = (G (clock t)).carrier := by
  have h0 : ∀ t < (1 / 3 : ℝ), clock t = 0 := fun t ht => Knot.smoothStep_of_le (by norm_num) ht.le
  have h1 : ∀ t > (1 - 1 / 3 : ℝ), clock t = 1 := fun t ht =>
    Knot.smoothStep_of_ge (by norm_num) (by linarith)
  have hs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G (clock p.1) i p.2 := fun i =>
    (hG i).comp (((Knot.contDiff_smoothStep _ _).comp contDiff_fst).prodMk contDiff_snd)
  have key : ∃ S : Knot.LinkCobordism (G (clock 0)) (G (clock 1)),
      ∀ t, timeSlice S t = (G (clock t)).carrier :=
    ⟨Knot.LinkCobordism.ofFamily (fun t => G (clock t)) hs (ε := 1 / 3) (by norm_num)
      (fun t ht => by rw [h0 t ht, h0 0 (by norm_num)]) fun t ht => by
        rw [h1 t ht, h1 1 (by norm_num)], fun _ => rfl⟩
  rw [h0 0 (by norm_num), h1 1 (by norm_num)] at key
  exact ⟨hs, key⟩

end Published3.LinkCobordism
