/-
Weighted rings of the outgoing part at a hole.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorChart
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorDrawings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.SlabCoordinates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.WeightedRings

/-!
# Weighted rings at a hole

The outgoing part of a cut cylinder passes through a hole of the incoming part.  The rings of an
upper lollipop lie round the box over this hole, in the outgoing part.  So linear combinations of
such rings with weights in the module of the powers of the coloured circle keep the lattices.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsDoorChart.ring_notMem`: the rings lie in the outgoing part.
* `FurtherTheorems.GraphLikeBasis.IsDoorChart.sum_throughMap_mem_connectedLattice`: weighted rings keep
  the lattices.
* `FurtherTheorems.GraphLikeBasis.exists_ringLevels`: places of any number of rings.
-/

noncomputable section

open BordismB hiding cylinder
open Function GilmerMasbaum FurtherNotions.PointAction Set
open Canon.BHMVPlanar (PetalBox netHeight petalCentre slabMap vColour)
open Canon.Skein.LineKink (Space)
open FurtherNotions.QuantumAction (cylinder)
open WRT (BandedPoints integralRing)
open WRT.PointStateSpace (connectedLattice)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {S T : ExtendedSurface} {P : BandedPoints S} {i : Fin P.count}
  {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
  {l₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {l₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {Φ : Space → (cylinder S).toBordismB.carrier} {τ : ℝ → ℝ} {d : ℝ}

section Rings

variable (hΦ : IsDoorChart P i (range l₁) (range l₂) Φ τ d) {a b : ℕ}
  (B : PetalBox (netHeight 1) (petalCentre (0 : Fin 1)) a b)
include hΦ

/-- The coordinates round the box are positive. -/
theorem IsDoorChart.isPositiveEmbedding_ring :
    Canon.Skein.IsPositiveEmbedding (cylinder S).toBordismB.toOther.orientation
      ((cylinder S).toBordismB.toOtherDiffeomorph ∘ Φ ∘ turnOver ∘ slabMap B.chart) := by
  have hturn : Canon.Skein.IsPositiveEmbedding (Canon.standardOrientation 3) turnOver :=
    isPositiveEmbedding_scale (s := ![1, -1, -1]) (c := ![0, 0, 1]) (by simp) fun p k => by
      fin_cases k <;> simp [turnOver]
      ring
  exact IntegralForm.isPositiveEmbedding_change hΦ.isPositiveEmbedding
    (IntegralForm.isPositiveEmbedding_change hturn
      (isPositiveEmbedding_slabMap B.contDiff B.injective B.det_pos))

/-- **The rings lie in the outgoing part.** -/
theorem IsDoorChart.ring_notMem {q : Space} (h0 : |q 0| < 1) (h : 1 / 2 < |q 0| ∨ 1 / 2 < |q 2|) :
    Φ (turnOver (slabMap B.chart q)) ∉ range l₁ := by
  refine hΦ.notMem_left _ ?_
  simp only [turnOver, slabMap, PiLp.toLp_apply, Matrix.cons_val]
  rcases h with h | h
  · have := B.clear_of_body (q 0, q 1) h.le h0.le
    simp only [netHeight, petalCentre, Nat.cast_one, Fin.val_zero, Nat.cast_zero] at this
    rcases this with h | h
    exacts [.inl (by linarith), .inr (.inr (.inr (by linarith)))]
  · rcases lt_abs.1 h with h | h
    exacts [.inr (.inl (by linarith)), .inr (.inr (.inl (by linarith)))]

/-- **Weighted rings beside a tangle of the outgoing part** keep the lattices. -/
theorem IsDoorChart.sum_throughMap_mem_connectedLattice (hDC : D.IsGluing C (cylinder S) l₁ l₂)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) [Nonempty T.surface.carrier]
    [ConnectedSpace C.toBordismB.carrier] {Q : Polynomial ℂ}
    (hQ : Q ∈ Submodule.span (integralRing p A) (range fun j : ℕ => vColour A ^ j))
    {σ : ℕ → Finset ℝ} {η : ℕ → ℝ} (hσ : ∀ k, (σ k).card = k ∧ 0 < η k ∧
      ∀ t ∈ σ k, |t| + η k < 3 / 4 ∧ ∀ t' ∈ σ k, t ≠ t' → 2 * η k < |t - t'|)
    {V : Set (cylinder S).toBordismB.carrier} (hV : Disjoint V ((Φ ∘ turnOver ∘ slabMap B.chart) ''
      {q : Space | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5})) {P' : BandedPoints S}
    {U : ℕ → Set C.toBordismB.carrier}
    (hU : ∀ k, IsThrough (BandedPoints.empty T) P' C.toBordismB (U k))
    (hUσ : ∀ k, U k = l₂ ⁻¹' (V ∪ (Φ ∘ turnOver ∘ slabMap B.chart) '' ringSet (σ k) (η k)))
    {x : RawSpace p A (BandedPoints.empty T)}
    (hx : toState p A _ x ∈ connectedLattice p A (BandedPoints.empty T)) :
    toState p A P' (∑ j ∈ Finset.range (Q.natDegree + 1),
      Q.coeff j • throughMap hp hA (hU j) x) ∈ connectedLattice p A P' := by
  obtain ⟨h1, h2, h3⟩ := IntegralForm.isPositiveEmbedding_iff.1 (hΦ.isPositiveEmbedding_ring B)
  have hring : {q : Space | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5} ⊆
      {q | |q 0| < 1 ∧ (1 / 2 < |q 0| ∨ 1 / 2 < |q 2|)} := fun q hq => by
    have := sq_abs (q 0)
    have := sq_abs (q 2)
    have := abs_nonneg (q 0)
    have := abs_nonneg (q 2)
    refine ⟨by nlinarith [hq.1], ?_⟩
    by_contra! h
    nlinarith [hq.1]
  refine sum_throughMap_preimage_mem_connectedLattice hp2 hp hA hDC.1
    (ψ := Φ ∘ turnOver ∘ slabMap B.chart)
    (U := {q | |q 0| < 1 ∧ (1 / 2 < |q 0| ∨ 1 / 2 < |q 2|)}) ?_ (fun q => ?_)
    (Injective.of_comp (f := (cylinder S).toBordismB.toOtherDiffeomorph) h2).injOn
    (fun q hq => hΦ.ring_notMem B hq.1 hq.2) hring hQ
    (fun k _ => ⟨(hσ k).1, (hσ k).2.1, fun t ht => ⟨?_, ((hσ k).2.2 t ht).2⟩⟩) hV hU
    (fun k _ => hUσ k) hx
  · have h (k : Fin 3) : Continuous fun q : Space => |q k| := by fun_prop
    exact (isOpen_lt (h 0) continuous_const).inter
      ((isOpen_lt continuous_const (h 0)).union (isOpen_lt continuous_const (h 2)))
  · have e : Φ ∘ turnOver ∘ slabMap B.chart = (cylinder S).toBordismB.toOtherDiffeomorph.symm ∘
        ((cylinder S).toBordismB.toOtherDiffeomorph ∘ Φ) ∘ turnOver ∘ slabMap B.chart :=
      funext fun y => ((cylinder S).toBordismB.toOtherDiffeomorph.symm_apply_apply _).symm
    rw [e]
    exact (IntegralForm.isLocalDiffeomorph_of_preserves h1 h3 q).comp _ _
      ((cylinder S).toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)
  · linarith [((hσ k).2.2 t ht).1]

end Rings

/-- **Levels of rings.** -/
theorem exists_ringLevels : ∃ (σ : ℕ → Finset ℝ) (η : ℕ → ℝ), ∀ k, (σ k).card = k ∧ 0 < η k ∧
    ∀ t ∈ σ k, |t| + η k < 3 / 4 ∧ ∀ t' ∈ σ k, t ≠ t' → 2 * η k < |t - t'| := by
  refine ⟨fun k => (Finset.range k).image fun j : ℕ => (j : ℝ) / (2 * (k + 1)),
    fun k => 1 / (8 * (k + 1)), fun k => ⟨?_, by positivity, fun t ht => ?_⟩⟩
  · rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    simpa [show (2 * ((k : ℝ) + 1)) ≠ 0 by positivity, div_left_inj'] using h
  · have hk : (0 : ℝ) < k + 1 := by positivity
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hj
    refine ⟨?_, fun t' ht' hne => ?_⟩
    · rw [abs_of_nonneg (by positivity), div_add_div _ _ (by positivity) (by positivity),
        div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    · obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 ht'
      have h1 : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
        have : (j : ℤ) - j' ≠ 0 := fun h => hne (by rw [show j = j' by omega])
        exact_mod_cast Int.one_le_abs this
      rw [← sub_div, abs_div, abs_of_pos (show 0 < 2 * ((k : ℝ) + 1) by positivity), mul_one_div,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith

end FurtherTheorems.GraphLikeBasis

end
