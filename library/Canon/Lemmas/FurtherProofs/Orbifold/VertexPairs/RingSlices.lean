/-
The products of the circle and the boundaries of balls round the vertices as slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.DatumSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Join.ExistsRing
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalPoints
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.BallComplement
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CollarUnion
import Canon.Lemmas.FurtherProofs.WebHomology.RingFlat

/-!
# Rings round several vertices

Let `S` be the disjoint union of two-spheres with three cone points of order two, with a twisted
bundle.  The components of the product of `S` and the circle are slices, and their flat connections
are non-degenerate.

## Main result

* `FurtherProofs.WebHomology.Turnover.exists_isRing_sigma`
-/

open scoped Manifold Quaternion Real
open Set Function

noncomputable section

namespace FurtherProofs.WebHomology.Turnover

open Orbifold Orbifold.OrbifoldSpace Orbifold.Join

/-- The ring as a slice without perturbation. -/
private theorem exists_isRing_zero {TS : MetricFrame (𝓡 2) Turnover 2} {G : QuaternionBundle TS}
    (hG : ∀ s : Turnover, (lift s : Cover (𝓡 2) Turnover) ∉ regular → G.IsTwistedAt s) :
    ∃ (K : SliceDatum (𝓡 3)) (k : K.Slice → Turnover × Circle)
      (n : K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsRing (fun _ : Unit => K) G (fun _ => k) (fun _ => n) ∧
        Nonempty K.Slice ∧ K.term.IsRegular ∧ K.term = 0 := by
  obtain ⟨_, T, F, hF⟩ := exists_ring (by simp) G
  let _ := action
  have hr (x : Turnover × Circle) : ∃ j : OpenPartialHomeomorph (ℝ × Turnover) (Turnover × Circle),
      x ∈ j.target ∧ TS.cylinder.IsPositive T j := by
    obtain ⟨t, ht⟩ := Circle.exp_surjective x.2
    obtain ⟨e, he, he', hGF⟩ := hF (-t / (2 * π), x.1)
    have h1 : e (-t / (2 * π), x.1) = x := he'.eq_of_nhds.trans (Prod.ext rfl (by
      rw [← ht, mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_neg]))
    exact ⟨e, h1 ▸ e.map_source he, hGF.isPositive⟩
  have : IsNearlyDouble (𝓡 3) (Turnover × Circle) :=
    isLocallyDouble.prod.isNearlyDouble hr isFiniteQuotient_map.isSharp.prod
  let _ : MeasurableSpace (Turnover × Circle) := borel _
  have : BorelSpace (Turnover × Circle) := ⟨rfl⟩
  refine ⟨{ Slice := Turnover × Circle, frame := T, bundle := F, term := 0 }, id,
    fun _ => .refl ℝ ℍ[ℝ], IsRing.of_isDivision ⟨fun _ x => ?_, fun _ _ _ _ => rfl,
    fun p q h => Sigma.ext rfl (heq_of_eq h), fun x => ⟨⟨(), x⟩, rfl⟩⟩ hF, inferInstance,
    isRegular_zero_ring (isRigidRing hF (s := (Finset.univ : Finset (ℤˣ × ℤˣ)))
      (e := (1 : ℤˣ × ℤˣ)) fun {T₁ F₁} h => isFourfold fun p hp =>
        h.isTwistedAt_apply (mem_univ p) ?_), rfl⟩
  · exact ((MetricBundle.AgreesAlong.refl F.toMetricBundle).agreesAt (mem_univ x)).isCoveredAt
  · exact (hG p.2 hp).cylinder p.1

/-- **The rings round several vertices** are slices without perturbation, and their flat connections
are non-degenerate. -/
theorem exists_isRing_sigma {ι : Type} [OrbifoldSpace (𝓡 2) (Σ _ : ι, Turnover)]
    {S : MetricFrame (𝓡 2) (Σ _ : ι, Turnover) 2} {S₀ : MetricFrame (𝓡 2) Turnover 2}
    {G : QuaternionBundle S} (hS₀ : ∀ i, S₀.IsPositive S (summand (fun _ => Turnover) i))
    (hG : ∀ p, (lift p : Cover (𝓡 2) (Σ _ : ι, Turnover)) ∉ regular → G.IsTwistedAt p) :
    ∃ (K : ι → SliceDatum (𝓡 3)) (k : ∀ i, (K i).Slice → (Σ _ : ι, Turnover) × Circle)
      (n : ∀ i, (K i).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsRing K G k n ∧ (∀ i, Nonempty (K i).Slice) ∧
        (∀ i, (K i).term.IsRegular) ∧ ∀ i, (K i).term = 0 := by
  have hs (i : ι) (s : Turnover) : s ∈ (summand (fun _ : ι => Turnover) i).source := mem_univ s
  choose T₁ G₁ _ hG₁ using fun i => G.exists_carried (hS₀ i).symm
    (eq_univ_of_forall fun s => hs i s)
  choose K k n hK hK1 hK2 hK3 using fun i => exists_isRing_zero (G := G₁ i) fun s h =>
    (hG₁ i).symm.isCovered.isTwistedAt (hs i s)
      (hG _ fun h1 => h (((hG₁ i).symm.isPositive.lift_mem_regular_iff (hs i s)).1 h1))
  refine ⟨K, fun i y => (⟨i, (k i y).1⟩, (k i y).2), n, ⟨fun i x => ?_, fun i => (hK i).map_mul (),
    ⟨?_, ?_⟩⟩, hK1, hK2, hK3⟩
  · obtain ⟨θ, h1, h2⟩ := (hK i).isCoveredAt () x
    refine ⟨θ, h1, MetricBundle.AgreesAt.comp_isCoveredAt (F' := (G₁ i).cylinder.toMetricBundle)
      (f := fun p => (p.1, (⟨i, p.2⟩ : Σ _ : ι, Turnover))) ?_ h2⟩
    exact ((hG₁ i).symm.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id fun t _ => by
      show 0 < deriv id t
      simp).agreesAt ⟨mem_univ _, hs i _⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : i = j := congrArg Sigma.fst h1
    obtain ⟨⟩ := @(hK i).bijective.1 ⟨(), x⟩ ⟨(), y⟩
      (Prod.ext (eq_of_heq (Sigma.mk.inj_iff.1 h1).2) h2)
    rfl
  · rintro ⟨⟨i, s⟩, z⟩
    obtain ⟨⟨_, x⟩, hx⟩ := (hK i).bijective.2 (s, z)
    exact ⟨⟨i, x⟩, congrArg (fun q : Turnover × Circle => ((⟨i, q.1⟩ : Σ _ : ι, Turnover), q.2)) hx⟩

end FurtherProofs.WebHomology.Turnover
