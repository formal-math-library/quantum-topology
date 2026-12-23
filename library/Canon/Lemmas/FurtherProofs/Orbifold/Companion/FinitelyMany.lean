/-
Finitely many bundles over a four-orbifold carry solutions of small dimension.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.EndConstants
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.OneBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RelativeBreaks
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.InnerPart

/-!
# Finitely many bundles with solutions

Solutions of small dimension may live on different bundles over a four-orbifold with cylindrical
ends, which are the same on the ends.  If the parameters of the solutions converge, then almost all
of these bundles are isomorphic, by a gauge transformation far out.

## Main results

* `FurtherProofs.Orbifold.Family.HasRegluedDimensions.eventually_areIsomorphicAlong`: almost all
  bundles are isomorphic.
* `FurtherProofs.Orbifold.Family.HasRegluedDimensions.exists_areIsomorphicAlong`: two of
  infinitely many bundles are isomorphic.
-/

open scoped Manifold Topology
open Set Filter Module
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type} [Finite κ]
  {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε}
  {C C₀ : Set M} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {ν m : ℕ} {U : Set Λ} {ι : Type} {T' : ι → MetricFrame I M 4}
  {F' : ∀ n, QuaternionBundle (T' n)} {z : ι → Λ × (M → FormSpace)}
  {x : ι → ∀ k, (N k).CriticalClass} (hC₀ : IsClosed C₀)
  (hWC₀ : ∀ x, 0 < W.time x → x ∈ C₀) (hC : C₀ ⊆ C)
  (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y) (hM : IsSharp I M)
  (hI : ∀ x : M, ¬IsClopenOnStrata I {x}) (hI' : ∀ x : M, HasSignChart 4 I x)
  {hPC₀ : P.IsWithin C₀} {hF : ∀ n, (F' n).IsRelative F C₀}
  (h : ∀ n, ((hF n).carryFamily hC₀ hPC₀).HasRegluedDimensions ((hF n).ends W hWC₀) C U m)
  (hν : HasIndexStep ν I M) (hP : P.IsCylindrical W)
  (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {r : ℝ} (hr : 0 < r)
  (hPr : P.IsWithin {x | r ≤ W.time x}) (hN : ∀ k, (N k).IsMorse)
include hC hWC hM hI hI' h hν hP hW hr hPr hN

/-- **Solutions of small dimension** live on isomorphic bundles if their parameters converge. -/
theorem Family.HasRegluedDimensions.eventually_areIsomorphicAlong {l : Ultrafilter ι} {ρ : ι → ℝ}
    (hρ : Tendsto ρ l atTop) {l₀ : Λ} (hl₀ : l₀ ∈ U) (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀))
    {d : ι → ℤ} (hd : ∀ n, d n < ν + m)
    (hz : ∀ n, z n ∈ (((hF n).carryFamily hC₀ hPC₀).problem fun _ _ => ()).solutions
      (((hF n).ends W hWC₀).ofDimension (((hF n).carryFamily hC₀ hPC₀).problem fun _ _ => ())
        (x n) (d n))) :
    ∀ᶠ m in l, ∀ᶠ n in l, F.AreIsomorphicAlong {x | r ≤ W.time x} (F' m) (F' n) := by
  have := Fintype.ofFinite κ
  have hN' (k : κ) := (hN k).isRegular
  have (k : κ) : Finite (N k).CriticalClass := (N k).term.finite_criticalClass (hN' k)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ∀ᶠ n in l, x n = x₀ :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun n => ⟨_, rfl⟩)
  -- the charges
  obtain ⟨c₀, hc₀⟩ := hP.exists_hasIndices (l := l) hC₀ hWC₀ hM hI hI' hN' hPC₀
    (fun U hU hne => hWC U hU (hne.mono (inter_subset_inter_right U hC))) hF
  have hq : ∀ᶠ n in l, (F' n).charge (z n).2 ≤ (ν + m - 1 - c₀ x₀ - finrank ℝ Λ) / 4 := by
    filter_upwards [hc₀, hx₀] with n h₀ hx
    have hP' := hP.carry_of_isRelative (hF n) hC₀ hPC₀ hWC₀
    obtain ⟨hs, hx', hd'⟩ := hz n
    obtain ⟨d', h1, h2⟩ := h₀.exists_hasDimension hN' hP'.isAdapted
      ((F' n).theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) (hP'.isStraight _)
        hs.isField hs.equation_eq_zero hx'
    have h3 : (d n : ℝ) + 1 ≤ ν + m := by exact_mod_cast hd n
    rw [Ends.hasDimension_eq hd' h1, h2, hx, finrank_zero_of_subsingleton (M := Unit)] at h3
    push_cast at h3
    linarith
  have hA (n : ι) : (F' n).IsConnection (z n).2 := (hz n).1.isField.1
  have he (n : ι) := (hz n).1.equation_eq_zero
  obtain ⟨t, u, q, B, c', hc', hnear, hbr⟩ := hP.isAdapted.exists_areNearUntil hN' hC₀ hPC₀ hWC₀ hF
    hρ hl hA he (hx₀.mono fun n hn => hn ▸ (hz n).2.1) hq
  -- the dimension up to the quiet times
  obtain ⟨c₁, c, h₁, hc, hadd, hadd₁⟩ := Ends.exists_hasIndices W hN' hP.isAdapted
    (Q := fun k => (N k).perturbation) fun k => ⟨0, fun i A _ t y _ => by
      rcases i with i | i <;> exact one_smul ℝ _⟩
  have hcc : c₀ x₀ - c₀ u = c₁ x₀ - c₁ u := by
    obtain ⟨δ, hδ⟩ := (eventually_all.2 fun k => (N k).eventually_hasGap).exists
    obtain ⟨n, h₀⟩ := hc₀.exists
    have hP' := hP.carry_of_isRelative (hF n) hC₀ hPC₀ hWC₀
    rw [h₀.eq_innerPart_add hN' hP'.isAdapted hδ, h₀.eq_innerPart_add hN' hP'.isAdapted hδ,
      h₁.eq_innerPart_add hN' hP.isAdapted hδ, h₁.eq_innerPart_add hN' hP.isAdapted hδ]
    ring
  choose e he' using fun k => (hbr k).exists_nat ((hN k).isGrading (hc k) (hadd k))
  have h1 := hadd₁ u x₀
  have h2 := Finset.sum_congr (rfl : (Finset.univ : Finset κ) = Finset.univ) fun k _ => he' k
  rw [finsum_eq_sum_of_fintype] at h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have h3 : (0 : ℝ) ≤ ∑ k, (e k : ℝ) := Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  have h4 := le_of_tendsto hc' hq
  exact (exists_areIsomorphicAlong_or_le hC₀ hWC₀ hC hWC hM hI hI' h hν hP hW hr hPr hN' hl₀ hl hA
    (fun r => .of_forall fun n x _ => congrFun (he n) x) hnear hc₀).resolve_right
      (not_le.2 (by rw [finsum_eq_sum_of_fintype]; linarith))

/-- **Finitely many bundles** carry solutions of small dimension: among infinitely many of them two
are isomorphic. -/
theorem Family.HasRegluedDimensions.exists_areIsomorphicAlong [Infinite ι] (hU : IsCompact U)
    {d : ℤ} (hd : d < ν + m)
    (hz : ∀ n, z n ∈ (((hF n).carryFamily hC₀ hPC₀).problem fun _ _ => ()).solutions
      (((hF n).ends W hWC₀).ofDimension (((hF n).carryFamily hC₀ hPC₀).problem fun _ _ => ())
        (x n) d) ∧ (z n).1 ∈ U) :
    ∃ m n, m ≠ n ∧ F.AreIsomorphicAlong {x | r ≤ W.time x} (F' m) (F' n) := by
  set f := Infinite.natEmbedding ι
  obtain ⟨l₀, hl₀, hl⟩ := hU.ultrafilter_le_nhds ((hyperfilter ℕ).map fun n => (z (f n)).1)
    (tendsto_principal.2 (.of_forall fun n => (hz (f n)).2))
  obtain ⟨m, hm⟩ := (eventually_areIsomorphicAlong (F' := fun n => F' (f n)) hC₀ hWC₀ hC hWC hM hI
    hI' (fun n => h (f n)) hν hP hW hr hPr hN
      (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop) hl₀ hl (fun _ => hd)
        fun n => (hz (f n)).1).exists
  obtain ⟨n, hn, hne⟩ := (hm.and (hyperfilter_le_cofinite (eventually_cofinite_ne m))).exists
  exact ⟨f m, f n, fun h => hne (f.injective h).symm, hn⟩

end FurtherProofs.Orbifold
