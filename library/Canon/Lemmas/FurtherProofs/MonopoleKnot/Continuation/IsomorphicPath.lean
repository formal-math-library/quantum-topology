/-
Homotopies of continuation maps on isomorphic four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Carried
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Homotopic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Families

/-!
# Paths of equations on isomorphic four-manifolds

Let the monopole equations on a four-manifold correspond to those on an isomorphic one, for another
metric.  If these are the start of a path of equations that keep the allowed pairs, the continuation
maps of the first equation and of the end of the path are homotopic, up to the sign of the
isomorphism.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.exists_areHomotopic`: the homotopy.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.relates_equation`: the equations with
  the perturbations of the ends correspond to each other.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}
  {W : S.Continuation N N'} {C : Set (N.CriticalClass × N'.CriticalClass)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M'] {T' : MetricFrame I' M' 4}
  {S' : SpincBundle T'} {F : S'.Transport S} {W' : S'.Continuation N N'}
  {θ : ∀ k, (Continuation.slices N N' k).Slice → Circle}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace M'] [BorelSpace M'] in
/-- The equations with the perturbations of the ends correspond to each other. -/
theorem Transport.IsFlat.relates_equation (h : F.IsFlat W' W θ) :
    F.Relates (Ends.equation W' 1) (Ends.equation W F.metric) where
  metric_eq_one := rfl
  metric_eq := rfl
  term_eq {u} x hu := by
    simp only [Ends.equation_term, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => h.term_carry hu k x

/-- Equations which keep the allowed pairs for twice the forms of a range do so for the forms. -/
theorem IsFormRange.keeps {K : Set M}
    {B : Set (M → PairSpace)} (hB : S.IsFormRange K B) {Q : Equation T}
    (h : ∀ η ∈ B, W.Keeps C (Q.add fun _ => (2 : ℝ) • η)) {η : M → PairSpace} (hη : η ∈ B) :
    W.Keeps C (Q.add fun _ => η) := by
  have h1 := (hB.eventually_smul_mem (hB.isForm hη) (hB.tsupport_subset hη)).self_of_nhds
  rw [zero_smul] at h1
  simpa [smul_smul] using h _ (hB.convex.smul_mem_of_zero_mem h1 hη
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩)

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [I'.Boundaryless]
  [SigmaCompactSpace M'] [T2Space M']

/-- **A path of equations on an isomorphic four-manifold.** -/
theorem Transport.IsFlat.exists_areHomotopic (h : F.IsFlat W' W θ) {χ : ℤˣ} (hχ : F.HasSign W' W χ)
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 4) {K' : Set M'} (hK' : IsCompact K')
    (hKU' : ∀ U : Set M', IsClopen U → U.Nonempty → (U ∩ interior K').Nonempty)
    (hM' : ∀ U : Set M', IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W'.time x)
    {B' : Set (M' → PairSpace)} (hB' : S'.IsFormRange K' B') {K : Set M} (hK : IsCompact K)
    (hKK : F.map '' K' ⊆ K) {B : Set (M → PairSpace)} (hB : S.IsFormRange K B)
    {P' : S'.Family Unit} (hP' : P'.IsOver W') (hKP' : ∀ m, Disjoint K' (P'.neckTerm m).support)
    {P : S.Family ℝ} (hP : P.HasNecks W) (hKP : ∀ m, Disjoint K (P.neckTerm m).support)
    (hP₀ : ∀ l ∈ ({0, 1} : Set ℝ), ∃ Q : S.Family Unit, Q.IsOver W ∧ Q.equation () = P.equation l ∧
      ∀ m, Disjoint K (Q.neckTerm m).support)
    (hQ : F.Relates (P'.equation ()) (P.equation 0))
    (hk' : ∀ η ∈ B', W'.Keeps C ((P'.equation ()).add fun _ => (2 : ℝ) • η))
    (hk : ∀ l ∈ Icc (0 : ℝ) 1, ∀ η ∈ B, W.Keeps C ((P.equation l).add fun _ => (2 : ℝ) • η))
    {g} (hg : W'.IsMapOf (P'.equation ()) B' g) :
    ∃ g₁, W.IsMapOf (P.equation 1) B g₁ ∧ CountedDatum.AreHomotopic C g (χ • g₁) := by
  let e := F.map.toHomeomorphOfSourceEqUnivTargetEqUniv F.isGlobalIso.source_eq
    F.isGlobalIso.target_eq
  -- the components of the second manifold
  have hKU (U : Set M) (hU : IsClopen U) (hne : U.Nonempty) : (U ∩ interior K).Nonempty := by
    obtain ⟨x, hx, hxK⟩ := hKU' (e ⁻¹' U) (hU.preimage e.continuous) (hne.preimage e.surjective)
    exact ⟨e x, hx, interior_mono hKK (e.image_interior K' ▸ mem_image_of_mem e hxK)⟩
  have hM (U : Set M) (hU : IsClopen U) (hne : U.Nonempty) : ∃ x ∈ U, 0 < W.time x := by
    obtain ⟨x, hx, hx0⟩ := hM' (e ⁻¹' U) (hU.preimage e.continuous) (hne.preimage e.surjective)
    obtain ⟨k, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq hx0
    have h1 := (W'.mem_source_map k p).1 hp
    have h2 := W.isEndSystem.apply_map k p ((W.mem_source_map k p).2 h1)
    exact ⟨_, hx, h1.trans_eq (h2.symm.trans (congrArg W.time (h.map_eq k p h1)).symm)⟩
  -- the forms which correspond to allowed forms on the other side
  have hB₁ : S'.IsFormRange K' {η ∈ B' | ∃ ζ ∈ B, ∀ x, η x = F.value x (ζ (F.map x))} := by
    refine ⟨?_, fun h => hB'.isForm h.1, fun h => hB'.tsupport_subset h.1, fun {η} hη hηK => ?_⟩
    · rintro η ⟨hη, ζ, hζ, h1⟩ η' ⟨hη', ζ', hζ', h1'⟩ a b ha hb hab
      exact ⟨hB'.convex hη hη' ha hb hab, _, hB.convex hζ hζ' ha hb hab, fun x => by
        simp [h1, h1']⟩
    · let ζ (y : M) : PairSpace := (F.value (F.equiv.symm y)).symm (η (F.equiv.symm y))
      have h1 (x : M') : η x = F.value x (ζ (F.map x)) := by
        have h2 : F.equiv.symm (F.map x) = x := F.equiv.symm_apply_apply x
        simp only [ζ, h2, ContinuousLinearEquiv.apply_symm_apply]
      have h2 : S.IsForm ζ := F.isForm_value_iff.1 (funext h1 ▸ hη)
      have h3 : tsupport ζ ⊆ K := closure_minimal (fun y hy => hKK ⟨F.equiv.symm y, hηK
        (subset_tsupport η fun h3 => hy ((congrArg _ h3).trans (map_zero _))),
          F.equiv.apply_symm_apply y⟩) hK.isClosed
      filter_upwards [hB'.eventually_smul_mem hη hηK, hB.eventually_smul_mem h2 h3] with c hc hc'
      exact ⟨hc, _, hc', fun x => by simp [h1]⟩
  obtain ⟨g', hg'⟩ := Continuation.exists_isMapOf hK' hKU' hM' hB₁ hP' hKP' fun η hη =>
    hB'.keeps hk' hη.1
  have h1 : CountedDatum.AreHomotopic C g g' := by
    refine hg.areHomotopic hE' hK' hKU' hM' hB' hP'.hasNecks hKP' (l' := ()) (fun _ _ => hk') ?_
    obtain ⟨Q, hr, ho, ⟨η, hη, h1⟩, h2⟩ := hg'
    exact ⟨Q, hr, ho, ⟨η, hη.1, h1⟩, h2⟩
  -- the other side
  obtain ⟨Q₀, hQ₀, h2, -⟩ := hP₀ 0 (.inl rfl)
  obtain ⟨Q₁, hQ₁, h3, hKQ₁⟩ := hP₀ 1 (.inr rfl)
  have h4 := hχ.isMapOf h (h2.symm ▸ hQ) hQ₀ (fun _ => hB.isForm) (fun _ hη => hη.2) hg'
  obtain ⟨g₁, hg₁⟩ := Continuation.exists_isMapOf hK hKU hM hB hQ₁ hKQ₁ fun η =>
    hB.keeps (h3.symm ▸ hk 1 ⟨zero_le_one, le_rfl⟩)
  rw [h2] at h4
  rw [h3] at hg₁
  have h5 := (h4.areHomotopic hE hK hKU hM hB hP hKP (fun z hz =>
    hk z (segment_eq_Icc (zero_le_one (α := ℝ)) ▸ hz)) hg₁).smul χ
  rw [smul_smul, Int.units_mul_self, one_smul] at h5
  exact ⟨g₁, hg₁, h1.trans h5⟩

end FurtherProofs.MonopoleKnot.SpincBundle
