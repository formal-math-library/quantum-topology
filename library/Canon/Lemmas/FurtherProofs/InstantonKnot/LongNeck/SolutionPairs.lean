/-
Pairs of solutions on the halves of a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.FamilyNumber
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Parts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MatchedPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LimitGap

/-!
# Pairs of solutions on the halves of a long neck

Let the numbers of regular solutions on both halves of a long neck be finite.  Then there are
finitely many pairs of regular solutions with the same limits on the neck, up to gauge
transformations of the halves with the same limits there.  Each pair of classes with equivalent
limits on the neck belongs to as many of them as there are signs on the necks, modulo those which
are products of locally constant signs on the halves.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsRegularPair`: pairs of regular solutions.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_mem_target`: components have ends.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isCritical_of_isSolution`: solutions
  with limits.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isCritical_of_isRegular`: regular
  solutions with limits.
* `FurtherProofs.InstantonKnot.LongNeck.haveMatchedPairs`: transforms of two solutions.
* `FurtherProofs.InstantonKnot.LongNeck.exists_regularPairs`: the pairs.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- A sum over pairs, with further indices of which the terms do not depend. -/
private theorem sum_eq_card_mul {α β γ : Type*} [Fintype γ] {A : Finset α} {B : Finset β} {a : ℤ}
    {f : α → ℤ} {g : β → ℤ} {h : A × B → γ → ℤ} (hh : ∀ p q, h p q = a * (f p.1 * g p.2)) :
    ∑ p : (A × B) × γ, h p.1 p.2 = Nat.card γ * (a * ((∑ x ∈ A, f x) * ∑ x ∈ B, g x)) := by
  have h1 : ∑ p : A × B, a * (f p.1 * g p.2) = a * ((∑ x ∈ A, f x) * ∑ x ∈ B, g x) := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type, ← Finset.sum_coe_sort A, ← Finset.sum_coe_sort B,
      Finset.sum_mul_sum]
  rw [Fintype.sum_prod_type_right]
  simp only [hh, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

omit [J.Boundaryless] in
/-- **Each component has an end**, if each open and closed set has a point of positive time. -/
theorem QuaternionBundle.Ends.exists_mem_target (W : F.Ends N ε)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (x : M) :
    ∃ y ∈ connectedComponent x, ∃ k, y ∈ (W.endAt k).map.target := by
  have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨y, hy, h0⟩ := hM _ isClopen_connectedComponent ⟨x, mem_connectedComponent⟩
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h0
  exact ⟨_, hy, k, (W.endAt k).map.map_source hp⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Finite κ]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Family F Λ}
  {c : Λ → (M → FormSpace) → Φ} {x : ∀ k, (N k).CriticalClass} {z : Λ × (M → FormSpace)}

omit [SigmaCompactSpace M] in
/-- **Transforms of solutions** which have limits at the ends are solutions, and their limits are
critical connections of the same classes. -/
theorem QuaternionBundle.Ends.exists_isCritical_of_isSolution (hP : P.IsCylindrical W)
    (hc : F.theory.IsCondition c) (hN : ∀ k, (N k).IsMorse)
    (hz : (P.problem c).IsSolution z) (hx : z.2 ∈ W.withLimits x)
    {A : M → FormSpace} (hA : F.IsGaugeEquivalent z.2 A)
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : W.IsAsymptotic A B) :
    (P.problem c).IsSolution (z.1, A) ∧
      ∃ B' : ∀ k, {B // (N k).term.IsCritical B}, (∀ k, (B' k).1 = B k) ∧
        (fun k => (⟦B' k⟧ : (N k).CriticalClass)) = x ∧ A ∈ W.near B' := by
  have (k : κ) : ConnectedSpace (N k).Slice := (hN k).connectedSpace
  obtain ⟨g, hg, B₀, hB₀, h⟩ := W.exists_isAsymptotic (fun k => (hN k).isRegular) hz.isField.1 hx
    (hP.isAdapted.exists_isSolutionAfter hz.isField.1 hz.equation_eq_zero)
  have hA' : F.IsConnection A := by
    obtain ⟨v, hv, rfl⟩ := hA
    exact hz.isField.1.gaugeTransform hv
  obtain ⟨B', hB', h'⟩ := h.exists_isCritical (hz.isField.1.gaugeTransform hg)
    (fun k => (hN k).isRegular) (.trans (.symm ⟨g, hg, rfl⟩) hA) hB
  have h1 : A ∈ W.near B' := Ends.IsAsymptotic.mem_near ((funext hB').symm ▸ hB) hA'
  have h2 : F.theory.IsField A := by
    obtain ⟨A₀, R₀, hA₀, h2, h3⟩ := id h1
    obtain ⟨C, hC⟩ := W.exists_norm_le (x := x) hA₀ fun k => ⟨B' k, (h' k).trans (hB₀ k), h3 k⟩
    obtain ⟨D, hD⟩ := h2.2
    exact ⟨hA', D + C, fun x => by simpa using norm_add_le_of_le (hD x) (hC x)⟩
  exact ⟨Family.isSolution_of_isGaugeEquivalent hc hz h2 hA, B', hB',
    funext fun k => (h' k).trans (hB₀ k), h1⟩

omit [SigmaCompactSpace M] in
/-- Transforms of solutions which have limits at the ends have the same dimension and the same
limits. -/
theorem QuaternionBundle.Ends.mem_solutions_of_isAsymptotic (hP : P.IsCylindrical W)
    (hc : F.theory.IsCondition c) (hN : ∀ k, (N k).IsMorse) {d : ℤ}
    (hz : z ∈ (P.problem c).solutions (W.ofDimension (P.problem c) x d))
    {A : M → FormSpace} (hA : F.IsGaugeEquivalent z.2 A)
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : W.IsAsymptotic A B) :
    (z.1, A) ∈ (P.problem c).solutions (W.ofDimension (P.problem c) x d) := by
  obtain ⟨h, B', -, rfl, h'⟩ := exists_isCritical_of_isSolution hP hc hN hz.1 hz.2.1 hA hB
  exact ⟨h, W.near_subset B' h', Problem.HasDimension.of_isGaugeEquivalent
    (P.isGaugeInvariant_problem hc) hz.1.isField h.isField hA hz.2.2⟩

/-- **Transforms of regular solutions** which have limits at the ends are regular solutions, and
their limits are critical connections of the same classes. -/
theorem QuaternionBundle.Ends.exists_isCritical_of_isRegular (hP : P.IsCylindrical W)
    (hc : F.theory.IsCondition c) (hN : ∀ k, (N k).IsMorse)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hz : (P.problem c).IsSolution z) (hx : z.2 ∈ W.withLimits x) (hr : (P.problem c).IsRegular z)
    {A : M → FormSpace} (hA : F.IsGaugeEquivalent z.2 A)
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : W.IsAsymptotic A B) :
    ((P.problem c).IsSolution (z.1, A) ∧ (P.problem c).IsRegular (z.1, A) ∧ ∃ C, F.HasGap A C) ∧
      ∃ B' : ∀ k, {B // (N k).term.IsCritical B}, (∀ k, (B' k).1 = B k) ∧
        (fun k => (⟦B' k⟧ : (N k).CriticalClass)) = x ∧ A ∈ W.near B' := by
  obtain ⟨h, B', hB', hx', h'⟩ := exists_isCritical_of_isSolution hP hc hN hz hx hA hB
  exact ⟨⟨h, hr.of_isGaugeEquivalent (P.isGaugeInvariant_problem hc) hz.isField h.isField hA,
    W.exists_hasGap hM (fun k B _ φ hφ h0 h => (hN k).isRegular.eq_zero_of_covForm B.2
      ⟨hφ, .of_compactSpace _, h0⟩ h) h.isField.1 (W.near_subset B' h')⟩, B', hB', hx', h'⟩

end Limits

namespace LongNeck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {Q' : Family F' Λ'}
  {Q'' : Family F'' Λ''}
  {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}

/-- The pair `p` consists of regular solutions on the halves with the limits `x` and `y` at the
outer ends and with parameters in `U'` and `U''`.  On the neck they have the same limits, of the
classes `u`. -/
structure IsRegularPair (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε'))
    (P' : Problem F'.theory Λ' Φ') (P'' : Problem F''.theory Λ'' Φ'') (U' : Set Λ') (U'' : Set Λ'')
    (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass) (u : ∀ k, (K k).CriticalClass)
    (p : (Λ' × (L → FormSpace)) × (Λ'' × (R → FormSpace))) : Prop where
  mem_left : p.1 ∈ P'.solutions {z | z.2 ∈ W'.withLimits (Sum.rec u x) ∧ z.1 ∈ U'}
  mem_right : p.2 ∈ P''.solutions {z | z.2 ∈ W''.withLimits (Sum.rec u y) ∧ z.1 ∈ U''}
  isRegular_left : P'.IsRegular p.1
  isRegular_right : P''.IsRegular p.2
  areMatched : W'.AreMatched W'' p.1.2 p.2.2

variable (hK : ∀ k, (K k).IsMorse) (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
  (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
  (hQ' : Q'.IsCylindrical W') (hQ'' : Q''.IsCylindrical W'') {x : ∀ k, (N k).CriticalClass}
  {y : ∀ k, (N' k).CriticalClass}
include hK hN hN' hL hR hQ' hQ''

omit [SigmaCompactSpace L] [SigmaCompactSpace R] [NormedSpace ℝ Φ'] [NormedSpace ℝ Φ''] in
/-- **Matched pairs of transforms of solutions** whose limits on the neck are equivalent. -/
theorem haveMatchedPairs {u : ∀ k, (K k).CriticalClass} {z' : Λ' × (L → FormSpace)}
    {z'' : Λ'' × (R → FormSpace)} (hz' : (Q'.problem c').IsSolution z')
    (hx : z'.2 ∈ W'.withLimits (Sum.rec u x)) (hz'' : (Q''.problem c'').IsSolution z'')
    (hy : z''.2 ∈ W''.withLimits (Sum.rec u y)) (h : W'.CanBeJoined W'' z'.2 z''.2) :
    W'.HaveMatchedPairs W'' z'.2 z''.2 := by
  have hKN : ∀ k, (Sum.elim K N k).IsMorse := Sum.rec hK hN
  have hKN' : ∀ k, (Sum.elim K N' k).IsMorse := Sum.rec hK hN'
  have h1 (k) : ConnectedSpace (Sum.elim K N k).Slice := (hKN k).connectedSpace
  have h2 (k) : ConnectedSpace (Sum.elim K N' k).Slice := (hKN' k).connectedSpace
  obtain ⟨g, hg, B, hB, hgB⟩ := W'.exists_isAsymptotic (fun k => (hKN k).isRegular) hz'.isField.1 hx
    (hQ'.isAdapted.exists_isSolutionAfter hz'.isField.1 hz'.equation_eq_zero)
  obtain ⟨g', hg', B', hB', hgB'⟩ := W''.exists_isAsymptotic (fun k => (hKN' k).isRegular)
    hz''.isField.1 hy (hQ''.isAdapted.exists_isSolutionAfter hz''.isField.1 hz''.equation_eq_zero)
  obtain ⟨θ, hθ, hθ', hθ''⟩ := (h.of_isGaugeEquivalent ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩).haveMatchedPairs
    (W'.exists_mem_target hL) (W''.exists_mem_target hR)
    (hz'.isField.1.gaugeTransform hg) (hz''.isField.1.gaugeTransform hg') hgB hgB'
    (fun k => (hKN k).isRegular.exists_hasGap (B k).2)
    (fun k => (hKN' k).isRegular.exists_hasGap (B' k).2)
    fun k => Quotient.exact ((hB (.inl k)).trans (hB' (.inl k)).symm)
  exact ⟨θ, fun q => ⟨.trans ⟨g, hg, rfl⟩ (hθ q).1, .trans ⟨g', hg', rfl⟩ (hθ q).2.1, (hθ q).2.2⟩,
    hθ', fun p h1 h2 => hθ'' p (.trans (.symm ⟨g, hg, rfl⟩) h1) (.trans (.symm ⟨g', hg', rfl⟩) h2)⟩

/-- **Representatives of all pairs** of regular solutions with the same limits on the neck. -/
theorem exists_regularPairs (hW : ∀ a b, W'.CanBeJoined W'' a b) (hc' : F'.theory.IsCondition c')
    (hc'' : F''.theory.IsCondition c'')
    {U' : Set Λ'} {U'' : Set Λ''} {σ' : (∀ k, (K k).CriticalClass) → Λ' × (L → FormSpace) → ℤ}
    {σ'' : (∀ k, (K k).CriticalClass) → Λ'' × (R → FormSpace) → ℤ}
    (hf' : ∀ u, (Q'.problem c').IsCounted
      {z | z.2 ∈ W'.withLimits (Sum.rec u x) ∧ z.1 ∈ U'} (σ' u))
    (hf'' : ∀ u, (Q''.problem c'').IsCounted
      {z | z.2 ∈ W''.withLimits (Sum.rec u y) ∧ z.1 ∈ U''} (σ'' u)) :
    ∃ S : Finset ((∀ k, (K k).CriticalClass) × ((Λ' × (L → FormSpace)) × (Λ'' × (R → FormSpace)))),
      (∀ j ∈ S, IsRegularPair W' W'' (Q'.problem c') (Q''.problem c'') U' U'' x y j.1 j.2) ∧
      (∀ j ∈ S, ∀ k ∈ S, j.2.1.1 = k.2.1.1 → j.2.2.1 = k.2.2.1 →
        W'.IsJointlyEquivalent W'' (j.2.1.2, j.2.2.2) (k.2.1.2, k.2.2.2) → j = k) ∧
      (∀ u p, IsRegularPair W' W'' (Q'.problem c') (Q''.problem c'') U' U'' x y u p →
        ∃ j ∈ S, j.2.1.1 = p.1.1 ∧ j.2.2.1 = p.2.1 ∧
          W'.IsJointlyEquivalent W'' (j.2.1.2, j.2.2.2) (p.1.2, p.2.2)) ∧
      ∀ a : (∀ k, (K k).CriticalClass) → ℤ, ∑ j ∈ S, a j.1 * (σ' j.1 j.2.1 * σ'' j.1 j.2.2) =
        Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') * ∑ᶠ u, a u * ((Q'.problem c').count
          {z | z.2 ∈ W'.withLimits (Sum.rec u x) ∧ z.1 ∈ U'} (σ' u) * (Q''.problem c'').count
            {z | z.2 ∈ W''.withLimits (Sum.rec u y) ∧ z.1 ∈ U''} (σ'' u)) := by
  classical
  have hK₀ (k) : Finite (K k).CriticalClass := (hK k).finite
  have hf₁ : Fintype (∀ k, (K k).CriticalClass) := .ofFinite _
  have hf₂ : Fintype ((η → ℤˣ) ⧸ W'.neckSigns W'') := .ofFinite _
  choose R' hR' hR'' using fun u => (hf' u).exists_finset
  choose R₂ hR₂ hR₂' using fun u => (hf'' u).exists_finset
  choose θ hθ hθ' hθ'' using fun u (r : R' u × R₂ u) => haveMatchedPairs hK hN hN' hL hR hQ' hQ''
    (u := u) (hR' u r.1 r.1.2).1.1 (hR' u r.1 r.1.2).1.2.1 (hR₂ u r.2 r.2.2).1.1
    (hR₂ u r.2 r.2.2).1.2.1 (hW _ _)
  let φ (j : Σ u, (R' u × R₂ u) × ((η → ℤˣ) ⧸ W'.neckSigns W'')) : (∀ k, (K k).CriticalClass) ×
      ((Λ' × (L → FormSpace)) × (Λ'' × (R → FormSpace))) :=
    (j.1, (j.2.1.1.1.1, (θ j.1 j.2.1 j.2.2).1), (j.2.1.2.1.1, (θ j.1 j.2.1 j.2.2).2))
  have hKN : ∀ k, (Sum.elim K N k).IsMorse := Sum.rec hK hN
  have hKN' : ∀ k, (Sum.elim K N' k).IsMorse := Sum.rec hK hN'
  have h1 (j) : IsRegularPair W' W'' (Q'.problem c') (Q''.problem c'') U' U'' x y (φ j).1
      (φ j).2 := by
    obtain ⟨h3, h4, h5⟩ := hθ j.1 j.2.1 j.2.2
    obtain ⟨B, B', hB, hB', -⟩ := id h5
    obtain ⟨⟨hz, hr⟩, hz', hr'⟩ := And.intro (hR' j.1 _ j.2.1.1.2) (hR₂ j.1 _ j.2.1.2.2)
    obtain ⟨⟨h6, h7, -⟩, B₁, -, hx, h8⟩ := Ends.exists_isCritical_of_isRegular hQ' hc' hKN hL hz.1
      hz.2.1 hr h3 hB
    obtain ⟨⟨h9, h10, -⟩, B₂, -, hy, h11⟩ := Ends.exists_isCritical_of_isRegular hQ'' hc'' hKN' hR
      hz'.1 hz'.2.1 hr' h4 hB'
    exact ⟨⟨h6, hx ▸ W'.near_subset _ h8, hz.2.2⟩, ⟨h9, hy ▸ W''.near_subset _ h11, hz'.2.2⟩, h7,
      h10, h5⟩
  have h2 (j k) (h2 : (φ j).2.1.1 = (φ k).2.1.1) (h3 : (φ j).2.2.1 = (φ k).2.2.1)
      (h : W'.IsJointlyEquivalent W'' ((φ j).2.1.2, (φ j).2.2.2) ((φ k).2.1.2, (φ k).2.2.2)) :
      j = k := by
    obtain ⟨g, hg, g', hg', -, h4, h5⟩ := id h
    obtain ⟨A₀, R₀, hA₀, h6, h7⟩ := (h1 j).mem_left.2.1
    have h8 := Ends.eq_of_mem_withLimits
      (⟨A₀, R₀, hA₀, h6.of_isGaugeEquivalent ⟨g, hg, h4⟩, h7⟩ : _ ∈ W'.withLimits _)
      (h1 k).mem_left.2.1
    obtain ⟨u, ⟨r, r₂⟩, q⟩ := j
    obtain ⟨u', ⟨r', r₂'⟩, q'⟩ := k
    obtain rfl : u = u' := funext fun k => congrFun h8 (.inl k)
    have h9 := h1 ⟨u, (r', r₂'), q'⟩
    obtain rfl : r = r' := Subtype.ext <| (hR'' u _ h9.mem_left h9.isRegular_left).unique
      ⟨r.2, h2, .trans (hθ u (r, r₂) q).1 ⟨g, hg, h4⟩⟩ ⟨r'.2, rfl, (hθ u (r', r₂') q').1⟩
    obtain rfl : r₂ = r₂' := Subtype.ext <| (hR₂' u _ h9.mem_right h9.isRegular_right).unique
      ⟨r₂.2, h3, .trans (hθ u (r, r₂) q).2.1 ⟨g', hg', h5⟩⟩ ⟨r₂'.2, rfl, (hθ u (r, r₂') q').2.1⟩
    obtain rfl := hθ' u (r, r₂) q q' h
    rfl
  refine ⟨Finset.univ.image φ, fun j hj => ?_, fun j hj k hk => ?_, fun u p hp => ?_, fun a => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hj
    exact h1 j
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hk
    exact fun h3 h4 h5 => congrArg φ (h2 j k h3 h4 h5)
  · obtain ⟨r, ⟨hr, hr1, hr2⟩, -⟩ := hR'' u p.1 hp.mem_left hp.isRegular_left
    obtain ⟨r₂, ⟨hr₂, hr3, hr4⟩, -⟩ := hR₂' u p.2 hp.mem_right hp.isRegular_right
    obtain ⟨q, hq⟩ := hθ'' u (⟨r, hr⟩, ⟨r₂, hr₂⟩) (p.1.2, p.2.2) hr2 hr4 hp.areMatched
    exact ⟨φ ⟨u, (⟨r, hr⟩, ⟨r₂, hr₂⟩), q⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hr1, hr3,
      hq⟩
  · rw [Finset.sum_image fun j _ k _ hjk => h2 j k (by rw [hjk]) (by rw [hjk]) (by
      rw [hjk]
      exact ⟨1, one_mem _, 1, one_mem _, fun δ hδ => ⟨0, fun k t t' y _ _ => by simpa using hδ.le⟩,
        gaugeTransform_one _, gaugeTransform_one _⟩), finsum_eq_sum_of_fintype, Finset.mul_sum,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h3 (r : R' u × R₂ u) (q) : a u * (σ' u (φ ⟨u, r, q⟩).2.1 * σ'' u (φ ⟨u, r, q⟩).2.2) =
        a u * (σ' u r.1 * σ'' u r.2) := by
      rw [((hf' u).eq_of_isGaugeEquivalent _ (hR' u _ r.1.2).1 _ (h1 ⟨u, r, q⟩).mem_left rfl
        (hθ u r q).1 (hR' u _ r.1.2).2).2, ((hf'' u).eq_of_isGaugeEquivalent _ (hR₂ u _ r.2.2).1 _
        (h1 ⟨u, r, q⟩).mem_right rfl (hθ u r q).2.1 (hR₂ u _ r.2.2).2).2]
    refine (sum_eq_card_mul h3).trans ?_
    rw [(Q'.problem c').count_eq_sum (hf' u).eq_of_isGaugeEquivalent (hR' u) (hR'' u),
      (Q''.problem c'').count_eq_sum (hf'' u).eq_of_isGaugeEquivalent (hR₂ u) (hR₂' u)]

end LongNeck

end FurtherProofs.InstantonKnot
