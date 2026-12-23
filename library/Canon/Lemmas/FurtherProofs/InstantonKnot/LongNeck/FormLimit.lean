/-
Integrals of products of forms over the solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ClassValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ClosedPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Tail
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FunctionIntegrand

/-!
# Integrals of products of forms on long necks

Two forms on the halves of a long neck have a product on the long neck.  On longer and longer necks
its integral over the solutions tends to the sum, over the limits on the neck, of the products of
the integrals of the two forms.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_integral_wedge`
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_integral_wedge_of_time_pos`:
  manifolds with ends.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_integral_wedge_of_isEmpty`: closed
  manifolds.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)
open Finset.HasAntidiagonal (antidiagonal)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [I.Boundaryless]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ]
  [Finite κ'] {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass}
  {o' : ∀ x, (P'.family Unit).Signs (W'.withLimits x)}
  {o'' : ∀ x, (P''.family Unit).Signs (W''.withLimits x)}
  {o : ∀ i x, ((P i).family Unit).Signs ((W i).withLimits x)}
  {k j : ℕ} {Ω' : SectionForm L FormSpace k} {dΩ' : SectionForm L FormSpace (k + 1)}
  {Ω'' : SectionForm R FormSpace j} {dΩ'' : SectionForm R FormSpace (j + 1)}

/-- The limit of the integrals, if the signs do not depend on the neck. -/
private theorem tendsto_integral_wedge_of_eq [l.IsCountablyGenerated]
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hM : (∀ i, ∀ U : Set (M i), IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W i).time y) ∨
      IsEmpty κ ∧ IsEmpty κ' ∧ ∀ i, PreconnectedSpace (M i)) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3) (hkj : k + j ≤ 7)
    (hP' : W'.IsRegularUpTo P' (k + j : ℕ)) (hP'' : W''.IsRegularUpTo P'' (k + j : ℕ))
    (hP : ∀ᶠ i in l, (W i).IsRegularUpTo (P i) (k + j : ℕ)) (hs' : P'.IsSmoothTerm)
    (hs'' : P''.IsSmoothTerm)
    (hj : ∀ (u : ∀ k, (K k).CriticalClass), ∀ p ∈ antidiagonal (k + j),
      ∀ (a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) p.1))
        (b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) p.2)),
          W'.CanBeJoined W'' a.field b.field)
    (hΩ' : F'.IsIntegrand (W'.solutions P') Ω' dΩ')
    (hΩ'' : F''.IsIntegrand (W''.solutions P'') Ω'' dΩ'') (ho' : ∀ x, (o' x).IsInvariant)
    (ho'' : ∀ x, (o'' x).IsInvariant) (ho : ∀ i x, (o i x).IsInvariant)
    (hi : ∀ᶠ i in l, (W i).IsIntegrable (o i (allLimits x y)) ((X i).wedge Ω' Ω''))
    {c : (∀ k, (K k).CriticalClass) → ℤ}
    (hχ : ∀ (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
      (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) →
      (∀ k, (⟦B (.inr k)⟧ : (N k).CriticalClass) = x k) →
      (∀ k, (⟦B' (.inr k)⟧ : (N' k).CriticalClass) = y k) →
      Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
        (h.isGluedProblem i).left.isIdentification_imaginaryForms
        (h.isGluedProblem i).right.isIdentification_imaginaryForms)
        (fun _ _ _ => c fun k => ⟦B (.inl k)⟧)
        (fun i => (W i).nearSigns (o i) univ (outerLimits B B')) (W'.nearSigns o' univ B)
        (W''.nearSigns o'' univ B')) :
    Tendsto (fun i => coordinateSign (k + j) *
        ∫ q, Ends.orbitValue (o i (allLimits x y)) ((X i).wedge Ω' Ω'') q
          ∂(W i).orbitVolume (P i) (allLimits x y) (k + j)) l
      (𝓝 (Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') * ∑ᶠ u, c u * (coordinateSign k *
        (∫ q, Ends.orbitValue (o' (allLimits u x)) Ω' q ∂W'.orbitVolume P' (allLimits u x) k) *
          (coordinateSign j * ∫ q, Ends.orbitValue (o'' (allLimits u y)) Ω'' q
            ∂W''.orbitVolume P'' (allLimits u y) j)))) := by
  have hcs (n : ℕ) (v : ℝ) : ‖(coordinateSign n : ℝ) * v‖ₑ = ‖v‖ₑ := by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (coordinateSign_mul_self n)) with h | h <;>
    simp [h]
  have hd' (p : ℕ × ℕ) (hp : p ∈ antidiagonal (k + j)) : p.1 + p.2 = k + j :=
    Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  let f' (u : ∀ k, (K k).CriticalClass) (p : ℕ × ℕ)
      (q : W'.Orbits P' (allLimits u x) p.1 × W''.Orbits P'' (allLimits u y) p.2) : ℝ :=
    if p = (k, j) then c u * (coordinateSign k * Ends.orbitValue (o' (allLimits u x)) Ω' q.1 *
      (coordinateSign j * Ends.orbitValue (o'' (allLimits u y)) Ω'' q.2)) else 0
  have hf' (u) (p) (hp : p ∈ antidiagonal (k + j)) : Integrable (f' u p)
      ((W'.orbitVolume P' (allLimits u x) p.1).prod (W''.orbitVolume P'' (allLimits u y) p.2)) := by
    obtain rfl | h0 := eq_or_ne p (k, j)
    · have h1 := ((hP'.mono (by norm_cast; omega)).integrable_value (k := k) hs' hE₁ hL
        (ho' (allLimits u x)) hΩ' (by omega) hE').const_mul (coordinateSign k : ℝ)
      have h2 := ((hP''.mono (by norm_cast; omega)).integrable_value (k := j) hs'' hE₂ hR
        (ho'' (allLimits u y)) hΩ'' (by omega) hE').const_mul (coordinateSign j : ℝ)
      simp only [f', if_true]
      exact (h1.mul_prod h2).const_mul _
    · simp only [f', if_neg h0]
      exact integrable_zero _ _ _
  have h1 := h.tendsto_integral hL hR hM hE hE₁ hE₂ hE' hkj hP' hP'' hP hs' hs'' hj
    (f := fun i q => coordinateSign (k + j) *
      Ends.orbitValue (o i (allLimits x y)) ((X i).wedge Ω' Ω'') q)
    (hi.mono fun i hi => hi.const_mul _) (f' := f') hf' (fun u p hp a b hab => ?_)
    fun e δ he hδ => ?_
  · have h2 (u : ∀ k, (K k).CriticalClass) : ∑ p ∈ antidiagonal (k + j), ∫ q, f' u p q
        ∂(W'.orbitVolume P' (allLimits u x) p.1).prod (W''.orbitVolume P'' (allLimits u y) p.2) =
        c u * (coordinateSign k *
          (∫ q, Ends.orbitValue (o' (allLimits u x)) Ω' q ∂W'.orbitVolume P' (allLimits u x) k) *
            (coordinateSign j * ∫ q, Ends.orbitValue (o'' (allLimits u y)) Ω'' q
              ∂W''.orbitVolume P'' (allLimits u y) j)) := by
      have : SFinite (W'.orbitVolume P' (allLimits u x) k) :=
        (hP'.isVolume_volume (by norm_cast; omega)).1
      have : SFinite (W''.orbitVolume P'' (allLimits u y) j) :=
        (hP''.isVolume_volume (by norm_cast; omega)).1
      rw [Finset.sum_eq_single_of_mem (k, j) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)
        fun p _ hp => by simp only [f', if_neg hp, integral_zero]]
      simp only [f', if_true]
      rw [integral_const_mul, integral_prod_mul (fun q => (coordinateSign k : ℝ) *
        Ends.orbitValue (o' (allLimits u x)) Ω' q) fun q => (coordinateSign j : ℝ) *
          Ends.orbitValue (o'' (allLimits u y)) Ω'' q, integral_const_mul, integral_const_mul]
    simp only [integral_const_mul, h2] at h1
    exact h1
  · have hdp := hd' p hp
    obtain rfl | h0 := eq_or_ne p (k, j)
    · simp only [f', if_true]
      refine h.tendsto_orbitValue hE₁ hE₂ (hP'.mono (by norm_cast; omega))
        (hP''.mono (by norm_cast; omega)) hab hΩ' hΩ'' ho' ho'' ho fun B B' hBB' hu hu' => ?_
      have h3 := hχ B B' hBB' (fun k => congrFun hu (.inr k)) fun k => congrFun hu' (.inr k)
      rwa [(funext fun k => congrFun hu (.inl k) :
        (fun k => (⟦B (.inl k)⟧ : (K k).CriticalClass)) = u)] at h3
    · simp only [f', if_neg h0]
      have h3 := (h.tendsto_orbitValue_zero hE₁ hE₂ (hP'.mono (by norm_cast; omega))
        (hP''.mono (by norm_cast; omega)) hab hdp (fun h1 => h0 (Prod.ext h1 (by omega))) hΩ' hΩ''
          ho).const_mul (coordinateSign (k + j) : ℝ)
      rwa [mul_zero] at h3
  · obtain ⟨D, hD⟩ := h.exists_lintegral_farWindows_le hL hR hE hE₁ hE₂ hE' hkj hP' hP'' hP hΩ' hΩ''
      (x := x) (y := y) (fun i => o i (allLimits x y)) he hδ
    refine ⟨D, hD.mono fun i hi => ?_⟩
    simp only [hcs]
    exact hi

/-- **The limit of the integrals of products of forms** on long necks. -/
theorem IsStretching.tendsto_integral_wedge [l.IsCountablyGenerated]
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hM : (∀ i, ∀ U : Set (M i), IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W i).time y) ∨
      IsEmpty κ ∧ IsEmpty κ' ∧ ∀ i, PreconnectedSpace (M i)) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3) (hkj : k + j ≤ 7)
    (hP' : W'.IsRegularUpTo P' (k + j : ℕ)) (hP'' : W''.IsRegularUpTo P'' (k + j : ℕ))
    (hP : ∀ᶠ i in l, (W i).IsRegularUpTo (P i) (k + j : ℕ)) (hs' : P'.IsSmoothTerm)
    (hs'' : P''.IsSmoothTerm)
    (hj : ∀ (u : ∀ k, (K k).CriticalClass), ∀ p ∈ antidiagonal (k + j),
      ∀ (a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) p.1))
        (b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) p.2)),
          W'.CanBeJoined W'' a.field b.field)
    (hΩ' : F'.IsIntegrand (W'.solutions P') Ω' dΩ')
    (hΩ'' : F''.IsIntegrand (W''.solutions P'') Ω'' dΩ'') (ho' : ∀ x, (o' x).IsInvariant)
    (ho'' : ∀ x, (o'' x).IsInvariant) (ho : ∀ i x, (o i x).IsInvariant)
    (hi : ∀ᶠ i in l, (W i).IsIntegrable (o i (allLimits x y)) ((X i).wedge Ω' Ω''))
    {χ : ι → (∀ k, (K k).CriticalClass) → ℤ} (hχ₁ : ∀ i u, IsUnit (χ i u))
    (hχ : ∀ (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
      (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) →
      (∀ k, (⟦B (.inr k)⟧ : (N k).CriticalClass) = x k) →
      (∀ k, (⟦B' (.inr k)⟧ : (N' k).CriticalClass) = y k) →
      Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
        (h.isGluedProblem i).left.isIdentification_imaginaryForms
        (h.isGluedProblem i).right.isIdentification_imaginaryForms)
        (fun i _ _ => χ i fun k => ⟦B (.inl k)⟧)
        (fun i => (W i).nearSigns (o i) univ (outerLimits B B')) (W'.nearSigns o' univ B)
        (W''.nearSigns o'' univ B')) :
    Tendsto (fun i => coordinateSign (k + j) * (W i).integral (o i (allLimits x y))
        ((X i).wedge Ω' Ω'') - Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') * ∑ᶠ u, χ i u *
          (coordinateSign k * W'.integral (o' (allLimits u x)) Ω' *
            (coordinateSign j * W''.integral (o'' (allLimits u y)) Ω''))) l (𝓝 0) := by
  have (k : η) : Finite (K k).CriticalClass := (hP'.isMorse (.inl k)).finite
  have := Fintype.ofFinite (∀ k, (K k).CriticalClass)
  choose g hg using hχ₁
  have key (c : (∀ k, (K k).CriticalClass) → ℤˣ) (V : Set ℂ) (hV : V ∈ 𝓝 0) : ∀ᶠ i in l,
      g i = c → coordinateSign (k + j) * (W i).integral (o i (allLimits x y))
        ((X i).wedge Ω' Ω'') - Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') * ∑ᶠ u, χ i u *
          (coordinateSign k * W'.integral (o' (allLimits u x)) Ω' *
            (coordinateSign j * W''.integral (o'' (allLimits u y)) Ω'')) ∈ V := by
    let ι' : Set ι := {i | g i = c}
    have hψ : Tendsto ((↑) : ι' → ι) (comap (↑) l) l := tendsto_comap
    have h0 : IsStretching (comap (↑) l) (fun i : ι' => X i) W' W'' (fun i : ι' => W i)
      (P'.family Unit) (P''.family Unit) (fun i : ι' => (P i).family (Unit × Unit)) (fun _ _ => ())
        (fun _ _ => ()) fun _ _ _ => ((), ()) := h.comp hψ
    have h1 := tendsto_integral_wedge_of_eq h0 (o := fun i : ι' => o i) hL hR
      (hM.imp (fun h i => h i) fun h => ⟨h.1, h.2.1, fun i => h.2.2 i⟩) hE hE₁ hE₂ hE' hkj hP' hP''
        (hψ.eventually hP) hs' hs'' hj hΩ' hΩ'' ho' ho'' (fun i => ho i) (hψ.eventually hi)
          (c := fun u => c u) fun B B' hBB' hx hy z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ e₁ e₂ i₁ i₂ => by
      obtain ⟨ε, hε, h2⟩ := hχ B B' hBB' hx hy z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ e₁ e₂ i₁ i₂
      refine ⟨ε, hε, (hψ.eventually h2).mono fun i hi => ?_⟩
      have h3 : χ i = fun u => (c u : ℤ) := funext fun u => by rw [← hg, i.2]
      beta_reduce at hi
      rw [h3] at hi
      exact hi
    obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, ∀ i, a i = ∫ q, Ends.orbitValue (o i (allLimits x y))
        ((X i).wedge Ω' Ω'') q ∂(W i).orbitVolume (P i) (allLimits x y) (k + j) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨a', ha'⟩ : ∃ a' : (∀ k, (K k).CriticalClass) → ℝ, ∀ u, a' u =
        ∫ q, Ends.orbitValue (o' (allLimits u x)) Ω' q ∂W'.orbitVolume P' (allLimits u x) k :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : (∀ k, (K k).CriticalClass) → ℝ, ∀ u, a'' u =
        ∫ q, Ends.orbitValue (o'' (allLimits u y)) Ω'' q ∂W''.orbitVolume P'' (allLimits u y) j :=
      ⟨_, fun _ => rfl⟩
    have hb (i) : (W i).integral (o i (allLimits x y)) ((X i).wedge Ω' Ω'') = a i :=
      congrArg ((↑) : ℝ → ℂ) (ha i).symm
    have hb' (u) : W'.integral (o' (allLimits u x)) Ω' = a' u :=
      congrArg ((↑) : ℝ → ℂ) (ha' u).symm
    have hb'' (u) : W''.integral (o'' (allLimits u y)) Ω'' = a'' u :=
      congrArg ((↑) : ℝ → ℂ) (ha'' u).symm
    simp only [← ha, ← ha', ← ha''] at h1
    simp only [hb, hb', hb'']
    have h2 := (Complex.continuous_ofReal.tendsto _).comp (tendsto_sub_nhds_zero_iff.2 h1)
    rw [Complex.ofReal_zero] at h2
    filter_upwards [eventually_comap.1 (h2.eventually hV)] with i h3 h5
    have h6 : _ ∈ V := h3 ⟨i, h5⟩ rfl
    convert h6 using 1
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    simp [← hg, h5]
  refine tendsto_def.2 fun V hV => ?_
  filter_upwards [eventually_all.2 fun c => key c V hV] with i h1 using h1 (g i) rfl

section

variable [l.IsCountablyGenerated]
  (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
    (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
  (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
  (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3)
  (hkj : k + j ≤ 7) (hP' : W'.IsRegularUpTo P' (k + j : ℕ))
  (hP'' : W''.IsRegularUpTo P'' (k + j : ℕ))
  (hP : ∀ᶠ i in l, (W i).IsRegularUpTo (P i) (k + j : ℕ)) (hs' : P'.IsSmoothTerm)
  (hs'' : P''.IsSmoothTerm) (hΩ' : F'.IsIntegrand (W'.solutions P') Ω' dΩ')
  (hΩ'' : F''.IsIntegrand (W''.solutions P'') Ω'' dΩ'') (ho' : ∀ x, (o' x).IsInvariant)
  (ho'' : ∀ x, (o'' x).IsInvariant) (ho : ∀ i x, (o i x).IsInvariant)
  (hi : ∀ᶠ i in l, (W i).IsIntegrable (o i (allLimits x y)) ((X i).wedge Ω' Ω''))
  {χ : ι → (∀ k, (K k).CriticalClass) → ℤ} (hχ₁ : ∀ i u, IsUnit (χ i u))
  (hχ : ∀ (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
    (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) →
    (∀ k, (⟦B (.inr k)⟧ : (N k).CriticalClass) = x k) →
    (∀ k, (⟦B' (.inr k)⟧ : (N' k).CriticalClass) = y k) →
    Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
      (h.isGluedProblem i).left.isIdentification_imaginaryForms
      (h.isGluedProblem i).right.isIdentification_imaginaryForms)
      (fun i _ _ => χ i fun k => ⟦B (.inl k)⟧)
      (fun i => (W i).nearSigns (o i) univ (outerLimits B B')) (W'.nearSigns o' univ B)
      (W''.nearSigns o'' univ B'))
include h hL hR hE hE₁ hE₂ hE' hkj hP' hP'' hP hs' hs'' hΩ' hΩ'' ho' ho'' ho hi hχ₁ hχ

/-- **The limit of the integrals on manifolds with ends.** -/
theorem IsStretching.tendsto_integral_wedge_of_time_pos
    (hM : ∀ i, ∀ U : Set (M i), IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W i).time y) :
    Tendsto (fun i => coordinateSign (k + j) * (W i).integral (o i (allLimits x y))
        ((X i).wedge Ω' Ω'') - Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') * ∑ᶠ u, χ i u *
          (coordinateSign k * W'.integral (o' (allLimits u x)) Ω' *
            (coordinateSign j * W''.integral (o'' (allLimits u y)) Ω''))) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨i⟩ := l.nonempty_of_neBot
  exact h.tendsto_integral_wedge hL hR (.inl hM) hE hE₁ hE₂ hE' hkj hP' hP'' hP hs' hs''
    (fun u p hp a b => (X i).canBeJoined (h.joinsEnds i) (h.hasOuterEnds i)
      ((W i).exists_mem_target (hM i)) _ _) hΩ' hΩ'' ho' ho'' ho hi hχ₁ hχ

/-- **The limit of the integrals on closed manifolds** which have connections of the dimension. -/
theorem IsStretching.tendsto_integral_wedge_of_isEmpty [IsEmpty κ] [IsEmpty κ']
    [∀ i, PreconnectedSpace (M i)] (hC : ∀ᶠ i in l, ∃ C, (F i).IsConnection C ∧
      (P i).problem.HasDimension ((), C) (k + j : ℕ)) :
    Tendsto (fun i => coordinateSign (k + j) * (W i).integral (o i (allLimits x y))
        ((X i).wedge Ω' Ω'') - Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') * ∑ᶠ u, χ i u *
          (coordinateSign k * W'.integral (o' (allLimits u x)) Ω' *
            (coordinateSign j * W''.integral (o'' (allLimits u y)) Ω''))) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  refine h.tendsto_integral_wedge hL hR (.inr ⟨‹_›, ‹_›, ‹_›⟩) hE hE₁ hE₂ hE' hkj hP' hP'' hP hs'
    hs'' (fun u p hp a b => ?_) hΩ' hΩ'' ho' ho'' ho hi hχ₁ hχ
  have h1 : ((k + j : ℕ) : ℤ) = p.1 + p.2 :=
    mod_cast (Finset.HasAntidiagonal.mem_antidiagonal.1 hp).symm
  rw [h1] at hC
  exact h.canBeJoined_of_hasDimension hE hE₁ hE₂ hE' (hP'.mono (by positivity))
    (hP''.mono (by positivity)) a b hC.frequently

end

end FurtherProofs.InstantonKnot.LongNeck
