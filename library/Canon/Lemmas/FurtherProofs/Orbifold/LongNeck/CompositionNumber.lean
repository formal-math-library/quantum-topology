/-
The numbers of solutions on compositions of four-orbifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.PairLimits
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RegularEnds

/-!
# The numbers of solutions on compositions of orbifolds

An end of one four-orbifold is joined to an end of another one.  On longer and longer necks let the
signs of the linearised equations be the products of the signs on the two halves, up to the sign of
the exchange of the halves and up to one more sign for each neck.  Then the numbers of solutions on
long necks are sums of products of the numbers on the halves, up to the sign of the neck.  The
metrics and the perturbations on both halves may depend on parameters.

## Main result

* `FurtherProofs.Orbifold.LongNeck.IsStretching.eventually_number_eq_of_parity`: the sum
  formula for compositions.
-/

open scoped Topology
open Filter Module

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle
open FurtherProofs.InstantonKnot (ImaginaryForm Orientation gluedSign productSign)

/-- There are no parameters to be ordered. -/
private theorem productSign_unit : productSign Unit Unit = 1 := by
  have : IsEmpty (Fin (finrank ℝ (Unit × Unit))) := by
    rw [finrank_zero_of_subsingleton]
    infer_instance
  rw [productSign, Basis.det_apply, Matrix.det_isEmpty, sign_one, SignType.coe_one]

/-- The sign of the exchange of the halves, if there are solutions on both. -/
private theorem neg_one_pow_mul {b b' : ZMod 2} {m m' : ℕ} {n n' : ℤ} (h : n ≠ 0 → b = m)
    (h' : n' ≠ 0 → b' = m') : (-1) ^ (b * b').val * (n * n') = (-1) ^ (m * m') * (n * n') := by
  by_cases h1 : n = 0
  · simp [h1]
  by_cases h2 : n' = 0
  · simp [h2]
  rw [h h1, h' h2, ← Nat.cast_mul, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Unique η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ' Λ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')}

/-- **The sum formula for compositions.**  Let the signs `o i` on the necks be the products of the
signs `o'` and `o''` on the halves, up to the signs `χ i` of the necks and up to the sign of the
exchange of two halves with the parities `a'` and `a''`.  Then the numbers of solutions multiply, up
to `χ i` and up to the order of the parameters. -/
theorem IsStretching.eventually_number_eq_of_parity
    (h : IsStretching l X W' W'' W Q' Q'' Q (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hK : ∀ k, (K k).IsMorse) (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    {ν ν' : ℕ} (hL : HasIndexStep ν I₁ L) (hR : HasIndexStep ν' I₂ R)
    (hW' : ∀ U : Set L, IsClopenOnStrata I₁ U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hW'' : ∀ U : Set R, IsClopenOnStrata I₂ U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hJ : ∀ a b, W'.CanBeJoined W'' a b) {U' : Set Λ'} {U'' : Set Λ''}
    (hQ' : Q'.IsRegularOver W' (fun _ _ => ()) U' 0)
    (hQ'' : Q''.IsRegularOver W'' (fun _ _ => ()) U'' 0) {o' : ∀ x, Q'.Signs (W'.withLimits x)}
    {o'' : ∀ x, Q''.Signs (W''.withLimits x)} {o : ∀ i x, (Q i).Signs ((W i).withLimits x)}
    (ho' : ∀ x, (o' x).IsInvariant) (ho'' : ∀ x, (o'' x).IsInvariant)
    (ho : ∀ i x, (o i x).IsInvariant) {a' : (∀ k, (Sum.elim K N k).CriticalClass) → ZMod 2}
    (ha' : W'.HasParity Q' a') {a'' : (∀ k, (Sum.elim K N' k).CriticalClass) → ZMod 2}
    (ha'' : W''.HasParity Q'' a'') {χ : ι → ℤ}
    (hχ : ∀ (l₁ : Λ') (l₂ : Λ'') (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
      (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) →
      ∃ U₁ ∈ 𝓝 l₁, ∃ U₂ ∈ 𝓝 l₂,
        Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
          (h.isGluedProblem i).left.isIdentification_imaginaryForms
          (h.isGluedProblem i).right.isIdentification_imaginaryForms)
          (fun i _ _ => χ i * (-1) ^ (a' (fun k => ⟦B k⟧) * a'' fun k => ⟦B' k⟧).val)
          (fun i => (W i).nearSigns (o i) (U₁ ×ˢ U₂) (outerLimits B B'))
          (W'.nearSigns o' U₁ B) (W''.nearSigns o'' U₂ B')) :
    ∀ᶠ i in l, ∀ (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass),
      ((Q i).problem fun _ _ => ((), ())).IsRegularTo
        {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} 0 ∧
      ((Q i).problem fun _ _ => ((), ())).number
        {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ U' ×ˢ U''} (o i (Sum.rec x y)).sgn =
          productSign Λ' Λ'' * (χ i * ∑ᶠ u : ∀ k, (K k).CriticalClass,
            (Q'.problem fun _ _ => ()).number {z | z.2 ∈ W'.withLimits (Sum.rec u x) ∧ z.1 ∈ U'}
                (o' (Sum.rec u x)).sgn *
              (Q''.problem fun _ _ => ()).number
                {z | z.2 ∈ W''.withLimits (Sum.rec u y) ∧ z.1 ∈ U''} (o'' (Sum.rec u y)).sgn) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₁ L
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₂ R
  have (i : ι) := OrbifoldSpace.sigmaCompactSpace_quotient I (M i)
  have (k : η) : Finite (K k).CriticalClass := (hK k).finite
  have (k : κ) : Finite (N k).CriticalClass := (hN k).finite
  have (k : κ') : Finite (N' k).CriticalClass := (hN' k).finite
  have hKN : ∀ k, (Sum.elim K N k).IsMorse := Sum.rec hK hN
  have hKN' : ∀ k, (Sum.elim K N' k).IsMorse := Sum.rec hK hN'
  have h0 : finrank ℝ Unit < ν :=
    finrank_zero_of_subsingleton.trans_lt (Nat.pos_of_dvd_of_pos hL.dvd (by norm_num))
  have h0' : finrank ℝ Unit < ν' :=
    finrank_zero_of_subsingleton.trans_lt (Nat.pos_of_dvd_of_pos hR.dvd (by norm_num))
  refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
  have h1 := h.eventually_number_eq hK hN hN' (fun U hU => hW' U (isClopenOnStrata hU))
    (fun U hU => hW'' U (isClopenOnStrata hU)) hJ hQ' hQ''
    (h.hasPairLimits hK hN hN' hL hR hW' hW'' h0 h0' hQ' hQ'' hJ (x := x) (y := y)) ho
    (fun x => hQ'.isCounted le_rfl hKN hL hW' h0 (ho' x))
    (fun x => hQ''.isCounted le_rfl hKN' hR hW'' h0' (ho'' x))
    (χ := fun i u => χ i * (-1) ^ (a' (Sum.rec u x) * a'' (Sum.rec u y)).val)
    fun l₁ l₂ B B' hB hx hy => by
      have h2 : (fun k => (⟦B k⟧ : (Sum.elim K N k).CriticalClass)) =
          Sum.rec (fun k => ⟦B (.inl k)⟧) x := funext (Sum.rec (fun _ => rfl) hx)
      have h3 : (fun k => (⟦B' k⟧ : (Sum.elim K N' k).CriticalClass)) =
          Sum.rec (fun k => ⟦B (.inl k)⟧) y :=
        funext (Sum.rec (fun k => congrArg _ (hB k).symm) hy)
      have h4 := hχ l₁ l₂ B B' hB
      rwa [h2, h3] at h4
  have h2 : finrank ℝ Unit = 0 := finrank_zero_of_subsingleton
  refine h1.mono fun i hi => ⟨hi.1, hi.2.2.trans ?_⟩
  let n' (u : ∀ k, (K k).CriticalClass) : ℤ := (Q'.problem fun _ _ => ()).number
    {z | z.2 ∈ W'.withLimits (Sum.rec u x) ∧ z.1 ∈ U'} (o' (Sum.rec u x)).sgn
  let n'' (u : ∀ k, (K k).CriticalClass) : ℤ := (Q''.problem fun _ _ => ()).number
    {z | z.2 ∈ W''.withLimits (Sum.rec u y) ∧ z.1 ∈ U''} (o'' (Sum.rec u y)).sgn
  have h3 (u) : χ i * (-1) ^ (a' (Sum.rec u x) * a'' (Sum.rec u y)).val * (n' u * n'' u) =
      χ i * (-1) ^ (finrank ℝ Λ' * finrank ℝ Λ'') * (n' u * n'' u) := by
    have h4 := neg_one_pow_mul (n := n' u) (n' := n'' u)
      (fun h => (ha'.eq_of_number_ne_zero (fun z hz => hz.1) h).trans (by rw [h2, add_zero]))
      fun h => (ha''.eq_of_number_ne_zero (fun z hz => hz.1) h).trans (by rw [h2, add_zero])
    rw [mul_assoc, h4, mul_assoc]
  have h4 := (finsum_congr h3).trans (smul_finsum (χ i * (-1) ^ (finrank ℝ Λ' * finrank ℝ Λ''))
    fun u => n' u * n'' u).symm
  refine (congrArg (gluedSign Λ' Λ'' Unit Unit * Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') * ·)
    h4).trans ?_
  rw [Ends.card_neckSigns, gluedSign, productSign_unit, h2, add_zero, smul_eq_mul]
  have h5 : (-1 : ℤ) ^ (finrank ℝ Λ' * finrank ℝ Λ'') * (-1) ^ (finrank ℝ Λ' * finrank ℝ Λ'') = 1 :=
    by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (productSign Λ' Λ'' * χ i * ∑ᶠ u, n' u * n'' u) * h5

end FurtherProofs.Orbifold.LongNeck
