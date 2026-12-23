/-
The signs of monopoles on composites of continuations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Signs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GivenSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionMetrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.RegularParity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ReorderedLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ReorderedOrientations

/-!
# Signs of monopoles on composites

Two four-manifolds lead from one datum of monopole Floer theory to a second one and from there to a
third one.  They are joined along longer and longer necks.  Then a monopole on the composite which
is near a matched pair of monopoles on the parts has the product of their signs, up to one sign for
each composite.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.AreCompositeSigns`: the signs of the
  composites for given equations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.SignsMultiply`: their signs for all
  equations with the given metrics.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.signsMultiply_of_multipliesAlong`: the
  signs in normal form determine them.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_signsMultiply`: they exist.
-/

open scoped ContDiff
open Set Filter MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Continuation

open InstantonKnot

section Signs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}

private theorem hasParity_lines {ε : Unit ⊕ Unit → ℝ} (hε : ∀ k, ε k * ε k = 1) :
    ∀ k (s t : (slices N N' k).Label), HasParity ((slices N N' k).lines (ε k) (hε k) s.term t.term)
      (s.degree (parity k) + t.degree (parity k))
  | .inl _ => SliceDatum.hasParity_lines N.isRegular.hasRegularLines N.orientation
      (fun _ => rfl) _ _
  | .inr _ => SliceDatum.hasParity_lines N'.isRegular.hasRegularLines N'.orientation
      (fun _ => rfl) _ _

private theorem orients_endSigns {D : SliceDatum} (σ : D.NormalSigns) {ε : ℝ} (hε : ε * ε = 1)
    (s t : D.Label) : Orients (D.lines ε hε s.term t.term) (InstantonKnot.endSigns ε σ.line s t) :=
  SliceDatum.orients_endSigns (σ.isNormalLine (by norm_num)) hε s t

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- Signs depend only on the limits. -/
private theorem sgn_congr {Λ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Ψ]
    {W : S.Continuation N N'} {P : S.Family Λ} (o : ∀ x, P.Signs (withLimits W.toEnd x))
    {x y : ∀ k, (slices N N' k).CriticalClass} (h : ∀ k, x k = y k) (z : Λ × (M → PairSpace))
    (L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Ψ) : (o x).sgn z L = (o y).sgn z L := by
  obtain rfl := funext h
  rfl

end Signs

variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [I'.Boundaryless] [SigmaCompactSpace L]
  [T2Space L] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [I''.Boundaryless] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {t : L → ℝ} {t' : R → ℝ} [I.Boundaryless]
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
  [∀ n, SigmaCompactSpace (M n)] [∀ n, T2Space (M n)] {T : ∀ n, MetricFrame I (M n) 4}
  {S : ∀ n, SpincBundle (T n)} {r : ℕ → ℝ} {X : ∀ n, LongNeck T' t T'' t' (T n) (r n)}
  {N N' N'' : CountedDatum} {V' : S'.Continuation N N'} {V'' : S''.Continuation N' N''}
  {V : ∀ n, (S n).Continuation N N''}

/-- **The union law of signs** for composites. -/
theorem exists_multipliesAlong (hr : Tendsto r atTop atTop)
    (hX : ∀ n, IsNeckOf (X n) (S n) V'.swap V'') (hV : ∀ n, HasOuterEnds (X n) V'.swap V'' (V n))
    {ρ' ρ''} {ρ : ℕ → ∀ k, (slices N N'' k).metric.FormTerm} {o' o''} {o : ∀ n, FormSigns (T n)}
    (σ' : V'.NormalSigns (fun _ => 0) parity (endSigns N N') ρ' o')
    (σ'' : V''.NormalSigns (fun _ => 0) parity (endSigns N' N'') ρ'' o'')
    (σ : ∀ n, (V n).NormalSigns (fun _ => 0) parity (endSigns N N'') (ρ n) (o n)) :
    ∃ c : ℕ → ℤ, (∀ n, c n * c n = 1) ∧ ∀ x y w, x (.inr ()) = y (.inl ()) →
      w (.inl ()) = x (.inl ()) → w (.inr ()) = y (.inr ()) →
      MultipliesAlong atTop (fun n => (X n).pieces PairSpace
          (isIdentification_pairs (hX n).isIdentification_plus_left)
          (isIdentification_pairs (hX n).isIdentification_plus_right))
        (fun n => c n * (-1) ^ (σ'.parity x * σ''.parity y).val)
        (fun n => (V n).operators w 1) (fun n => (σ n).sign w 1) (V'.operators x 1) (σ'.sign x 1)
        (V''.operators y 1) (σ''.sign y 1) := by
  obtain ⟨g, hg, ho, hc⟩ := σ'.areCoherent.exists_reorder (W' := V'.swap) (f := Sum.swap)
    (Equiv.sumComm _ _).bijective (by rintro (k | k) <;> rfl) rfl (p' := parity)
    (s' := endSigns N' N) (by rintro (k | k) <;> exact .rfl) (by rintro (k | k) <;> exact .rfl)
  have h1 (x) : HasParity (V'.swap.operators x 1) (σ'.parity (g x)) := by
    rw [ho]
    exact σ'.hasParity (g x) 1
  obtain ⟨c, hc, h2⟩ := MonopoleKnot.exists_multipliesAlong_composite hr hX hV (r₂ := fun _ => 0)
    (r₃ := fun _ => 0) isRegular_slices isRegular_slices
    (fun x y w h => isGlueingAlong_operators hr hX hV isRegular_slices isRegular_slices h)
    h1 (fun x => σ''.hasParity x 1) (fun n x => (σ n).hasParity x 1) hc σ''.areCoherent
    (fun n => (σ n).areCoherent) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (hasParity_lines _) (hasParity_lines _)
    (fun _ => orients_endSigns _ _) (fun _ => orients_endSigns _ _) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) fun _ s t => (endSigns_neg_one t s).trans (endSigns_one s t).symm
  refine ⟨c, hc, fun x y w h3 h4 h5 => ?_⟩
  have h6 := h2 (Sum.rec (fun k => x (.inr k)) fun k => x (.inl k)) y w
    ⟨fun _ => h3.symm, fun _ => h4, fun _ => h5⟩
  have h7 := hg (Sum.rec (fun k => x (.inr k)) fun k => x (.inl k)) x
    (by rintro (k | k) <;> exact .rfl)
  simp only [ho, h7] at h6
  exact h6

variable {P : ∀ n, (S n).Family (Unit × Unit)} {P' : S'.Family Unit} {P'' : S''.Family Unit}

variable (X) in
/-- The signs `χ n` of the composites `V n`: monopoles near a matched pair of monopoles on the parts
have `χ n` times the product of the signs of this pair. -/
def AreCompositeSigns (hP : ∀ n, (P n).IsCylindrical (V n)) (h' : P'.IsCylindrical V')
    (h'' : P''.IsCylindrical V'') (χ : ℕ → ℤˣ) : Prop :=
  ∀ a u b {z z'}, IsMatched V'.swap V'' (P'.problem fun _ _ => ()) (P''.problem fun _ _ => ())
      (fun _ => a) (fun _ => b) z z' →
    (P'.problem fun _ _ => ()).IsRegular z → (P''.problem fun _ _ => ()).IsRegular z' →
    z.2 ∈ withLimits V'.toEnd (limits a u) → z'.2 ∈ withLimits V''.toEnd (limits u b) →
    ∀ v : ∀ n, (Unit × Unit) × (M n → PairSpace), (∀ᶠ n in atTop,
      v n ∈ ((P n).problem fun _ _ => ((), ())).solutions
        {w | w.2 ∈ withLimits (V n).toEnd (limits a b)} ∧
          ((P n).problem fun _ _ => ((), ())).IsRegular (v n) ∧ (S n).pairs.IsBounded (v n).2) →
      (∀ d > 0, ∀ᶠ n in atTop, (S n).IsWithin d (v n).2 ((X n).glue z.2 z'.2)) →
      ∀ᶠ n in atTop, ((V n).signs.signs (hP n) (limits a b)).sgn (v n)
          (((P n).problem fun _ _ => ((), ())).linearization (v n)) =
        χ n * ((V'.signs.signs h' (limits a u)).sgn z
            ((P'.problem fun _ _ => ()).linearization z) *
          (V''.signs.signs h'' (limits u b)).sgn z' ((P''.problem fun _ _ => ()).linearization z'))

variable (X V' V'' V) in
/-- The signs `χ n` of the composites `V n` for all equations with the given metrics. -/
def SignsMultiply (χ : ℕ → ℤˣ) : Prop :=
  ∀ ⦃P : ∀ n, (S n).Family (Unit × Unit)⦄ ⦃P' : S'.Family Unit⦄ ⦃P'' : S''.Family Unit⦄
    (hX : IsStretching atTop X V'.swap V'' V P P' P'' (fun _ _ _ => ((), ())) (fun _ _ => ())
      fun _ _ => ()) (h' : P'.IsCylindrical V') (h'' : P''.IsCylindrical V''),
    P'.metric () = 1 → P''.metric () = 1 →
      AreCompositeSigns X (fun n => (hX.hasRegularEnds n).toIsCylindrical) h' h'' χ

/-- Monopoles have the factors of the signs in normal form. -/
theorem signsMultiply_of_multipliesAlong (hX : ∀ n, IsNeckOf (X n) (S n) V'.swap V'') {ρ' ρ''}
    {ρ : ℕ → ∀ k, (slices N N'' k).metric.FormTerm} {o' o''} {o : ∀ n, FormSigns (T n)}
    {σ' : V'.NormalSigns (fun _ => 0) parity (endSigns N N') ρ' o'}
    {σ'' : V''.NormalSigns (fun _ => 0) parity (endSigns N' N'') ρ'' o''}
    {σ : ∀ n, (V n).NormalSigns (fun _ => 0) parity (endSigns N N'') (ρ n) (o n)}
    (e' : V'.signs = (σ'.areClassSigns isRegular_slices (orientations N N') parity_eq).signSystem
      isRegular_slices)
    (e'' : V''.signs = (σ''.areClassSigns isRegular_slices (orientations N' N'')
      parity_eq).signSystem isRegular_slices)
    (e : ∀ n, (V n).signs = ((σ n).areClassSigns isRegular_slices (orientations N N'')
      parity_eq).signSystem isRegular_slices)
    {χ : ℕ → ℤˣ} (key : ∀ x y w, x (.inr ()) = y (.inl ()) → w (.inl ()) = x (.inl ()) →
      w (.inr ()) = y (.inr ()) → MultipliesAlong atTop (fun n => (X n).pieces PairSpace
          (isIdentification_pairs (hX n).isIdentification_plus_left)
          (isIdentification_pairs (hX n).isIdentification_plus_right))
        (fun n => χ n * (-1) ^ (σ'.parity x * σ''.parity y).val)
        (fun n => (V n).operators w 1) (fun n => (σ n).sign w 1) (V'.operators x 1) (σ'.sign x 1)
        (V''.operators y 1) (σ''.sign y 1)) :
    SignsMultiply X V' V'' V χ := by
  intro P P' P'' hX h' h'' hm' hm'' a u b z z' hz hr hr' hu hu' v hv hvz
  have q₁ := σ'.areClassSigns isRegular_slices (orientations N N') parity_eq
  have q₂ := σ''.areClassSigns isRegular_slices (orientations N' N'') parity_eq
  have q n := (σ n).areClassSigns isRegular_slices (orientations N N'') parity_eq
  have hP n := (hX.hasRegularEnds n).toIsCylindrical
  have m₁ (l) : h'.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hm'
  have m₂ (l) : h''.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hm''
  have m₀ (n l) : (hP n).metricAt l = 1 :=
    (MetricFrame.Metric.mk.injEq ..).mpr (hX.metric_eq_one (fun _ => hm') (fun _ => hm'') n l)
  rw [e', e'']
  simp only [e]
  obtain ⟨o', g, ho, hg, hB⟩ := Ends.exists_isGivenBy_reorder (W := V') (W' := V'.swap)
    (f := Sum.swap) (Equiv.sumComm _ _).bijective (by rintro (k | k) <;> rfl)
    (o := q₁.signs isRegular_slices h')
    (𝒟 := fun B => V'.operators (fun k => .inl (B k)) 1)
    (σ := fun B => σ'.sign (fun k => .inl (B k)) 1)
    (fun B => by simpa only [m₁] using q₁.isGivenBy isRegular_slices h' univ B)
  have h4 := hX.eventually_sgn_eq_of_isGivenBy (t := fun _ => u)
    (o := fun n => (q n).signs isRegular_slices (hP n)) (o' := o')
    (o'' := q₂.signs isRegular_slices h'')
    (𝒟 := fun n B => (V n).operators (fun k => .inl (B k)) 1)
    (σ := fun n B => (σ n).sign (fun k => .inl (B k)) 1)
    (𝒟'' := fun B => V''.operators (fun k => .inl (B k)) 1)
    (σ'' := fun B => σ''.sign (fun k => .inl (B k)) 1) (χ := fun n => χ n)
    (fun n B => by simpa only [m₀] using (q n).isGivenBy isRegular_slices (hP n) univ B) hB
    (fun B => by simpa only [m₂] using q₂.isGivenBy isRegular_slices h'' univ B)
    hz hr hr' ?_ ?_ ?_ (hv.mono fun n hn => ⟨hn.1.1, hn.2.1, hn.2.2⟩) hvz
  · filter_upwards [h4] with n hn
    exact (sgn_congr ((q n).signs isRegular_slices (hP n)) (by rintro (k | k) <;> rfl) _ _).trans
      (hn.trans (congrArg _ (congrArg₂ _ (ho _ _ (by rintro (k | k) <;> exact .rfl) _ _)
        (sgn_congr (q₂.signs isRegular_slices h'') (by rintro (k | k) <;> rfl) _ _))))
  · exact (withLimits_reorder (W := V') (f := Sum.swap) (Equiv.sumComm _ _).bijective
      (by rintro (k | k) <;> rfl) (by rintro (k | k) <;> exact .rfl)).ge hu
  · exact (withLimits_reorder (W := V'') (f := id) Function.bijective_id (fun _ => rfl)
      (by rintro (k | k) <;> exact .rfl)).ge hu'
  · intro B B' b₀ b₁ b₂ b₃
    have g₁ (k) : B (.inl k) = g B (.inr k) := eq_of_heq (hg B (.inl k))
    have g₂ (k) : B (.inr k) = g B (.inl k) := eq_of_heq (hg B (.inr k))
    have h0 : σ'.parity (fun k => .inl (g B k)) = 0 := by
      refine σ'.parity_eq_zero isRegular_slices (orientations N N') parity_eq h' hz.left hr ?_
      refine (withLimits_reorder (W := V') (f := id) Function.bijective_id (fun _ => rfl)
        (y := limits a u) ?_).ge hu
      rintro (k | k)
      exacts [heq_of_eq (g₂ k ▸ b₂ k), heq_of_eq (g₁ k ▸ b₁ k)]
    refine (key (fun k => .inl (g B k)) (fun k => .inl (B' k)) _
      (congrArg Sum.inl ((g₁ ()).symm.trans (b₀ ()))) (congrArg Sum.inl (g₂ ())) rfl).congr
        (.of_forall fun n => ?_)
    beta_reduce
    rw [h0, zero_mul, ZMod.val_zero, pow_zero, mul_one]

/-- **Monopoles on composites** have the product of the signs of their parts, up to one sign for
each composite. -/
theorem exists_signsMultiply (hr : Tendsto r atTop atTop)
    (hX : ∀ n, IsNeckOf (X n) (S n) V'.swap V'') (hV : ∀ n, HasOuterEnds (X n) V'.swap V'' (V n)) :
    ∃ χ, SignsMultiply X V' V'' V χ := by
  obtain ⟨ρ', o', σ', e'⟩ := V'.exists_signs_eq
  obtain ⟨ρ'', o'', σ'', e''⟩ := V''.exists_signs_eq
  choose ρ o σ e using fun n => (V n).exists_signs_eq
  obtain ⟨c, hc, key⟩ := exists_multipliesAlong hr hX hV σ' σ'' σ
  exact ⟨fun n => ⟨c n, c n, hc n, hc n⟩, signsMultiply_of_multipliesAlong hX e' e'' e key⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation
