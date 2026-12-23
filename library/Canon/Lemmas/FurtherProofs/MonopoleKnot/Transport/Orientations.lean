/-
Orientations of isomorphic problems of gauge theory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Transfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# Orientations of isomorphic problems

An isomorphism of two problems of gauge theory carries orientations of the linearised equations
along.  If it turns one orientation into another one up to a common sign, then the numbers of
solutions differ by this sign.

## Main definition

* `FurtherProofs.InstantonKnot.Problem.Isomorphism.IsTurned e o o' s`: the isomorphism turns the
  orientation `o` into `s` times `o'`.

## Main results

* `FurtherProofs.InstantonKnot.Problem.Isomorphism.isRegularTo`: regular problems.
* `FurtherProofs.InstantonKnot.Problem.Isomorphism.IsTurned.sgn_eq`: the signs of solutions.
* `FurtherProofs.InstantonKnot.Problem.Isomorphism.IsTurned.number_eq`: the numbers of solutions.
* `FurtherProofs.InstantonKnot.Problem.Transfer.fieldOperator_pairs`: the linearised equations at
  all fields.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Function Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M'] {T' : MetricFrame I' M' 4}
  {V' D' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup D']
  [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D'] {𝒯' : Theory T' V' D'}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Problem 𝒯 Λ Φ} {P' : Problem 𝒯' Λ Φ}

/-- **Regular problems** correspond to each other. -/
theorem Isomorphism.isRegularTo (e : P.Isomorphism P') {K : Set (Λ × (M → V))}
    {K' : Set (Λ × (M' → V'))} {k : ℤ} (h : P'.IsRegularTo K' k)
    (hK : ∀ z ∈ P.solutions K, e.pairs z ∈ K') : P.IsRegularTo K k := by
  intro z hz L hL hF hk
  obtain ⟨L', hL', hF', hi⟩ := (e.hasDimension_iff hz.1).2 ⟨L, hL, hF, rfl⟩
  have h1 := hL'.eq ((e.isLinearization_pairs_iff hz.1).2 hL)
  have h2 := h (e.pairs z) ⟨(e.isSolution_iff z.1 z.2).2 hz.1, hK z hz⟩ L' hL' hF' (hi.trans_le hk)
  rw [h1] at h2
  intro y
  obtain ⟨⟨l, J⟩, hJ⟩ := h2 (e.values z.1 y.1, y.2)
  rw [← e.jets.apply_symm_apply J, e.operators_apply] at hJ
  have h3 := Prod.ext_iff.1 hJ
  exact ⟨(l, e.jets.symm J), Prod.ext ((e.values z.1).injective h3.1) h3.2⟩

variable {K : Set (Λ × (M → V))} {K' : Set (Λ × (M' → V'))}

/-- The isomorphism turns the orientation `o` into `s` times the orientation `o'`. -/
def Isomorphism.IsTurned (e : P.Isomorphism P') (o : P.Signs K) (o' : P'.Signs K') (s : ℤ) : Prop :=
  ∀ (z : T.FieldSpace K) (z' : T'.FieldSpace K'), 𝒯.IsField z.1.2 → z'.1 = e.pairs z.1 →
    ∀ {p q : ℕ} {L : 𝒯.bundle.jets × (Fin p → ℝ) →L[ℝ] Lp D 2 T.volume × (Fin q → ℝ)},
      corner L = P.fieldOperator z.1 → L.IsInvertible →
        o'.sign z' (carried e.jets (e.values z.1.1) L) = s * o.sign z L

namespace Transfer

variable (S : Transfer P P') (hl : ∀ l l', S.value l = S.value l') {l : Λ} {A : M → V}
  (hA : 𝒯.IsField A) {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}
include hl hA

/-- The equations with gauge fixing at corresponding fields. -/
private theorem sliceEquation_smul (l' : Λ) {w : M → D} (hw : 𝒯.bundle.IsSmooth w) (s : ℝ)
    (x : M') : P'.sliceEquation (l, S.isomorphism.field A)
      (s • (l', fun x => 𝒯'.inclusion (S.variation x (w (S.map x))))) x =
        S.value l x (P.sliceEquation (l, A) (s • (l', fun y => 𝒯.inclusion (w y))) (S.map x)) := by
  have h1 := S.equation_eq (l + s • l') x hA (hw.const_smul s)
  have h2 := S.fixing_eq l l x hA (hw.const_smul s)
  have h3 : carry S.map S.linear S.shift A +
      s • (fun x => 𝒯'.inclusion (S.variation x (w (S.map x)))) =
      carry S.map S.linear S.shift (A + fun y => 𝒯.inclusion (s • w y)) := by
    funext x
    simp only [carry, Pi.add_apply, Pi.smul_apply, map_add, map_smul, S.linear_inclusion]
    abel
  have h4 : s • (fun x => 𝒯'.inclusion (S.variation x (w (S.map x)))) =
      fun x => 𝒯'.inclusion (S.variation x (s • w (S.map x))) := by
    funext x
    simp
  have h5 : s • (fun y => 𝒯.inclusion (w y)) = fun y => 𝒯.inclusion (s • w y) := by
    funext x
    simp
  rw [hl (l + s • l') l] at h1
  show P'.equation (l + s • l', carry S.map S.linear S.shift A + s • _) x +
    𝒯'.fixing (P'.metric l) (carry S.map S.linear S.shift A) (s • _) x =
      S.value l x (P.equation (l + s • l', A + s • _) (S.map x) +
        𝒯.fixing (P.metric l) A (s • _) (S.map x))
  rw [h3, h1, h4, h5, map_add]
  exact congrArg _ h2

/-- **The linearised problems at all fields** correspond to each other if the values of the equation
do so in one way for all parameters. -/
theorem isLinearization_operators_iff :
    P'.IsLinearization (S.isomorphism.pairs (l, A)) (S.isomorphism.operators l L) ↔
      P.IsLinearization (l, A) L := by
  have h1 (l' : Λ) (J : 𝒯.bundle.jets) {w : M → D} (hw : 𝒯.bundle.IsSmooth w) :
      ((∀ᵐ x ∂T'.volume, HasDerivAt (fun s : ℝ => P'.sliceEquation (l, S.isomorphism.field A)
          (s • (l', fun x => 𝒯'.inclusion (S.variation x (w (S.map x))))) x)
          (𝒯'.inclusion ((S.isomorphism.operators l L (l', S.jets J)).1 x)) 0) ∧
        HasDerivAt (fun s : ℝ => P'.condition (l + s • l') (S.isomorphism.field A +
          s • fun x => 𝒯'.inclusion (S.variation x (w (S.map x)))))
          (S.isomorphism.operators l L (l', S.jets J)).2 0) ↔
      (∀ᵐ x ∂T.volume, HasDerivAt (fun s : ℝ => P.sliceEquation (l, A)
          (s • (l', fun y => 𝒯.inclusion (w y))) x) (𝒯.inclusion ((L (l', J)).1 x)) 0) ∧
        HasDerivAt (fun s : ℝ => P.condition (l + s • l') (A + s • fun y => 𝒯.inclusion (w y)))
          (L (l', J)).2 0 := by
    have h2 : S.isomorphism.operators l L (l', S.jets J) =
        (S.values l (L (l', J)).1, (L (l', J)).2) := S.isomorphism.operators_apply l L l' J
    rw [h2]
    refine and_congr ?_ (iff_of_eq (congrArg (HasDerivAt · _ _) (funext fun s => ?_)))
    · rw [← S.ae_iff]
      refine eventually_congr ((S.coeFn_values l (L (l', J)).1).mono fun x hx => ?_)
      simp only [S.sliceEquation_smul hl hA l' hw, hx]
      refine ⟨fun h => ?_, fun h => (S.value l x).hasFDerivAt.comp_hasDerivAt 0 h⟩
      have h3 := (S.value l x).symm.hasFDerivAt.comp_hasDerivAt 0 h
      simpa [Function.comp_def] using h3
    · refine Eq.trans (congrArg (P'.condition _) (funext fun x => ?_)) (S.condition_eq _ _)
      simp only [isomorphism_field, carry, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
        S.linear_inclusion]
      abel
  refine ⟨fun h l' J w hJ => (h1 l' J hJ.isSmooth).1 (h l' _ _ ((S.isJet_iff J w).2 hJ)),
    fun h l' J' w' hJ' => ?_⟩
  let w (y : M) : D := (S.variation (S.map.symm y)).symm (w' (S.map.symm y))
  have h3 : (fun x => S.variation x (w (S.map x))) = w' := funext fun x => by simp [w]
  have h4 := S.jets.apply_symm_apply J'
  rw [← h3, ← h4] at hJ' ⊢
  have h5 := (S.isJet_iff _ w).1 hJ'
  exact (h1 l' _ h5.isSmooth).2 (h l' _ w h5)

/-- **The linearised equations at all fields** correspond to each other. -/
theorem fieldOperator_pairs (J : 𝒯.bundle.jets) :
    P'.fieldOperator (S.isomorphism.pairs (l, A)) (S.isomorphism.jets J) =
      S.isomorphism.values l (P.fieldOperator (l, A) J) := by
  have hA' : 𝒯'.IsField (S.isomorphism.field A) := (S.isField_iff A).2 hA
  have h1 : P'.linearization (S.isomorphism.pairs (l, A)) =
      S.isomorphism.operators l (P.linearization (l, A)) := by
    by_cases h : ∃ L, P.IsLinearization (l, A) L
    · obtain ⟨L, hL⟩ := h
      rw [hL.linearization_eq,
        ((S.isLinearization_operators_iff hl hA).2 hL).linearization_eq]
    · have h1 : ¬∃ L, P'.IsLinearization (S.isomorphism.pairs (l, A)) L := by
        rintro ⟨L, hL⟩
        obtain ⟨L, rfl⟩ := (S.isomorphism.operators l).surjective L
        exact h ⟨L, (S.isLinearization_operators_iff hl hA).1 hL⟩
      have h2 : P.linearization (l, A) = 0 := dif_neg h
      have h3 : S.isomorphism.operators l 0 = 0 := (S.isomorphism.operators l).map_zero
      exact (dif_neg h1).trans (h3.symm.trans (congrArg (S.isomorphism.operators l) h2.symm))
  have h4 := (congrArg (fun B : Λ × 𝒯'.bundle.jets →L[ℝ] Lp D' 2 T'.volume × Φ =>
    B (0, S.isomorphism.jets J)) h1).trans
      (S.isomorphism.operators_apply l (P.linearization (l, A)) 0 J)
  have h2 : P'.fieldOperator (S.isomorphism.pairs (l, A)) (S.isomorphism.jets J) =
      (P'.linearization (S.isomorphism.pairs (l, A)) (0, S.isomorphism.jets J)).1 :=
    congrArg (fun B : 𝒯'.bundle.jets →L[ℝ] Lp D' 2 T'.volume => B (S.isomorphism.jets J))
      (if_pos hA')
  have h3 : P.fieldOperator (l, A) J = (P.linearization (l, A) (0, J)).1 :=
    congrArg (fun B : 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume => B J) (if_pos hA)
  exact h2.trans ((congrArg Prod.fst h4).trans (congrArg (S.isomorphism.values l) h3.symm))

end Transfer

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]

private theorem Isomorphism.bordered_operators (e : P.Isomorphism P') (l : Λ)
    (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) :
    bordered (e.operators l L) = carried e.jets (e.values l) (bordered L) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 := (congrArg (fun J => e.operators l L ((Module.finBasis ℝ Λ).equivFunL.symm x.2, J))
    (e.jets.apply_symm_apply x.1)).symm.trans (e.operators_apply _ _ _ _)
  exact congrArg (fun v : Lp D' 2 T'.volume × Φ => (v.1, (Module.finBasis ℝ Φ).equivFunL v.2)) h1

/-- **The signs of regular solutions agree** up to the sign by which the orientations differ. -/
theorem Isomorphism.IsTurned.sgn_eq {e : P.Isomorphism P'} {o : P.Signs K} {o' : P'.Signs K'}
    {s : ℤ} (h : e.IsTurned o o' s) {z : Λ × (M → V)} (hz : P.IsSolution z) (hr : P.IsRegular z)
    (hK : z ∈ K) (hK' : e.pairs z ∈ K') :
    o'.sgn (e.pairs z) (P'.linearization (e.pairs z)) = s * o.sgn z (P.linearization z) := by
  obtain ⟨L, hL, hi⟩ := hr
  rw [e.linearization_pairs hz, hL.linearization_eq]
  refine (dif_pos hK').trans (Eq.trans ?_ (congrArg (s * ·) (dif_pos hK)).symm)
  refine (congrArg (o'.sign _) (e.bordered_operators _ L)).trans ?_
  exact h ⟨_, hK⟩ ⟨_, hK'⟩ hz.isField rfl ((corner_bordered L).trans
    (hL.fieldOperator_eq hz.isField).symm) (isInvertible_bordered hi)

/-- **The numbers of solutions agree** up to the sign by which the orientations differ. -/
theorem Isomorphism.IsTurned.number_eq {e : P.Isomorphism P'} {o : P.Signs K} {o' : P'.Signs K'}
    {s : ℤ} (h : e.IsTurned o o' s) {C : Set (Λ × (M → V))} {C' : Set (Λ × (M' → V'))}
    (hC : P.solutions C ⊆ K) (hC' : P'.solutions C' ⊆ K')
    (hCC : ∀ z, P.IsSolution z → (e.pairs z ∈ C' ↔ z ∈ C))
    (ho : ∀ z ∈ P'.solutions C', ∀ w ∈ P'.solutions C', z.1 = w.1 → 𝒯'.IsGaugeEquivalent z.2 w.2 →
      P'.IsRegular z → P'.IsRegular w ∧
        o'.sgn z (P'.linearization z) = o'.sgn w (P'.linearization w)) :
    P'.number C' o'.sgn = s * P.number C o.sgn := by
  classical
  have h1 : P.solutions (e.pairs ⁻¹' C') = P.solutions C :=
    ext fun z => and_congr_right (hCC z)
  have h2 {C₁ C₂ : Set (Λ × (M → V))} (h : P.solutions C₁ = P.solutions C₂) (σ) :
      P.count C₁ σ = P.count C₂ σ := by
    let f (A : Set (Λ × (M → V))) : ℤ :=
      ∑ᶠ c : Quotient ((⟨fun z w => z.1.1 = w.1.1 ∧ 𝒯.IsGaugeEquivalent z.1.2 w.1.2,
        fun _ => ⟨rfl, 𝒯.equivalence.refl _⟩, fun h => ⟨h.1.symm, 𝒯.equivalence.symm h.2⟩,
          fun h h' => ⟨h.1.trans h'.1, 𝒯.equivalence.trans h.2 h'.2⟩⟩ : Setoid A)),
        if P.IsRegular c.out.1 then σ c.out.1 else 0
    exact congrArg f h
  refine (e.number_eq ho).symm.trans ((h2 h1 _).trans ?_)
  refine Eq.trans (finsum_congr fun c => ?_) (smul_finsum s _).symm
  split_ifs with hr
  · exact (congrArg (o'.sgn _) (e.linearization_pairs c.out.2.1).symm).trans
      (h.sgn_eq c.out.2.1 hr (hC c.out.2) (hC' ⟨(e.isSolution_iff _ _).2 c.out.2.1,
        (hCC _ c.out.2.1).2 c.out.2.2⟩))
  · exact (smul_zero s).symm

end FurtherProofs.InstantonKnot.Problem
