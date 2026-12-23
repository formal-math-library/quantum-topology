/-
Problems in other coordinates of the parameters and of the conditions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySigns

/-!
# Other coordinates

If other coordinates are used for the parameters and the conditions of a problem, its solutions stay
the same.  Their number changes by the signs of the isomorphisms.

## Main definition

* `FurtherProofs.Orbifold.Problem.change P e f`: the problem in other coordinates.

## Main results

* `FurtherProofs.Orbifold.Problem.IsRegularTo.of_change`: regular problems.
* `FurtherProofs.Orbifold.Problem.number_change`,
  `FurtherProofs.Orbifold.Family.Signs.IsInvariant.number_change`: the numbers of solutions.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (Orientation basisSign corner)

open OrbifoldSpace

namespace Problem

open FurtherProofs.InstantonKnot (Orientation basisSign corner)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {𝒯 : Theory T V D} {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] (P : Problem 𝒯 Λ Φ) (e : Λ' ≃L[ℝ] Λ) (f : Φ ≃L[ℝ] Φ')

/-- The problem in other coordinates of the parameters and of the conditions. -/
def change : Problem 𝒯 Λ' Φ' where
  metric := P.metric ∘ e
  term := P.term ∘ e
  condition l A := f (P.condition (e l) A)

variable {P} {z : Λ' × (M → V)}

/-- Solutions in other coordinates. -/
theorem isSolution_change_iff : (P.change e f).IsSolution z ↔ P.IsSolution (e z.1, z.2) := by
  have h1 : f (P.condition (e z.1) z.2) = 0 ↔ P.condition (e z.1) z.2 = 0 :=
    f.toLinearEquiv.map_eq_zero_iff
  exact ⟨fun h => ⟨h.1, h.2, h1.1 h.3⟩, fun h => ⟨h.1, h.2, h1.2 h.3⟩⟩

variable [FiniteDimensional ℝ D] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- A linearised problem in other coordinates. -/
def changeOperator (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) :
    Λ' × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ' :=
  ((ContinuousLinearEquiv.refl ℝ (Lp D 2 T.volume)).prodCongr f : _ →L[ℝ] _) ∘L L ∘L
    (e.prodCongr (.refl ℝ 𝒯.bundle.jets) : _ →L[ℝ] _)

variable {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}

/-- **The linearised problem** in other coordinates. -/
theorem IsLinearization.change (h : P.IsLinearization (e z.1, z.2) L) :
    (P.change e f).IsLinearization z (changeOperator e f L) := by
  intro m J w hJ y
  obtain ⟨h1, h2⟩ := h (e m) J w hJ
  have h3 (s : ℝ) : e (z.1 + s • m) = e z.1 + s • e m := by simp
  refine ⟨?_, ?_⟩
  · filter_upwards [h1] with x hx
    refine hx.congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact congrArg₂ (fun a b => 𝒯.equation a (z.2 + s • y.2) x + b (z.2 + s • y.2) x +
      𝒯.fixing (P.metric (e z.1)) z.2 (s • y.2) x) (congrArg P.metric (h3 s))
        (congrArg P.term (h3 s))
  · refine (f.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact congrArg (fun l => f (P.condition l (z.2 + s • y.2))) (h3 s)

/-- The linearised problems correspond to each other. -/
theorem exists_isLinearization_change_iff
    {p : (Λ' × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ') → Prop} :
    (∃ L, (P.change e f).IsLinearization z L ∧ p L) ↔
      ∃ L, P.IsLinearization (e z.1, z.2) L ∧ p (changeOperator e f L) := by
  refine ⟨fun ⟨L, hL, hp⟩ => ?_, fun ⟨L, hL, hp⟩ => ⟨_, hL.change e f, hp⟩⟩
  have h1 : (P.change e f).IsLinearization (e.symm (e z.1), z.2) L := by
    rwa [e.symm_apply_apply]
  have h2 := h1.change (z := (e z.1, z.2)) e.symm f.symm
  have h3 : (P.change e f).change e.symm f.symm = P := by
    cases P
    simp [Problem.change, Function.comp_def]
  rw [h3] at h2
  refine ⟨_, h2, ?_⟩
  convert hp using 1
  exact ContinuousLinearMap.ext fun x => by simp [changeOperator, Prod.map]

/-- Regular solutions correspond to each other. -/
theorem isRegular_change_iff : (P.change e f).IsRegular z ↔ P.IsRegular (e z.1, z.2) :=
  (exists_isLinearization_change_iff e f).trans <| exists_congr fun _ => and_congr_right' <|
    (ContinuousLinearMap.isInvertible_equiv_comp
      (e := (ContinuousLinearEquiv.refl ℝ (Lp D 2 T.volume)).prodCongr f)).trans <|
        ContinuousLinearMap.isInvertible_comp_equiv (e := e.prodCongr (.refl ℝ 𝒯.bundle.jets))

/-- **Regular problems** are regular in other coordinates. -/
theorem IsRegularTo.of_change {K : Set (Λ × (M → V))} {k : ℤ}
    (h : (P.change e f).IsRegularTo {z | (e z.1, z.2) ∈ K} k) : P.IsRegularTo K k := by
  intro z hz L hL hF hk
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp hF
    (e.prodCongr (.refl ℝ 𝒯.bundle.jets))
    ((ContinuousLinearEquiv.refl ℝ (Lp D 2 T.volume)).prodCongr f)
  have h0 : (e (e.symm z.1), z.2) = z := Prod.ext (e.apply_symm_apply _) rfl
  have h3 := h (e.symm z.1, z.2) ⟨(isSolution_change_iff e f).2 (h0.symm ▸ hz.1),
    mem_ofPred.2 (h0.symm ▸ hz.2)⟩ (changeOperator e f L) (.change e f (h0.symm ▸ hL)) h1
      (h2.trans_le hk)
  intro y
  obtain ⟨x, hx⟩ := h3 (((ContinuousLinearEquiv.refl ℝ (Lp D 2 T.volume)).prodCongr f) y)
  exact ⟨_, ((ContinuousLinearEquiv.refl ℝ (Lp D 2 T.volume)).prodCongr f).injective hx⟩

/-- **The number of solutions in other coordinates.**  The sign `s` belongs to the change of the
coordinates. -/
theorem number_change {K : Set (Λ × (M → V))}
    {sgn : Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → ℤ}
    {sgn' : Λ' × (M → V) → (Λ' × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ') → ℤ} {s : ℤ}
    (h : ∀ z ∈ P.solutions K, ∀ z' ∈ P.solutions K, z.1 = z'.1 → 𝒯.IsGaugeEquivalent z.2 z'.2 →
      P.IsRegular z → P.IsRegular z' ∧ sgn z (P.linearization z) = sgn z' (P.linearization z'))
    (hs : ∀ z : Λ' × (M → V), (e z.1, z.2) ∈ P.solutions K → ∀ L,
      P.IsLinearization (e z.1, z.2) L → L.IsInvertible →
        sgn' z (changeOperator e f L) = s * sgn (e z.1, z.2) L) :
    (P.change e f).number {z | (e z.1, z.2) ∈ K} sgn' = s * P.number K sgn := by
  classical
  let g : (P.change e f).solutions {z | (e z.1, z.2) ∈ K} ≃ P.solutions K :=
    (e.toEquiv.prodCongr (Equiv.refl _)).subtypeEquiv fun z =>
      and_congr_left' (isSolution_change_iff e f)
  let q : Quotient ((P.change e f).setoid {z | (e z.1, z.2) ∈ K}) ≃ Quotient (P.setoid K) :=
    Quotient.congr g fun z z' => and_congr_left' e.injective.eq_iff.symm
  rw [number, number, count, count, ← smul_eq_mul, smul_finsum]
  refine finsum_eq_of_bijective q q.bijective fun c => ?_
  have h0 : q c = ⟦g c.out⟧ := (congrArg q c.out_eq).symm
  obtain ⟨h1, h2⟩ := h0 ▸ Quotient.mk_out (s := P.setoid K) (g c.out)
  have h3 : (P.change e f).IsRegular c.out.1 ↔ P.IsRegular (g c.out).1 := isRegular_change_iff e f
  by_cases h4 : (P.change e f).IsRegular c.out.1
  · obtain ⟨h5, h6⟩ := h _ (g c.out).2 _ (q c).out.2 h1.symm (𝒯.equivalence.symm h2) (h3.1 h4)
    obtain ⟨L, hL, hi⟩ := h3.1 h4
    have h7 := (IsLinearization.change (z := c.out.1) e f hL).linearization_eq
    rw [if_pos h4, if_pos h5, ← h6, hL.linearization_eq, h7]
    exact hs _ (g c.out).2 L hL hi
  · rw [if_neg h4, if_neg fun h' => h4 (h3.2 (h _ (q c).out.2 _ (g c.out).2 h1 h2 h').1), smul_zero]

/-- The operators in the direction of the fields are the same. -/
theorem fieldOperator_change : (P.change e f).fieldOperator z = P.fieldOperator (e z.1, z.2) := by
  by_cases hA : 𝒯.IsField z.2
  swap
  · exact (if_neg hA).trans (if_neg hA).symm
  by_cases hL : ∃ L, P.IsLinearization (e z.1, z.2) L
  · obtain ⟨L, hL⟩ := hL
    rw [hL.fieldOperator_eq hA, (hL.change e f).fieldOperator_eq hA]
    exact ContinuousLinearMap.ext fun x => by simp [changeOperator]
  · have h1 : ¬∃ L, (P.change e f).IsLinearization z L := fun ⟨L', hL'⟩ =>
      hL (((exists_isLinearization_change_iff e f (p := fun _ => True)).1 ⟨L', hL', trivial⟩).imp
        fun _ => And.left)
    rw [fieldOperator, fieldOperator, linearization, linearization, dif_neg hL, dif_neg h1]
    rfl

/-- The orientations in other coordinates. -/
def Signs.change {K : Set (Λ × (M → V))} (o : P.Signs K) :
    (P.change e f).Signs {z | (e z.1, z.2) ∈ K} :=
  let g (z : T.FieldSpace {z : Λ' × (M → V) | (e z.1, z.2) ∈ K}) : T.FieldSpace K :=
    ⟨(e z.1.1, z.1.2), z.2⟩
  have he : 1 ≤ ((max 1 ‖(e : Λ' →L[ℝ] Λ)‖₊ : NNReal) : ENNReal) :=
    ENNReal.coe_le_coe.2 (le_max_left _ _)
  have hg : Continuous g := LipschitzWith.continuous (K := max 1 ‖(e : Λ' →L[ℝ] Λ)‖₊) fun z w =>
    max_le (((e : Λ' →L[ℝ] Λ).lipschitz z.1.1 w.1.1).trans
      (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _)) (le_max_left _ _)))
        ((le_max_right _ _).trans (le_mul_of_one_le_left' he))
  have hD (z) : P.fieldOperator (g z).1 = (P.change e f).fieldOperator z.1 :=
    (fieldOperator_change e f).symm
  { sign := fun z => o.sign (g z)
    sign_eq_one_or := fun hS => o.sign_eq_one_or (hS.trans (hD _).symm)
    sign_eq_mul_relSign := fun hS hS' =>
      o.sign_eq_mul_relSign (hS.trans (hD _).symm) (hS'.trans (hD _).symm)
    eventually_sign_eq := fun hS hSi => ((o.comap hg).eventually_sign_eq
      (hS.trans (hD _).symm) hSi).mono fun _ hx h => hx (h.trans (hD _).symm) }

/-- **The signs** in other coordinates. -/
theorem Signs.sgn_change {K : Set (Λ × (M → V))} (o : P.Signs K) [FiniteDimensional ℝ Λ]
    [FiniteDimensional ℝ Λ'] {Ψ Ψ' : Type*} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
    [FiniteDimensional ℝ Ψ] [NormedAddCommGroup Ψ'] [NormedSpace ℝ Ψ'] [FiniteDimensional ℝ Ψ']
    (f' : Ψ ≃L[ℝ] Ψ') (hz : (e z.1, z.2) ∈ K)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Ψ}
    (hL : .fst ℝ _ Ψ ∘L L ∘L .inr ℝ Λ _ = P.fieldOperator (e z.1, z.2)) (hi : L.IsInvertible) :
    (o.change e f).sgn z (changeOperator e f' L) =
      basisSign e * basisSign f' * o.sgn (e z.1, z.2) L := by
  have h1 : (o.change e f).sgn z (changeOperator e f' L) =
      o.signOf (⟨(e z.1, z.2), hz⟩ : T.FieldSpace K) (changeOperator e f' L) := dif_pos hz
  have h2 : o.sgn (e z.1, z.2) L = o.signOf (⟨(e z.1, z.2), hz⟩ : T.FieldSpace K) L := dif_pos hz
  rw [h1, h2]
  exact InstantonKnot.Orientation.signOf_comp_equiv o hL hi e f'

end Problem

namespace Family

open FurtherProofs.InstantonKnot (Orientation basisSign corner)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  {P : Family F Λ} {S : Set (M → FormSpace)} (o : P.Signs S) (e : Λ' ≃L[ℝ] Λ) (f : Φ ≃L[ℝ] Φ')
  {C : Λ → (M → FormSpace) → Φ}

/-- The orientations of a family in other coordinates of the parameters. -/
def Signs.change : (P.comp e.contDiff).Signs S := Problem.Signs.change e (.refl ℝ Unit) o

variable [T2Space M] {o}

/-- Gauge transformations keep the signs also in other coordinates. -/
theorem Signs.IsInvariant.change (ho : o.IsInvariant) : (o.change e).IsInvariant := by
  intro g z z' hz hz' p q L hL hi
  have h1 : corner L = (P.problem fun _ _ => ()).fieldOperator (e z.1.1, z.1.2) :=
    hL.trans (Problem.fieldOperator_change (P := P.problem fun _ _ => ()) e (.refl ℝ Unit))
  have h2 : (e z'.1.1, z'.1.2) = (e z.1.1, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.1.2) :=
    congrArg (fun z : Λ' × (M → FormSpace) => (e z.1, z.2)) hz'
  exact ho g ⟨(e z.1.1, z.1.2), z.2⟩ ⟨(e z'.1.1, z'.1.2), z'.2⟩ hz h2 h1 hi

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Φ]
  [FiniteDimensional ℝ Φ']

/-- **The number of solutions of a family in other coordinates.** -/
theorem Signs.IsInvariant.number_change (ho : o.IsInvariant) (hC : F.theory.IsCondition C)
    (U : Set Λ) :
    ((P.comp e.contDiff).problem fun l A => f (C (e l) A)).number {z | z.2 ∈ S ∧ e z.1 ∈ U}
      (o.change e).sgn = basisSign e * basisSign f *
        (P.problem C).number {z | z.2 ∈ S ∧ z.1 ∈ U} o.sgn := by
  refine Problem.number_change (P := P.problem C) e f (K := {z | z.2 ∈ S ∧ z.1 ∈ U})
    (fun z hz w hw => ho.sgn_eq hC hz.1.isField hw.1.isField hz.2.1 hw.2.1) fun z hz L hL hi => ?_
  exact Problem.Signs.sgn_change e (.refl ℝ Unit) o f hz.2.1
    (fst_comp_eq_fieldOperator hL hz.1.isField) hi

end Family

end FurtherProofs.Orbifold
