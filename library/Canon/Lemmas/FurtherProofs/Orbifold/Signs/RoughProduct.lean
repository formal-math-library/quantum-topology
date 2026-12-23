/-
Products of rough one-forms with the forms over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SkewProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.MeasurableField
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SliceLabels
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.RoughProduct

/-!
# Products with rough one-forms

A one-form on a closed three-orbifold belongs to a self-dual two-form on the cylinder, which acts on
the one-forms there.  If it is smooth off a thin set, with bounded derivatives, then this product
acts on the forms of class `L²_1`, and its commutator with the operator `d/dt + D₀` is of order
zero.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_zeroTerm`: measurable fields of endomorphisms.
* `FurtherProofs.Orbifold.SliceDatum.line_zero`: the operator `d/dt + D₀`.
* `FurtherProofs.Orbifold.SliceDatum.exists_product`: products with rough one-forms.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace NNReal
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (ImaginaryForm IsThin fieldForm headForm imaginaryPair imaginaryProduct
  imaginarySymbol symbolPairing symbolPairing_apply toForm)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- Operators without terms of order zero. -/
private theorem lineOperator_zero {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
    {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (F : MetricBundle Ψ.frame V) (F' : MetricBundle Ψ.frame.cylinder V')
    (γ : Fin (n + 1) → V' →L[ℝ] W) (L : V' →L[ℝ] V) (L' : V →L[ℝ] W) :
    F.lineOperator F' γ L L' 0 = F'.diracOperator γ 0 := by
  rw [MetricBundle.lineOperator, map_zero, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero]

section Lp

variable {α W : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup W]
  {a b c : Lp W 2 μ}

private theorem neg_eq_of_ae (h : ∀ᵐ p ∂μ, -a p = b p) : -a = b := by
  refine Lp.ext ?_
  filter_upwards [h, Lp.coeFn_neg a] with p h1 h2
  rw [h2, Pi.neg_apply, h1]

private theorem neg_eq_add_of_ae (h : ∀ᵐ p ∂μ, -a p = b p + c p) : -a = b + c := by
  refine Lp.ext ?_
  filter_upwards [h, Lp.coeFn_neg a, Lp.coeFn_add b c] with p h1 h2 h3
  rw [h2, h3, Pi.neg_apply, Pi.add_apply, h1]

end Lp

section Term

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {S : Set X}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T U} {F' : MetricBundle T.cylinder V} {B : U →ₗ[ℝ] V →ₗ[ℝ] V}
  {γ : Fin (n + 1) → V →L[ℝ] V}

/-- Operators of Dirac type at products with rough sections. -/
private theorem exists_roughTerm (hB : IsParallelPairing F.cylinder F' F' B)
    (hγ : ∀ k u v, γ k (B u v) = B u (γ k v)) (hS : IsThin T.cover (proj ⁻¹' S)) :
    ∃ K : ℝ≥0, ∀ (C : ℝ≥0) (a : X → U), F.IsRough S C a →
      ∃ (A : F'.jets →L[ℝ] F'.jets) (Y Z : X → V →L[ℝ] V),
        ‖A‖ ≤ K * C ∧ AEStronglyMeasurable Y T.volume ∧ AEStronglyMeasurable Z T.volume ∧
        (∀ᵐ x ∂T.volume, ‖Y x‖ ≤ K * C) ∧ (∀ᵐ x ∂T.volume, ‖Z x‖ ≤ K * C) ∧
        (∀ x v, Y x v = B (a x) v) ∧ (∀ x v, Z x v = ∑ i, γ i.succ (B (F.deriv i a x) v)) ∧
        ∀ J, F'.jetValue (A J) =ᵐ[T.cylinder.volume] (fun p => Y p.2 (F'.jetValue J p)) ∧
          F'.diracOperator γ 0 (A J) =ᵐ[T.cylinder.volume] fun p =>
            Y p.2 (F'.diracOperator γ 0 J p) + Z p.2 (F'.jetValue J p) := by
  obtain ⟨K, hK⟩ := MetricBundle.exists_pairJets_of_isThin hB hS
  set Q := B.toContinuousBilinearMap
  set G := (symbolPairing (fun i : Fin n => γ i.succ) B).toContinuousBilinearMap
  refine ⟨(K + ‖Q‖₊ + ‖G‖₊) * (n + 1), fun C a ha => ?_⟩
  set C' : ℝ≥0 := (n + 1) * C
  have hs (x) (hx : x ∉ S) : F.IsSmoothAt a x := ha.isSmoothAt (by rwa [proj_lift])
  have h1 (x) (hx : x ∉ S) : ‖a x‖ ≤ C' := (ha.norm_le hx).trans <| NNReal.coe_le_coe.2 <|
    le_mul_of_one_le_left' (by simp)
  have h2 (x) (hx : x ∉ S) : ‖F.gradient a x‖ ≤ C' := (ha.norm_gradient_le hx).trans <| by
    simp only [C']
    push_cast
    gcongr
    simp
  obtain ⟨A, hA, hAJ⟩ := hK C' a hs h1 h2
  obtain ⟨h3, h4⟩ := MetricBundle.aestronglyMeasurable_of_isThin hS hs
  have h0 : ∀ᵐ x ∂T.volume, x ∉ S :=
    T.ae_volume_iff.2 (measure_eq_zero_iff_ae_notMem.1 hS.measure_eq_zero)
  have hle {r : ℝ≥0} (hr : r ≤ K + ‖Q‖₊ + ‖G‖₊) :
      (r * C' : ℝ) ≤ ((K + ‖Q‖₊ + ‖G‖₊) * (n + 1) : ℝ≥0) * C := by
    rw [← NNReal.coe_mul, ← NNReal.coe_mul, NNReal.coe_le_coe, mul_assoc]
    gcongr
  refine ⟨A, fun x => Q (a x), fun x => G (F.gradient a x), hA.trans (hle ?_),
    Q.continuous.comp_aestronglyMeasurable h3, G.continuous.comp_aestronglyMeasurable h4,
    h0.mono fun x hx => (Q.le_opNorm_of_le (h1 x hx)).trans (hle (r := ‖Q‖₊) ?_),
    h0.mono fun x hx => (G.le_opNorm_of_le (h2 x hx)).trans (hle (r := ‖G‖₊) le_add_self),
    fun x v => rfl, fun x v => symbolPairing_apply _ _ _ _, fun J => ⟨(hAJ J).1, ?_⟩⟩
  · rw [add_assoc]
    exact le_self_add
  · rw [add_right_comm]
    exact le_add_self
  · filter_upwards [MetricBundle.coeFn_diracOperator_zero (γ := γ) (A J),
      MetricBundle.coeFn_diracOperator_zero (γ := γ) J, (hAJ J).2] with p h5 h6 h7
    have h8 : G (F.gradient a p.2) (F'.jetValue J p) =
        ∑ i : Fin n, γ i.succ (B (F.gradient a p.2 i) (F'.jetValue J p)) :=
      symbolPairing_apply _ _ _ _
    have h9 (k : Fin (n + 1)) : F'.jetGradient (A J) p k = B (a p.2) (F'.jetGradient J p k) +
        B (headForm n U (F.gradient a p.2) k) (F'.jetValue J p) :=
      congrArg (fun b : PiLp 2 fun _ : Fin (n + 1) => V => b k) h7
    have h10 : B (headForm n U (F.gradient a p.2) 0) (F'.jetValue J p) = 0 :=
      (congrArg (B · (F'.jetValue J p)) rfl).trans (LinearMap.map_zero₂ B _)
    rw [h5, h6, h8, map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun k => Q (a p.2) _),
      add_assoc, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · rw [h9, h10, add_zero]
      exact hγ _ _ _
    · rw [h9, map_add]
      exact congrArg (· + _) (hγ _ _ _)

end Term

/-- Measurable fields of endomorphisms, in other coordinates of the fibres. -/
private theorem exists_fieldTerm {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F : MetricBundle T V) (e : W ≃ₗᵢ[ℝ] V)
    {Y : X → W →L[ℝ] W} (hY : AEStronglyMeasurable Y T.volume) {C : ℝ≥0}
    (hC : ∀ᵐ x ∂T.volume, ‖Y x‖ ≤ C) :
    ∃ b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F), ‖b‖ ≤ C ∧
      (∀ f : Lp W 2 T.cylinder.volume, ((e.symm : V →L[ℝ] W).compLpL 2 _ ∘L
        F.sliceTerm (.const ℝ b) ∘L (e : W →L[ℝ] V).compLpL 2 _) f =ᵐ[T.cylinder.volume]
          fun p => Y p.2 (f p)) ∧
      ((∀ᵐ x ∂T.volume, ∀ p q, ⟪Y x p, q⟫ = ⟪p, Y x q⟫) → ∀ u v, ⟪b u, v⟫ = ⟪u, b v⟫) := by
  let L := (e : W →L[ℝ] V)
  let L' := (e.symm : V →L[ℝ] W)
  have hc : Continuous fun A : W →L[ℝ] W => L ∘L A ∘L L' :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hY' : AEStronglyMeasurable (fun x => L ∘L Y x ∘L L') T.volume :=
    hc.comp_aestronglyMeasurable hY
  have hC' : ∀ᵐ x ∂T.volume, ‖L ∘L Y x ∘L L'‖ ≤ C := by
    filter_upwards [hC] with x hx
    refine ContinuousLinearMap.opNorm_le_bound _ C.2 fun p => ?_
    refine (e.norm_map _).trans_le (((Y x).le_of_opNorm_le hx _).trans_eq ?_)
    exact congrArg ((C : ℝ) * ·) (e.symm.norm_map p)
  obtain ⟨b, h1, h2, h3⟩ := F.exists_fieldTerm hY' hC'
  refine ⟨b, h1, fun f => ?_, fun h => h3 ?_⟩
  · filter_upwards [L'.coeFn_compLpL (F.sliceTerm (.const ℝ b) (L.compLpL 2 _ f)),
      h2 (L.compLpL 2 _ f), L.coeFn_compLpL f] with p h4 h5 h6
    refine h4.trans ?_
    rw [h5, h6]
    exact (e.symm_apply_apply _).trans (congrArg (Y p.2) (e.symm_apply_apply _))
  · filter_upwards [h] with x hx p q
    have h4 := hx (e.symm p) (e.symm q)
    rw [← e.inner_map_map, ← e.inner_map_map (e.symm p), e.apply_symm_apply,
      e.apply_symm_apply] at h4
    exact h4

variable {N : SliceDatum I}

/-- **Measurable fields of endomorphisms** act on the forms over the cylinder. -/
theorem SliceDatum.exists_zeroTerm {Y : N.Slice → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}
    (hY : AEStronglyMeasurable Y N.frame.volume) {C : ℝ≥0} (hC : ∀ᵐ x ∂N.frame.volume, ‖Y x‖ ≤ C) :
    ∃ b : N.ZeroTerm, ‖b‖ ≤ C ∧
      (∀ f, N.valueTerm (.const ℝ b) f =ᵐ[N.frame.cylinder.volume] fun p => Y p.2 (f p)) ∧
      ((∀ᵐ x ∂N.frame.volume, ∀ p q, ⟪Y x p, q⟫ = ⟪p, Y x q⟫) → ∀ u v, ⟪b u, v⟫ = ⟪u, b v⟫) :=
  exists_fieldTerm N.bundle.imaginaryPairs imaginaryPair hY hC

/-- The product with one-forms on the slices. -/
private abbrev product :
    (PiLp 2 fun _ : Fin 3 => ℝ) →ₗ[ℝ] ImaginaryForm 4 →ₗ[ℝ] ImaginaryForm 4 :=
  imaginaryProduct ∘ₗ headForm 3 ℝ

private theorem isParallelPairing_product (N : SliceDatum I) :
    IsParallelPairing (MetricBundle.trivial N.frame ℝ).forms.cylinder
      N.bundle.cylinder.imaginaryForms N.bundle.cylinder.imaginaryForms product := by
  have h := N.bundle.cylinder.isParallelPairing_imaginaryProduct
  rw [← MetricBundle.cylinder_trivial, MetricBundle.cylinder_values] at h
  exact h.comp (MetricBundle.isParallel_headForm _)

private theorem inner_symbol_product (i : Fin 3) (v : PiLp 2 fun _ : Fin 3 => ℝ)
    (a b : ImaginaryForm 4) : ⟪imaginarySymbol i.succ (product v a), b⟫ =
      ⟪a, imaginarySymbol i.succ (product v b)⟫ := by
  have h1 (a b : ImaginaryForm 4) :
      ⟪imaginarySymbol i.succ a, b⟫ = -⟪a, imaginarySymbol i.succ b⟫ := by
    rw [← imaginaryPair.inner_map_map, ← imaginaryPair.inner_map_map a,
      InstantonKnot.imaginaryPair_imaginarySymbol, InstantonKnot.imaginaryPair_imaginarySymbol]
    exact InstantonKnot.inner_pairSymbol i _ _
  have h2 (a b : ImaginaryForm 4) : ⟪product v a, b⟫ = -⟪a, product v b⟫ := by
    rw [← toForm.inner_map_map, ← toForm.inner_map_map a]
    exact (congrArg (⟪·, toForm b⟫)
      (InstantonKnot.toForm_imaginaryProduct (fieldForm v) a)).trans
        ((InstantonKnot.inner_formProduct rfl _ _).trans (congrArg (-⟪toForm a, ·⟫)
          (InstantonKnot.toForm_imaginaryProduct (fieldForm v) b).symm))
  rw [h1, h2, neg_neg]
  exact congrArg (⟪a, ·⟫) (InstantonKnot.imaginarySymbol_imaginaryProduct (fieldForm v) _ b).symm

namespace SliceDatum

variable {S : Set N.Slice}

/-- The operator `d/dt + D₀`. -/
theorem line_zero (N : SliceDatum I) :
    N.line 0 = N.bundle.cylinder.imaginaryForms.diracOperator imaginarySymbol 0 :=
  lineOperator_zero (Ψ := N.frame.cylinderEnd 1 (one_mul 1)) N.bundle.imaginaryPairs
    N.bundle.cylinder.imaginaryForms _ _ _

/-- **Products with rough one-forms** on the forms of class `L²₁` over the cylinder. -/
theorem exists_product (hS : IsThin N.frame.cover (proj ⁻¹' S)) :
    ∃ K : ℝ≥0, ∀ (C : ℝ≥0) (w : N.Slice → PiLp 2 fun _ : Fin 3 => ℝ),
    N.frame.IsRoughForm S C w → ∃ (P B : N.ZeroTerm)
      (A : N.bundle.cylinder.imaginaryForms.jets →L[ℝ] N.bundle.cylinder.imaginaryForms.jets),
      ‖P‖ ≤ K * C ∧ ‖B‖ ≤ K * C ∧ ‖A‖ ≤ K * C ∧ (∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) ∧
      (∀ f, N.valueTerm (.const ℝ P) f =ᵐ[N.frame.cylinder.volume]
        fun p => -imaginaryProduct (fieldForm (w p.2)) (f p)) ∧
      (∀ J, N.bundle.cylinder.imaginaryForms.jetValue (A J) =
        N.valueTerm (.const ℝ P) (N.bundle.cylinder.imaginaryForms.jetValue J)) ∧
      ∀ J, N.line 0 (A J) = N.valueTerm (.const ℝ P) (N.line 0 J) +
        N.valueTerm (.const ℝ B) (N.bundle.cylinder.imaginaryForms.jetValue J) := by
  obtain ⟨K, hK⟩ := exists_roughTerm (isParallelPairing_product N)
    (fun k u v => InstantonKnot.imaginarySymbol_imaginaryProduct (fieldForm u) k v) hS
  refine ⟨K, fun C w hw => ?_⟩
  obtain ⟨A, Y, Z, hA, hY, hZ, hYC, hZC, hYw, hZw, hJ⟩ := hK C w hw
  obtain ⟨P, hP, hPf, -⟩ := exists_zeroTerm (N := N) (C := K * C) hY.neg
    (hYC.mono fun x hx => by simpa using hx)
  obtain ⟨B, hB, hBf, hBs⟩ := exists_zeroTerm (N := N) (C := K * C) hZ.neg
    (hZC.mono fun x hx => by simpa using hx)
  refine ⟨P, B, -A, hP.trans_eq (by simp), hB.trans_eq (by simp), (by simpa using hA), hBs ?_,
    fun f => ?_, fun J => ?_, fun J => ?_⟩
  · refine .of_forall fun x a b => ?_
    have h : ⟪Z x a, b⟫ = ⟪a, Z x b⟫ := by
      rw [hZw, hZw, sum_inner, inner_sum]
      exact Finset.sum_congr rfl fun i _ => inner_symbol_product i _ a b
    exact (inner_neg_left _ _).trans ((congrArg Neg.neg h).trans (inner_neg_right _ _).symm)
  · exact (hPf f).trans (.of_forall fun p => congrArg Neg.neg (hYw _ _))
  · refine (map_neg N.bundle.cylinder.imaginaryForms.jetValue (A J)).trans (neg_eq_of_ae ?_)
    filter_upwards [hPf (N.bundle.cylinder.imaginaryForms.jetValue J), (hJ J).1] with p h1 h2
    exact (congrArg Neg.neg h2).trans h1.symm
  · rw [line_zero]
    refine (map_neg (N.bundle.cylinder.imaginaryForms.diracOperator imaginarySymbol 0) (A J)).trans
      (neg_eq_add_of_ae ?_)
    filter_upwards [hPf (N.bundle.cylinder.imaginaryForms.diracOperator imaginarySymbol 0 J),
      hBf (N.bundle.cylinder.imaginaryForms.jetValue J), (hJ J).2] with p h1 h2 h3
    exact (congrArg Neg.neg h3).trans ((neg_add _ _).trans (congrArg₂ (· + ·) h1.symm h2.symm))

end SliceDatum

end FurtherProofs.Orbifold
