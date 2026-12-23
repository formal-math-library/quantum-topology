/-
Automorphisms of a slice carry the operators over its cylinder along.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.CarriedHessian
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Bordism
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CylinderAction

/-!
# Automorphisms of a slice and the operators over its cylinder

The limits of the linearised equations at an end are critical connections or complex linear
operators.  An automorphism of the bundle of a slice which commutes with its term acts on both
kinds, and it carries the operators over the cylinder along.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.variation_imaginaryProduct`: isomorphisms of
  bundles and products with one-forms.
* `FurtherProofs.Orbifold.SliceDatum.IsCylinderAction.line_apply`,
  `FurtherProofs.Orbifold.SliceDatum.IsCylinderAction.comp_comp_mem_lines`: the action on the
  operators over the cylinder.
* `FurtherProofs.Orbifold.SliceDatum.IsCylinderAction.exists_labels`: **the action on the
  limits**.
-/

open scoped Quaternion BoundedContinuousFunction
open MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr)
open FurtherProofs.InstantonKnot (CarriesTerm ImaginaryForm consForm formMap formMap_one_apply
  imaginaryPair imaginaryPair_imaginarySymbol imaginaryProduct imaginarySymbol imaginarySymbol_zero
  productMatrix toForm toForm_imaginaryProduct)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Isomorphisms of bundles commute with the product with a one-form. -/
theorem QuaternionBundle.IsTurn.variation_imaginaryProduct {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
    {T : MetricFrame I M 4} {F F' : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : M → PropertyP.FormSpace} (h : F'.IsTurn F U b) (x : M) (w : PiLp 2 fun _ : Fin 4 => ℝ)
    (q : ImaginaryForm 4) :
    h.variation x (imaginaryProduct w q) = imaginaryProduct w (h.variation x q) :=
  toForm.injective <| by
    rw [h.toForm_variation, toForm_imaginaryProduct, toForm_imaginaryProduct, h.toForm_variation]
    refine PiLp.ext fun i => (formMap_one_apply _ _ i).trans ?_
    change (U x).symm (∑ k, productMatrix w i k • toForm q k) =
      ∑ k, productMatrix w i k • formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm q) k
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, formMap_one_apply]

namespace SliceDatum

/-- The images of terms of order zero are as close as before. -/
private theorem lipschitzWith_of_carriesTerm {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] {D : Module.End ℝ S} {U : S ≃ₗᵢ[ℝ] S}
    {τ : (Completion S →L[ℝ] Completion S) → Completion S →L[ℝ] Completion S}
    (hτ : ∀ β, CarriesTerm D U β (τ β)) : LipschitzWith 1 τ := .of_dist_le_mul fun b c => by
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact (hτ b).norm_sub_le (hτ c)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

variable {N : SliceDatum I} {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (h : N.bundle.IsTurn N.bundle u c)
include h

variable {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hab : N.IsCylinderAction u a b)
include hab

section Pairs

variable {Φ : SmoothSection N.bundle.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection N.bundle.imaginaryPairs}
  (hΦ : ∀ v y, (Φ v y).1.fst = (u y).symm (v y).1.fst ∧
    ∀ i, (Φ v y).1.snd i = (u y).symm ((v y).1.snd i))
include hΦ

omit hab in
/-- The action on pairs is that on forms. -/
private theorem apply_eq_imaginaryPair (v : SmoothSection N.bundle.imaginaryPairs) (y : N.Slice) :
    Φ v y = imaginaryPair (h.cylinder.variation (0, y) (imaginaryPair.symm (v y))) := by
  have h1 (a : ImaginaryForm 4) : consForm 3 ℍ[ℝ] (imaginaryPair a).1 = toForm a :=
    (consForm 3 ℍ[ℝ]).apply_symm_apply _
  refine Subtype.ext ((consForm 3 ℍ[ℝ]).injective (PiLp.ext fun i => ?_))
  rw [h1]
  refine Eq.trans ?_ (congrArg (· i) (h.cylinder.toForm_variation (0, y) _)).symm
  rw [formMap_one_apply, ← h1, imaginaryPair.apply_symm_apply]
  exact Fin.cases (hΦ v y).1 (hΦ v y).2 i

/-- **The slices** of the images of square integrable forms. -/
theorem IsCylinderAction.sliceEquiv_apply (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N.bundle.imaginaryPairs.sliceEquiv (toPairs N.frame (b f)) =
      (completionCongr Φ).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        (N.bundle.imaginaryPairs.sliceEquiv (toPairs N.frame f)) := by
  let A (y : N.Slice) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 := h.cylinder.variation (0, y)
  exact sliceEquiv_compLpL (Ψ := N.frame.cylinderEnd 1 (one_mul 1))
    (F' := N.bundle.cylinder.imaginaryForms) (ρ := imaginaryPair.toContinuousLinearEquiv)
    (σ := imaginaryPair.toContinuousLinearEquiv) N.bundle.isParallel_imaginaryPair (U := Φ)
    (Z := fun y => imaginaryPair.toContinuousLinearEquiv.toContinuousLinearMap ∘L A y ∘L
      imaginaryPair.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (apply_eq_imaginaryPair h hΦ) (A := A)
    (fun y p => congrArg (fun q => imaginaryPair (A y q)) (imaginaryPair.symm_apply_apply p).symm)
    (B := A)
    (fun y p => congrArg (fun q => imaginaryPair (A y q)) (imaginaryPair.symm_apply_apply p).symm)
    (a := a.toContinuousLinearMap) (hab.isJet_apply h) (b := b.toContinuousLinearMap)
    (hab.coeFn_apply h) f

/-- **The operators over the cylinder** are carried along if their terms are. -/
theorem IsCylinderAction.line_apply {β β' : ℝ →ᵇ N.ZeroTerm} (hβ : ∀ t, CarriesTerm
      N.bundle.isParallelSymbol_imaginaryPairs.operator Φ (β t) (β' t))
    (K : N.bundle.cylinder.imaginaryForms.jets) : N.line β' (a K) = b (N.line β K) := by
  let A (y : N.Slice) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 := h.cylinder.variation (0, y)
  exact N.bundle.isParallelSymbol_imaginaryPairs.lineOperator_eq
    (Ψ := N.frame.cylinderEnd 1 (one_mul 1)) (F' := N.bundle.cylinder.imaginaryForms)
    (γ := imaginarySymbol) (ρ := imaginaryPair.toContinuousLinearEquiv)
    (σ := imaginaryPair.toContinuousLinearEquiv)
    (by exact N.bundle.isParallel_imaginaryPair)
    (by exact IsParallel.symm N.bundle.isParallel_imaginaryPair)
    (fun i p => Fin.cases (congrArg imaginaryPair (imaginarySymbol_zero p))
      (fun i => imaginaryPair_imaginarySymbol i p) i)
    (U := Φ) (Z := fun y => imaginaryPair.toContinuousLinearEquiv.toContinuousLinearMap ∘L A y ∘L
      imaginaryPair.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (apply_eq_imaginaryPair h hΦ) (A := A)
    (fun y p => congrArg (fun q => imaginaryPair (A y q)) (imaginaryPair.symm_apply_apply p).symm)
    (B := A)
    (fun y p => congrArg (fun q => imaginaryPair (A y q)) (imaginaryPair.symm_apply_apply p).symm)
    (a := a.toContinuousLinearMap) (hab.isJet_apply h) (b := b.toContinuousLinearMap)
    (hab.coeFn_apply h) hβ K

/-- **The operators over the cylinder with given limits** are carried along if the terms of the
limits are. -/
theorem IsCylinderAction.comp_comp_mem_lines {β₀ β₁ β₀' β₁' : N.ZeroTerm}
    (h₀ : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator Φ β₀ β₀')
    (h₁ : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator Φ β₁ β₁') {ε : ℝ}
    {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hK : K ∈ N.lines ε β₀ β₁) :
    b.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap ∈ N.lines ε β₀' β₁' := by
  choose τ hτ using h₀.exists_term
  have hL := lipschitzWith_of_carriesTerm hτ
  obtain ⟨β, h4, h5, rfl⟩ := hK
  exact ⟨β.comp _ hL, (hτ β₀).eq h₀ ▸ (hL.continuous.tendsto _).comp h4,
    (hτ β₁).eq h₁ ▸ (hL.continuous.tendsto _).comp h5, ContinuousLinearMap.ext fun K =>
      (hab.line_apply h hΦ (β' := β.comp _ hL) (fun t => hτ (β t)) _).symm.trans
        (congrArg _ (a.apply_symm_apply K))⟩

end Pairs

/-- The complex structures of the square integrable forms are kept. -/
theorem IsCylinderAction.lpStructure_apply (v : N.UnitForm)
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    b (v.lpStructure f) = v.lpStructure (b f) := by
  refine Lp.ext ?_
  filter_upwards [hab.coeFn_apply h (v.lpStructure f), v.coeFn_valueTerm f, v.coeFn_valueTerm (b f),
    hab.coeFn_apply h f] with p h1 h2 h3 h4
  refine h1.trans ((congrArg (h.cylinder.variation (0, p.2)) h2).trans (Eq.trans ?_ h3.symm))
  rw [h4, map_neg]
  exact congrArg Neg.neg (h.cylinder.variation_imaginaryProduct _ _ _)

/-- The complex structures of the one-forms of class `L²_1` are kept. -/
theorem IsCylinderAction.jetStructure_apply (v : N.UnitForm)
    (K : N.bundle.cylinder.imaginaryForms.jets) :
    a (v.jetStructure K) = v.jetStructure (a K) :=
  N.bundle.cylinder.imaginaryForms.injective_jetValue <| (hab.jetValue_apply _).trans <|
    (congrArg b (v.jetValue_jetStructure K)).trans <| (lpStructure_apply h hab v _).trans <|
      (congrArg v.lpStructure (hab.jetValue_apply K).symm).trans (v.jetValue_jetStructure _).symm

/-- The images of the terms of complex linear operators. -/
private theorem isComplex_image {v : N.UnitForm} {β β' : N.ZeroTerm}
    (hβ : ∀ K, N.line (.const ℝ β') (a K) = b (N.line (.const ℝ β) K))
    (hβ' : (N.line (.const ℝ β)).IsInvertible ∧
      N.line (.const ℝ β) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ β)) :
    (N.line (.const ℝ β')).IsInvertible ∧
      N.line (.const ℝ β') ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ β') := by
  have h1 : N.line (.const ℝ β') = b.toContinuousLinearMap ∘L N.line (.const ℝ β) ∘L
      a.symm.toContinuousLinearMap := ContinuousLinearMap.ext fun K =>
    (congrArg _ (a.apply_symm_apply K).symm).trans (hβ _)
  refine ⟨h1 ▸ .comp ⟨_, rfl⟩ (hβ'.1.comp ⟨_, rfl⟩), ContinuousLinearMap.ext fun K => ?_⟩
  obtain ⟨K, rfl⟩ := a.surjective K
  exact (congrArg (N.line (.const ℝ β')) (hab.jetStructure_apply h v K).symm).trans <|
    (hβ _).trans <| (congrArg b (DFunLike.congr_fun hβ'.2 K)).trans <|
      (hab.lpStructure_apply h v _).trans (congrArg v.lpStructure (hβ K).symm)

/-- **An automorphism acts on the limits** of both kinds, and it carries the operators over the
cylinder with given limits along. -/
theorem IsCylinderAction.exists_labels (hs : N.IsFreeSymmetry h) (v : N.UnitForm) :
    ∃ g : Label v → Label v, (∀ B : {B // N.term.IsCritical B},
        ∃ hB : N.term.IsCritical (h.carry B.1), g (.inl B) = .inl ⟨h.carry B.1, hB⟩) ∧
      (∀ C, ∃ C', g (.inr C) = .inr C') ∧
      (∀ s, N.line (.const ℝ (g s).term) ∘L a.toContinuousLinearMap =
        b.toContinuousLinearMap ∘L N.line (.const ℝ s.term)) ∧
      ∀ ε s t, ∀ K ∈ N.lines ε s.term t.term, b.toContinuousLinearMap ∘L K ∘L
        a.symm.toContinuousLinearMap ∈ N.lines ε (g s).term (g t).term := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := h.exists_carriesTerm hs.keeps
  choose τ hτ using (hΦ' QuaternionBundle.isConnection_zero).exists_term
  have h1 {β β' : N.ZeroTerm} (hβ : CarriesTerm
      N.bundle.isParallelSymbol_imaginaryPairs.operator Φ β β')
      (K : N.bundle.cylinder.imaginaryForms.jets) :
      N.line (.const ℝ β') (a K) = b (N.line (.const ℝ β) K) :=
    hab.line_apply h hΦ (fun _ => hβ) K
  let g : Label v → Label v
    | .inl B => .inl ⟨h.carry B.1, hs.isCritical_carry.2 B.2⟩
    | .inr C => .inr ⟨τ C.1, isComplex_image h hab (h1 (hτ C.1)) C.2⟩
  have h2 (s : Label v) : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator Φ
      s.term (g s).term := by
    rcases s with B | C
    · exact hΦ' B.2.1
    · exact hτ C.1
  refine ⟨g, fun B => ⟨_, rfl⟩, fun C => ⟨_, rfl⟩, fun s => ContinuousLinearMap.ext fun K => ?_,
    fun ε s t K hK => hab.comp_comp_mem_lines h hΦ (h2 s) (h2 t) hK⟩
  exact (ContinuousLinearMap.comp_apply ..).trans (h1 (h2 s) K)

end SliceDatum

end FurtherProofs.Orbifold
