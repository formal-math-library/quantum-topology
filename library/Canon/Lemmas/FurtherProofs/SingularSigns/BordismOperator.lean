/-
Operators on sections over a cobordism as operators over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Closure
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismSpaces

/-!
# Operators over a cobordism

An operator of first order on smooth forms with compact support over the complement of a surface and
a sheet in `ℝ × S³` has a closure in the weighted spaces.  If the operator is elliptic over the
four-orbifold of the cobordism, then this closure is the operator between the Sobolev spaces of the
orbifold.

## Main definition

* `FurtherProofs.Orbifold.BordismSpaces.IsOperator`: the operators over the orbifold.

## Main result

* `FurtherProofs.Orbifold.BordismSpaces.isOperator`: **closures of elliptic operators**.
-/

open scoped Quaternion
open SingularInstanton MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.BordismSpaces

open InstantonKnot (ImaginaryForm imaginarySymbol readPath readValue)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} (𝒮 : BordismSpaces F V G R r)

/-- For each weight the closure of the operator `D` on sections is the operator `L` over the
orbifold. -/
structure IsOperator (hr : T.IsExponent fun x => (r x).1) (D : PairPath → PairPath)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) : Prop where
  domain_eq (ε : ℝ) : (cobordismSpaces V G).domain D ε = 𝒮.unknowns ε
  realises (ε : ℝ) : (𝒮.realisation ε).Realises ((cobordismSpaces V G).extend D ε)
    (F.withWeight (hr.const_mul ε) L)

variable {ε : ℝ}

omit [I.Boundaryless] in
/-- The elements given by the one-forms. -/
private theorem is_emb_iff {A : (cobordismSpaces V G).SquareSpace (formNorm G) ε
      (Lp (ImaginaryForm 4) 2 T.volume)} (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ x ∂T.volume,
        InstantonKnot.toForm (y x) = Real.exp (ε * (r x).1) • readPath R r (ofClass u) x)
    {u : SectionClass} {J : F.imaginaryForms.jets} : A.Is u (F.imaginaryForms.jetValue J) ↔
      ∃ hu : u ∈ 𝒮.unknowns ε, (𝒮.realisation ε).emb ⟨u, hu⟩ = J := by
  have h1 (u : 𝒮.unknowns ε) : A.Is u (F.imaginaryForms.jetValue ((𝒮.realisation ε).emb u)) :=
    (hA u (A.mem_space_iff.2 (𝒮.subset_squareIntegrable ε u.2)) _).2 (𝒮.toForm_emb ε u)
  constructor
  · intro h2
    obtain ⟨u', rfl⟩ := 𝒮.surjective_emb ε J
    obtain rfl : u = u' := h2.symm.trans (h1 u')
    exact ⟨u'.2, rfl⟩
  · rintro ⟨hu, rfl⟩
    exact h1 ⟨u, hu⟩

omit [I.Boundaryless] in
/-- The elements given by the values. -/
private theorem is_tgt_iff {A : (cobordismSpaces V G).SquareSpace (selfDualNorm G) ε
      (Lp (ImaginaryForm 4) 2 T.volume)} (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ x ∂T.volume,
        InstantonKnot.toForm (valueScale.symm (y x)) =
          Real.exp (ε * (r x).1) • readValue R r (ofClass u) x)
    {u : SectionClass} {y : Lp (ImaginaryForm 4) 2 T.volume} : A.Is u y ↔
      ∃ hu : u ∈ 𝒮.values ε, (𝒮.realisation ε).tgt ⟨u, hu⟩ =
        (valueScale.compLpL T.volume 2).symm y := by
  obtain ⟨z, rfl⟩ := (valueScale.compLpL T.volume 2).surjective y
  have h1 : u ∈ A.space ↔ u ∈ 𝒮.values ε := by
    rw [A.mem_space_iff, ← SetLike.mem_coe, 𝒮.coe_values]
    rfl
  rw [ContinuousLinearEquiv.symm_apply_apply]
  constructor
  · intro h2
    refine ⟨h1.1 h2.mem, Lp.ext ?_⟩
    filter_upwards [(hA u h2.mem _).1 h2, 𝒮.toForm_tgt ε ⟨u, h1.1 h2.mem⟩,
      valueScale.coeFn_compLpL T.volume 2 z] with x h3 h4 h5
    rw [h5, valueScale.symm_apply_apply] at h3
    exact InstantonKnot.toForm.injective (h4.trans h3.symm)
  · rintro ⟨hu, rfl⟩
    refine (hA u (h1.2 hu) _).2 ?_
    filter_upwards [𝒮.toForm_tgt ε ⟨u, hu⟩, valueScale.coeFn_compLpL T.volume 2
      ((𝒮.realisation ε).tgt ⟨u, hu⟩)] with x h4 h5
    rw [h5, valueScale.symm_apply_apply, h4]

/-- **Closures of elliptic operators** on the official sections are operators over the orbifold. -/
theorem isOperator [T2Space X] (h : IsCobordism V G A₀ R F r) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ]
    {N : κ → SliceDatum J} {ς c : κ → ℝ} {W : F.Ends N ς} (hr : W.IsClock (fun x => (r x).1) c)
    {B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hB : ∀ {θ : ℝ → ℝ} (hθ : T.IsBoundedCutoff fun x => θ (r x).1) f,
      B (lpSmul (ImaginaryForm 4) hθ f) = lpSmul (ImaginaryForm 4) hθ (B f))
    {D : PairPath → PairPath}
    (hD : IsReadAs F V G R r D (F.imaginaryForms.diracOperator imaginarySymbol B)) :
    𝒮.IsOperator hr.isExponent D (F.imaginaryForms.diracOperator imaginarySymbol B) := by
  obtain ⟨K, hK⟩ := W.isEndSystem.exists_isCurvatureBound fun k =>
    (W.toEnd k).isSliceBundle_imaginaryForms
  have key (ε : ℝ) : (cobordismSpaces V G).domain D ε = 𝒮.unknowns ε ∧
      (𝒮.realisation ε).Realises ((cobordismSpaces V G).extend D ε) (F.withWeight
        (hr.isExponent.const_mul ε) (F.imaginaryForms.diracOperator imaginarySymbol B)) := by
    obtain ⟨A, hA⟩ := h.exists_formSpace ε
    obtain ⟨A', hA'⟩ := h.exists_valueSpace ε
    exact (h.isClosure hr.isExponent hK hA hA' hB hD).realises (a := .refl ℝ _)
      (b := (valueScale.compLpL T.volume 2).symm) (𝒮.surjective_emb ε) (𝒮.is_emb_iff hA)
        (𝒮.is_tgt_iff hA') fun J => ContinuousLinearEquiv.symm_apply_apply _ _
  exact ⟨fun ε => (key ε).1, fun ε => (key ε).2⟩

end FurtherProofs.Orbifold.BordismSpaces
