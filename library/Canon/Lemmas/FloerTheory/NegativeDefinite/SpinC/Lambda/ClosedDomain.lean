/-
The value of a two-cochain on a closed domain.
-/
import Canon.HeegaardFloer.CobordismMap
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.DefectCochain

/-!
# The value of a two-cochain on a closed domain

A closed domain is a chain of a surface closed by chains of three handlebodies.  Let a two-cochain
have primitives along embeddings whose images cover the surface with the first handlebody, and the
other two.  Then its value on the domain is the sum over the circles of the last two families of the
difference of the values of the primitives.

## Main definitions

* `FloerTheory.NegativeDefinite.IsPrimitiveAlong`: a primitive of a two-cochain along a map.

## Main results

* `FloerTheory.NegativeDefinite.linearCombination_eq_of_isClosedDomain`: the value on a closed domain.
* `FloerTheory.NegativeDefinite.IsPrimitiveAlong.exists_prod`: a primitive extends to a cylinder.
-/

open Set Function AlgebraicTopology FloerAnalysis FloerAnalysis.IsCobordismMap Topology
open scoped Real

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {X : Type} [TopologicalSpace X] {ψ : singularCochain X ℚ 2} {d : ℕ}
  {Z Z' Z'' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace Z'']
  {j : C(Z, X)} {j' : C(Z', X)} {j'' : C(Z'', X)} {ζ : singularCochain Z ℚ 1}
  {ζ' : singularCochain Z' ℚ 1} {ζ'' : singularCochain Z'' ℚ 1}

/-- The cochain `ζ` is a primitive of `ψ`, pulled back along `j`. -/
def IsPrimitiveAlong (ψ : singularCochain X ℚ 2) (j : C(Z, X)) (ζ : singularCochain Z ℚ 1) : Prop :=
  singularCoboundary ℚ Z ℚ 1 ζ = singularCochainMap ℚ ℚ 2 j ψ

/-- The value of a two-cochain on a chain in the image of an embedding. -/
theorem IsPrimitiveAlong.linearCombination_eq (h : IsPrimitiveAlong ψ j ζ) (hj : IsEmbedding j)
    {u : singularChain X 2} (hu : u ∈ singularChainsIn X (range j) 2) {c : singularChain Z 1}
    (hc : singularChainBoundary X 2 u = singularChainPush 1 j c) :
    Finsupp.linearCombination ℤ ψ u = Finsupp.linearCombination ℤ ζ c := by
  obtain ⟨u', rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hj hu
  have hb : singularChainBoundary Z 2 u' = c := singularChainPush_injective 1 hj.injective
    ((singularChainBoundary_singularChainPush 2 _ u').symm.trans hc)
  rw [← linearCombination_singularCochainMap_eq (R := ℚ), ← h,
    linearCombination_singularCoboundary_eq, hb]

/-- The chain of a combination of closed curves. -/
def curveSum (a : Fin d → C(Circle, Z)) (m : Fin d → ℤ) : singularChain Z 1 :=
  ∑ i, Finsupp.single (SingularSimplex.ofPath (loopPath (a i))) (m i)

/-- A combination of closed curves is the image of one of curves over them. -/
theorem eq_push_curveSum {a : Fin d → Circle → X} {m : Fin d → ℤ} {c : singularChain X 1}
    (h : IsCurveSum a m c) {a' : Fin d → C(Circle, Z)} (ha : ∀ i z, j (a' i z) = a i z) :
    c = singularChainPush 1 j (curveSum a' m) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  rw [curveSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [singularChainPush_single]
  refine congrArg (Finsupp.single · (m i)) (Eq.trans (SingularSimplex.ext_toMap fun s => ?_)
    (SingularSimplex.toSSet_map_ofPath _ _).symm)
  rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath, hγ, ← ha]
  refine congrArg (fun θ : ℝ => j (a' i (Circle.exp θ))) ?_
  show 2 * π * s 1 = (1 - s 1) * 0 + s 1 * (2 * π)
  ring

/-- A cochain on a combination of closed curves. -/
theorem linearCombination_curveSum (ζ : singularCochain Z ℚ 1) (a : Fin d → C(Circle, Z))
    (m : Fin d → ℤ) :
    Finsupp.linearCombination ℤ ζ (curveSum a m) = ∑ i, (m i : ℚ) * loopValue ζ (a i) := by
  rw [curveSum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finsupp.linearCombination_single, zsmul_eq_mul, loopValue]

/-- **The value on a closed domain.** -/
theorem linearCombination_eq_of_isClosedDomain (hj : IsEmbedding j) (hj' : IsEmbedding j')
    (hj'' : IsEmbedding j'') (h : IsPrimitiveAlong ψ j ζ) (h' : IsPrimitiveAlong ψ j' ζ')
    (h'' : IsPrimitiveAlong ψ j'' ζ'') {F A B C : Set X} (hF : F ⊆ range j) (hA : A ⊆ range j)
    (hB : B ⊆ range j') (hC : C ⊆ range j'') {a b c : Fin d → Circle → X} {ja jb jc : Fin d → ℤ}
    {ω : singularChain X 2} (hω : IsClosedDomain F A B C a b c ja jb jc ω)
    {b₀ c₀ : Fin d → C(Circle, Z)} {b₁ : Fin d → C(Circle, Z')} {c₁ : Fin d → C(Circle, Z'')}
    (hb₀ : ∀ i z, j (b₀ i z) = b i z) (hc₀ : ∀ i z, j (c₀ i z) = c i z)
    (hb₁ : ∀ i z, j' (b₁ i z) = b i z) (hc₁ : ∀ i z, j'' (c₁ i z) = c i z) :
    Finsupp.linearCombination ℤ ψ ω =
      ∑ i, (jb i : ℚ) * (loopValue ζ (b₀ i) - loopValue ζ' (b₁ i)) +
        ∑ i, (jc i : ℚ) * (loopValue ζ (c₀ i) - loopValue ζ'' (c₁ i)) := by
  obtain ⟨p, hp, u, hu, v, hv, w, hw, -, hvb, hwc, hb, rfl⟩ := hω
  have hpu := h.linearCombination_eq hj (u := p - u) (c := curveSum b₀ jb + curveSum c₀ jc)
    (sub_mem (singularChainsIn_mono hF 2 hp) (singularChainsIn_mono hA 2 hu)) (by
      rw [map_sub, hb, map_add, map_add, add_assoc, add_sub_cancel_left, map_add,
        ← eq_push_curveSum hvb hb₀, ← eq_push_curveSum hwc hc₀])
  rw [show p - (u + v + w) = p - u - v - w by abel, map_sub, map_sub, hpu,
    h'.linearCombination_eq hj' (singularChainsIn_mono hB 2 hv) (eq_push_curveSum hvb hb₁),
    h''.linearCombination_eq hj'' (singularChainsIn_mono hC 2 hw) (eq_push_curveSum hwc hc₁),
    map_add]
  simp only [linearCombination_curveSum, mul_sub, Finset.sum_sub_distrib]
  ring

/-- A primitive along a map, pulled back. -/
theorem IsPrimitiveAlong.comp (h : IsPrimitiveAlong ψ j ζ) (f : C(Z', Z)) :
    IsPrimitiveAlong ψ (j.comp f) (singularCochainMap ℚ ℚ 1 f ζ) := by
  rw [IsPrimitiveAlong, ← singularCochainMap_singularCoboundary, h, singularCochainMap_comp,
    LinearMap.comp_apply]

/-- Two primitives differ by the same number on two loops that an annulus in both maps joins. -/
theorem IsPrimitiveAlong.loopValue_sub_eq (h : IsPrimitiveAlong ψ j ζ)
    (h' : IsPrimitiveAlong ψ j' ζ') {G : C(unitInterval × Circle, Z)}
    {G' : C(unitInterval × Circle, Z')} (hG : ∀ q, j (G q) = j' (G' q)) :
    loopValue ζ (G.comp (SpinC.annulusRim 0)) - loopValue ζ' (G'.comp (SpinC.annulusRim 0)) =
      loopValue ζ (G.comp (SpinC.annulusRim 1)) - loopValue ζ' (G'.comp (SpinC.annulusRim 1)) := by
  have e := loopValue_eq_of_homotopy (φ := singularCochainMap ℚ ℚ 1 G ζ -
    singularCochainMap ℚ ℚ 1 G' ζ') (by
      rw [map_sub, h.comp G, h'.comp G',
        show j.comp G = j'.comp G' from ContinuousMap.ext hG, sub_self])
    (ContinuousMap.id _)
  have e' : ∀ γ : C(Circle, unitInterval × Circle),
      loopValue (singularCochainMap ℚ ℚ 1 G ζ - singularCochainMap ℚ ℚ 1 G' ζ') γ =
        loopValue ζ (G.comp γ) - loopValue ζ' (G'.comp γ) := fun γ =>
    congrArg₂ (· - ·) (loopValue_map (R := ℚ) ζ G γ) (loopValue_map (R := ℚ) ζ' G' γ)
  rwa [e', e'] at e

/-- The start of a cylinder. -/
def cylinderStart (Z : Type) [TopologicalSpace Z] : C(Z, Z × unitInterval) :=
  ⟨fun a => (a, 0), by fun_prop⟩

/-- **A primitive extends from the start of a cylinder**, with the same values on loops. -/
theorem IsPrimitiveAlong.exists_prod {G : C(Z × unitInterval, X)}
    (hψ : singularCoboundary ℚ X ℚ 2 ψ = 0) (h : IsPrimitiveAlong ψ (G.comp (cylinderStart Z)) ζ) :
    ∃ ξ : singularCochain (Z × unitInterval) ℚ 1, IsPrimitiveAlong ψ G ξ ∧
      ∀ γ : C(Circle, Z), loopValue ξ ((cylinderStart Z).comp γ) = loopValue ζ γ := by
  let i := cylinderStart Z
  let r : C(Z × unitInterval, Z) := ContinuousMap.fst
  let H : G.Homotopy ((G.comp i).comp r) :=
    { toFun := fun q => G (q.2.1, unitInterval.symm q.1 * q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun a => by simp
      map_one_left := fun a => by simp [i, r, cylinderStart] }
  obtain ⟨θ, hθ⟩ := mem_singularCoboundaries_succ_iff.1
    (singularCochainMap_sub_mem_singularCoboundaries ℚ ℚ 2 H ⟨ψ, mem_singularCocycles_iff.2 hψ⟩)
  have hi : ∀ {k : ℕ} (φ : singularCochain Z ℚ k),
      singularCochainMap ℚ ℚ k i (singularCochainMap ℚ ℚ k r φ) = φ := fun {k} φ => by
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
    exact congrFun (congrArg DFunLike.coe (singularCochainMap_id ℚ ℚ k)) φ
  have hθ' : singularCoboundary ℚ _ ℚ 1 θ = singularCochainMap ℚ ℚ 2 G ψ -
      singularCochainMap ℚ ℚ 2 r (singularCoboundary ℚ Z ℚ 1 ζ) := by
    rw [hθ, h]
    rfl
  have hiθ : singularCoboundary ℚ Z ℚ 1 (singularCochainMap ℚ ℚ 1 i θ) = 0 := by
    rw [← singularCochainMap_singularCoboundary, hθ', map_sub, hi, h, singularCochainMap_comp,
      LinearMap.comp_apply, sub_self]
  refine ⟨singularCochainMap ℚ ℚ 1 r (ζ - singularCochainMap ℚ ℚ 1 i θ) + θ, ?_, fun γ => ?_⟩
  · rw [IsPrimitiveAlong, map_add, ← singularCochainMap_singularCoboundary, map_sub, hiθ, sub_zero,
      hθ', add_sub_cancel]
  · rw [← loopValue_map (R := ℚ), map_add, hi, sub_add_cancel]

end FloerTheory.NegativeDefinite

end
