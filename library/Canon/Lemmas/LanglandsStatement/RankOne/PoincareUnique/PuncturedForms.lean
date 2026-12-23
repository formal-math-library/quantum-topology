import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.FormsCurve

/-!
# Invariant forms on an open part of a generating curve

Let the rational points of a smooth projective curve generate those of a smooth connected
commutative group in characteristic zero. An invariant form on the group is zero if its inverse
image is zero on some non-empty open part of the curve: the inverse image at the generic point
determines the form.

## Main results

* `ClassicalLanglands.eq_zero_of_sum_frameCoeff_comp`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicSet (functionFieldAlgebra)

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [IsIntegral X.left] {B₀ : Type u} [CommRing B₀] [Algebra k B₀]
  [Algebra B₀ k] [IsScalarTower k B₀ k] {n : ℕ}
  (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k])) {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsCommMonObj G] [IsIntegral G.left] [Smooth G.hom]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) (f : X ⟶ G) {m : ℕ}
  (hgen : ∀ a : 𝟙_ _ ⟶ G, ∃ y : Fin m → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ y i ≫ f).prod = a)

include hgen in
/-- **The coefficients of the differential are independent** on a non-empty open part of the
curve. -/
theorem eq_zero_of_sum_frameCoeff_comp {U₀ : Over (Spec (CommRingCat.of k))} (j : U₀ ⟶ X)
    [IsOpenImmersion j.left] [Nonempty U₀.left] (c : Fin n → k)
    (h : ∀ (V : U₀.left.Opens) (P : vectorFields U₀ V),
      ∑ i, algebraMap k Γ(U₀.left, V) (c i) * frameCoeff b j₀ h₀ (j ≫ f) P i = 0) : c = 0 := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : Smooth U₀.hom := Over.w j ▸ inferInstance
  obtain ⟨u, hu⟩ : genericPoint X.left ∈ j.left.opensRange :=
    ((genericPoint_spec X.left).mem_open_set_iff j.left.opensRange.2).2
      ⟨_, trivial, ⟨Classical.arbitrary U₀.left, rfl⟩⟩
  obtain ⟨W, hW, huW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : G.left.Opens))
    (x := (j ≫ f).left u) trivial
  obtain ⟨d, V, hVU, huV, hV, ⟨co⟩⟩ :=
    exists_coordinateChart (X := U₀) (U := (j ≫ f).left ⁻¹ᵁ W) (x := u) huW
  have hVW : V ≤ (j ≫ f).left ⁻¹ᵁ W := hVU.trans inf_le_left
  have hz : cotangentPullback (R := Γ(U₀.left, V)) j₀ h₀ (affineChart hV ≫ j ≫ f)
      (∑ i, c i • b i) = 0 :=
    (existsUnique_differential_of_linear hV co 0).unique
      (fun P => (sum_frameCoeff_eq_lift b j₀ h₀ (j ≫ f) hW hV hVW c P).symm.trans (h V P))
      (fun P => map_zero _)
  let := functionFieldAlgebra X.hom
  let K := X.left.functionField
  have hr : ∀ y, (curveGenericPoint X).left y = j.left u := fun y =>
    (curveGenericPoint_apply y).trans hu.symm
  let q : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ U₀ :=
    Over.homMk (IsOpenImmersion.lift j.left (curveGenericPoint X).left
      (by rintro _ ⟨y, rfl⟩; exact ⟨u, (hr y).symm⟩)) (by
        rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w])
  have hq : q ≫ j = curveGenericPoint X := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  obtain ⟨φ, hφ⟩ := exists_affineChart_factor hV q fun y => by
    have e : j.left (q.left y) = j.left u := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hq]
      exact hr y
    rwa [j.left.isOpenEmbedding.injective e]
  let : Algebra Γ(U₀.left, V) K := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k Γ(U₀.left, V) K :=
    IsScalarTower.of_algebraMap_eq' φ.hom.comp_algebraMap.symm
  have hc := cotangentPullback_comp j₀ h₀ (R' := K) (affineChart hV ≫ j ≫ f)
  rw [← Category.assoc, show specMap (IsScalarTower.toAlgHom k Γ(U₀.left, V) K) ≫ affineChart hV = q
    from hφ, ← Category.assoc, hq] at hc
  have hv := injective_cotangentPullback_curve b j₀ h₀ f (curveGenericPoint X)
    curveGenericPoint_apply hgen (a₁ := ∑ i, c i • b i) (a₂ := 0) (by
      rw [hc, LinearMap.comp_apply, hz, map_zero, map_zero])
  funext i
  refine (congrFun (b.repr_sum_self c) i).symm.trans ?_
  rw [hv, map_zero]
  rfl

end ClassicalLanglands
