/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumRep.AnalyticSections.InverseImage
import Canon.Lemmas.FurtherProofs.TwistedModuli.NormalLift

/-!
# Maps with algebraic graph

A continuous map from the complex points of a normal proper variety to those of a proper scheme is a
morphism as soon as its graph is closed in the Zariski topology.

## Main results

* `TwistedModuli.exists_hom_of_graph`
-/

open CategoryTheory Limits AlgebraicGeometry Set StatementNotions SchemePoints FurtherTheory
open Scheme.ValuedPoints

noncomputable section

namespace TwistedModuli

/-- Morphisms of varieties that agree on complex points are equal. -/
theorem hom_ext_of_map {X Y : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType X.hom]
    [IsReduced X.left] [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] {f f' : X ⟶ Y}
    (h : ∀ x, AnalyticPoints.map f x = AnalyticPoints.map f' x) : f = f' := by
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := (Over.w f).symm ▸ ‹LocallyOfFiniteType X.hom›
  refine Over.OverMorphism.ext (ext_of_apply_eq Y.hom Set.univ isClosed_univ.isLocallyClosed
    dense_univ (fun x _ hx => ?_) ((Over.w f).trans (Over.w f').symm))
  let y : analyticPoints X := ⟨pointOfClosedPoint X.hom x hx,
    (pointOfClosedPoint_comp X.hom x hx).trans (Spec.map_id _).symm⟩
  have hy : y.1 default = x := pointOfClosedPoint_apply X.hom x hx _
  rw [← hy]
  exact congrArg (fun z : analyticPoints Y => z.1 default) (h y)

/-- **Maps with algebraic graph are morphisms**: a continuous map `τ` from the complex points of a
normal proper variety to those of a proper scheme, such that every pair of points outside its graph
is told apart from the graph by two proportional pairs of regular functions. -/
theorem exists_hom_of_graph {X Y : Over (Spec (CommRingCat.of ℂ))} [IsProper X.hom] [IsProper Y.hom]
    [IsIntegral X.left] (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x))
    {τ : analyticPoints X → analyticPoints Y} (hτ : Continuous τ)
    (h : ∀ x y, τ x ≠ y → ∃ (U : X.left.Opens) (V : Y.left.Opens) (a b : Γ(X.left, U))
      (a' b' : Γ(Y.left, V)), x ∈ pointsIn U ∧ y ∈ pointsIn V ∧
        evalOrZero a x * evalOrZero b' y ≠ evalOrZero b x * evalOrZero a' y ∧
          ∀ z ∈ pointsIn U, τ z ∈ pointsIn V →
            evalOrZero a z * evalOrZero b' (τ z) = evalOrZero b z * evalOrZero a' (τ z)) :
    ∃ f : X ⟶ Y, ∀ x, AnalyticPoints.map f x = τ x := by
  let P : Over (Spec (CommRingCat.of ℂ)) := Over.mk (pullback.fst X.hom Y.hom ≫ X.hom)
  let p : P ⟶ X := Over.homMk (pullback.fst X.hom Y.hom)
  let q : P ⟶ Y := Over.homMk (pullback.snd X.hom Y.hom) pullback.condition.symm
  have hP : IsProper P.hom := inferInstanceAs (IsProper (pullback.fst X.hom Y.hom ≫ X.hom))
  obtain ⟨e, he⟩ := isHomeomorph_iff_exists_homeomorph.1
    (isHomeomorph_pair p q (IsPullback.of_hasPullback X.hom Y.hom))
  have hp (z) : AnalyticPoints.map p z = (e z).1 := congrArg Prod.fst (congrFun he z).symm
  have hq (z) : AnalyticPoints.map q z = (e z).2 := congrArg Prod.snd (congrFun he z).symm
  have := compactSpace_analyticPoints (X := X)
  let t (x : analyticPoints X) : analyticPoints P := e.symm (x, τ x)
  have ht (x) : e (t x) = (x, τ x) := e.apply_symm_apply _
  obtain ⟨Z, i, Ψ, hi, -, hΨ⟩ := exists_closedSubscheme (X := P) (t := t) (C := ∅)
    (V := closure (range fun x => basePoint (t x)))
    (e.symm.continuous.comp (continuous_id.prodMk hτ))
    (fun x x' h => congrArg Prod.fst (e.symm.injective h)) isClosed_closure
    (fun x => subset_closure ⟨x, rfl⟩) isClosed_empty (disjoint_empty _) (by
      refine fun z hz => Or.inl ?_
      by_contra hzt
      obtain ⟨U, V, a, b, a', b', hU, hV, hne, hgraph⟩ := h (e z).1 (e z).2 fun h => hzt
        ⟨(e z).1, e.symm_apply_eq.2 (Prod.ext rfl h)⟩
      have hzW : basePoint z ∈ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V :=
        ⟨mem_pointsIn_iff.1 (AnalyticPoints.map_mem_pointsIn.1 ((hp z).symm ▸ hU)),
          mem_pointsIn_iff.1 (AnalyticPoints.map_mem_pointsIn.1 ((hq z).symm ▸ hV))⟩
      obtain ⟨W, hW, hzW, hWUV⟩ := exists_isAffineOpen_mem_and_subset hzW
      have hWU : W ≤ p.left ⁻¹ᵁ U := hWUV.trans inf_le_left
      have hWV : W ≤ q.left ⁻¹ᵁ V := hWUV.trans inf_le_right
      let c : Γ(P.left, W) := p.left.appLE U W hWU a * q.left.appLE V W hWV b' -
        p.left.appLE U W hWU b * q.left.appLE V W hWV a'
      have hc {y} (hy : y ∈ pointsIn W) : evalHom y hy c =
          evalOrZero a (e y).1 * evalOrZero b' (e y).2 -
            evalOrZero b (e y).1 * evalOrZero a' (e y).2 := by
        simp only [c, map_sub, map_mul, ← hp, ← hq]
        simp only [← evalOrZero_of_mem _ hy, QuantumRep.AnalyticSections.evalOrZero_appLE _ _ _ hy]
      have hz' : basePoint z ∈ P.left.basicOpen c := mem_pointsIn_iff.1
        ((mem_pointsIn_basicOpen hW c z (mem_pointsIn_iff.2 hzW)).2 (by
          rw [hc, sub_ne_zero]
          exact hne))
      obtain ⟨_, hy, x, rfl⟩ := mem_closure_iff.1 hz _ (P.left.basicOpen c).2 hz'
      have hxW : t x ∈ pointsIn W := mem_pointsIn_iff.2 (P.left.basicOpen_le c hy)
      refine (mem_pointsIn_basicOpen hW c _ hxW).1 (mem_pointsIn_iff.2 hy) ?_
      rw [hc, ht, sub_eq_zero]
      refine hgraph x ?_ ?_
      · have := AnalyticPoints.map_mem_pointsIn.2 (pointsIn_mono hWU hxW)
        rwa [hp, ht] at this
      · have := AnalyticPoints.map_mem_pointsIn.2 (pointsIn_mono hWV hxW)
        rwa [hq, ht] at this)
  have hip (x) : AnalyticPoints.map (i ≫ p) (Ψ x) = x := by rw [map_comp, hΨ, hp, ht]
  have hinj : Function.Injective (AnalyticPoints.map (i ≫ p)) :=
    Function.RightInverse.injective fun z => by
      obtain ⟨x, rfl⟩ := Ψ.surjective z
      rw [hip]
  have : IsProper Z.hom := by
    rw [← Over.w i]
    infer_instance
  have := isFinite_of_injective_map (i ≫ p) hinj
  obtain ⟨φ, hφ⟩ := exists_lift hX (i ≫ p) hinj (𝟙 X) fun x => ⟨Ψ x, (hip x).trans
    (toHom_injective (Category.comp_id _).symm)⟩
  refine ⟨φ ≫ i ≫ q, fun x => ?_⟩
  obtain ⟨x', hx'⟩ := Ψ.surjective (AnalyticPoints.map φ x)
  obtain rfl : x = x' := by
    rw [← hip x', hx', ← map_comp, hφ]
    exact toHom_injective (Category.comp_id _).symm
  rw [map_comp, ← hx', map_comp, hΨ, hq, ht]

end TwistedModuli
