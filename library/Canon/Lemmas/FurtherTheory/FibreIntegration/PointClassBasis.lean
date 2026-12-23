/-
Integration along the fibre as the coefficient of the class of a point.
-/
import Canon.Lemmas.FurtherTheory.FibreIntegration.LineClass

/-!
# The basis of a sphere bundle

When a class `q` of degree two restricts to the class of a point on every fibre of
`EG ×_G ℂP^1 → BG`, the cohomology of the total space is free over that of the base on `1` and `q`,
and integration along the fibre is the linear map with `ε (1) = 0` and `ε (q) = 1`.

## Main results

* `FurtherTheory.bijective_pullback_add_mul_class`: the basis.
* `FurtherTheory.isFibreIntegration_iff_apply_class`: the integration.
-/

open AlgebraicTopology KhovanovB MulAction Topology Set DirectSum
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace FurtherTheory

/-- A pulled back cochain that is a cocycle has a pulled back class. -/
theorem SphereAtlas.exists_map_eq_of_pullback {B E S : Type} [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace S] {p : C(E, B)} (A : SphereAtlas p S) (e₀ : S) {n : ℕ}
    {b : singularCochain B ℤ (n + 1)}
    (hb : singularCochainMap ℤ ℤ (n + 1) p b ∈ singularCocyclesB ℤ E ℤ (n + 1)) :
    ∃ a, singularCohomologyB.map ℤ ℤ (n + 1) p a = Submodule.Quotient.mk ⟨_, hb⟩ := by
  have hz : singularCochainMap ℤ ℤ (n + 2) p (singularCoboundary ℤ B ℤ (n + 1) b) = 0 := by
    rw [singularCochainMap_singularCoboundary]
    exact mem_singularCocycles_iff.1 hb
  obtain ⟨y, hy, hdy⟩ := (exists_small_cochain_operators (R := ℤ) (A := ℤ)
    (biUnion_interior_range A.isOpen A.cover)).2.2 (n + 1) _
      (isVanishingOnSmall_range fun i => A.isVanishingOn_of_pullback_eq_zero e₀ hz i)
      (singularCoboundary_sq_apply _ _ _ _ _)
  obtain ⟨t, -, ht⟩ := (exists_small_cochain_operators (R := ℤ) (A := ℤ)
    (biUnion_interior_range (fun i => (A.isOpen i).preimage p.continuous)
      (by rw [← preimage_iUnion, A.cover, preimage_univ]))).2.2 n
      (singularCochainMap ℤ ℤ (n + 1) p y)
      (isVanishingOnSmall_range fun i =>
        (IsVanishingOnSmall.isVanishingOn hy i).singularCochainMap ℤ p)
      (by rw [← singularCochainMap_singularCoboundary, hdy, hz])
  refine ⟨Submodule.Quotient.mk ⟨b - y, mem_singularCocycles_iff.2 (by
    rw [map_sub, hdy, sub_self])⟩, ?_⟩
  rw [singularCohomologyB.map_mk]
  refine singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨-t, ?_⟩)
  change _ = singularCochainMap ℤ ℤ (n + 1) p (b - y) - singularCochainMap ℤ ℤ (n + 1) p b
  rw [map_neg, ht, map_sub, sub_sub_cancel_left]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G (ℙ ℂ (Fin 2 → ℂ))] [ContinuousSMul G (ℙ ℂ (Fin 2 → ℂ))]
  {q : singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}

/-- **The cohomology of the total space is free on `1` and a class that restricts to the class of
a point on every fibre.** -/
theorem bijective_pullback_add_mul_class
    (hq : ∀ e : MilnorJoin.Point G, IsPointClass (singularCohomologyB.map ℤ ℤ 2
      (KhovanovB.fibreInclusion e) q)) :
    Function.Bijective fun p : (⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n) ×
        ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n =>
      equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) p.1 + equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) p.2 *
        DirectSum.of (fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) 2 q := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq q
  have hφ := isGlobalAngularCochain_of_class φ hq
  obtain ⟨f, hf, -⟩ := existsUnique_of_isGlobalAngular hφ
  have h (a b) := apply_pullback_add_mul_class hf hq a b
  refine ⟨fun x y e => ?_, fun x => ?_⟩
  · have h₂ : x.2 = y.2 := (h x.1 x.2).symm.trans ((congrArg f e).trans (h y.1 y.2))
    have e₁ : equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) x.1 =
        equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) y.1 := by
      simpa [h₂] using e
    refine Prod.ext ((h 0 x.1).symm.trans (Eq.trans ?_ (h 0 y.1))) h₂
    rw [e₁]
  · induction x using DirectSum.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]; abel⟩
    | of n x =>
      match n, x with
      | 0, x =>
        obtain ⟨a, rfl⟩ := exists_eq_map_of_lt_two hφ two_pos x
        exact ⟨(DirectSum.of _ 0 a, 0), by
          simp only [map_zero, zero_mul, add_zero]
          exact singularCohomologyRingMap_of ℤ _ 0 a⟩
      | 1, x =>
        obtain ⟨a, rfl⟩ := exists_eq_map_of_lt_two hφ one_lt_two x
        exact ⟨(DirectSum.of _ 1 a, 0), by
          simp only [map_zero, zero_mul, add_zero]
          exact singularCohomologyRingMap_of ℤ _ 1 a⟩
      | m + 2, x =>
        obtain ⟨b, c, hc, rfl⟩ := exists_combination hφ m x
        have hu := cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ)
          (singularCocycleMap ℤ ℤ m (borelProjection (G := G) (ℙ ℂ (Fin 2 → ℂ))) c).2 φ.2
        have hb : singularCochainMap ℤ ℤ (m + 2) (borelProjection (G := G) (ℙ ℂ (Fin 2 → ℂ))) b ∈
            singularCocyclesB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (m + 2) :=
          (Submodule.add_mem_iff_left _ hu).1 hc
        obtain ⟨a, ha⟩ := (borelAtlas G (ℙ ℂ (Fin 2 → ℂ))).exists_map_eq_of_pullback basePoint hb
        refine ⟨(DirectSum.of _ (m + 2) a, DirectSum.of _ m (Submodule.Quotient.mk c)), ?_⟩
        refine (congrArg₂ (fun u v => u + v * _) (singularCohomologyRingMap_of ℤ _ (m + 2) a)
          (singularCohomologyRingMap_of ℤ _ m _)).trans ?_
        rw [ha, singularCohomologyB.map_mk]
        exact (congrArg (_ + ·) (DirectSum.of_mul_of
          (A := fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) _ _)).trans
            (map_add (DirectSum.of
              (fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) (m + 2)) _
                _).symm

/-- **Integration along the fibre is the coefficient of the class of a point**: for a class `q`
that restricts to the class of a point on every fibre it is the additive map that takes
`π^* a + π^* b q` to `b`. -/
theorem isFibreIntegration_iff_apply_class
    (hq : ∀ e : MilnorJoin.Point G, IsPointClass (singularCohomologyB.map ℤ ℤ 2
      (KhovanovB.fibreInclusion e) q))
    {f : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n} :
    IsFibreIntegration f ↔ ∀ a b, f (equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) a +
      equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) b * DirectSum.of
        (fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) 2 q) = b := by
  refine ⟨fun hf => apply_pullback_add_mul_class hf hq, fun h => ?_⟩
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq q
  obtain ⟨g, hg, -⟩ := existsUnique_of_isGlobalAngular (isGlobalAngularCochain_of_class φ hq)
  convert hg
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := (bijective_pullback_add_mul_class hq).2 x
  exact (h a b).trans (apply_pullback_add_mul_class hg hq a b).symm

end FurtherTheory

end
