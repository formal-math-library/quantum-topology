/-
Integration along the fibre is linear over the cohomology of the base.
-/
import Canon.Lemmas.FurtherTheory.FibreIntegration.Integration

/-!
# The projection formula

Below degree two every class of the total space of an oriented Borel bundle of `ℂP^1` is pulled
back, and integration along the fibre commutes with the product by a pulled back class on the
left.

## Main results

* `FurtherTheory.exists_eq_map_of_lt_two`: below degree two every class is pulled back.
* `FurtherTheory.apply_equivariantPullback_mul`: linearity over the base.
-/

open AlgebraicTopology KhovanovB MulAction Topology Set DirectSum OpenCochains
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace FurtherTheory

namespace SphereAtlas

variable {B E S : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace S]
  {p : C(E, B)} {A : SphereAtlas p S} {w : singularCohomologyB ℤ S ℤ 2} {e₀ : S}
  {ψ : singularCochain E ℤ 2} {ε : singularCochain B ℤ 3}

/-- Below degree two every class is pulled back from the base. -/
theorem IsAngular.surjective_map_of_lt_two (hw : IsSphereClass ℤ 2 w e₀)
    (hψ : A.IsAngular w ψ ε) {n : ℕ} (hn : n < 2) :
    Function.Surjective (singularCohomologyB.map ℤ ℤ n p) := fun x => by
  obtain ⟨γ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  let g : (pullCone p).M (n + 1) := (0, toBase γ.1)
  obtain ⟨a, e, -, he₁, he₂⟩ := CochainSystem.surjective_of_isExactAt_cone _
    (hψ.isExactAt_gysinHom hw (n + 1)) (c := g) (by
      refine ⟨mem_pairVanish_iff.2 (isVanishingOn_univ_iff.2 ?_),
        mem_pairVanish_iff.2 (isVanishingOn_univ_iff.2 ?_)⟩
      · exact map_zero (singularCoboundary ℤ B ℤ (n + 1))
      · change singularCochainMap ℤ ℤ (n + 1) p 0 - singularCoboundary ℤ E ℤ n γ.1 = 0
        rw [map_zero, mem_singularCocycles_iff.1 γ.2, sub_zero])
  rcases n with _ | _ | m
  · let e₁ : singularCochain B ℤ 0 := e.1.1
    have h₁ : (0 : singularCochain B ℤ 1) - 0 - singularCoboundary ℤ B ℤ 0 e₁ = 0 :=
      isVanishingOn_univ_iff.1 (mem_pairVanish_iff.1 he₁)
    have h₂ : γ.1 - 0 - (singularCochainMap ℤ ℤ 0 p e₁ - 0) = 0 :=
      isVanishingOn_univ_iff.1 (mem_pairVanish_iff.1 he₂)
    rw [sub_zero, zero_sub, neg_eq_zero] at h₁
    rw [sub_zero, sub_zero, sub_eq_zero] at h₂
    exact ⟨Submodule.Quotient.mk ⟨e₁, mem_singularCocycles_iff.2 h₁⟩,
      map_classOf p _ h₂.symm γ.2⟩
  · let e₁ : singularCochain B ℤ 1 := e.1.1
    let e₂ : singularCochain E ℤ 0 := e.2.1
    have h₁ : (0 : singularCochain B ℤ 2) - 0 - singularCoboundary ℤ B ℤ 1 e₁ = 0 :=
      isVanishingOn_univ_iff.1 (mem_pairVanish_iff.1 he₁)
    have h₂ : γ.1 - 0 - (singularCochainMap ℤ ℤ 1 p e₁ - singularCoboundary ℤ E ℤ 0 e₂) = 0 :=
      isVanishingOn_univ_iff.1 (mem_pairVanish_iff.1 he₂)
    rw [sub_zero, zero_sub, neg_eq_zero] at h₁
    rw [sub_zero, sub_eq_zero] at h₂
    refine ⟨Submodule.Quotient.mk ⟨e₁, mem_singularCocycles_iff.2 h₁⟩, ?_⟩
    rw [singularCohomologyB.map_mk]
    refine singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨e₂, ?_⟩)
    change _ = singularCochainMap ℤ ℤ 1 p e₁ - γ.1
    rw [h₂]
    abel
  · omega

end SphereAtlas

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G (ℙ ℂ (Fin 2 → ℂ))] [ContinuousSMul G (ℙ ℂ (Fin 2 → ℂ))]

/-- Below degree two every class of an oriented bundle is pulled back. -/
theorem exists_eq_map_of_lt_two {ψ : singularCochain (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (hψ : IsGlobalAngularCochain ψ) {n : ℕ} (hn : n < 2)
    (x : singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) :
    ∃ a, singularCohomologyB.map ℤ ℤ n (borelProjection (ℙ ℂ (Fin 2 → ℂ))) a = x := by
  obtain ⟨w, e₀, hw, hs⟩ := exists_pointClass_isSphereClass
  obtain ⟨ε, hA⟩ := exists_isAngular hψ hw
  exact hA.surjective_map_of_lt_two hs hn x

variable {f : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
  ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n}

/-- Every pulled back class goes to zero. -/
theorem apply_equivariantPullback (hf : IsFibreIntegration f)
    (b : ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n) :
    f (equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) b) = 0 := by
  induction b using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of n a =>
    refine (congrArg f (singularCohomologyRingMap_of ℤ _ n a)).trans ?_
    match n, a with
    | 0, a => exact hf.1 0 two_pos _
    | 1, a => exact hf.1 1 one_lt_two _
    | m + 2, a => exact apply_map_projection hf m a
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

/-- The product of the pull-back of a cocycle and a combination is a combination. -/
theorem cup_combination (ψ : singularCochain (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2) {p n : ℕ}
    (d : singularCochain (MilnorJoin.Base G) ℤ p)
    (b : singularCochain (MilnorJoin.Base G) ℤ (n + 2))
    (c : singularCochain (MilnorJoin.Base G) ℤ n) :
    cochainCup (LinearMap.mul ℤ ℤ) p (n + 2)
        (singularCochainMap ℤ ℤ p (borelProjection (ℙ ℂ (Fin 2 → ℂ))) d) (combination ψ b c) =
      combination ψ (cochainCup (LinearMap.mul ℤ ℤ) p (n + 2) d b)
        (cochainCup (LinearMap.mul ℤ ℤ) p n d c) := by
  change _ = singularCochainMap ℤ ℤ (p + (n + 2)) (borelProjection (ℙ ℂ (Fin 2 → ℂ)))
      (cochainCup (LinearMap.mul ℤ ℤ) p (n + 2) d b) +
    cochainCup (LinearMap.mul ℤ ℤ) (p + n) 2
      (singularCochainMap ℤ ℤ (p + n) (borelProjection (ℙ ℂ (Fin 2 → ℂ)))
        (cochainCup (LinearMap.mul ℤ ℤ) p n d c)) ψ
  rw [combination, map_add, singularCochainMap_cochainCup, singularCochainMap_cochainCup]
  refine congrArg (_ + ·) (funext fun s => ?_)
  exact (cochainCup_assoc (LinearMap.mul ℤ ℤ) (LinearMap.mul ℤ ℤ) (LinearMap.mul ℤ ℤ)
    (LinearMap.mul ℤ ℤ) (fun a b c => mul_assoc a b c) p n 2 _ _ ψ s).symm

/-- **Integration along the fibre is linear over the cohomology of the base.** -/
theorem apply_equivariantPullback_mul (hf : IsFibreIntegration f)
    (b : ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n)
    (x : ⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) :
    f (equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) b * x) = b * f x := by
  obtain ⟨-, ψ, hψ, -⟩ := id hf
  induction b using DirectSum.induction_on with
  | zero => rw [map_zero, zero_mul, map_zero, zero_mul]
  | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, add_mul]
  | of p a =>
    induction x using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | of n x =>
      match n, x with
      | 0, x =>
        obtain ⟨α, rfl⟩ := exists_eq_map_of_lt_two hψ two_pos x
        refine Eq.trans ?_
          (((congrArg (_ * ·) (hf.1 0 two_pos _)).trans (mul_zero _)).symm)
        rw [← singularCohomologyRingMap_of]
        exact (congrArg f (map_mul (equivariantPullback (ℙ ℂ (Fin 2 → ℂ))) _ _).symm).trans
          (apply_equivariantPullback hf _)
      | 1, x =>
        obtain ⟨α, rfl⟩ := exists_eq_map_of_lt_two hψ one_lt_two x
        refine Eq.trans ?_
          (((congrArg (_ * ·) (hf.1 1 one_lt_two _)).trans (mul_zero _)).symm)
        rw [← singularCohomologyRingMap_of]
        exact (congrArg f (map_mul (equivariantPullback (ℙ ℂ (Fin 2 → ℂ))) _ _).symm).trans
          (apply_equivariantPullback hf _)
      | m + 2, x =>
        obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
        obtain ⟨e, c, h, rfl⟩ := exists_combination hψ m x
        have hd : cochainCup (LinearMap.mul ℤ ℤ) p m φ.1 c.1 ∈
            singularCocyclesB ℤ (MilnorJoin.Base G) ℤ (p + m) :=
          cochainCup_mem_singularCocycles _ φ.2 c.2
        have hprod := cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ)
          (singularCocycleMap ℤ ℤ p (borelProjection (ℙ ℂ (Fin 2 → ℂ))) φ).2 h
        have h' : combination ψ (cochainCup (LinearMap.mul ℤ ℤ) p (m + 2) φ.1 e)
            (cochainCup (LinearMap.mul ℤ ℤ) p m φ.1 c.1) ∈
              singularCocyclesB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (p + m + 2) := by
          rw [← cup_combination]
          exact hprod
        refine Eq.trans ?_ (((congrArg (_ * ·) (apply_of_isGlobalAngular hf hψ h)).trans
          (DirectSum.of_mul_of (A := fun k => singularCohomologyB ℤ (MilnorJoin.Base G) ℤ k)
            (Submodule.Quotient.mk φ) (Submodule.Quotient.mk c))).symm)
        refine Eq.trans (congrArg f ?_)
          ((apply_of_isGlobalAngular hf hψ (c := ⟨_, hd⟩) h').trans rfl)
        refine (congrArg (· * _) (singularCohomologyRingMap_of ℤ _ p _)).trans ?_
        refine (DirectSum.of_mul_of
          (A := fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) _ _).trans ?_
        exact congrArg _ ((cupProductB_mk_mk _ _ _).trans (classOf_congr (cup_combination ψ _ _ _)))

end FurtherTheory

end
