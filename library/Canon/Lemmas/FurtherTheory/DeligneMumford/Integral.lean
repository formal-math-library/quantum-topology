/-
Integration over the Deligne–Mumford spaces: existence and uniqueness.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Existence
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.IntegralUnique
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Kunneth

/-!
# Integration over the Deligne–Mumford spaces

A functional on the cohomology of `M̄_{g,n}` that kills all degrees but the top one and counts the
points of local universal families with the inverse of their automorphisms exists and is unique.

## Main results

* `FurtherTheory.DeligneMumford.existsUnique_integral`.
* `FurtherTheory.DeligneMumford.existsUnique_dual`: the integral pairs the cohomology perfectly.
* `FurtherTheory.DeligneMumford.existsUnique_isPushforward`: so push-forwards exist.
* `FurtherTheory.DeligneMumford.existsUnique_integratesCrossProducts`: integrals over products.
-/

open Set Metric StableMappingClass.Moduli ModuliIntersectionData AlgebraicTopology
open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace FurtherTheory.DeligneMumford

open StableNodalCurve (Moduli IsLocalFamily)

variable {g n : ℕ}

/-- There is no class on an empty space. -/
theorem subsingleton_cohomology_of_isEmpty {X : Type*} [TopologicalSpace X] [IsEmpty X] :
    Subsingleton (ComplexCohomology X) := by
  have h : ∀ k, Subsingleton (singularCohomologyB ℂ X ℂ k) := fun k => by
    refine ⟨fun a b => ?_⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    refine congrArg _ (Subtype.ext (funext fun s => ?_))
    exact isEmptyElim (α := X) (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋k⦌) s
      (stdSimplex.vertex 0))
  exact DFunLike.coe_injective.subsingleton

/-- A functional that counts the point of `M̄_{0,3}` takes on the class of a function its value. -/
theorem apply_of_countsPoint_zero_three {I : ComplexCohomology (Moduli 0 3) →ₗ[ℂ] ℂ}
    (hI : ∀ (φ : ball (0 : Fin 0 → ℂ) 1 → Moduli 0 3)
      (C : ball (0 : Fin 0 → ℂ) 1 → StableNodalCurve 0 3),
      IsLocalFamily 0 φ C → CountsPoint φ (C ⟨0, by simp⟩).automorphismCount I)
    (x : Moduli 0 3) (u : singularCocyclesB ℂ (Moduli 0 3) ℂ 0) :
    I (ComplexCohomology.of 0 (Submodule.Quotient.mk u)) =
      u.1 ((TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ x)) := by
  have hsub := subsingleton_moduli_zero_three
  obtain ⟨B, -⟩ := exists_threePointedSphere
  have hc := hI _ _ (isLocalFamily_zero_three B) (fun _ => 0)
    ⟨fun _ => mem_ball_self one_pos, ⟨fun _ => 1, fun _ => one_pos, by simp,
      funext fun k => (k : Fin 0).elim0⟩, by simp⟩
    ((TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ x)) (fun _ _ => Subsingleton.elim _ _)
    u (funext fun w => absurd (Subsingleton.elim _ _)
      ((TopCat.toSSetObjEquiv (TopCat.of _) _ w (stdSimplex.vertex 0)).2))
  rwa [automorphismCount_zero_three, Nat.cast_one, mul_one] at hc

/-- Every `M̄_{g,n}` has an orbifold atlas whose integral kills all degrees but the top one and
counts the points of local universal families with the inverse of their automorphisms. -/
theorem exists_isOrbifoldAtlas_integral (g n : ℕ) [T2Space (Moduli g n)]
    [CompactSpace (Moduli g n)] :
    ∃ (weight : Moduli g n → ℕ) (chart : Moduli g n → OrbifoldChart (3 * g + n - 3) (Moduli g n))
      (h : IsOrbifoldAtlas weight chart),
      (∀ k (a : singularCohomologyB ℂ (Moduli g n) ℂ k), k ≠ 2 * (3 * g + n - 3) →
        h.integral (ComplexCohomology.of k a) = 0) ∧
      ∀ (φ : ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → Moduli g n)
        (C : ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve g n),
        IsLocalFamily (3 * g + n - 3) φ C →
          CountsPoint φ (C ⟨0, by simp⟩).automorphismCount h.integral := by
  obtain ⟨weight, chart, hatlas, hweight, hlift⟩ := exists_isOrbifoldAtlas_moduli (fun g n h C =>
    (exists_orbifoldChart h C).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩) g n
  refine ⟨weight, chart, hatlas, fun k a hk => hatlas.integral_of_ne hk a, fun φ B hφ => ?_⟩
  obtain ⟨U, ψ, hU, hUo, h0, hd, hmaps, heq⟩ := hlift φ B hφ
  have hw : weight (φ ⟨0, mem_ball_self one_pos⟩) =
      (B ⟨0, mem_ball_self one_pos⟩).automorphismCount := by
    rw [hφ.2.1]
    exact hweight _ (hφ.2.2.1 _)
  exact hw ▸ hatlas.countsPoint_integral hφ.1 hUo h0 hU hd hmaps heq

/-- A smooth stable curve has finitely many automorphisms, and at least one. -/
theorem automorphismCount_ne_zero (hs : 2 < 2 * g + n) {C : StableNodalCurve g n}
    (hC : C.nodes = 0) : C.automorphismCount ≠ 0 := by
  obtain ⟨c, hc0, hc, -⟩ := exists_orbifoldChart hs C
  rw [automorphismCount_eq_card hC, hc 0 c.zero_mem C hc0.symm]
  exact Nat.card_ne_zero.2 ⟨⟨⟨1, by rw [map_one]; rfl⟩⟩, inferInstance⟩

/-- **The integral exists and is unique**: one functional kills all degrees but the top one and
counts the points of local universal families with the inverse of their automorphisms. -/
theorem existsUnique_integral (g n : ℕ) : ∃! I : ComplexCohomology (Moduli g n) →ₗ[ℂ] ℂ,
    (∀ k (a : singularCohomologyB ℂ (Moduli g n) ℂ k), k ≠ 2 * (3 * g + n - 3) →
      I (ComplexCohomology.of k a) = 0) ∧
    ∀ (φ : ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → Moduli g n)
      (C : ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve g n),
      IsLocalFamily (3 * g + n - 3) φ C →
        CountsPoint φ (C ⟨0, by simp⟩).automorphismCount I := by
  have := t2Space g n
  have := compactSpace_moduli g n
  obtain ⟨weight, chart, h, hI⟩ := exists_isOrbifoldAtlas_integral g n
  refine ⟨h.integral, hI, fun J hJ => ?_⟩
  by_cases hs : 2 < 2 * g + n
  swap
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hs)
    have := subsingleton_cohomology_of_isEmpty (X := Moduli g n)
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  by_cases hd : 3 * g + n - 3 = 0
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    obtain ⟨B, -⟩ := exists_threePointedSphere
    refine DirectSum.linearMap_ext ℂ fun k => LinearMap.ext fun a => ?_
    by_cases hk : k = 0
    · subst hk
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact (apply_of_countsPoint_zero_three hJ.2 (.mk B) u).trans
        (apply_of_countsPoint_zero_three hI.2 (.mk B) u).symm
    · exact (hJ.1 k a hk).trans (hI.1 k a hk).symm
  · refine h.eq_integral hd hJ.1 fun O hO hne => ?_
    obtain ⟨φ, B, hφ, hmem⟩ := exists_isLocalFamily
      (fun C => (exists_orbifoldChart hs C).imp fun _ hc => ⟨hc.1, hc.2.2.1⟩) hO hne
    exact ⟨φ, _, hφ.1, hmem, automorphismCount_ne_zero hs (hφ.2.2.1 _),
      hJ.2 φ B hφ, hI.2 φ B hφ⟩

/-- **The integral pairs the cohomology of `M̄_{g,n}` perfectly**: every functional is the integral
against exactly one class. -/
theorem existsUnique_dual {I : ComplexCohomology (Moduli g n) →ₗ[ℂ] ℂ}
    (hI : (∀ k (a : singularCohomologyB ℂ (Moduli g n) ℂ k), k ≠ 2 * (3 * g + n - 3) →
      I (ComplexCohomology.of k a) = 0) ∧
    ∀ (φ : ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → Moduli g n)
      (C : ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve g n),
      IsLocalFamily (3 * g + n - 3) φ C →
        CountsPoint φ (C ⟨0, by simp⟩).automorphismCount I)
    (L : ComplexCohomology (Moduli g n) →ₗ[ℂ] ℂ) : ∃! β, ∀ γ, I (β * γ) = L γ := by
  have := t2Space g n
  have := compactSpace_moduli g n
  by_cases h : 2 < 2 * g + n
  swap
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 h)
    have := subsingleton_cohomology_of_isEmpty (X := Moduli g n)
    exact ⟨0, fun γ => by rw [Subsingleton.elim γ 0, mul_zero, map_zero, map_zero],
      fun _ _ => Subsingleton.elim _ _⟩
  by_cases hd : 3 * g + n - 3 = 0
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    have hsub := subsingleton_moduli_zero_three
    obtain ⟨B, -⟩ := exists_threePointedSphere
    have h1 : I 1 = 1 := apply_of_countsPoint_zero_three hI.2 (.mk B) (constantCocycle ℂ _ (1 : ℂ))
    have hx := StableMappingClass.Recon.eq_valueAt_smul_one (Moduli.mk B)
    refine ⟨L 1 • 1, fun γ => ?_, fun β hβ => ?_⟩
    · rw [hx γ, smul_one_mul, map_smul, map_smul, map_smul, h1]
      simp [mul_comm]
    · have := hβ 1
      rw [mul_one, hx β, map_smul, h1, smul_eq_mul, mul_one] at this
      rw [hx β, this]
  · obtain ⟨weight, chart, hatlas, hatI⟩ := exists_isOrbifoldAtlas_integral g n
    obtain rfl := (existsUnique_integral g n).unique hI hatI
    obtain ⟨β, hβ⟩ := hatlas.exists_forall_integral_mul_eq hd L
    exact ⟨β, hβ, fun β' hβ' => sub_eq_zero.1 (hatlas.eq_zero_of_forall_integral_mul hd fun γ => by
      rw [sub_mul, map_sub, hβ, hβ', sub_self])⟩

/-- **Push-forwards exist and are unique** along maps into a space whose cohomology an integral
pairs perfectly, and they are linear. -/
theorem existsUnique_isPushforward {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {J : ComplexCohomology Y →ₗ[ℂ] ℂ} (hJ : ∀ L : ComplexCohomology Y →ₗ[ℂ] ℂ,
      ∃! β, ∀ γ, J (β * γ) = L γ) (f : C(X, Y)) (I : ComplexCohomology X →ₗ[ℂ] ℂ) :
    ∃! F : ComplexCohomology X →ₗ[ℂ] ComplexCohomology Y, ∀ α, IsPushforward f I J α (F α) := by
  choose F hF hu using fun α => hJ
    ((I.comp (LinearMap.mulLeft ℂ α)).comp (ComplexCohomology.pullback f).toLinearMap)
  refine ⟨{ toFun := F, map_add' := fun α β => ?_, map_smul' := fun c α => ?_ }, hF,
    fun G hG => LinearMap.ext fun α => hu α _ (hG α)⟩
  · refine (hu (α + β) _ fun γ => ?_).symm
    rw [add_mul, map_add, hF, hF]
    simp [add_mul]
  · refine (hu (c • α) _ fun γ => ?_).symm
    rw [RingHom.id_apply, smul_mul_assoc, map_smul, hF]
    simp

/-- The cohomology of `M̄_{g,n}` is finite dimensional in every degree. -/
theorem finiteDimensional_cohomology (g n k : ℕ) :
    FiniteDimensional ℂ (singularCohomologyB ℂ (Moduli g n) ℂ k) := by
  have := t2Space g n
  have := compactSpace_moduli g n
  by_cases hs : 2 < 2 * g + n
  swap
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hs)
    have := subsingleton_cohomology_of_isEmpty (X := Moduli g n)
    have : Subsingleton (singularCohomologyB ℂ (Moduli g n) ℂ k) :=
      (DirectSum.of_injective (β := fun i => singularCohomologyB ℂ (Moduli g n) ℂ i) k).subsingleton
    infer_instance
  by_cases hd : 3 * g + n - 3 = 0
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    have hsub := subsingleton_moduli_zero_three
    obtain rfl | hk := eq_or_ne k 0
    · obtain ⟨B, -⟩ := exists_threePointedSphere
      have : PathConnectedSpace (Moduli 0 3) :=
        ⟨⟨.mk B⟩, fun x y => by rw [Subsingleton.elim x y]⟩
      exact (singularCohomologyZeroEquivOfPathConnected
        (R := ℂ) (X := Moduli 0 3) (A := ℂ)).symm.finiteDimensional
    · have := subsingleton_singularCohomology_of_subsingleton (R := ℂ) (A := ℂ)
        (X := Moduli 0 3) hk
      infer_instance
  · obtain ⟨weight, chart, h, -⟩ := exists_isOrbifoldAtlas_integral g n
    exact h.finiteDimensional_cohomology hd k

/-- **The integral over a product exists and is unique**: one functional takes on cross products of
classes the product of their integrals. -/
theorem existsUnique_integratesCrossProducts {N : ℕ} (gs ns : Fin N → ℕ)
    {I : ∀ i, ComplexCohomology (Moduli (gs i) (ns i)) →ₗ[ℂ] ℂ}
    (hI : ∀ i, (∀ k (a : singularCohomologyB ℂ (Moduli (gs i) (ns i)) ℂ k),
      k ≠ 2 * (3 * gs i + ns i - 3) → I i (ComplexCohomology.of k a) = 0) ∧
    ∀ (φ : ball (0 : Fin (3 * gs i + ns i - 3) → ℂ) 1 → Moduli (gs i) (ns i))
      (C : ball (0 : Fin (3 * gs i + ns i - 3) → ℂ) 1 → StableNodalCurve (gs i) (ns i)),
      IsLocalFamily (3 * gs i + ns i - 3) φ C →
        CountsPoint φ (C ⟨0, by simp⟩).automorphismCount (I i)) :
    ∃! P : ComplexCohomology (∀ i, Moduli (gs i) (ns i)) →ₗ[ℂ] ℂ,
      IntegratesCrossProducts I P := by
  have := fun i => t2Space (gs i) (ns i)
  have := fun i => compactSpace_moduli (gs i) (ns i)
  choose weight chart h hh using fun i => exists_isOrbifoldAtlas_integral (gs i) (ns i)
  obtain rfl : I = fun i => (h i).integral :=
    funext fun i => (existsUnique_integral (gs i) (ns i)).unique (hI i) (hh i)
  obtain ⟨P, hP⟩ := IsOrbifoldAtlas.exists_integratesCrossProducts_integral h
  refine ⟨P, hP, fun Q hQ => LinearMap.ext fun x => ?_⟩
  induction StableMappingClass.Recon.mem_span_piClass
    (fun i k => finiteDimensional_cohomology (gs i) (ns i) k) x using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, -, rfl⟩ := hz
    exact (hQ a).trans (hP a).symm
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul t x _ hx => rw [map_smul, map_smul, hx]

end FurtherTheory.DeligneMumford
