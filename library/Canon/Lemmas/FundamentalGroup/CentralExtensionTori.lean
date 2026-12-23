/-
Tori that bound and commutators in central extensions.
-/
import Canon.Lemmas.FundamentalGroup.CentralLiftingGenerators
import Canon.Lemmas.FundamentalGroup.StallingsTheorem
import Canon.Lemmas.SingularHomology.TorusTwoCyclic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Tori that bound and commutators in central extensions

Let tori in a space sum to zero in the second homology and let `ψ` be a homomorphism from the
fundamental group to a group `Q`. In a central extension of `Q` the images of the generators of
each torus have preimages whose commutator lies in the kernel and does not depend on the choices.
The product of these commutators is `1`: the obstruction to lifting `ψ`, paired with the classes
of the tori, gives these commutators up to one sign.

## Main results

* `FundamentalGroup.exists_cupPairing_torus`: the product of the two coordinates as a cocycle;
  its value on a generator of the second homology of the torus is a unit.
* `FundamentalGroup.prod_commutator_eq_one_of_sum_map_torus_eq_zero`: the relation.
-/

universe u v w

open CategoryTheory Simplicial Opposite Hurewicz
open scoped commutatorElement

namespace AlgebraicTopology

/-- Evaluation of cochains commutes with homomorphisms of the coefficients. -/
theorem singularChainEval_comp {X : Type u} [TopologicalSpace X] {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (L : A →+ B) {n : ℕ} (φ : singularCochain X A n)
    (c : (singularChainsOver ℤ X).X n) :
    singularChainEval ℤ n (fun σ => L (φ σ) : singularCochain X B n) c =
      L (singularChainEval ℤ n φ c) := by
  have key : singularChainEval ℤ n (fun σ => L (φ σ) : singularCochain X B n) =
      L.toIntLinearMap.comp (singularChainEval ℤ n φ) := by
    refine singularChain_linearMap_ext ℤ fun σ => ?_
    rw [LinearMap.comp_apply, singularChainEval_singularSimplexChain,
      singularChainEval_singularSimplexChain]
    rfl
  exact congrArg (fun k => k c) key

/-- A two-cocycle of a path-connected space with projective first homology that pairs to zero with
the second homology is a coboundary. -/
theorem exists_singularCoboundary_eq_of_kronecker_eq_zero {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [Module.Projective ℤ ((singularChainsOver ℤ X).homology 1)] {A : Type*}
    [AddCommGroup A] {φ : singularCochain X A 2} (hφ : φ ∈ singularCocyclesB ℤ X A 2)
    (h0 : ∀ z, singularCohomologyB.kronecker ℤ X A 2 (Submodule.Quotient.mk ⟨φ, hφ⟩) z = 0) :
    ∃ ψ : singularCochain X A 1, singularCoboundary ℤ X A 1 ψ = φ := by
  obtain ⟨k, hk⟩ := exists_filling_of_projective_homology_one ℤ X
  obtain ⟨ψ, hψ⟩ := (singularChainEval_bijective (X := X) (A := A) ℤ 1).2
    ((singularChainEval ℤ 2 φ).comp k)
  refine ⟨ψ, (singularChainEval_bijective ℤ 2).1 (LinearMap.ext fun c => ?_)⟩
  obtain ⟨z, hz⟩ := exists_iCycles_eq_of_d_eq_zero ℤ
    (c - k (((singularChainsOver ℤ X).d 2 1).hom c)) (by rw [map_sub, hk, sub_self])
  have h := (singularCohomologyB.kronecker_mk_homologyπ ℤ ⟨φ, hφ⟩ z).symm.trans (h0 _)
  rw [hz, map_sub, sub_eq_zero] at h
  rw [← singularChainEval_d, hψ, LinearMap.comp_apply]
  exact h.symm

end AlgebraicTopology

namespace FundamentalGroup

open AlgebraicTopology

/-- The abelianised group of the torus is free, so its first homology is projective. -/
theorem projective_homology_one_torus :
    Module.Projective ℤ ((singularChainsOver ℤ (Circle × Circle)).homology 1) := by
  have := pathConnectedSpace_torus
  let e := torusEquiv (1 : Circle) 1
  let f : FreeGroup Bool →* FundamentalGroup (Circle × Circle) (1, 1) := FreeGroup.lift fun b =>
    if b then e.symm (Multiplicative.ofAdd 1, 1) else e.symm (1, Multiplicative.ofAdd 1)
  refine projective_homology_one_of_abelianization ((1 : Circle), (1 : Circle)) f ?_
  let r : Multiplicative ℤ × Multiplicative ℤ →* Abelianization (FreeGroup Bool) :=
    (zpowersHom _ (Abelianization.of (FreeGroup.of true))).coprod
      (zpowersHom _ (Abelianization.of (FreeGroup.of false)))
  let g := Abelianization.lift (r.comp e.toMonoidHom)
  have hgf : g.comp (Abelianization.map f) = MonoidHom.id _ := by
    refine Abelianization.hom_ext _ _ (FreeGroup.ext_hom _ _ fun b => ?_)
    cases b <;> simp [g, f, r, e, zpowersHom_apply]
  refine ⟨fun a b h => ?_, fun y => ?_⟩
  · simpa using (DFunLike.congr_fun hgf a).symm.trans ((congrArg g h).trans
      (DFunLike.congr_fun hgf b))
  · obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨Abelianization.of (FreeGroup.of true ^ (e α).1.toAdd *
      FreeGroup.of false ^ (e α).2.toAdd), ?_⟩
    rw [Abelianization.map_of]
    refine congrArg Abelianization.of (e.injective ?_)
    simp only [f, map_mul, map_zpow, FreeGroup.lift_apply_of, if_true, Bool.false_eq_true,
      if_false, e.apply_symm_apply]
    ext <;> simp [← ofAdd_zsmul]

/-- **The cup product of the coordinates of the torus.** The integral cochain that multiplies the
second coordinate of the last edge of a triangle with the first coordinate of its first edge is a
cocycle, and its values on the second homology are all integers. -/
theorem exists_cupPairing_torus :
    ∃ (κ : singularCochain (Circle × Circle) ℤ 2)
      (hκ : κ ∈ singularCocyclesB ℤ (Circle × Circle) ℤ 2)
      (_ : PathConnectedSpace (Circle × Circle)),
      (∀ τ, κ τ =
        (torusEquiv 1 1 (conjLoopClass ((1 : Circle), (1 : Circle))
          (simplexPath ((TopCat.toSSet.obj (TopCat.of (Circle × Circle))).δ 0 τ)))).2.toAdd *
        (torusEquiv 1 1 (conjLoopClass ((1 : Circle), (1 : Circle))
          (simplexPath ((TopCat.toSSet.obj (TopCat.of (Circle × Circle))).δ 2 τ)))).1.toAdd) ∧
      ∀ e, (∀ y, ∃ n : ℤ, n • e = y) →
        IsUnit (singularCohomologyB.kronecker ℤ (Circle × Circle) ℤ 2
          (Submodule.Quotient.mk ⟨κ, hκ⟩) e) := by
  have := pathConnectedSpace_torus
  let S := TopCat.toSSet.obj (TopCat.of (Circle × Circle))
  let cl : S _⦋1⦌ → FundamentalGroup (Circle × Circle) ((1 : Circle), (1 : Circle)) :=
    fun σ => conjLoopClass _ (simplexPath σ)
  let a : S _⦋1⦌ → ℤ := fun σ => (torusEquiv 1 1 (cl σ)).1.toAdd
  let b : S _⦋1⦌ → ℤ := fun σ => (torusEquiv 1 1 (cl σ)).2.toAdd
  have hadd : ∀ τ, a (S.δ 1 τ) = a (S.δ 0 τ) + a (S.δ 2 τ) ∧
      b (S.δ 1 τ) = b (S.δ 0 τ) + b (S.δ 2 τ) := fun τ => by
    have h := congrArg (torusEquiv (1 : Circle) 1) (conjLoopClass_triangle ((1 : Circle), (1 : Circle)) τ)
    rw [map_mul] at h
    exact ⟨congrArg (fun x : Multiplicative ℤ × Multiplicative ℤ => x.1.toAdd) h,
      congrArg (fun x : Multiplicative ℤ × Multiplicative ℤ => x.2.toAdd) h⟩
  let κ : singularCochain (Circle × Circle) ℤ 2 := fun τ => b (S.δ 0 τ) * a (S.δ 2 τ)
  have hκ : κ ∈ singularCocyclesB ℤ (Circle × Circle) ℤ 2 := by
    rw [mem_singularCocycles_iff]
    funext ρ
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      show ((-1 : ℤ) ^ 2) = 1 by norm_num, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      show ((-1 : ℤ) ^ 3) = -1 by norm_num, one_zsmul, neg_one_zsmul, Pi.zero_apply]
    have h1 : S.δ 0 (S.δ 1 ρ) = S.δ 0 (S.δ 0 ρ) :=
      S.δ_comp_δ_apply (n := 1) (i := 0) (j := 0) le_rfl ρ
    have h2 : S.δ 0 (S.δ 3 ρ) = S.δ 2 (S.δ 0 ρ) :=
      S.δ_comp_δ_apply (n := 1) (i := 0) (j := 2) (by decide) ρ
    have h3 : S.δ 0 (S.δ 2 ρ) = S.δ 1 (S.δ 0 ρ) :=
      S.δ_comp_δ_apply (n := 1) (i := 0) (j := 1) (by decide) ρ
    have h4 : S.δ 1 (S.δ 3 ρ) = S.δ 2 (S.δ 1 ρ) :=
      S.δ_comp_δ_apply (n := 1) (i := 1) (j := 2) (by decide) ρ
    have h5 : S.δ 2 (S.δ 3 ρ) = S.δ 2 (S.δ 2 ρ) :=
      S.δ_comp_δ_apply (n := 1) (i := 2) (j := 2) le_rfl ρ
    have hb' := (hadd (S.δ 0 ρ)).2
    rw [← h3, ← h2] at hb'
    have ha' := (hadd (S.δ 3 ρ)).1
    rw [h4, h5] at ha'
    simp only [κ]
    rw [h1, ← h5, ← h4, ← h2, hb']
    rw [← h4] at ha'
    rw [ha', h5]
    ring
  refine ⟨κ, hκ, this, fun τ => rfl, fun e he => ?_⟩
  by_contra hunit
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd fun h =>
    hunit (Int.isUnit_iff_natAbs_eq.2 h)
  have : Fact q.Prime := ⟨hq⟩
  let red : ℤ →+ ZMod q := Int.castAddHom (ZMod q)
  let κ' : singularCochain (Circle × Circle) (ZMod q) 2 := fun τ => red (κ τ)
  have hκ' : κ' ∈ singularCocyclesB ℤ (Circle × Circle) (ZMod q) 2 := by
    rw [mem_singularCocycles_iff]
    funext ρ
    have h := congrFun (mem_singularCocycles_iff.1 hκ) ρ
    rw [singularCoboundary_apply_eq_sum] at h ⊢
    have h' := congrArg red h
    rw [map_sum] at h'
    simpa only [κ', map_zsmul, Pi.zero_apply, map_zero] using h'
  have := projective_homology_one_torus
  obtain ⟨β, hβ⟩ := exists_singularCoboundary_eq_of_kronecker_eq_zero hκ' fun y => by
    obtain ⟨n, rfl⟩ := he y
    obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
      (singularChainsOver ℤ (Circle × Circle)) 2 e
    have h1 : singularCohomologyB.kronecker ℤ (Circle × Circle) (ZMod q) 2
        (Submodule.Quotient.mk ⟨κ', hκ'⟩)
          (((singularChainsOver ℤ (Circle × Circle)).homologyπ 2).hom z) = 0 := by
      refine (singularCohomologyB.kronecker_mk_homologyπ ℤ ⟨κ', hκ'⟩ z).trans
        ((singularChainEval_comp red κ _).trans ?_)
      have h2 := singularCohomologyB.kronecker_mk_homologyπ ℤ ⟨κ, hκ⟩ z
      refine (congrArg red h2.symm).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 ?_)
      exact Int.natCast_dvd.2 hqk
    exact (map_zsmul _ n _).trans ((congrArg (n • ·) h1).trans (zsmul_zero n))
  -- two commuting loops
  let F : ∀ {s t : Circle × Circle}, Path s t → ZMod q := fun γ => β (pathSimplex γ)
  have htri : ∀ τ, red (b (S.δ 0 τ)) * red (a (S.δ 2 τ)) =
      β (S.δ 0 τ) - β (S.δ 1 τ) + β (S.δ 2 τ) := by
    intro τ
    have h := congrFun hβ τ
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three] at h
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_zsmul, neg_one_zsmul, κ', κ, ← sub_eq_add_neg,
      red, Int.coe_castAddHom, Int.cast_mul] at h
    exact h.symm
  have hcl : ∀ {s t : Circle × Circle} (γ : Path s t),
      cl (pathSimplex γ) = conjLoopClass _ γ := fun γ =>
    conjLoopClass_congr _ _ _ (simplexPath_pathSimplex_apply γ)
  have hrefl : ∀ s : Circle × Circle, a (pathSimplex (Path.refl s)) = 0 ∧
      b (pathSimplex (Path.refl s)) = 0 ∧ F (Path.refl s) = 0 := by
    intro s
    have h1 := hadd (mapSimplex 2 (transTriangle (Path.refl s) (Path.refl s)))
    rw [δ_one_transTriangle, δ_zero_transTriangle, δ_two_transTriangle, Path.refl_trans_refl] at h1
    have ha : a (pathSimplex (Path.refl s)) = 0 := by linarith [h1.1]
    have hb : b (pathSimplex (Path.refl s)) = 0 := by linarith [h1.2]
    have h2 := htri (mapSimplex 2 (transTriangle (Path.refl s) (Path.refl s)))
    rw [δ_one_transTriangle, δ_zero_transTriangle, δ_two_transTriangle, Path.refl_trans_refl,
      ha, hb] at h2
    exact ⟨ha, hb, by simpa [F] using h2.symm⟩
  have hhom : ∀ {s t : Circle × Circle} {γ γ' : Path s t}, γ.Homotopic γ' → F γ = F γ' := by
    rintro s t γ γ' ⟨H⟩
    have h1 := htri (mapSimplex 2 (upperTriangle H))
    rw [δ_one_upperTriangle, δ_zero_upperTriangle, δ_two_upperTriangle, (hrefl t).2.1,
      map_zero, zero_mul, show β (pathSimplex (Path.refl t)) = 0 from (hrefl t).2.2] at h1
    have h2 := htri (mapSimplex 2 (lowerTriangle H))
    rw [δ_one_lowerTriangle, δ_zero_lowerTriangle, δ_two_lowerTriangle, (hrefl s).1,
      map_zero, mul_zero, show β (pathSimplex (Path.refl s)) = 0 from (hrefl s).2.2] at h2
    linear_combination h2 - h1
  obtain ⟨γ₁, hγ₁⟩ := Quotient.exists_rep
    (toPath ((torusEquiv (1 : Circle) 1).symm (Multiplicative.ofAdd 1, 1)))
  obtain ⟨γ₂, hγ₂⟩ := Quotient.exists_rep
    (toPath ((torusEquiv (1 : Circle) 1).symm (1, Multiplicative.ofAdd 1)))
  have hval : ∀ γ : Path ((1 : Circle), (1 : Circle)) (1, 1),
      torusEquiv 1 1 (cl (pathSimplex γ)) =
        torusEquiv 1 1 (fromPath (Path.Homotopic.Quotient.mk γ)) := fun γ => by
    rw [hcl, conjLoopClass_loop, map_mul, map_mul, map_inv]
    exact inv_mul_cancel_comm _ _
  have e1 : torusEquiv 1 1 (fromPath (Path.Homotopic.Quotient.mk γ₁)) =
      (Multiplicative.ofAdd 1, 1) :=
    (congrArg (fun x => torusEquiv 1 1 (fromPath x)) hγ₁).trans
      ((torusEquiv 1 1).apply_symm_apply _)
  have e2 : torusEquiv 1 1 (fromPath (Path.Homotopic.Quotient.mk γ₂)) =
      (1, Multiplicative.ofAdd 1) :=
    (congrArg (fun x => torusEquiv 1 1 (fromPath x)) hγ₂).trans
      ((torusEquiv 1 1).apply_symm_apply _)
  have hcomm : (γ₁.trans γ₂).Homotopic (γ₂.trans γ₁) := by
    refine Quotient.exact (?_ : Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _)
    have : fromPath (Path.Homotopic.Quotient.mk (γ₁.trans γ₂)) =
        fromPath (Path.Homotopic.Quotient.mk (γ₂.trans γ₁)) := by
      apply (torusEquiv 1 1).injective
      change torusEquiv 1 1 (fromPath (Path.Homotopic.Quotient.mk γ₂) *
        fromPath (Path.Homotopic.Quotient.mk γ₁)) = torusEquiv 1 1
        (fromPath (Path.Homotopic.Quotient.mk γ₁) * fromPath (Path.Homotopic.Quotient.mk γ₂))
      rw [map_mul, map_mul, mul_comm]
    exact congrArg toPath this
  have t12 := htri (mapSimplex 2 (transTriangle γ₁ γ₂))
  rw [δ_one_transTriangle, δ_zero_transTriangle, δ_two_transTriangle] at t12
  have t21 := htri (mapSimplex 2 (transTriangle γ₂ γ₁))
  rw [δ_one_transTriangle, δ_zero_transTriangle, δ_two_transTriangle] at t21
  simp only [a, b, hval, e1, e2, toAdd_ofAdd, toAdd_one, map_zero, mul_zero,
    red, Int.coe_castAddHom, Int.cast_one, mul_one] at t12 t21
  have h := hhom hcomm
  simp only [F] at h
  exact one_ne_zero (show (1 : ZMod q) = 0 by linear_combination t12 - t21 - h)

/-- **Tori that bound give a relation between commutators.** If tori sum to zero in the second
homology of a path-connected space, the commutators of preimages in a central extension of the
images of their generators multiply to `1`. -/
theorem prod_commutator_eq_one_of_sum_map_torus_eq_zero {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] {E Q : Type v} [Group E] [Group Q] (x : X) (p : E →* Q)
    (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center E) {ι : Type*} [Fintype ι]
    (g : ι → C(Circle × Circle, X)) (d : ∀ i, Path (g i (1, 1)) x)
    (hzero : ∀ e, ∑ i, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (g i))).hom e = 0)
    (ψ : FundamentalGroup X x →* Q) (u v : ι → E)
    (hu : ∀ i, p (u i) = ψ (fundamentalGroupMulEquivOfPath (d i) (map (g i) (1, 1)
      ((torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1)))))
    (hv : ∀ i, p (v i) = ψ (fundamentalGroupMulEquivOfPath (d i) (map (g i) (1, 1)
      ((torusEquiv 1 1).symm (1, Multiplicative.ofAdd 1)))))
    {A : Type w} [CommGroup A] (χ : p.ker →* A) (hmem : ∀ i, ⁅u i, v i⁆ ∈ p.ker) :
    ∏ i, χ ⟨⁅u i, v i⁆, hmem i⟩ = 1 := by
  obtain ⟨κ, hκ, hT, hκτ, hunit⟩ := exists_cupPairing_torus
  obtain ⟨e₀, he₀⟩ := SingularHomology.exists_generator_homologyTwo_torus
  choose s hs using hp
  obtain ⟨c, hc₀, hrel⟩ := exists_obstruction x p hc ψ (fun h => s (ψ h)) fun h => hs _
  let χ' : Additive p.ker → Additive A := fun z => Additive.ofMul (χ z.toMul)
  let φ : singularCochain X (Additive A) 2 := fun τ => Additive.ofMul (χ (c τ))
  have hφ : φ ∈ singularCocyclesB ℤ X (Additive A) 2 := by
    rw [mem_singularCocycles_iff]
    funext ρ
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      show ((-1 : ℤ) ^ 2) = 1 by norm_num, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      show ((-1 : ℤ) ^ 3) = -1 by norm_num, one_zsmul, neg_one_zsmul, Pi.zero_apply]
    let S := TopCat.toSSet.obj (TopCat.of X)
    have key : χ (c (S.δ 0 ρ)) * χ (c (S.δ 2 ρ)) = χ (c (S.δ 3 ρ)) * χ (c (S.δ 1 ρ)) := by
      rw [← map_mul, ← map_mul]
      exact congrArg χ (Subtype.ext (hrel ρ))
    have key' : φ (S.δ 0 ρ) + φ (S.δ 2 ρ) = φ (S.δ 3 ρ) + φ (S.δ 1 ρ) := key
    linear_combination (norm := abel) key'
  let K := singularCohomologyB.kronecker ℤ X (Additive A) 2 (Submodule.Quotient.mk ⟨φ, hφ⟩)
  let C : ι → Additive A := fun i => Additive.ofMul (χ ⟨⁅u i, v i⁆, hmem i⟩)
  have hK : ∀ i, K ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (g i))).hom e₀) =
        singularCohomologyB.kronecker ℤ (Circle × Circle) ℤ 2 (Submodule.Quotient.mk ⟨κ, hκ⟩) e₀ •
          -C i := by
    intro i
    let η : FundamentalGroup (Circle × Circle) ((1 : Circle), (1 : Circle)) → E := fun h =>
      u i ^ (torusEquiv 1 1 h).1.toAdd * v i ^ (torusEquiv 1 1 h).2.toAdd
    have hη : ∀ h, p (η h) = ψ (fundamentalGroupMulEquivOfPath (d i) (map (g i) (1, 1) h)) := by
      intro h
      let T := (ψ.comp ((fundamentalGroupMulEquivOfPath (d i)).toMonoidHom.comp
        (map (g i) ((1 : Circle), (1 : Circle))))).comp
          (torusEquiv (1 : Circle) 1).symm.toMonoidHom
      have hT' : ∀ ab : Multiplicative ℤ × Multiplicative ℤ,
          p (u i) ^ ab.1.toAdd * p (v i) ^ ab.2.toAdd = T ab := by
        intro ab
        rw [hu, hv]
        change T _ ^ _ * T _ ^ _ = _
        rw [← map_zpow, ← map_zpow, ← map_mul]
        congr 1
        ext <;> simp [← ofAdd_zsmul]
      simp only [η, map_mul, map_zpow, hT']
      change ψ (fundamentalGroupMulEquivOfPath (d i) (map (g i) ((1 : Circle), (1 : Circle))
        ((torusEquiv 1 1).symm (torusEquiv 1 1 h)))) = _
      rw [MulEquiv.symm_apply_apply]
    obtain ⟨β, hβ⟩ := exists_pullback_obstruction_eq_coboundary x p hc ψ (fun h => s (ψ h))
      (fun h => hs _) (g i) ((1 : Circle), (1 : Circle)) (d i) η hη
    -- the obstruction of the product of powers is the cup product
    let z : p.ker := ⟨⁅u i, v i⁆, hmem i⟩
    have hz : ∀ w : E, w * (z : E) = z * w := fun w => Subgroup.mem_center_iff.1 (hc z.2) w
    have hswap : ∀ m n : ℤ, v i ^ n * u i ^ m = (z : E) ^ (-(n * m)) * (u i ^ m * v i ^ n) := by
      intro m n
      have h1 : u i * v i * (u i)⁻¹ = (z : E) * v i := by
        simp [z, commutatorElement_def]
      have hcv : Commute (z : E) (v i) := (hz (v i)).symm
      have h2 : u i * v i ^ n * (u i)⁻¹ = (z : E) ^ n * v i ^ n := by
        rw [← conj_zpow, h1, hcv.mul_zpow]
      have h3 : v i ^ n * u i = ((z : E) ^ n)⁻¹ * (u i * v i ^ n) := by
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h2, inv_mul_cancel_right]
      have h4 : (v i ^ n) * u i * (v i ^ n)⁻¹ = (z : E) ^ (-n) * u i := by
        rw [h3, zpow_neg]
        group
      have hcu : Commute ((z : E) ^ (-n)) (u i) :=
        (show Commute (z : E) (u i) from (hz (u i)).symm).zpow_left _
      have h5 : v i ^ n * u i ^ m * (v i ^ n)⁻¹ = (z : E) ^ (-(n * m)) * u i ^ m := by
        rw [← conj_zpow, h4, hcu.mul_zpow, ← zpow_mul, neg_mul]
      rw [← mul_assoc, ← h5, inv_mul_cancel_right]
    have hdefect : ∀ τ, (η (conjLoopClass _ (simplexPath
          ((TopCat.toSSet.obj (TopCat.of (Circle × Circle))).δ 0 τ))) *
        η (conjLoopClass _ (simplexPath
          ((TopCat.toSSet.obj (TopCat.of (Circle × Circle))).δ 2 τ))) *
        (η (conjLoopClass _ (simplexPath
          ((TopCat.toSSet.obj (TopCat.of (Circle × Circle))).δ 1 τ))))⁻¹) =
        ((z ^ (-(κ τ)) : p.ker) : E) := by
      intro τ
      have ht := congrArg (torusEquiv (1 : Circle) 1)
        (conjLoopClass_triangle ((1 : Circle), (1 : Circle)) τ)
      rw [map_mul] at ht
      simp only [η, hκτ, ht, Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add, Subgroup.coe_zpow]
      generalize (torusEquiv (1 : Circle) 1 (conjLoopClass _ (simplexPath
        ((TopCat.toSSet.obj (TopCat.of (Circle × Circle))).δ 0 τ)))).1.toAdd = a₀
      generalize (torusEquiv (1 : Circle) 1 (conjLoopClass _ (simplexPath
        ((TopCat.toSSet.obj (TopCat.of (Circle × Circle))).δ 0 τ)))).2.toAdd = b₀
      generalize (torusEquiv (1 : Circle) 1 (conjLoopClass _ (simplexPath
        ((TopCat.toSSet.obj (TopCat.of (Circle × Circle))).δ 2 τ)))).1.toAdd = a₂
      generalize (torusEquiv (1 : Circle) 1 (conjLoopClass _ (simplexPath
        ((TopCat.toSSet.obj (TopCat.of (Circle × Circle))).δ 2 τ)))).2.toAdd = b₂
      have hcz : Commute (u i ^ a₀) ((z : E) ^ (-(b₀ * a₂))) :=
        (show Commute (u i) (z : E) from hz (u i)).zpow_zpow _ _
      rw [show u i ^ a₀ * v i ^ b₀ * (u i ^ a₂ * v i ^ b₂) =
          u i ^ a₀ * (v i ^ b₀ * u i ^ a₂) * v i ^ b₂ by simp only [mul_assoc], hswap,
        ← mul_assoc (u i ^ a₀), hcz.eq]
      group
    let β' : singularCochain (Circle × Circle) (Additive A) 1 := fun σ => Additive.ofMul (χ (β σ))
    let κC : singularCochain (Circle × Circle) (Additive A) 2 := fun τ => κ τ • -C i
    have hpull : singularCochainMap ℤ (Additive A) 2 (g i) φ =
        singularCoboundary ℤ (Circle × Circle) (Additive A) 1 β' + κC := by
      funext τ
      rw [Pi.add_apply, singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_zsmul, neg_one_zsmul]
      let S := TopCat.toSSet.obj (TopCat.of (Circle × Circle))
      have h : c ((TopCat.toSSet.map (TopCat.ofHom (g i))).app (op ⦋2⦌) τ) =
          β (S.δ 0 τ) * (β (S.δ 1 τ))⁻¹ * β (S.δ 2 τ) * z ^ (-(κ τ)) :=
        Subtype.ext (((hc₀ _).trans (hβ τ)).trans (congrArg (_ * ·) (hdefect τ)))
      change Additive.ofMul (χ (c _)) = _
      rw [h, map_mul χ, map_mul χ, map_mul χ, map_inv χ, map_zpow χ]
      simp only [β', κC, C, z, ofMul_mul, ofMul_inv, ofMul_zpow, neg_smul, zsmul_neg]
      rfl
    obtain ⟨w, hw⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
      (singularChainsOver ℤ (Circle × Circle)) 2 e₀
    rw [← hw]
    refine (singularCohomologyB.kronecker_map ℤ (g i) _ _).symm.trans ?_
    refine (LinearMap.congr_fun (congrArg _ (singularCohomologyB.map_mk ℤ _ 2 (g i) ⟨φ, hφ⟩)) _).trans
      ((singularCohomologyB.kronecker_mk_homologyπ ℤ _ w).trans ?_)
    rw [coe_singularCocycleMap, hpull, map_add, LinearMap.add_apply,
      singularChainEval_singularCoboundary_iCycles, zero_add,
      singularCohomologyB.kronecker_mk_homologyπ ℤ ⟨κ, hκ⟩ w]
    exact singularChainEval_comp ((zmultiplesHom (Additive A)) (-C i)) κ _
  have hsum := congrArg K (hzero e₀)
  rw [map_sum, map_zero, Finset.sum_congr rfl fun i _ => hK i] at hsum
  replace hsum := (map_sum (zsmulAddGroupHom (α := Additive A)
    (singularCohomologyB.kronecker ℤ (Circle × Circle) ℤ 2
      (Submodule.Quotient.mk ⟨κ, hκ⟩) e₀)) (fun i => -C i) Finset.univ).trans hsum
  rw [zsmulAddGroupHom_apply] at hsum
  obtain ⟨k', hk'⟩ := hunit e₀ he₀
  rw [← hk'] at hsum
  rcases Int.units_eq_one_or k' with rfl | rfl <;>
    simpa [C, ← ofMul_prod, ofMul_eq_zero, Finset.sum_neg_distrib] using hsum

end FundamentalGroup
