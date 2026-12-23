/-
The Johnson homomorphism in genus two: a proved frame and a non-zero value.
-/
import Canon.Lemmas.FurtherTheory.Johnson.BoundingPairMap
import Canon.Lemmas.FurtherTheory.Johnson.PairMap
import Canon.Lemmas.StableMappingClass.Johnson.TauValues
import Canon.Lemmas.Surface.JohnsonHomomorphism

/-!
# A non-zero value of the Johnson homomorphism in genus two

On every surface of type `(2, 1, 0)` some boundary frame `a₁, b₁, a₂, b₂` has classes which form a
basis in which the intersection forms are `± 1` times the symplectic form, and some element of the
Torelli group has a representative which acts in it as the bounding pair map of genus one. Every
Johnson homomorphism sends it to `± (b₁ ∧ a₁ ∧ b₂)`, which is not zero.

## Main results

* `FurtherTheory.Johnson.isJohnsonValue_pairMap`: the value on the free group.
* `FurtherTheory.Johnson.exists_genusTwo_frame_value`: the frame, the element and the value.
-/

open CategoryTheory AlgebraicTopology FundamentalGroup
open scoped Manifold ContDiff commutatorElement
open Surface (IsOfType IsJohnsonHomomorphism IsJohnsonValue Mod diffeoGroup torelliGroup
  symplecticSum)
open StableMappingClass.Torelli (bpMap pivotWord seg_single bpMap_mem bpMap_pivot)
open Surface.Johnson (expo expo_one expo_of expo_inv expo_mul)

noncomputable section

namespace FurtherTheory.Johnson

/-- It is the bounding pair map of the last two of two handles. -/
theorem bpMap_apply_eq_pairMap (w : FreeGroup (Fin 2 ⊕ Fin 2)) :
    ((bpMap 0 1 one_lt_two : _root_.Surface.Johnson.wordStabilizer 2) :
      MulAut (FreeGroup (Fin 2 ⊕ Fin 2))) w = pairMap w := by
  suffices h : ∀ x, ((bpMap 0 1 one_lt_two : _root_.Surface.Johnson.wordStabilizer 2) :
      MulAut (FreeGroup (Fin 2 ⊕ Fin 2))) (FreeGroup.of x) = pairMap (FreeGroup.of x) from
    DFunLike.congr_fun (FreeGroup.ext_hom
      (((bpMap 0 1 one_lt_two : _root_.Surface.Johnson.wordStabilizer 2) :
        MulAut (FreeGroup (Fin 2 ⊕ Fin 2))).toMonoidHom) pairMap h) w
  obtain ⟨a₀, b₀⟩ := StableMappingClass.Johnson.of_eq_handle (0 : Fin 2)
  obtain ⟨a₁, b₁⟩ := StableMappingClass.Johnson.of_eq_handle (1 : Fin 2)
  obtain ⟨h₀, h₀'⟩ := (bpMap_mem (g := 2) (p := 0) (h := 1) (hh := one_lt_two) (i := 0) le_rfl
    one_pos).1
  obtain ⟨h₁, h₁'⟩ := (bpMap_pivot (g := 2) (p := 0) (h := 1) (hh := one_lt_two) zero_le_one).1
  simp only [Fin.val_zero, Fin.val_one] at a₀ b₀ a₁ b₁
  simp only [pivotWord, seg_single, ← a₀, ← b₀, ← a₁, ← b₁] at h₀ h₀' h₁ h₁'
  rintro (i | i) <;> fin_cases i
  · exact h₀.trans (by simp [pairMap, gen])
  · exact h₁.trans (by simp [pairMap, gen])
  · exact h₀'.trans (by simp [pairMap, gen])
  · exact h₁'.trans (by simp [pairMap, gen])

section Value

variable {A : Type*} [AddCommGroup A] [Module ℤ A]
  {hF : FreeGroup (Fin 2 ⊕ Fin 2) →* Multiplicative A} (c : Module.Basis (Fin 2 ⊕ Fin 2) ℤ A)
  (hc : ∀ x, (hF (FreeGroup.of x)).toAdd = c x) {Q : LinearMap.BilinForm ℤ A} {k : ℤ}
  (hQ : ∀ x y, Q (c x) (c y) = k * symplecticSum (Pi.single x 1) (Pi.single y 1))
  (hk : k * k = 1)

include hc hQ hk in
/-- **The value of the bounding pair map of genus one** is `k • (b₁ ∧ a₁ ∧ b₂)`. -/
theorem isJohnsonValue_pairMap :
    IsJohnsonValue (fun a => (hF a).toAdd) Q pairMap
      (k • exteriorPower.ιMulti ℤ 3 ![c (.inr 0), c (.inl 0), c (.inr 1)]) := by
  refine _root_.Surface.isJohnsonValue_smul_of_generators c hc hQ hk fun y => ?_
  let L := (⊤ : Subgroup (FreeGroup (Fin 2 ⊕ Fin 2))).lowerCentralSeries 2
  let p := QuotientGroup.mk' L
  have hcen : ∀ (a b : FreeGroup (Fin 2 ⊕ Fin 2)) (u : FreeGroup (Fin 2 ⊕ Fin 2) ⧸ L),
      Commute ⁅p a, p b⁆ u := fun a b u => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective L u
    refine commutatorElement_eq_one_iff_commute.1 ?_
    rw [← map_commutatorElement, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
      (Subgroup.mem_top d))
  -- conjugation by a commutator times a conjugate of `e` brackets with `e`
  have hconj : ∀ (a b d e x : FreeGroup (Fin 2 ⊕ Fin 2)),
      ⁅p a, p b⁆ * (p d * p e * (p d)⁻¹) * p x * (p d * ((p e)⁻¹ * (p d)⁻¹) * ⁅p b, p a⁆) *
        (p x)⁻¹ = ⁅p e, p x⁆ := fun a b d e x => by
    rw [show p d * ((p e)⁻¹ * (p d)⁻¹) * ⁅p b, p a⁆ =
      (⁅p a, p b⁆ * (p d * p e * (p d)⁻¹))⁻¹ by rw [← commutatorElement_inv (p a) (p b)]; group]
    have h1 : p d * p e * (p d)⁻¹ = ⁅p d, p e⁆ * p e := by group
    have key : ∀ u z v : FreeGroup (Fin 2 ⊕ Fin 2) ⧸ L, Commute z (u * v * u⁻¹) →
        z * u * v * (z * u)⁻¹ = u * v * u⁻¹ := fun u z v hz => by
      rw [show z * u * v * (z * u)⁻¹ = z * (u * v * u⁻¹) * z⁻¹ by group, hz.eq,
        mul_inv_cancel_right]
    rw [h1, ← mul_assoc, key (p e) (⁅p a, p b⁆ * ⁅p d, p e⁆) (p x)
      ((hcen a b _).mul_left (hcen d e _)), commutatorElement_def]
  refine (QuotientGroup.eq_one_iff _).1 (show p _ = 1 from ?_)
  rw [map_mul, map_inv, mul_inv_eq_one]
  rcases y with i | i <;> fin_cases i <;>
    simp [pairMap, gen, symplecticSum, Fin.sum_univ_two, hconj, commutatorElement_inv]

include hk in
/-- It is not zero. -/
theorem smul_ιMulti_ne_zero {i j l : Fin 2 ⊕ Fin 2} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    k • (exteriorPower.ιMulti ℤ 3 ![c i, c j, c l] : ⋀[ℤ]^3 A) ≠ 0 := by
  intro h0
  let φ : ⋀[ℤ]^3 A →ₗ[ℤ] ℤ := ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    CliffordAlgebra.contractLeft (c.coord l) ∘ₗ CliffordAlgebra.contractLeft (c.coord j) ∘ₗ
      CliffordAlgebra.contractLeft (c.coord i) ∘ₗ Submodule.subtype _
  have h1 : φ (exteriorPower.ιMulti ℤ 3 ![c i, c j, c l]) = 1 := by
    change ExteriorAlgebra.algebraMapInv (CliffordAlgebra.contractLeft (c.coord l)
      (CliffordAlgebra.contractLeft (c.coord j) (CliffordAlgebra.contractLeft (c.coord i)
        (exteriorPower.ιMulti ℤ 3 ![c i, c j, c l] : ⋀[ℤ]^3 A).1))) = 1
    simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ι,
      CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, hij, hjl, hil, hij.symm]
  have h2 := congrArg φ h0
  rw [map_zero, map_zsmul, h1, smul_eq_mul, mul_one] at h2
  simp [h2] at hk

end Value

section Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {x₀ : S}

/-- **Genus two, nothing assumed.**  A frame with classes a symplectic basis up to sign, an
element of the Torelli group which acts in it as the bounding pair map, and its value. -/
theorem exists_genusTwo_frame_value (hS : IsOfType S 2 1 0) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ (e : FreeGroup (Fin 2 ⊕ Fin 2) ≃* (FundamentalGroup S x₀)ᵐᵒᵖ)
      (c : Module.Basis (Fin 2 ⊕ Fin 2) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
      (k : ℤ) (φ : torelliGroup o) (f : diffeoGroup o (∅ : Set S)),
      (∀ x, Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
        (Additive.ofMul (e (FreeGroup.of x)).unop) = c x) ∧
      k * k = 1 ∧
      (∀ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q → ∀ x y,
        Q (c x) (c y) = k * symplecticSum (Pi.single x 1) (Pi.single y 1)) ∧
      (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ ∧
      (∀ a, e (pairMap a) = MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
        (f.2.1.2 x₀ hx₀) (e a).unop)) ∧
      ∀ τ, IsJohnsonHomomorphism o x₀ hx₀ τ →
        Multiplicative.toAdd (τ φ) =
            k • exteriorPower.ιMulti ℤ 3 ![c (.inr 0), c (.inl 0), c (.inr 1)] ∧
          Multiplicative.toAdd (τ φ) ≠ 0 := by
  have := hS.pathConnectedSpace
  obtain ⟨γ, hγx, E, φ, hγi, hrange, hE, hφ⟩ :=
    exists_torelli_markedAction_eq_bpMap (k := 0) o hS hx₀
  obtain ⟨Q₀, -, huniq, k, hk, hQv⟩ :=
    hS.exists_symplectic_isHomologyIntersectionForm o γ hγi hrange hγx E hE
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Mod o (∅ : Set S))
  let ψ : (ModuleCat.of ℤ (ULift.{0} ℤ) : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ :=
    ULift.moduleEquiv (R := ℤ) (M := ℤ)
  let e : FreeGroup (Fin 2 ⊕ Fin 2) ≃* (FundamentalGroup S x₀)ᵐᵒᵖ :=
    E.symm.trans (MulEquiv.inv' (FundamentalGroup S x₀))
  -- loops compose as paths, so the classes are negated
  have hv : ∀ a, Hurewicz.loopClass ψ x₀ (Additive.ofMul (e a).unop) =
      -Hurewicz.loopClass ψ x₀ (Additive.ofMul (E.symm a)) := fun a => by
    rw [← map_neg, ← ofMul_inv]
    rfl
  let hF : FreeGroup (Fin 2 ⊕ Fin 2) →* Multiplicative (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) :=
    MonoidHom.mk' (fun a => Multiplicative.ofAdd
      (Hurewicz.loopClass ψ x₀ (Additive.ofMul (e a).unop))) fun a b => by
      rw [← ofAdd_add, map_mul, MulOpposite.unop_mul, ofMul_mul, map_add, add_comm]
  -- the classes of the frame form a basis
  let L := Finsupp.linearCombination ℤ fun x =>
    Hurewicz.loopClass ψ x₀ (Additive.ofMul (e (FreeGroup.of x)).unop)
  have hL : ∀ w, L (expo w) = (hF w).toAdd := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one hF, expo_one, map_zero]; rfl
    | of x =>
      rw [expo_of]
      simp only [L, Finsupp.linearCombination_single]
      exact @one_smul ℤ _ _ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)).isModule.toMulAction _
    | inv_of x hx => rw [map_inv, toAdd_inv, expo_inv, map_neg, hx]
    | mul a b ha hb => rw [map_mul, toAdd_mul, expo_mul, map_add, ha, hb]
  have hbij : Function.Bijective L := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun b => ?_⟩
    · obtain ⟨w, rfl⟩ := StableMappingClass.Johnson.exists_expo_eq a
      have h : Hurewicz.loopClass ψ x₀ (Additive.ofMul (E.symm w)) = 0 := by
        rw [← neg_eq_zero, ← hv]
        exact (hL w).symm.trans ha
      rw [Hurewicz.loopClass_eq_zero_iff] at h
      have h' : w ∈ _root_.commutator (FreeGroup (Fin 2 ⊕ Fin 2)) := by
        have hm := Subgroup.mem_map_of_mem E.toMonoidHom h
        rw [_root_.commutator_def, Subgroup.map_commutator,
          Subgroup.map_top_of_surjective _ E.surjective, ← _root_.commutator_def] at hm
        simpa using hm
      exact congrArg Multiplicative.toAdd
        (Abelianization.commutator_subset_ker (FreeGroup.exponentVector (Fin 2 ⊕ Fin 2)) h')
    · obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective ψ x₀ b
      exact ⟨expo (e.symm (MulOpposite.op a.toMul)), (hL _).trans (by simp [hF])⟩
  let c := Finsupp.basisSingleOne.map (LinearEquiv.ofBijective L hbij)
  have hc : ∀ x, (hF (FreeGroup.of x)).toAdd = c x := fun x => by
    rw [← hL, expo_of]
    rfl
  have hform : ∀ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q → ∀ x y,
      Q (c x) (c y) = k * symplecticSum (Pi.single x 1) (Pi.single y 1) := fun Q hQ x y => by
    rw [← hc, ← hc, huniq Q hQ]
    show Q₀ (Hurewicz.loopClass ψ x₀ _) (Hurewicz.loopClass ψ x₀ _) = _
    rw [hv, hv, map_neg, map_neg, LinearMap.neg_apply, neg_neg, hQv]
  have hθ : ∀ a, e (pairMap a) = MulOpposite.op (FundamentalGroup.mapOfEq
      ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) (e a).unop) := fun a => by
    obtain ⟨z, rfl⟩ := E.surjective a
    rw [← bpMap_apply_eq_pairMap, ← hφ, ← hf,
      StableMappingClass.markedAction_mk_apply hx₀ E f z]
    simp [e, map_inv]
  refine ⟨e, c, k, φ, f, fun x => hc x, hk, hform, hf, hθ, fun τ hτ => ?_⟩
  obtain ⟨Q, hQ, hv'⟩ := hτ
  have ht : Multiplicative.toAdd (τ φ) =
      k • exteriorPower.ιMulti ℤ 3 ![c (.inr 0), c (.inl 0), c (.inr 1)] :=
    ((_root_.Surface.isJohnsonValue_iff_of_mulEquiv e (h := fun a => (hF a).toAdd)
      (fun _ => rfl) hθ).2 (hv' φ f hf)).eq c hc hk (hform Q hQ)
        (isJohnsonValue_pairMap c hc (hform Q hQ) hk)
  exact ⟨ht, ht.symm ▸ smul_ιMulti_ne_zero c hk (by simp) (by simp) (by simp)⟩

end Surface

end FurtherTheory.Johnson
