import Canon.Lemmas.ExteriorAlgebra.Supercommute
import Canon.Lemmas.FurtherTheory.StolzTeichner.ComplexFunctions
import Canon.Lemmas.Manifold.SuperPoint.Grassmann
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Homomorphisms between the functions on superdomains

The functions on a superdomain are the tensor product of the smooth functions and an exterior
algebra.  A homomorphism into the functions on another superdomain is given by the images of the
coordinates, which are any even functions with values in the domain and any odd functions.

## Main definitions

* `FurtherTheory.tensorEquiv`: the description as a tensor product.

## Main results

* `FurtherTheory.exists_algHom_coords`: the existence of a homomorphism with given coordinates.
* `FurtherTheory.algHom_ext_coords`: its uniqueness.
-/

open TensorProduct TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- A homomorphism of commutative algebras can be moved along a derivation by a nilpotent. -/
theorem exists_algHom_add {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (Φ : A →ₐ[ℂ] B) (d : A →ₗ[ℂ] A) (hd : ∀ a b, d (a * b) = d a * b + a * d b) {n : B}
    (hn : IsNilpotent n) :
    ∃ Ψ : A →ₐ[ℂ] B, (∀ a, d (d a) = 0 → Ψ a = Φ a + n * Φ (d a)) ∧
      Ψ.toLinearMap ∈ Submodule.span B (Set.range fun k : ℕ => Φ.toLinearMap ∘ₗ d ^ k) := by
  let D : A ⊗[ℂ] B →ₗ[ℂ] A ⊗[ℂ] B := TensorProduct.map d (LinearMap.mulLeft ℂ n)
  have hD : ∀ x y, D (x * y) = x * D y + D x * y := fun x y => by
    induction x with
    | zero => simp
    | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add]; ring
    | tmul a b =>
      induction y with
      | zero => simp
      | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add]; ring
      | tmul a' b' =>
        simp only [D, Algebra.TensorProduct.tmul_mul_tmul, map_tmul, hd, add_tmul,
          LinearMap.mulLeft_apply]
        rw [add_comm, mul_assoc, mul_left_comm b]
  have hnil : IsNilpotent D := by
    obtain ⟨k, hk⟩ := hn
    refine ⟨k, (TensorProduct.map_pow d (LinearMap.mulLeft ℂ n) k).trans ?_⟩
    rw [LinearMap.pow_mulLeft, hk, LinearMap.mulLeft_zero_eq_zero]
    exact TensorProduct.map_zero_right _
  let : Module ℚ (A ⊗[ℂ] B) := Module.compHom _ (algebraMap ℚ ℂ)
  have he : ∀ x, D (D x) = 0 → IsNilpotent.exp D x = x + D x := fun x hx => by
    have := IsNilpotent.exp_smul_eq_sum (A := Module.End ℂ (A ⊗[ℂ] B)) (a := D) (m := x) (k := 2)
      (by rw [pow_two]; exact hx) hnil
    simpa [Finset.sum_range_succ] using this
  have h1 : D 1 = 0 := by
    have := hD 1 1
    rw [mul_one, one_mul, mul_one] at this
    exact left_eq_add.1 this
  let μ : A ⊗[ℂ] B →ₐ[ℂ] B := Algebra.TensorProduct.lift Φ (AlgHom.id ℂ B) fun _ _ => .all _ _
  let Ψ : A →ₐ[ℂ] B := (μ.comp (AlgHom.ofLinearMap (IsNilpotent.exp D)
    ((he 1 (by rw [h1, map_zero])).trans (by rw [h1, add_zero]))
      (Module.End.exp_mul_of_derivation ℂ _ D hD hnil))).comp Algebra.TensorProduct.includeLeft
  refine ⟨Ψ, fun a ha => ?_, ?_⟩
  · have hDa : D (a ⊗ₜ 1) = d a ⊗ₜ n := by simp [D]
    have hDDa : D (D (a ⊗ₜ 1)) = 0 := by rw [hDa]; simp [D, ha]
    refine (congrArg μ (he _ hDDa)).trans ?_
    rw [hDa, map_add]
    simp [μ, mul_comm]
  · have hk : ∀ (k : ℕ) (a : A), (D ^ k) (a ⊗ₜ 1) = (d ^ k) a ⊗ₜ (n ^ k) := fun k a => by
      rw [TensorProduct.map_pow, LinearMap.pow_mulLeft, map_tmul, LinearMap.mulLeft_apply, mul_one]
    have hs : Ψ.toLinearMap = ∑ k ∈ Finset.range (nilpotencyClass D),
        (((k.factorial : ℚ)⁻¹ : ℚ) : ℂ) • n ^ k • (Φ.toLinearMap ∘ₗ d ^ k) :=
      LinearMap.ext fun a => by
        change μ (IsNilpotent.exp D (a ⊗ₜ 1)) = _
        rw [IsNilpotent.exp, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        change μ ((((k.factorial : ℚ)⁻¹ : ℚ) : ℂ) • (D ^ k) (a ⊗ₜ 1)) = _
        rw [hk, map_smul]
        simp [μ, mul_comm]
    rw [hs]
    exact Submodule.sum_mem _ fun k _ => by
      rw [← smul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}

/-- The iterated partial derivatives. -/
def derivative (w : List (Fin p)) : Module.End ℂ (smoothFunctions V) :=
  (w.map partialDeriv).prod

theorem derivative_append (w w' : List (Fin p)) :
    (derivative (w ++ w') : Module.End ℂ (smoothFunctions V)) = derivative w * derivative w' := by
  rw [derivative, List.map_append, List.prod_append]
  rfl

theorem derivative_singleton (i : Fin p) :
    (derivative [i] : Module.End ℂ (smoothFunctions V)) = partialDeriv i :=
  List.prod_singleton

theorem comp_mem_span {B : Type*} [CommRing B] [Algebra ℂ B] {Φ L : smoothFunctions V →ₗ[ℂ] B}
    (hL : L ∈ Submodule.span B (Set.range fun w => Φ ∘ₗ derivative w)) (w : List (Fin p)) :
    L ∘ₗ derivative w ∈ Submodule.span B (Set.range fun w => Φ ∘ₗ derivative w) := by
  induction hL using Submodule.span_induction with
  | mem L hL =>
    obtain ⟨w', rfl⟩ := hL
    exact Submodule.subset_span ⟨w' ++ w, congrArg (Φ ∘ₗ ·) (derivative_append w' w)⟩
  | zero => exact zero_mem _
  | add L L' _ _ h h' => exact add_mem h h'
  | smul c L _ h => exact Submodule.smul_mem _ c h

theorem exists_algHom_coordinate {B : Type*} [CommRing B] [Algebra ℂ B]
    (Φ : smoothFunctions V →ₐ[ℂ] B) {n : Fin p → B} (hn : ∀ i, IsNilpotent (n i)) :
    ∃ Ψ : smoothFunctions V →ₐ[ℂ] B, (∀ i, Ψ (coordinate i) = Φ (coordinate i) + n i) ∧
      Ψ.toLinearMap ∈ Submodule.span B (Set.range fun w => Φ.toLinearMap ∘ₗ derivative w) := by
  classical
  suffices h : ∀ s : Finset (Fin p), ∃ Ψ : smoothFunctions V →ₐ[ℂ] B,
      (∀ i, Ψ (coordinate i) = Φ (coordinate i) + if i ∈ s then n i else 0) ∧
        Ψ.toLinearMap ∈ Submodule.span B (Set.range fun w => Φ.toLinearMap ∘ₗ derivative w) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Φ, by simp, Submodule.subset_span ⟨[], rfl⟩⟩
  | insert j s hj ih =>
    obtain ⟨Ψ, hΨ, hs⟩ := ih
    obtain ⟨Ψ', hΨ', hs'⟩ := exists_algHom_add Ψ (partialDeriv j) (partialDeriv_mul j) (hn j)
    have h0 : ∀ i, partialDeriv j (partialDeriv j (coordinate i : smoothFunctions V)) = 0 :=
      fun i => by
        rw [partialDeriv_coordinate]
        split_ifs
        exacts [partialDeriv_one j, map_zero _]
    refine ⟨Ψ', fun i => ?_, Submodule.span_le.2 ?_ hs'⟩
    · rw [hΨ' _ (h0 i), hΨ, partialDeriv_coordinate]
      rcases eq_or_ne j i with rfl | h
      · simp [hj]
      · simp [h, h.symm]
    · rintro _ ⟨k, rfl⟩
      have : derivative (V := V) (List.replicate k j) = partialDeriv j ^ k := by
        rw [derivative, List.map_replicate, List.prod_replicate]
      change Ψ.toLinearMap ∘ₗ partialDeriv j ^ k ∈ _
      exact this ▸ comp_mem_span hs (List.replicate k j)

/-- The smooth functions as functions on a superdomain. -/
def ofSmooth (q : ℕ) : smoothFunctions V →ₐ[ℂ] grassmannFunctions p q V :=
  AlgHom.codRestrict (((Algebra.ofId ℂ (ExteriorAlgebra ℂ (Fin q → ℂ))).compLeft V).comp
    (smoothFunctions V).val) _ fun f s => by
      have h : ∀ x, (grassmannBasis q).repr (algebraMap ℂ _ (f.1 x)) s =
          f.1 x * (grassmannBasis q).repr 1 s := fun x => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact (funext h).symm ▸ contMDiff_mul_complex f.2 contMDiff_const

/-- The elements of the exterior algebra as functions on a superdomain. -/
def ofGrassmann (V : Opens (EuclideanSpace ℝ (Fin p))) :
    ExteriorAlgebra ℂ (Fin q → ℂ) →ₐ[ℂ] grassmannFunctions p q V :=
  AlgHom.codRestrict (Pi.constAlgHom ℂ V _) _ fun w s =>
    show ContMDiff _ _ _ fun _ : V => (grassmannBasis q).repr w s from contMDiff_const

/-- A linear form applied to the values of a function on a superdomain. -/
def applyForm (l : ExteriorAlgebra ℂ (Fin q → ℂ) →ₗ[ℂ] ℂ) :
    grassmannFunctions p q V →ₗ[ℂ] smoothFunctions V where
  toFun f := ⟨fun x => l (f.1 x), by
    have h : ∀ x, l (f.1 x) = ∑ s, (grassmannBasis q).repr (f.1 x) s * l (grassmannBasis q s) :=
      fun x => by
        conv_lhs => rw [← (grassmannBasis q).sum_repr (f.1 x)]
        simp only [map_sum, map_smul, smul_eq_mul]
    exact (funext h).symm ▸ contMDiff_finsetSum fun s _ =>
      contMDiff_mul_complex (f.2 s) contMDiff_const⟩
  map_add' f g := Subtype.ext (funext fun x => map_add l _ _)
  map_smul' c f := Subtype.ext (funext fun x => map_smul l _ _)

theorem commute_ofSmooth_ofGrassmann (f : smoothFunctions V) (w : ExteriorAlgebra ℂ (Fin q → ℂ)) :
    Commute (ofSmooth q f) (ofGrassmann V w) :=
  Subtype.ext (funext fun x => Algebra.commutes (f.1 x) w)

/-- The functions `C^∞(V, ℂ) ⊗ Λ[θ₁, …, θ_q]` are the tensor product. -/
def tensorEquiv (q : ℕ) (V : Opens (EuclideanSpace ℝ (Fin p))) :
    smoothFunctions V ⊗[ℂ] ExteriorAlgebra ℂ (Fin q → ℂ) ≃ₐ[ℂ] grassmannFunctions p q V :=
  let μ := Algebra.TensorProduct.lift (ofSmooth q) (ofGrassmann V) commute_ofSmooth_ofGrassmann
  have hμ : ∀ f w x, (μ (f ⊗ₜ w)).1 x = f.1 x • w := fun f w x =>
    (congrFun (congrArg Subtype.val (Algebra.TensorProduct.lift_tmul _ _ _ f w)) x).trans
      (Algebra.smul_def (f.1 x) w).symm
  let ν : grassmannFunctions p q V →ₗ[ℂ] smoothFunctions V ⊗[ℂ] ExteriorAlgebra ℂ (Fin q → ℂ) :=
    ∑ s, ((TensorProduct.mk ℂ _ _).flip (grassmannBasis q s)).comp
      (applyForm ((grassmannBasis q).coord s))
  have hν : ∀ f, ν f = ∑ s, applyForm ((grassmannBasis q).coord s) f ⊗ₜ grassmannBasis q s :=
    fun f => by simp [ν]
  { μ with
    invFun := ν
    left_inv := LinearMap.congr_fun (f := ν.comp μ.toLinearMap) (g := .id)
      (TensorProduct.ext' fun f w => by
        have h : ∀ s, applyForm ((grassmannBasis q).coord s) (μ (f ⊗ₜ w)) =
            (grassmannBasis q).repr w s • f := fun s => Subtype.ext (funext fun x => by
          change (grassmannBasis q).repr ((μ (f ⊗ₜ w)).1 x) s = _
          rw [hμ, map_smul]
          exact mul_comm _ _)
        change ν (μ (f ⊗ₜ w)) = f ⊗ₜ w
        simp only [hν, h, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum,
          (grassmannBasis q).sum_repr])
    right_inv := fun f => Subtype.ext (funext fun x => by
      change (μ (ν f)).1 x = f.1 x
      refine Eq.trans ?_ ((grassmannBasis q).sum_repr (f.1 x))
      rw [hν, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun s _ => hμ _ _ x) }

theorem tensorEquiv_tmul (f : smoothFunctions V) (w : ExteriorAlgebra ℂ (Fin q → ℂ)) :
    tensorEquiv q V (f ⊗ₜ w) = ofSmooth q f * ofGrassmann V w :=
  Algebra.TensorProduct.lift_tmul _ _ commute_ofSmooth_ofGrassmann f w

section

variable {B : Type*} [Ring B] [Algebra ℂ B]

theorem exists_algHom_extend (F : smoothFunctions V →ₐ[ℂ] B)
    (L : ExteriorAlgebra ℂ (Fin q → ℂ) →ₐ[ℂ] B) (h : ∀ f w, Commute (F f) (L w)) :
    ∃ Ψ : grassmannFunctions p q V →ₐ[ℂ] B, (∀ f, Ψ (ofSmooth q f) = F f) ∧
      ∀ w, Ψ (ofGrassmann V w) = L w := by
  refine ⟨(Algebra.TensorProduct.lift F L h).comp (tensorEquiv q V).symm.toAlgHom, fun f => ?_,
    fun w => ?_⟩
  · rw [← mul_one (ofSmooth q f), ← map_one (ofGrassmann V), ← tensorEquiv_tmul]
    simp
  · rw [← one_mul (ofGrassmann V w), ← map_one (ofSmooth q), ← tensorEquiv_tmul]
    simp

theorem algHom_ext_extend {Ψ Ψ' : grassmannFunctions p q V →ₐ[ℂ] B}
    (h : ∀ f, Ψ (ofSmooth q f) = Ψ' (ofSmooth q f))
    (h' : ∀ w, Ψ (ofGrassmann V w) = Ψ' (ofGrassmann V w)) : Ψ = Ψ' := by
  have : Ψ.comp (tensorEquiv q V).toAlgHom = Ψ'.comp (tensorEquiv q V).toAlgHom :=
    Algebra.TensorProduct.ext (AlgHom.ext fun f => by simpa [tensorEquiv_tmul] using h f)
      (AlgHom.ext fun w => by simpa [tensorEquiv_tmul] using h' w)
  refine AlgHom.ext fun f => ?_
  simpa using DFunLike.congr_fun this ((tensorEquiv q V).symm f)

end

section

variable {m n : ℕ} {I : Opens (EuclideanSpace ℝ (Fin m))}

theorem sub_pow_eq_zero {w : ExteriorAlgebra ℂ (Fin n → ℂ)} {c : ℂ}
    (h : ExteriorAlgebra.algebraMapInv w = c) : (w - algebraMap ℂ _ c) ^ (n + 1) = 0 := by
  have hk := Submodule.pow_mem_pow (LinearMap.ker (ExteriorAlgebra.algebraMapInv (R := ℂ)
    (M := Fin n → ℂ)).toLinearMap) (x := w - algebraMap ℂ _ c) (by simp [h]) (n + 1)
  have h0 := ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot (K := ℂ) (W := Fin n → ℂ)
  rw [Module.finrank_fin_fun] at h0
  rwa [h0, Submodule.mem_bot] at hk

/-- A function with values outside the augmentation ideal is invertible. -/
theorem isUnit_of_forall_ne (f : grassmannFunctions m n I)
    (h : ∀ y, ExteriorAlgebra.algebraMapInv (f.1 y) ≠ 0) : IsUnit f := by
  let g : smoothFunctions I := applyForm ExteriorAlgebra.algebraMapInv.toLinearMap f
  have hg : IsUnit g := IsUnit.of_mul_eq_one ⟨fun y => (g.1 y)⁻¹, fun y =>
    ContDiffAt.comp_contMDiffAt (contDiffAt_inv ℝ (h y)) (g.2 y)⟩
      (Subtype.ext (funext fun y => mul_inv_cancel₀ (h y)))
  have hn : IsNilpotent (f - ofSmooth n g) :=
    ⟨n + 1, Subtype.ext (funext fun y => sub_pow_eq_zero rfl)⟩
  have := hn.isUnit_add_left_of_commute (hg.map (ofSmooth n)) (Subtype.ext (funext fun y =>
    (Algebra.commutes (g.1 y) _).symm))
  rwa [add_sub_cancel] at this

theorem contMDiff_of_coords {b : I → EuclideanSpace ℝ (Fin p)}
    (h : ∀ i, (fun y => ((b y i : ℝ) : ℂ)) ∈ smoothFunctions I) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ b :=
  (EuclideanSpace.equiv (Fin p) ℝ).symm.contDiff.comp_contMDiff (contMDiff_pi_space.2 fun i =>
    Complex.reCLM.contDiff.comp_contMDiff (h i))

/-- Composition with a smooth map. -/
def compSmooth (b : I → V) (hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
    𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ fun y => (b y).1) :
    smoothFunctions V →ₐ[ℂ] smoothFunctions I where
  toFun f := ⟨fun y => f.1 (b y), fun y => by
    have := ContDiffAt.comp_contMDiffAt (f := fun y => (b y).1) (contDiffAt_extendZero f (b y))
      (hb y)
    exact this.congr_of_eventuallyEq (.of_forall fun z => (extendZero_apply f.1 (b z)).symm)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem contMDiff_of_algebraMapInv {X : Fin p → grassmannFunctions m n I} {b : I → V}
    (hb : ∀ i y, ExteriorAlgebra.algebraMapInv ((X i).1 y) = (((b y).1 i : ℝ) : ℂ)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ fun y => (b y).1 :=
  contMDiff_of_coords fun i => (funext (hb i)) ▸
    (applyForm ExteriorAlgebra.algebraMapInv.toLinearMap (X i)).2

theorem exists_algHom_coords {X : Fin p → grassmannFunctions m n I}
    (hX : ∀ i y, CliffordAlgebra.involute ((X i).1 y) = (X i).1 y)
    {Θ : Fin q → grassmannFunctions m n I}
    (hΘ : ∀ j y, CliffordAlgebra.involute ((Θ j).1 y) = -(Θ j).1 y) (b : I → V)
    (hb : ∀ i y, ExteriorAlgebra.algebraMapInv ((X i).1 y) = (((b y).1 i : ℝ) : ℂ)) :
    ∃ Ψ : grassmannFunctions p q V →ₐ[ℂ] grassmannFunctions m n I,
      (∀ i, Ψ (ofSmooth q (coordinate i)) = X i) ∧
        (∀ j, Ψ (ofGrassmann V (ExteriorAlgebra.ι ℂ (Pi.single j 1))) = Θ j) ∧
          Ψ.toLinearMap ∘ₗ (ofSmooth q).toLinearMap ∈ Submodule.span (grassmannFunctions m n I)
            (Set.range fun w => ((ofSmooth n).comp
              (compSmooth b (contMDiff_of_algebraMapInv hb))).toLinearMap ∘ₗ derivative w) := by
  have hc : ∀ {a : grassmannFunctions m n I}, (∀ y, CliffordAlgebra.involute (a.1 y) = a.1 y) →
      a ∈ Subalgebra.center ℂ (grassmannFunctions m n I) := fun {a} h =>
    Subalgebra.mem_center_iff.2 fun c => Subtype.ext (funext fun y =>
      ExteriorAlgebra.commute_of_involute_eq_self (c.1 y) (h y))
  let Φ : smoothFunctions V →ₐ[ℂ] Subalgebra.center ℂ (grassmannFunctions m n I) :=
    AlgHom.codRestrict ((ofSmooth n).comp (compSmooth b (contMDiff_of_algebraMapInv hb))) _ fun f =>
      hc fun y => AlgHom.commutes _ _
  let N : Fin p → Subalgebra.center ℂ (grassmannFunctions m n I) := fun i =>
    ⟨X i, hc (hX i)⟩ - Φ (coordinate i)
  obtain ⟨F, hF, hs⟩ := exists_algHom_coordinate Φ (n := N) fun i => by
    refine ⟨n + 1, Subtype.ext (Subtype.ext (funext fun y => ?_))⟩
    exact sub_pow_eq_zero (hb i y)
  let L : ExteriorAlgebra ℂ (Fin q → ℂ) →ₐ[ℂ] grassmannFunctions m n I :=
    ExteriorAlgebra.lift ℂ ⟨Fintype.linearCombination ℂ Θ, fun v => Subtype.ext (funext fun y => by
      let w := (Fintype.linearCombination ℂ Θ v).1 y
      have hw : CliffordAlgebra.involute w = -w := by
        simp only [w, Fintype.linearCombination_apply, AddSubmonoidClass.coe_finsetSum,
          Finset.sum_apply, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        change CliffordAlgebra.involute (v j • (Θ j).1 y) = -(v j • (Θ j).1 y)
        rw [map_smul, hΘ, smul_neg]
      have := IsAddTorsionFree.of_isTorsionFree ℂ (ExteriorAlgebra ℂ (Fin n → ℂ))
      exact self_eq_neg.1 (ExteriorAlgebra.mul_eq_neg_mul_of_involute_eq_neg hw hw))⟩
  obtain ⟨Ψ, h₁, h₂⟩ := exists_algHom_extend ((Subalgebra.val _).comp F) L fun f w =>
    (Subalgebra.mem_center_iff.1 (F f).2 (L w)).symm
  refine ⟨Ψ, fun i => ?_, fun j => ?_, ?_⟩
  · rw [h₁]
    change (F (coordinate i)).1 = X i
    rw [hF]
    exact add_sub_cancel (Φ (coordinate i)).1 (X i)
  · rw [h₂, ExteriorAlgebra.lift_ι_apply]
    simp
  · rw [show Ψ.toLinearMap ∘ₗ (ofSmooth q).toLinearMap =
      (Subalgebra.val _).toLinearMap ∘ₗ F.toLinearMap from LinearMap.ext h₁]
    refine Submodule.span_induction (p := fun L _ => (Subalgebra.val _).toLinearMap ∘ₗ L ∈ _)
      ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨w, rfl⟩
      exact Submodule.subset_span ⟨w, rfl⟩
    · exact zero_mem _
    · exact fun L L' _ _ h h' => add_mem h h'
    · exact fun c L _ h => Submodule.smul_mem _ c.1 h

theorem algHom_ext_coords {Ψ Ψ' : grassmannFunctions p q V →ₐ[ℂ] ExteriorAlgebra ℂ (Fin n → ℂ)}
    (c : V) (hc : ∀ i, ExteriorAlgebra.algebraMapInv (Ψ (ofSmooth q (coordinate i))) =
      ((c.1 i : ℝ) : ℂ))
    (h : ∀ i, Ψ (ofSmooth q (coordinate i)) = Ψ' (ofSmooth q (coordinate i)))
    (h' : ∀ j, Ψ (ofGrassmann V (ExteriorAlgebra.ι ℂ (Pi.single j 1))) =
      Ψ' (ofGrassmann V (ExteriorAlgebra.ι ℂ (Pi.single j 1)))) : Ψ = Ψ' := by
  refine algHom_ext_extend (fun f => ?_) fun w => ?_
  · suffices key : ∀ (k : ℕ) (f : smoothFunctions V), Ψ (ofSmooth q f) - Ψ' (ofSmooth q f) ∈
        LinearMap.ker (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := Fin n → ℂ)).toLinearMap ^ k *
          ⊤ by
      have := key (Module.finrank ℂ (Fin n → ℂ) + 1) f
      rwa [ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot, Submodule.bot_mul, Submodule.mem_bot,
        sub_eq_zero] at this
    intro k
    induction k with
    | zero => exact fun f => by rw [pow_zero, one_mul]; trivial
    | succ k ih =>
      intro f
      obtain ⟨g, hg⟩ := exists_eq_add_sum f c
      have e : Ψ (ofSmooth q f) - Ψ' (ofSmooth q f) =
          ∑ i, (Ψ (ofSmooth q (coordinate i)) - algebraMap ℂ _ ((c.1 i : ℝ) : ℂ)) *
            (Ψ (ofSmooth q (g i)) - Ψ' (ofSmooth q (g i))) := by
        conv_lhs => rw [hg]
        simp only [map_add, map_sum, map_mul, map_sub, AlgHom.commutes, ← h, mul_sub,
          Finset.sum_sub_distrib]
        abel
      rw [e, pow_succ', mul_assoc]
      exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (by simp [hc]) (ih (g i))
  · refine DFunLike.congr_fun (f := Ψ.comp (ofGrassmann V)) (g := Ψ'.comp (ofGrassmann V))
      (ExteriorAlgebra.hom_ext (LinearMap.pi_ext' fun j => LinearMap.ext_ring (h' j))) w

/-- A homomorphism of functions over a map `b` is a differential operator along `b`. -/
theorem comp_ofSmooth_mem_span (Ψ : grassmannFunctions p q V →ₐ[ℂ] grassmannFunctions m n I)
    (hX : ∀ i y, CliffordAlgebra.involute ((Ψ (ofSmooth q (coordinate i))).1 y) =
      (Ψ (ofSmooth q (coordinate i))).1 y)
    (hΘ : ∀ j y, CliffordAlgebra.involute
      ((Ψ (ofGrassmann V (ExteriorAlgebra.ι ℂ (Pi.single j 1)))).1 y) =
        -(Ψ (ofGrassmann V (ExteriorAlgebra.ι ℂ (Pi.single j 1)))).1 y) (b : I → V)
    (hb : ∀ i y, ExteriorAlgebra.algebraMapInv ((Ψ (ofSmooth q (coordinate i))).1 y) =
      (((b y).1 i : ℝ) : ℂ)) :
    Ψ.toLinearMap ∘ₗ (ofSmooth q).toLinearMap ∈ Submodule.span (grassmannFunctions m n I)
      (Set.range fun w => ((ofSmooth n).comp
        (compSmooth b (contMDiff_of_algebraMapInv hb))).toLinearMap ∘ₗ derivative w) := by
  obtain ⟨Ψ', h₁, h₂, h₃⟩ := exists_algHom_coords hX hΘ b hb
  let ev : ∀ y : I, grassmannFunctions m n I →ₐ[ℂ] ExteriorAlgebra ℂ (Fin n → ℂ) := fun y =>
    (Pi.evalAlgHom ℂ _ y).comp (Subalgebra.val _)
  have : Ψ' = Ψ := AlgHom.ext fun f => Subtype.ext (funext fun y =>
    DFunLike.congr_fun (algHom_ext_coords (Ψ := (ev y).comp Ψ') (Ψ' := (ev y).comp Ψ) (b y)
      (fun i => (congrArg (fun f => ExteriorAlgebra.algebraMapInv (ev y f)) (h₁ i)).trans (hb i y))
      (fun i => congrArg (ev y) (h₁ i)) fun j => congrArg (ev y) (h₂ j)) f)
  exact this ▸ h₃

end

end FurtherTheory
