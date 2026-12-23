/-
Maps of induced modules that are free over the powers of a distinguished element.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerInduction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Induced modules with a basis of powers

If `B (φ 1)` has a basis over `A` indexed by `Fin m × ℕ` and right multiplication by `x` raises the
second index, an induced module is a polynomial module in `x`. A map of two such modules that
moves `x₁` to `x₀` commutes with the shift of degrees.

## Main results

* `FloerLinks.Webster.bijective_inducedCoord`
* `FloerLinks.Webster.exists_shift_conjugate`
* `FloerLinks.Webster.finiteDimensional_of_surjective_induced`
-/

universe v w

open TensorProduct

noncomputable section

namespace FloerLinks.Webster

variable {k : Type v} [Field k] {A B : Type w} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {φ : A →ₙₐ[k] B} {N : Type w} [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]

/-- A free basis of `B (φ 1)` makes the coordinates of the induced module bijective. -/
theorem bijective_inducedCoord {ι : Type*} (u : ι → B) (c : B →ₗ[k] ι →₀ A)
    (hc : ∀ y a j, c (y * φ a) j = c y j * a)
    (hu : ∀ y, ((c y).sum fun j a => u j * φ a) = y * φ 1)
    (hb : ∀ j a, c (u j * φ a) = Finsupp.single j a) :
    Function.Bijective (inducedCoord φ c hc (N := N)) ∧
      ∀ j y, inducedCoord φ c hc (inducedTmul φ (u j) y) = Finsupp.single j (y : N) := by
  classical
  have hsingle : ∀ j y, inducedCoord φ c hc (inducedTmul φ (u j) y) = Finsupp.single j (y : N) := by
    intro j y
    refine Finsupp.ext fun l => ?_
    rw [← inducedTmul_mul_map_one, inducedCoord_inducedTmul, hb, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs <;> simp
  refine ⟨⟨fun x x' h => ?_, fun f => ⟨f.sum fun j y => inducedTmul φ (u j) y, ?_⟩⟩, hsingle⟩
  · rw [← sum_inducedCoord φ c hc u hu x, h, sum_inducedCoord φ c hc u hu]
  rw [Finsupp.sum, map_sum]
  simp only [hsingle]
  exact f.sum_single

/-- A free basis survives base change. -/
theorem exists_baseChange_basis {ι : Type*} (u : ι → B)
    (h : ∃ c : B →ₗ[k] ι →₀ A, (∀ y a j, c (y * φ a) j = c y j * a) ∧
      (∀ y, ((c y).sum fun j a => u j * φ a) = y * φ 1) ∧
      ∀ j a, c (u j * φ a) = Finsupp.single j a)
    (S : Type w) [Ring S] [Algebra k S] :
    ∃ c' : S ⊗[k] B →ₗ[k] ι →₀ S ⊗[k] A,
      (∀ y a j, c' (y * baseChangeMap φ S a) j = c' y j * a) ∧
      (∀ y, ((c' y).sum fun j a => (1 ⊗ₜ u j) * baseChangeMap φ S a) =
        y * baseChangeMap φ S 1) ∧
      ∀ j a, c' ((1 ⊗ₜ u j) * baseChangeMap φ S a) = Finsupp.single j a := by
  classical
  obtain ⟨c, hc, hu, hb⟩ := h
  obtain ⟨c', ht, hc', hu'⟩ := exists_baseChange_coord u c hc hu S
  refine ⟨c', hc', hu', fun j a => ?_⟩
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add (baseChangeMap φ S), mul_add, map_add, hx, hy, Finsupp.single_add]
  | tmul s r =>
    refine Finsupp.ext fun l => ?_
    rw [baseChangeMap_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ht, hb,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

/-- An element that commutes with the source and moves the basis moves the coordinates. -/
theorem coord_mul {ι : Type*} (u : ι → B) (c : B →ₗ[k] ι →₀ A)
    (hc : ∀ y a j, c (y * φ a) j = c y j * a)
    (hu : ∀ y, ((c y).sum fun j a => u j * φ a) = y * φ 1)
    (hb : ∀ j a, c (u j * φ a) = Finsupp.single j a) {x : B} {σ : ι → ι}
    (hx : ∀ j, u j * x = u (σ j)) (hcomm : ∀ a, φ a * x = x * φ a) (z : B) :
    c (z * x) = (c z).mapDomain σ := by
  have hone : ∀ y, c (y * φ 1) = c y := fun y => Finsupp.ext fun j => by rw [hc, mul_one]
  rw [← hone, mul_assoc, ← hcomm, ← mul_assoc, ← hu z, Finsupp.sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, hcomm, ← mul_assoc, hx, hb]

/-- In two free bases of powers a map of induced modules that moves `x₁` to `x₀` is conjugate to an
endomorphism of a polynomial module. -/
theorem exists_shift_conjugate {A' : Type w} [Ring A'] [Algebra k A'] {φ₁ : A' →ₙₐ[k] B}
    {N' : Type w} [AddCommGroup N'] [Module A' N'] [Module k N'] [IsScalarTower k A' N']
    (eN : N' ≃ₗ[k] N) {m : ℕ}
    (u₀ : Fin m × ℕ → B) (h₀ : ∃ c : B →ₗ[k] (Fin m × ℕ) →₀ A,
      (∀ y a j, c (y * φ a) j = c y j * a) ∧
      (∀ y, ((c y).sum fun j a => u₀ j * φ a) = y * φ 1) ∧
      ∀ j a, c (u₀ j * φ a) = Finsupp.single j a)
    (u₁ : Fin m × ℕ → B) (h₁ : ∃ c : B →ₗ[k] (Fin m × ℕ) →₀ A',
      (∀ y a j, c (y * φ₁ a) j = c y j * a) ∧
      (∀ y, ((c y).sum fun j a => u₁ j * φ₁ a) = y * φ₁ 1) ∧
      ∀ j a, c (u₁ j * φ₁ a) = Finsupp.single j a)
    {x₀ x₁ G : B} (hx₀ : ∀ q, u₀ q * x₀ = u₀ (q.1, q.2 + 1))
    (hx₁ : ∀ q, u₁ q * x₁ = u₁ (q.1, q.2 + 1)) (hcomm : ∀ a, φ a * x₀ = x₀ * φ a)
    (Φ : Induced φ₁ N' →ₗ[B] Induced φ N)
    (hΦ : ∀ z y, Φ (inducedTmul φ₁ z y) = inducedTmul φ (z * G) (eN y))
    (hG : ∀ z y, inducedTmul φ (z * x₁ * G) (y : N) = inducedTmul φ (z * G * x₀) y) :
    ∃ (E₁ : Induced φ₁ N' ≃ₗ[k] (ℕ →₀ Fin m → N)) (E₀ : Induced φ N ≃ₗ[k] (ℕ →₀ Fin m → N)),
      ∀ f, E₀ (Φ (E₁.symm (f.mapDomain Nat.succ))) =
        (E₀ (Φ (E₁.symm f))).mapDomain Nat.succ := by
  obtain ⟨c₀, hc₀, hu₀, hb₀⟩ := h₀
  obtain ⟨c₁, hc₁, hu₁, hb₁⟩ := h₁
  obtain ⟨hbij₀, hsingle₀⟩ := bijective_inducedCoord (N := N) u₀ c₀ hc₀ hu₀ hb₀
  obtain ⟨hbij₁, hsingle₁⟩ := bijective_inducedCoord (N := N') u₁ c₁ hc₁ hu₁ hb₁
  let K₁ := LinearEquiv.ofBijective (inducedCoord φ₁ c₁ hc₁ (N := N')) hbij₁
  let K₀ := LinearEquiv.ofBijective (inducedCoord φ c₀ hc₀ (N := N)) hbij₀
  let e : ((Fin m × ℕ) →₀ N) ≃ₗ[k] (ℕ →₀ Fin m → N) :=
    Finsupp.domLCongr (Equiv.prodComm _ _) ≪≫ₗ Finsupp.curryLinearEquiv k ≪≫ₗ
      Finsupp.mapRange.linearEquiv (Finsupp.linearEquivFunOnFinite k N (Fin m))
  have he : ∀ f, e (f.mapDomain fun q => (q.1, q.2 + 1)) = (e f).mapDomain Nat.succ := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [Finsupp.mapDomain_add, hf, hg]
    | single j y =>
      simp [e, Finsupp.mapDomain_single, Finsupp.curryLinearEquiv]
  have hκ : ∀ z (y : N), inducedCoord φ c₀ hc₀ (inducedTmul φ (z * x₀) y) =
      (inducedCoord φ c₀ hc₀ (inducedTmul φ z y)).mapDomain fun q => (q.1, q.2 + 1) := by
    intro z y
    have key : ∀ z, inducedCoord φ c₀ hc₀ (inducedTmul φ z y) =
        (c₀ z).mapRange (fun x => x • y) (zero_smul _ y) := fun z => Finsupp.ext fun j => by
      rw [inducedCoord_inducedTmul, Finsupp.mapRange_apply]
    rw [key, key, coord_mul u₀ c₀ hc₀ hu₀ hb₀ hx₀ hcomm, Finsupp.mapDomain_mapRange]
    exact fun x x' => add_smul x x' y
  let M₁ : ((Fin m × ℕ) →₀ N') ≃ₗ[k] ((Fin m × ℕ) →₀ N) := Finsupp.mapRange.linearEquiv eN
  have hbasis : ∀ f : (Fin m × ℕ) →₀ N,
      K₀ (Φ (K₁.symm (M₁.symm (f.mapDomain fun q => (q.1, q.2 + 1))))) =
        (K₀ (Φ (K₁.symm (M₁.symm f)))).mapDomain fun q => (q.1, q.2 + 1) := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [Finsupp.mapDomain_add, map_add, hf, hg]
    | single j y =>
      have hK : ∀ l, K₁.symm (M₁.symm (Finsupp.single l y)) =
          inducedTmul φ₁ (u₁ l) (eN.symm y) := fun l =>
        K₁.symm_apply_eq.2 (by
          show _ = inducedCoord φ₁ c₁ hc₁ (inducedTmul φ₁ (u₁ l) (eN.symm y))
          rw [hsingle₁]
          simp [M₁])
      rw [Finsupp.mapDomain_single, hK, hK, hΦ, hΦ, eN.apply_symm_apply]
      simp only [K₀, LinearEquiv.ofBijective_apply]
      rw [← hκ, ← hx₁, hG]
  refine ⟨K₁ ≪≫ₗ M₁ ≪≫ₗ e, K₀ ≪≫ₗ e, fun f => ?_⟩
  obtain ⟨f, rfl⟩ := e.surjective f
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    ← he, hbasis]

/-- A quotient of an induced module on which a cofinite subspace of generators vanishes has finite
dimension. -/
theorem finiteDimensional_of_surjective_induced [FiniteDimensional k N] {R : Type w}
    [AddCommGroup R] [Module k R] (K : Submodule k R) [FiniteDimensional k (R ⧸ K)]
    (f : R →ₗ[k] B) (hgen : ∀ y, y * φ 1 ∈ Submodule.span k
      (Set.range fun p : R × A => f p.1 * φ p.2))
    {C : Type w} [AddCommGroup C] [Module B C] [Module k C] [IsScalarTower k B C]
    (hK : ∀ z ∈ K, ∀ x : C, f z • x = 0) (q : Induced φ N →ₗ[B] C) (hq : Function.Surjective q) :
    FiniteDimensional k C := by
  let g : R →ₗ[k] N →ₗ[k] C :=
    LinearMap.mk₂ k (fun z y => f z • q (inducedTmul φ 1 y))
      (fun z z' y => by rw [map_add, add_smul])
      (fun r z y => by rw [map_smul, smul_assoc])
      (fun z y y' => by rw [inducedTmul_add_right, map_add, smul_add])
      (fun r z y => by
        rw [← algebraMap_smul_inducedTmul, LinearMap.map_smul_of_tower, smul_comm])
  let G : R ⧸ K →ₗ[k] N →ₗ[k] C := K.liftQ g fun z hz => LinearMap.ext fun y => hK z hz _
  refine Module.Finite.of_surjective (TensorProduct.lift G) fun x => ?_
  obtain ⟨x, rfl⟩ := hq x
  rw [← LinearMap.mem_range]
  induction x using induced_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x x' hx hx' => rw [map_add]; exact add_mem hx hx'
  | tmul y n =>
    rw [← inducedTmul_mul_map_one]
    generalize y * φ 1 = w, hgen y = hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨z, a⟩, rfl⟩ := hw
      refine ⟨Submodule.Quotient.mk z ⊗ₜ (a • n), ?_⟩
      show f z • q (inducedTmul φ 1 (a • n)) = q (inducedTmul φ (f z * φ a) n)
      rw [← inducedTmul_mul_map, one_mul, ← map_smul, smul_inducedTmul]
    | zero =>
      refine ⟨0, ?_⟩
      rw [map_zero, ← zero_mul (1 : B), ← smul_inducedTmul, zero_smul, map_zero]
    | add w w' _ _ hw hw' => rw [inducedTmul_add, map_add]; exact add_mem hw hw'
    | smul r w _ hw =>
      rw [← algebraMap_smul B r w, smul_eq_mul, ← smul_inducedTmul, algebraMap_smul,
        LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ r hw

/-- The cokernel of a map into the module induced from a restriction maps to the module, and the
module maps to it, with composite `φ 1`, as soon as the image of the map goes to zero. -/
theorem exists_maps_quotient {A' : Type w} [Ring A'] [Algebra k A'] {φ₁ : A' →ₙₐ[k] B}
    {M : Type w} [AddCommGroup M] [Module B M] [Module k M] [IsScalarTower k B M]
    {N' : Type w} [AddCommGroup N'] [Module A' N'] (eN : N' → restricted φ M)
    (Φ : Induced φ₁ N' →ₗ[B] Induced φ (restricted φ M)) (G : B)
    (hΦ : ∀ z y, Φ (inducedTmul φ₁ z y) = inducedTmul φ (z * G) (eN y))
    (hG : ∀ x : M, G • x = 0) :
    ∃ (r : (Induced φ (restricted φ M) ⧸ LinearMap.range Φ) →ₗ[B] M)
      (f : M →ₗ[k] Induced φ (restricted φ M) ⧸ LinearMap.range Φ),
      (∀ x, r (f x) = φ 1 • x) ∧
      ∀ z w, φ w = z * φ 1 → φ 1 * z = z * φ 1 → ∀ x, f (z • x) = z • f x := by
  let r₀ : Induced φ (restricted φ M) →ₗ[B] M :=
    inducedLift φ (restricted φ M).subtype.toAddMonoidHom fun x y => coe_smul_restricted x y
  have hr₀ : ∀ z (y : restricted φ M), r₀ (inducedTmul φ z y) = z • (y : M) := fun z y =>
    inducedLift_inducedTmul _ _ _ z y
  have hrange : LinearMap.range Φ ≤ LinearMap.ker r₀ := by
    rintro _ ⟨x, rfl⟩
    induction x using induced_induction with
    | zero => simp
    | add x x' hx hx' => rw [map_add]; exact add_mem hx hx'
    | tmul w y => rw [LinearMap.mem_ker, hΦ, hr₀, mul_smul, hG, smul_zero]
  let f : M →ₗ[k] Induced φ (restricted φ M) ⧸ LinearMap.range Φ :=
    { toFun := fun x => Submodule.Quotient.mk (inducedTmul φ 1 (restrictedProj φ M x))
      map_add' := fun x x' => by rw [map_add, inducedTmul_add_right, Submodule.Quotient.mk_add]
      map_smul' := fun c x => by
        rw [map_smul, ← algebraMap_smul_inducedTmul, RingHom.id_apply, Submodule.Quotient.mk_smul] }
  refine ⟨(LinearMap.range Φ).liftQ r₀ hrange, f, fun x => ?_, fun z w hw hz x => ?_⟩
  · show r₀ (inducedTmul φ 1 (restrictedProj φ M x)) = _
    rw [hr₀, one_smul, coe_restrictedProj]
  · have hproj : restrictedProj φ M (z • x) = w • restrictedProj φ M x := Subtype.ext (by
      rw [coe_restrictedProj, coe_smul_restricted, coe_restrictedProj, ← mul_smul, ← mul_smul, hw,
        mul_assoc, map_one_mul_map_one, hz])
    show Submodule.Quotient.mk _ = z • Submodule.Quotient.mk _
    rw [hproj, ← inducedTmul_mul_map, one_mul, hw, inducedTmul_mul_map_one,
      ← Submodule.Quotient.mk_smul, smul_inducedTmul, mul_one]

end FloerLinks.Webster
