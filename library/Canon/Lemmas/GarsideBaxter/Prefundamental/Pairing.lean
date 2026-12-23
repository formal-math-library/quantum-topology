/-
Invariant pairings of modules over the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.Borel.WeightSpaces
import Canon.Lemmas.GarsideBaxter.Loop.Tensor
import Canon.Lemmas.GarsideBaxter.QChar.LWeight
import Canon.Lemmas.GarsideBaxter.QChar.Triangular

/-!
# Invariant pairings

Let `P` be a pairing of two modules `V` and `W` over the Borel algebra that is invariant for
`Δ e = e ⊗ k + 1 ⊗ e`, `Δ k = k ⊗ k`. The modes `φ^+_{i,n}` act on it through the counit, which is
`δ_{n,0}`, and are triangular on weight spaces. So on a vector `v` of a weight with no weights of
`V` above it the eigen series of `v` and the series that `P v` sees on a vector `g` are inverse to
each other.

## Main statements

* `GarsideBaxter.Borel.counit_phi`: the counit of the Cartan modes.
* `GarsideBaxter.Prefundamental.mul_eq_one_of_pairing`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

namespace Borel

/-- The counit takes `φ^+_{i,n}` to `δ_{n,0}`. -/
theorem counit_phi (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
    {ε : borel C q →ₐ[ℂ] ℂ} (hε : ∀ i, ε (QuantumAffine.Borel.k C q 1 i) = 1) (i : I) (n : ℕ) :
    ε ⟨_, phi_mem_borel hC hind hq i n⟩ = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [if_pos rfl, ← hε i]
    exact congrArg ε (Subtype.ext (congrArg (toLoop C q) (phi_zero 1 i)))
  have hδ : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (not_isOfFinOrder_qPow hq i)
  set a : borel C q :=
    ⟨toLoop C q (x C q 1 i 0), xPlus_mem_borel hC hind hq i le_rfl⟩ with ha
  set b : borel C q :=
    ⟨toLoop C q (x C q (-1) i n), xMinus_mem_borel hC hind hq i (by exact_mod_cast hn)⟩ with hb
  have h : a * b - b * a =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
        (⟨_, phi_mem_borel hC hind hq i n⟩ : borel C q) := by
    refine Subtype.ext ?_
    simp only [ha, hb, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_smul]
    rw [map_x_commutator (π := toLoop C q) toLoop_cHalf, zero_add,
      phi_eq_zero i (s := -1) (n := (n : ℤ)) (by simpa using hn), map_zero, sub_zero]
  have h' := congrArg ε h
  rw [map_sub, map_mul, map_mul, mul_comm, sub_self, map_smul, smul_eq_mul, eq_comm,
    mul_eq_zero] at h'
  rw [if_neg hn.ne']
  exact h'.resolve_left (inv_ne_zero hδ)

end Borel

namespace Prefundamental

open Borel

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W]
  [Module (borel C q) W] [IsScalarTower ℂ (borel C q) W]

/-- A coproduct acts on the tensor product of two modules, factors swapped. -/
theorem exists_tensorHom {Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q}
    (hΔ : ∀ a, Δ (generatorMap C q a) = comulGen C q a) :
    ∃ ρ : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W),
      (∀ s j, ρ (QuantumAffine.Borel.k C q s j) = TensorProduct.map
        (Algebra.lsmul ℂ ℂ V (QuantumAffine.Borel.k C q s j))
        (Algebra.lsmul ℂ ℂ W (QuantumAffine.Borel.k C q s j))) ∧
      (∀ j, ρ (QuantumAffine.Borel.e C q j) =
        TensorProduct.map (Algebra.lsmul ℂ ℂ V (QuantumAffine.Borel.e C q j))
          (Algebra.lsmul ℂ ℂ W (QuantumAffine.Borel.k C q 1 j)) +
        TensorProduct.map 1 (Algebra.lsmul ℂ ℂ W (QuantumAffine.Borel.e C q j))) ∧
      ∀ p, ρ (eNought C q p) =
        TensorProduct.map (Algebra.lsmul ℂ ℂ V (eNought C q p))
          (Algebra.lsmul ℂ ℂ W (QuantumAffine.Borel.kZero C q 1)) +
        TensorProduct.map 1 (Algebra.lsmul ℂ ℂ W (eNought C q p)) := by
  let ρ : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W) :=
    ((Module.endTensorEndAlgHom.comp
      (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ V) (Algebra.lsmul ℂ ℂ W))).comp
        (Algebra.TensorProduct.comm ℂ (borel C q) (borel C q)).toAlgHom).comp Δ
  have hρ : ∀ y, ρ (generatorMap C q y) =
      Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := V) (N := W)
        (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ V) (Algebra.lsmul ℂ ℂ W)
          (Algebra.TensorProduct.comm ℂ (borel C q) (borel C q) (comulGen C q y))) := fun y => by
    simp [ρ, hΔ]
  exact ⟨ρ, fun s j => (hρ (.inl (s, j))).trans (TensorProduct.ext' fun x y => by
      simp [comulGen, Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul]),
    fun j => (hρ (.inr (.inl j))).trans (TensorProduct.ext' fun x y => by
      simp [comulGen, Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul,
        add_comm]),
    fun p => (hρ (.inr (.inr p))).trans (TensorProduct.ext' fun x y => by
      simp [comulGen, Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul,
        add_comm])⟩

/-- An algebra map acts on a functional through the counit if its generators do. -/
theorem comp_eq_smul_of_generators {X : Type*} [AddCommGroup X] [Module ℂ X]
    (ρ : borel C q →ₐ[ℂ] End ℂ X) (ε : borel C q →ₐ[ℂ] ℂ) (f : X →ₗ[ℂ] ℂ)
    (h : ∀ y, f ∘ₗ ρ (generatorMap C q y) = ε (generatorMap C q y) • f) (b : borel C q) :
    f ∘ₗ ρ b = ε b • f := by
  obtain ⟨u, rfl⟩ := generatorHom_surjective C q b
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    ext x
    simp [Algebra.algebraMap_eq_smul_one]
  | grade1 y =>
    rw [generatorHom, FreeAlgebra.lift_ι_apply]
    exact h y
  | mul y z hy hz =>
    rw [map_mul (generatorHom C q), map_mul ρ, map_mul ε, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, hy, LinearMap.smul_comp, hz, smul_smul]
  | add y z hy hz =>
    rw [map_add (generatorHom C q), map_add ρ, map_add ε, LinearMap.comp_add, hy, hz, add_smul]

/-- **The series of an invariant pairing are inverse to each other.** -/
theorem mul_eq_one_of_pairing (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q}
    (hΔ : ∀ a, Δ (generatorMap C q a) = comulGen C q a) (P : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (hk : ∀ s i x g, P (QuantumAffine.Borel.k C q s i • x) (QuantumAffine.Borel.k C q s i • g) =
      P x g)
    (he : ∀ i x g, P (QuantumAffine.Borel.e C q i • x) (QuantumAffine.Borel.k C q 1 i • g) +
      P x (QuantumAffine.Borel.e C q i • g) = 0)
    (he0 : ∀ p x g, P (eNought C q p • x) (QuantumAffine.Borel.kZero C q 1 • g) +
      P x (eNought C q p • g) = 0)
    {a : I → ℂˣ} {v : V} (hv : v ∈ QuantumAffine.Borel.weightSpace C q V a)
    (hbelow : ∀ b, QuantumAffine.Borel.weightSpace C q V b ≠ ⊥ → Below C q b a)
    {g : W} (hvg : P v g = 1) (i : I) {c d : PowerSeries ℂ}
    (hc : ∀ n, phiPlus C q V i n v = PowerSeries.coeff n c • v)
    (hd : ∀ n, P v (phiPlus C q W i n g) = PowerSeries.coeff n d) : c * d = 1 := by
  classical
  obtain ⟨ε, hε⟩ := exists_counit (C := C) (q := q)
  obtain ⟨H, hH⟩ := QChar.exists_weightHeight (C := C) (q := q) hC hq
  obtain ⟨ρ, hρk, hρe, hρ0⟩ := exists_tensorHom (V := V) (W := W) hΔ
  set ev : V ⊗[ℂ] W →ₗ[ℂ] ℂ := TensorProduct.lift P
  have hev : ∀ b, ev ∘ₗ ρ b = ε b • ev := comp_eq_smul_of_generators ρ ε ev fun y => by
    rw [hε y]
    refine TensorProduct.ext' fun x z => ?_
    rcases y with ⟨s, j⟩ | j | p
    · simpa [generatorMap, hρk, ev] using hk s j x z
    · simpa [generatorMap, hρe, ev] using he j x z
    · simpa [generatorMap, hρ0, ev] using he0 p x z
  refine PowerSeries.ext fun n => ?_
  have hφ := phi_mem_borel hC hind hq i n
  have hz : v ⊗ₜ[ℂ] g ∈ LinearMap.range (TensorProduct.map
      (QuantumAffine.Borel.weightSpace C q V a).subtype LinearMap.id) := ⟨⟨v, hv⟩ ⊗ₜ g, rfl⟩
  have htri := QChar.exists_triangular_phi hC hind hq hH ρ hρk hρe
    (fun l j hp => hρ0 ⟨(l, j), hp⟩) i n hφ a hz
  have hbot : ⨆ b ∈ {b : I → ℂˣ | H a < H b}, LinearMap.range
      (TensorProduct.map (QuantumAffine.Borel.weightSpace C q V b).subtype
        (LinearMap.id : W →ₗ[ℂ] W)) = ⊥ := by
    refine iSup₂_eq_bot.2 fun b (hb : H a < H b) => ?_
    have h0 : QuantumAffine.Borel.weightSpace C q V b = ⊥ := by
      by_contra hne
      obtain ⟨m, rfl⟩ := hbelow b hne
      rw [hH] at hb
      exact hb.not_ge (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => by positivity))
    refine LinearMap.range_eq_bot.2 (TensorProduct.ext' fun x y => ?_)
    have hx : (x : V) = 0 := (Submodule.eq_bot_iff _).1 h0 x x.2
    simp [hx]
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at htri
  have h := LinearMap.congr_fun (hev ⟨_, hφ⟩) (v ⊗ₜ g)
  rw [LinearMap.comp_apply, htri, counit_phi hC hind hq (fun j => hε (.inl (1, j))) i n,
    LinearMap.smul_apply, smul_eq_mul, show ev (v ⊗ₜ g) = 1 by simpa [ev] using hvg, mul_one] at h
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simpa [ev, hc, hd, hvg] using h

end Prefundamental

end GarsideBaxter
