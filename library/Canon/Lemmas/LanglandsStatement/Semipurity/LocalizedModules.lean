import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CyclicLocalization
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Modules along a localisation of frames

A map of rings carrying a frame to a frame over a localisation of the functions has denominators
on both sides. So every finitely generated module has a localisation along it with the universal
property, which is projective if the module is, and localisation keeps surjections and exact
sequences.

## Main results

* `Semipurity.exists_mul_coeff_eq`: denominators on the right.
* `Semipurity.exists_moduleLocalization`: the localisation of a module.
* `Semipurity.exact_of_moduleLocalization`: exactness.
-/

universe u w

open MvPolynomial DifferentialFrame

noncomputable section

namespace Semipurity

variable {R R' D D' : Type u} [CommRing R] [CommRing R'] [Ring D] [Ring D'] {n : ℕ}
  {S : Submonoid R} [Algebra R R'] {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame R' D' n}
  {ψ : D →+* D'} (h : IsFrameLocalization S Φ Ψ ψ)

include h in
/-- Inverted functions are invertible operators. -/
theorem isUnit_coeff {s : R} (hs : s ∈ S) : IsUnit (Ψ.coeff (algebraMap R R' s)) :=
  haveI := h.isLocalization
  (IsLocalization.map_units R' ⟨s, hs⟩).map Ψ.coeff

include h in
/-- Multiplication by an inverted function is injective. -/
theorem coeff_smul_cancel {W : Type w} [AddCommGroup W] [Module D' W] {s : R} (hs : s ∈ S)
    {x y : W} (e : Ψ.coeff (algebraMap R R' s) • x = Ψ.coeff (algebraMap R R' s) • y) : x = y :=
  (isUnit_coeff h hs).smul_left_cancel.1 e

include h in
/-- Left denominators common to finitely many operators. -/
theorem exists_coeff_mul_eq_pi {ι : Type w} [Fintype ι] (b : ι → D') :
    ∃ s ∈ S, ∃ a : ι → D, ∀ i, Ψ.coeff (algebraMap R R' s) * b i = ψ (a i) := by
  classical
  choose t ht a ha using fun i => h.exists_coeff_mul_eq (b i)
  choose u hu using fun i => Finset.dvd_prod_of_mem t (Finset.mem_univ i)
  refine ⟨∏ i, t i, prod_mem fun i _ => ht i, fun i => Φ.coeff (u i) * a i, fun i => ?_⟩
  rw [hu i, mul_comm, map_mul, map_mul, mul_assoc, ha, ← h.map_coeff, ← map_mul]

include h in
/-- Right denominators. -/
theorem exists_mul_coeff_eq (b : D') :
    ∃ s ∈ S, ∃ a, b * Ψ.coeff (algebraMap R R' s) = ψ a := by
  have := h.isLocalization
  obtain ⟨q, rfl⟩ := Ψ.nf.surjective b
  induction q using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨⟨a, s, hs⟩, e⟩ := IsLocalization.surj S c
    exact ⟨s, hs, Φ.coeff a, by rw [Ψ.nf_C, ← map_mul, e, h.map_coeff]⟩
  | add p q hp hq =>
    obtain ⟨s, hs, a, ha⟩ := hp
    obtain ⟨t, ht, c, hc⟩ := hq
    refine ⟨s * t, mul_mem hs ht, a * Φ.coeff t + c * Φ.coeff s, ?_⟩
    rw [map_add, add_mul, map_add, map_mul ψ, map_mul ψ, ← ha, ← hc, h.map_coeff, h.map_coeff,
      mul_assoc, mul_assoc, ← map_mul Ψ.coeff, ← map_mul Ψ.coeff, ← map_mul (algebraMap R R'),
      ← map_mul (algebraMap R R'), mul_comm t s]
  | mul_X q i hq =>
    obtain ⟨s, hs, a, ha⟩ := hq
    refine ⟨s * s, mul_mem hs hs, a * (Φ.coeff s * Φ.op i + Φ.coeff (Φ.der i s + Φ.der i s)), ?_⟩
    have key : Φ.op i * Φ.coeff (s * s) =
        Φ.coeff s * (Φ.coeff s * Φ.op i + Φ.coeff (Φ.der i s + Φ.der i s)) := by
      rw [Φ.op_coeff, Derivation.leibniz, smul_eq_mul, ← mul_add s, map_mul, map_mul, mul_add,
        mul_assoc]
    rw [Ψ.nf_mul_X, mul_assoc, ← h.map_op, ← h.map_coeff, ← map_mul ψ, key, map_mul ψ,
      h.map_coeff, ← mul_assoc, ha, ← map_mul]

include h in
/-- Right denominators common to finitely many operators. -/
theorem exists_mul_coeff_eq_pi {ι : Type w} [Fintype ι] (b : ι → D') :
    ∃ s ∈ S, ∃ a : ι → D, ∀ i, b i * Ψ.coeff (algebraMap R R' s) = ψ (a i) := by
  classical
  choose t ht a ha using fun i => exists_mul_coeff_eq h (b i)
  choose u hu using fun i => Finset.dvd_prod_of_mem t (Finset.mem_univ i)
  refine ⟨∏ i, t i, prod_mem fun i _ => ht i, fun i => a i * Φ.coeff (u i), fun i => ?_⟩
  rw [hu i, map_mul, map_mul, ← mul_assoc, ha, ← h.map_coeff, ← map_mul]

include h in
/-- The kernel is killed by inverted functions from the left. -/
theorem exists_coeff_mul_eq_zero {a : D} (ha : ψ a = 0) : ∃ s ∈ S, Φ.coeff s * a = 0 := by
  classical
  have := h.isLocalization
  obtain ⟨p, rfl⟩ := Φ.nf.surjective a
  rw [h.map_nf] at ha
  have hp : MvPolynomial.map (algebraMap R R') p = 0 :=
    Ψ.nf.injective (ha.trans (map_zero _).symm)
  have hc : ∀ α, ∃ s : S, (s : R) * p.coeff α = 0 := fun α =>
    (IsLocalization.map_eq_zero_iff S R' _).1 (by rw [← coeff_map, hp, coeff_zero])
  choose s hs using hc
  refine ⟨∏ α ∈ p.support, (s α : R), prod_mem fun α _ => (s α).2, ?_⟩
  rw [← Φ.nf_C_mul, show C (∏ α ∈ p.support, (s α : R)) * p = 0 from
    MvPolynomial.ext _ _ fun α => ?_,
    map_zero]
  rw [coeff_C_mul, coeff_zero]
  by_cases hα : α ∈ p.support
  · obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem (fun β => (s β : R)) hα
    rw [hu, mul_right_comm, hs, zero_mul]
  · rw [MvPolynomial.notMem_support_iff.1 hα, mul_zero]

/-- An operator killed by a function from the left is killed by its powers from the right. -/
theorem mul_coeff_pow_eq_zero {s : R} : ∀ {d : ℕ} {a : D}, a ∈ Φ.orderLT d →
    Φ.coeff s * a = 0 → a * Φ.coeff (s ^ d) = 0
  | 0, a, ha, _ => by
    rw [Φ.orderLT_zero, AddSubgroup.mem_bot] at ha
    rw [ha, zero_mul]
  | d + 1, a, ha, hsa => by
    have hc := Φ.commutator_coeff_mem ha s
    rw [hsa, sub_zero] at hc
    rw [pow_succ', map_mul, ← mul_assoc]
    exact mul_coeff_pow_eq_zero hc (by rw [← mul_assoc, hsa, zero_mul])

include h in
/-- The kernel is killed by inverted functions from the right. -/
theorem exists_mul_coeff_eq_zero {a : D} (ha : ψ a = 0) : ∃ s ∈ S, a * Φ.coeff s = 0 := by
  obtain ⟨s, hs, hsa⟩ := exists_coeff_mul_eq_zero h ha
  obtain ⟨d, hd⟩ := Φ.exists_mem_orderLT a
  exact ⟨s ^ (d + 1), pow_mem hs _, mul_coeff_pow_eq_zero hd hsa⟩

variable {M₁ M₂ M₃ W₁ W₂ W₃ : Type w} [AddCommGroup M₁] [Module D M₁] [AddCommGroup M₂]
  [Module D M₂] [AddCommGroup M₃] [Module D M₃] [AddCommGroup W₁] [Module D' W₁] [AddCommGroup W₂]
  [Module D' W₂] [AddCommGroup W₃] [Module D' W₃]
  {ℓ₁ : M₁ →+ W₁} {ℓ₂ : M₂ →+ W₂} {ℓ₃ : M₃ →+ W₃}

/-- Linear maps out of a localisation are determined by their restriction. -/
theorem hom_ext_of_moduleLocalization (h₁ : IsModuleLocalization S Φ Ψ ψ ℓ₁) {F F' : W₁ →ₗ[D'] W₂}
    (e : ∀ m, F (ℓ₁ m) = F' (ℓ₁ m)) : F = F' := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨s, hs, m, hm⟩ := h₁.surj y
  refine coeff_smul_cancel h₁.toIsFrameLocalization hs ?_
  rw [← map_smul, ← map_smul, hm, e]

/-- Localisations of surjections are surjective. -/
theorem surjective_of_moduleLocalization (h₂ : IsModuleLocalization S Φ Ψ ψ ℓ₂)
    {f : M₁ →ₗ[D] M₂} {F : W₁ →ₗ[D'] W₂} (e : ∀ m, F (ℓ₁ m) = ℓ₂ (f m))
    (hf : Function.Surjective f) : Function.Surjective F := fun y => by
  obtain ⟨s, hs, m, hm⟩ := h₂.surj y
  obtain ⟨x, rfl⟩ := hf m
  obtain ⟨u, hu⟩ := isUnit_coeff h₂.toIsFrameLocalization hs
  refine ⟨(↑u⁻¹ : D') • ℓ₁ x, coeff_smul_cancel h₂.toIsFrameLocalization hs ?_⟩
  rw [hm, map_smul, e, smul_smul, ← hu, Units.mul_inv, one_smul]

/-- Localisations of exact sequences are exact. -/
theorem exact_of_moduleLocalization (h₁ : IsModuleLocalization S Φ Ψ ψ ℓ₁)
    (h₂ : IsModuleLocalization S Φ Ψ ψ ℓ₂) (h₃ : IsModuleLocalization S Φ Ψ ψ ℓ₃)
    {f : M₁ →ₗ[D] M₂} {g : M₂ →ₗ[D] M₃} {F : W₁ →ₗ[D'] W₂} {G : W₂ →ₗ[D'] W₃}
    (eF : ∀ m, F (ℓ₁ m) = ℓ₂ (f m)) (eG : ∀ m, G (ℓ₂ m) = ℓ₃ (g m))
    (hex : Function.Exact f g) : Function.Exact F G := by
  intro y
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨s, hs, m, hm⟩ := h₂.surj y
    have hg : ℓ₃ (g m) = 0 := by rw [← eG, ← hm, map_smul, hy, smul_zero]
    obtain ⟨t, ht, htm⟩ := h₃.exists_of_eq_zero _ hg
    obtain ⟨x, hx⟩ := (hex (Φ.coeff t • m)).1 (by rw [map_smul]; exact htm)
    obtain ⟨u, hu⟩ := isUnit_coeff h₂.toIsFrameLocalization (mul_mem ht hs)
    refine ⟨(↑u⁻¹ : D') • ℓ₁ x, coeff_smul_cancel h₂.toIsFrameLocalization (mul_mem ht hs) ?_⟩
    rw [map_smul, eF, hx, h₂.map_smul, h₂.map_coeff, ← hm, smul_smul, smul_smul, ← hu,
      Units.mul_inv, one_mul, ← mul_smul, hu, ← map_mul, ← map_mul]
  · rintro ⟨x, rfl⟩
    refine LinearMap.congr_fun (hom_ext_of_moduleLocalization (F := G.comp F) (F' := 0) h₁
      fun m => ?_) x
    rw [LinearMap.comp_apply, eF, eG, hex.apply_apply_eq_zero, map_zero, LinearMap.zero_apply]

include h in
/-- A finitely generated module has a localisation, through which semilinear maps factor, and it
is projective if the module is. -/
theorem exists_moduleLocalization (M : Type u) [AddCommGroup M] [Module D M] [Module.Finite D M] :
    ∃ (W : ModuleCat.{u} D') (ℓ : M →+ W), IsModuleLocalization S Φ Ψ ψ ℓ ∧
      (∀ (V : Type u) [AddCommGroup V] [Module D' V] (f : M →+ V),
        (∀ (P : D) m, f (P • m) = ψ P • f m) → ∃ F : W →ₗ[D'] V, ∀ m, F (ℓ m) = f m) ∧
      (Module.Projective D M → Module.Projective D' W) := by
  classical
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin' D M
  let ι : (Fin r → D) →+ (Fin r → D') :=
    AddMonoidHom.mk' (fun a i => ψ (a i)) fun a b => funext fun i => map_add ψ _ _
  have hι : ∀ (P : D) a, ι (P • a) = ψ P • ι a := fun P a => funext fun i => map_mul ψ _ _
  let K : Submodule D' (Fin r → D') := Submodule.span D' (ι '' (LinearMap.ker s : Set (Fin r → D)))
  have hwd : ∀ a b, s a = s b → K.mkQ (ι a) = K.mkQ (ι b) := fun a b e =>
    sub_eq_zero.1 (by
      rw [← map_sub, ← map_sub ι]
      exact (Submodule.Quotient.mk_eq_zero K).2
        (Submodule.subset_span ⟨a - b, by simp [e], rfl⟩))
  let σ := Function.surjInv hs
  have hσ : ∀ m, s (σ m) = m := Function.surjInv_eq hs
  let ℓ : M →+ ((Fin r → D') ⧸ K) := AddMonoidHom.mk' (fun m => K.mkQ (ι (σ m))) fun x y => by
    rw [← map_add, ← map_add ι]
    exact hwd _ _ (by rw [map_add, hσ, hσ, hσ])
  have hℓ : ∀ a, ℓ (s a) = K.mkQ (ι a) := fun a => hwd _ _ (hσ _)
  have hsmul : ∀ (P : D) m, ℓ (P • m) = ψ P • ℓ m := fun P m => by
    obtain ⟨a, rfl⟩ := hs m
    rw [← map_smul, hℓ, hℓ, hι, map_smul]
  have hK : ∀ y ∈ K, ∃ t ∈ S, ∃ a ∈ LinearMap.ker s,
      Ψ.coeff (algebraMap R R' t) • y = ι a := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨1, one_mem S, a, ha, by rw [map_one, map_one, one_smul]⟩
    | zero => exact ⟨1, one_mem S, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
    | add y z _ _ hy hz =>
      obtain ⟨t, ht, a, ha, e⟩ := hy
      obtain ⟨t', ht', a', ha', e'⟩ := hz
      refine ⟨t' * t, mul_mem ht' ht, Φ.coeff t' • a + Φ.coeff t • a',
        add_mem (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ ha'), ?_⟩
      rw [map_add, hι, hι, h.map_coeff, h.map_coeff, ← e, ← e', smul_smul, smul_smul, ← map_mul,
        ← map_mul, ← map_mul, ← map_mul, smul_add, mul_comm t t']
    | smul b y _ hy =>
      obtain ⟨t, ht, a, ha, e⟩ := hy
      obtain ⟨u, hu⟩ := isUnit_coeff h ht
      obtain ⟨t', ht', c, hc⟩ := h.exists_coeff_mul_eq (b * ↑u⁻¹)
      refine ⟨t', ht', c • a, Submodule.smul_mem _ _ ha, ?_⟩
      rw [hι, ← hc, ← e, smul_smul, smul_smul, ← hu, mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  refine ⟨ModuleCat.of D' ((Fin r → D') ⧸ K), ℓ, ⟨h, hsmul, fun y => ?_, fun m hm => ?_⟩,
    fun V _ _ f hf => ?_, fun hproj => ?_⟩
  · obtain ⟨b, rfl⟩ := K.mkQ_surjective y
    obtain ⟨t, ht, a, ha⟩ := exists_coeff_mul_eq_pi h b
    refine ⟨t, ht, s a, ?_⟩
    rw [hℓ, ← map_smul]
    exact congrArg K.mkQ (funext ha)
  · obtain ⟨a, rfl⟩ := hs m
    rw [hℓ] at hm
    obtain ⟨t, ht, c, hc, e⟩ := hK _ ((Submodule.Quotient.mk_eq_zero K).1 hm)
    have hz : ∀ i, ψ ((Φ.coeff t • a - c) i) = 0 := fun i => by
      have h1 : ι (Φ.coeff t • a - c) = 0 := by rw [map_sub, hι, h.map_coeff, e, sub_self]
      exact congrFun h1 i
    choose v hv hv' using fun i => exists_coeff_mul_eq_zero h (hz i)
    refine ⟨(∏ i, v i) * t, mul_mem (prod_mem fun i _ => hv i) ht, ?_⟩
    have h0 : Φ.coeff (∏ i, v i) • (Φ.coeff t • a - c) = 0 := funext fun i => by
      obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem v (Finset.mem_univ i)
      rw [Pi.smul_apply, smul_eq_mul, hu, mul_comm, map_mul, mul_assoc, hv', mul_zero,
        Pi.zero_apply]
    have h1 := congrArg s h0
    rwa [map_smul, map_sub, map_smul, LinearMap.mem_ker.1 hc, sub_zero, map_zero, smul_smul,
      ← map_mul] at h1
  · let F₀ : (Fin r → D') →ₗ[D'] V :=
      Fintype.linearCombination D' fun i => f (s (Pi.single i 1))
    have hF₀ : ∀ a, F₀ (ι a) = f (s a) := fun a => by
      conv_rhs => rw [pi_eq_sum_univ' a]
      rw [map_sum, map_sum, Fintype.linearCombination_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hf]
      rfl
    have hle : K ≤ LinearMap.ker F₀ := Submodule.span_le.2 fun y hy => by
      obtain ⟨a, ha, rfl⟩ := hy
      rw [SetLike.mem_coe, LinearMap.mem_ker, hF₀, LinearMap.mem_ker.1 ha, map_zero]
    refine ⟨K.liftQ F₀ hle, fun m => ?_⟩
    obtain ⟨a, rfl⟩ := hs m
    rw [hℓ]
    exact hF₀ a
  · obtain ⟨t, ht⟩ := Module.projective_lifting_property s LinearMap.id hs
    let T : Fin r → (Fin r → D') := fun i => ι (t (s (Pi.single i 1)))
    have hT : ∀ a, Fintype.linearCombination D' T (ι a) = ι (t (s a)) := fun a => by
      conv_rhs => rw [pi_eq_sum_univ' a]
      rw [map_sum, map_sum, map_sum, Fintype.linearCombination_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, hι]
      rfl
    have hle : K ≤ LinearMap.ker (Fintype.linearCombination D' T) :=
      Submodule.span_le.2 fun y hy => by
        obtain ⟨a, ha, rfl⟩ := hy
        rw [SetLike.mem_coe, LinearMap.mem_ker, hT, LinearMap.mem_ker.1 ha, map_zero, map_zero]
    refine Module.Projective.of_split (K.liftQ _ hle) K.mkQ (Submodule.linearMap_qext _ ?_)
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    have h1 : (Pi.single i 1 : Fin r → D') = ι (Pi.single i 1) := funext fun j => by
      by_cases hji : j = i
      · subst hji; simp [ι]
      · simp [ι, Pi.single_eq_of_ne hji]
    change K.mkQ (K.liftQ _ hle (K.mkQ (Pi.single i 1))) = K.mkQ (Pi.single i 1)
    rw [h1]
    refine (congrArg K.mkQ (hT _)).trans (hwd _ _ ?_)
    exact LinearMap.congr_fun ht _

end Semipurity
