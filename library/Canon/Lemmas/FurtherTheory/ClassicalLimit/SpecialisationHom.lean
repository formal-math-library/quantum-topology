/-
The homomorphism from the form over the local ring at `q = 1` to the enveloping algebra.
-/
import Canon.Lemmas.QuantumGroup.OfUq.FieldChange
import Canon.Lemmas.QuantumGroup.OfUq.Injective
import Canon.Lemmas.FurtherTheory.ClassicalLimit.ClassicalForm
import Canon.Lemmas.QuantumGroup.SymmetricPair.HadicLimit
import Canon.Lemmas.QuantumGroup.UhIntegral.Transcendental

/-!
# The homomorphism `U_A → U(𝔤)` at `q = 1`

For a Cartan datum of finite type the comparison map `U → Frac ℂ⟦h⟧ ⊗ U_h(𝔤)` carries `U_A` into
`U_h(𝔤)`, which has no `h`-torsion.  Composed with the classical limit of `U_h(𝔤)` it gives a
homomorphism of rings `U_A → U(𝔤)` that evaluates the scalars at `1` and has the expected values
on the generators.

* `FurtherTheory.ClassicalLimit.Uq.exists_classicalHom`
-/

noncomputable section

open PowerSeries TensorProduct

namespace FurtherTheory.ClassicalLimit

open QuantumGroup

open RootDatum (rootLattice)

namespace UhB

open QuantumGroup.UhB

/-- The embedding of `ℂ(q)` in the field of fractions of `ℂ⟦h⟧` with `q ↦ e^h`. -/
theorem exists_fieldHom_exp :
    ∃ σ : RatFunc ℂ →+* FractionRing ℂ⟦X⟧,
      σ RatFunc.X = algebraMap ℂ⟦X⟧ _ (q ℂ 1 : ℂ⟦X⟧) ∧
      ∀ a : classicalRing, ∃ s : ℂ⟦X⟧,
        σ a = algebraMap ℂ⟦X⟧ _ s ∧ constantCoeff s = classicalEval a := by
  obtain ⟨g, hg⟩ : ∃ g : Polynomial ℂ →+* ℂ⟦X⟧,
      g = (Polynomial.aeval (q ℂ 1 : ℂ⟦X⟧)).toRingHom := ⟨_, rfl⟩
  have hginj : Function.Injective g := by
    rw [hg]
    exact transcendental_iff_injective.mp (PowerSeries.transcendental_of_coeff_one_ne_zero _
      (by rw [q_coeff_one, map_one]; exact one_ne_zero))
  obtain ⟨f, hf⟩ : ∃ f : Polynomial ℂ →+* FractionRing ℂ⟦X⟧,
      f = (algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧)).comp g := ⟨_, rfl⟩
  have hfinj : Function.Injective f := by
    rw [hf, RingHom.coe_comp]
    exact (IsFractionRing.injective ℂ⟦X⟧ (FractionRing ℂ⟦X⟧)).comp hginj
  obtain ⟨σ, hσ⟩ : ∃ σ : RatFunc ℂ →+* FractionRing ℂ⟦X⟧, σ = RatFunc.liftRingHom f
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hfinj) := ⟨_, rfl⟩
  have hdiv : ∀ p r, σ (algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) r) = f p / f r := fun p r => by
    rw [hσ, RatFunc.liftRingHom_apply_div]
  have hgc : ∀ p, constantCoeff (g p) = p.eval 1 := fun p => by
    rw [hg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def,
      Polynomial.hom_eval₂, constantCoeff_q,
      show constantCoeff.comp (algebraMap ℂ ℂ⟦X⟧) = RingHom.id ℂ from
        RingHom.ext fun c => by simp]
    exact Polynomial.eval₂_id
  refine ⟨σ, ?_, fun a => ?_⟩
  · rw [← RatFunc.algebraMap_X, ← div_one (algebraMap (Polynomial ℂ) (RatFunc ℂ) _),
      ← map_one (algebraMap (Polynomial ℂ) (RatFunc ℂ)), hdiv, map_one, div_one, hf, hg]
    simp
  · have hden : (a : RatFunc ℂ).denom.eval 1 ≠ 0 := mem_classicalRing.mp a.2
    have hu : IsUnit (g (a : RatFunc ℂ).denom) := isUnit_iff_constantCoeff.mpr (by
      rw [hgc]; exact hden.isUnit)
    obtain ⟨u, hu'⟩ := hu
    refine ⟨g (a : RatFunc ℂ).num * ((u⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧), ?_, ?_⟩
    · conv_lhs => rw [← RatFunc.num_div_denom (a : RatFunc ℂ), hdiv, hf, RingHom.comp_apply,
        RingHom.comp_apply, ← hu']
      rw [map_mul, map_units_inv, div_eq_mul_inv]
    · have h1 : constantCoeff ((u⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = ((a : RatFunc ℂ).denom.eval 1)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← hgc, ← hu', ← map_mul, Units.inv_mul, map_one]
      rw [map_mul, hgc, h1, ← div_eq_mul_inv]
      change _ = (a : RatFunc ℂ).eval (RingHom.id ℂ) 1
      rw [RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id]

end UhB

namespace Uq

open QuantumGroup.Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The homomorphism `U_A → U(𝔤)` at `q = 1`.**  For a Cartan datum of finite type there is a
homomorphism of rings from `U_A` to `U(𝔤)` that evaluates the scalars at `1` and sends `E_i`,
`F_i` and `(K_i - 1) / (q_i - 1)` to `e_i`, `f_i` and `h_i`. -/
theorem exists_classicalHom (hC : C.IsFiniteType) :
    ∃ sp : classicalForm C →+* C.Enveloping,
      (∀ a : classicalRing,
        sp (algebraMap _ (classicalForm C) a) = algebraMap ℂ C.Enveloping (classicalEval a)) ∧
      (∀ i, sp ⟨_, E_mem_classicalForm i⟩ = CartanDatum.Enveloping.e C i) ∧
      (∀ i, sp ⟨_, F_mem_classicalForm i⟩ = CartanDatum.Enveloping.f C i) ∧
      ∀ i, sp ⟨_, smul_K_single_sub_one_mem_classicalForm i⟩ =
        CartanDatum.Enveloping.h C i := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have ht : constantCoeff (1 : ℂ⟦X⟧) ≠ 0 := by rw [map_one]; exact one_ne_zero
  obtain ⟨σ, hσX, hσA⟩ := UhB.exists_fieldHom_exp
  have hq : Units.map (σ : RatFunc ℂ →* FractionRing ℂ⟦X⟧) (genericParameter ℂ) =
      UhB.qFrac ℂ 1 := by
    ext
    exact hσX.trans rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Uq (RatFunc ℂ) (genericParameter ℂ) (rootLattice C) →+* _,
      Φ = (UhB.ofUq ℂ C 1 ht).toRingHom.comp
        (fieldChange σ (genericParameter ℂ) (UhB.qFrac ℂ 1) (rootLattice C) hq) := ⟨_, rfl⟩
  have hΦs : ∀ c x, Φ (c • x) = σ c • Φ x := fun c x => by
    rw [hΦ]; exact UhB.ofUq_comp_fieldChange_smul hq ht c x
  obtain ⟨π, hπE, hπF, hπH, hπs⟩ := UhB.exists_classicalLimitHom C
  obtain ⟨M, hM⟩ : ∃ M : UhB ℂ C 1 →ₐ[ℂ⟦X⟧] FractionRing ℂ⟦X⟧ ⊗[ℂ⟦X⟧] UhB ℂ C 1,
      M = Hadic.fracMk ℂ (UhB ℂ C 1) := ⟨_, rfl⟩
  have hMinj : Function.Injective M := by
    rw [hM]
    exact (UhB.isTopologicalBasis_pbwFamily_of_constantCoeff_ne_zero ℂ C 1 hC ht w hw
      ).fracMk_injective
  have hMs : ∀ (s : ℂ⟦X⟧) u, algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧) s • M u = M (s • u) :=
    fun s u => by rw [map_smul, algebraMap_smul]
  have hE : ∀ i, Φ (E _ (genericParameter ℂ) (rootLattice C) i) = M (UhB.E ℂ C 1 i) := fun i => by
    rw [hΦ, hM]; exact UhB.ofUq_comp_fieldChange_E hq ht i
  have hF : ∀ i, Φ (F _ (genericParameter ℂ) (rootLattice C) i) = M (UhB.F ℂ C 1 i) := fun i => by
    rw [hΦ, hM]; exact UhB.ofUq_comp_fieldChange_F hq ht i
  have hK : ∀ i, Φ (K _ (genericParameter ℂ) (rootLattice C) (Finsupp.single i 1)) =
      M (UhB.K ℂ C 1 i : UhB ℂ C 1) := fun i => by
    rw [hΦ, hM]; exact UhB.ofUq_comp_fieldChange_K_single hq ht i
  have hK' : ∀ i, Φ (K _ (genericParameter ℂ) (rootLattice C) (Finsupp.single i (-1))) =
      M (((UhB.K ℂ C 1 i)⁻¹ : (UhB ℂ C 1)ˣ) : UhB ℂ C 1) := fun i => by
    rw [hΦ, hM]; exact UhB.ofUq_comp_fieldChange_K_single_neg hq ht i
  choose y hy hy' using hπH
  have hH : ∀ i, Φ (((RatFunc.X : RatFunc ℂ) ^ C.d i - 1)⁻¹ •
      (K _ (genericParameter ℂ) (rootLattice C) (Finsupp.single i 1) - 1)) = M (y i) := fun i => by
    have h1 : σ ((RatFunc.X : RatFunc ℂ) ^ C.d i - 1) = algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧)
        (((UhB.q ℂ 1 ^ C.d i : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) - 1) := by
      rw [map_sub, map_pow, map_one, hσX, map_sub, Units.val_pow_eq_pow_val, map_pow, map_one]
    rw [hΦs, map_sub, hK, map_one, ← map_one M, ← map_sub, hy, ← hMs, smul_smul, map_inv₀, ← h1,
      inv_mul_cancel₀ ((map_ne_zero σ).mpr (X_pow_sub_one_ne_zero (C.d_pos i).ne')), one_smul]
  have key : ∀ x : classicalForm C, ∃ u, Φ x = M u := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl | rfl | rfl | rfl | rfl⟩
      exacts [⟨_, hE i⟩, ⟨_, hF i⟩, ⟨_, hK i⟩, ⟨_, hK' i⟩, ⟨_, hH i⟩]
    | algebraMap a =>
      obtain ⟨s, hs, -⟩ := hσA a
      refine ⟨s • 1, ?_⟩
      show Φ (algebraMap _ _ a) = _
      rw [Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul (RatFunc ℂ) a, hΦs,
        map_one, ← hMs, map_one]
      exact congrArg (· • _) hs
    | add x x' _ _ hx hx' =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hx'
      exact ⟨u + v, by simp only at hu hv ⊢; rw [map_add, hu, hv, map_add]⟩
    | mul x x' _ _ hx hx' =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hx'
      exact ⟨u * v, by simp only at hu hv ⊢; rw [map_mul, hu, hv, map_mul]⟩
  choose L hL using key
  obtain ⟨Lhom, hLhom⟩ : ∃ Lhom : classicalForm C →+* UhB ℂ C 1, ∀ x, Lhom x = L x :=
    ⟨{ toFun := L
       map_one' := hMinj (by rw [← hL]; simp)
       map_mul' := fun x x' => hMinj (by rw [map_mul, ← hL, ← hL, ← hL]; simp)
       map_zero' := hMinj (by rw [← hL]; simp)
       map_add' := fun x x' => hMinj (by rw [map_add, ← hL, ← hL, ← hL]; simp) }, fun _ => rfl⟩
  have hval : ∀ {x : classicalForm C} {u : UhB ℂ C 1}, Φ x = M u → Lhom x = u :=
    fun {x u} h => by rw [hLhom]; exact hMinj ((hL x).symm.trans h)
  refine ⟨π.comp Lhom, fun a => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨s, hs, hs0⟩ := hσA a
    rw [RingHom.comp_apply, hval (u := s • 1) (by
      show Φ (algebraMap _ _ a) = _
      rw [Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul (RatFunc ℂ) a, hΦs,
        map_one, ← hMs, map_one]
      exact congrArg (· • _) hs),
      hπs, map_one, hs0, ← Algebra.algebraMap_eq_smul_one]
  · rw [RingHom.comp_apply, hval (hE i), hπE]
  · rw [RingHom.comp_apply, hval (hF i), hπF]
  · rw [RingHom.comp_apply, hval (hH i), hy']

end Uq

end FurtherTheory.ClassicalLimit
