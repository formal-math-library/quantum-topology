/-
The specialisation of the De Concini–Procesi form of the simply connected quantum group.
-/
import Canon.Lemmas.FurtherNotions.DeConciniProcesi.FormReduction
import Canon.Lemmas.FurtherNotions.DeConciniProcesi.WeightBraid
import Canon.Lemmas.QuantumGroup.RootPowerKernel
import Canon.Lemmas.RootSystem.SemisimpleCoprime

/-!
# The specialisation of the De Concini–Procesi form

The form of De Concini and Procesi of the simply connected quantum group is the smallest subalgebra
over `k[q, q⁻¹]` that contains the `K_λ` and the scaled generators `(q_i - q_i⁻¹) E_i` and
`(q_i - q_i⁻¹) F_i` and that the braid group preserves. If the order of `ζ ^ 2` exceeds every `d_i`,
its specialisation at `q = ζ` is the same algebra as that of the form that the `E_i`, `F_i` and
`K_λ` generate.

## Main definitions

* `FurtherNotions.DeConciniProcesi.form k hC`: the form of De Concini and Procesi.

## Main results

* `FurtherNotions.DeConciniProcesi.exists_specialization`: its specialisation.
-/

noncomputable section

namespace FurtherNotions.DeConciniProcesi

open QuantumGroup hiding evalAt
open QuantumGroup.Uq FormReduction
open QuantumGroup.Uq.deConciniKacSpecialization (evalAt zpow_mem evalAt_zpow)

universe u v

section Scalars

variable {I : Type u} (C : CartanDatum I) (k : Type v) [Field k] (ζ : kˣ)

/-- The scalar `q_i - q_i⁻¹`, a Laurent polynomial. -/
def gap (i : I) : laurentSubalgebra k k :=
  ⟨_, zpow_mem k (C.d i)⟩ - ⟨_, zpow_mem k (-(C.d i : ℤ))⟩

/-- The value of `q_i - q_i⁻¹` at `ζ`. -/
theorem evalAt_gap (i : I) :
    evalAt k ζ (gap C k i) = ((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k) := by
  rw [gap, map_sub, evalAt_zpow, evalAt_zpow, zpow_neg, zpow_natCast]

/-- The Laurent polynomial `q - ζ`. -/
def parameterSub : laurentSubalgebra k k :=
  ⟨_, zpow_mem k 1⟩ - algebraMap k _ (ζ : k)

/-- The Laurent polynomial `q - ζ` vanishes at `ζ`. -/
theorem evalAt_parameterSub : evalAt k ζ (parameterSub k ζ) = 0 := by
  rw [parameterSub, map_sub, evalAt_zpow, AlgHom.commutes, zpow_one]
  exact sub_self _

/-- A Laurent polynomial differs from its value at `ζ` by a multiple of `q - ζ`. -/
theorem exists_eq_add_parameterSub_mul (a : laurentSubalgebra k k) :
    ∃ b, a = algebraMap k _ (evalAt k ζ a) + parameterSub k ζ * b := by
  let x : laurentSubalgebra k k := ⟨_, zpow_mem k 1⟩
  let y : laurentSubalgebra k k := ⟨_, zpow_mem k (-1)⟩
  have hx : evalAt k ζ x = (ζ : k) := by rw [evalAt_zpow, zpow_one]
  have hy : evalAt k ζ y = ((ζ⁻¹ : kˣ) : k) := by rw [evalAt_zpow, zpow_neg_one]
  have hxy : x * y = 1 := Subtype.ext (by
    show ((genericParameter k ^ (1 : ℤ) : (RatFunc k)ˣ) : RatFunc k) *
      ((genericParameter k ^ (-1 : ℤ) : (RatFunc k)ˣ) : RatFunc k) = 1
    rw [← Units.val_mul, ← zpow_add]
    rfl)
  have ht : parameterSub k ζ = x - algebraMap k _ (ζ : k) := rfl
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · have e : (⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : laurentSubalgebra k k) = x :=
        Subtype.ext (congrArg Units.val (zpow_one (genericParameter k)).symm)
      exact ⟨1, by rw [e, hx, ht]; ring⟩
    · have e : (⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ :
          laurentSubalgebra k k) = y :=
        Subtype.ext (congrArg Units.val (zpow_neg_one (genericParameter k)).symm)
      refine ⟨-(y * algebraMap k _ ((ζ⁻¹ : kˣ) : k)), ?_⟩
      have h : algebraMap k (laurentSubalgebra k k) (ζ : k) *
          algebraMap k _ ((ζ⁻¹ : kˣ) : k) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [e, hy, ht]
      linear_combination algebraMap k (laurentSubalgebra k k) ((ζ⁻¹ : kˣ) : k) * hxy - y * h
  | algebraMap r =>
    exact ⟨0, by
      rw [mul_zero, add_zero]
      exact congrArg (algebraMap k _) (AlgHom.commutes (evalAt k ζ) r).symm⟩
  | add a b ha hb iha ihb =>
    obtain ⟨c, hc⟩ := iha
    obtain ⟨d, hd⟩ := ihb
    have e : (⟨a + b, _⟩ : laurentSubalgebra k k) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    refine ⟨c + d, ?_⟩
    rw [e, map_add, map_add]
    linear_combination hc + hd
  | mul a b ha hb iha ihb =>
    obtain ⟨c, hc⟩ := iha
    obtain ⟨d, hd⟩ := ihb
    have e : (⟨a * b, _⟩ : laurentSubalgebra k k) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    refine ⟨c * ⟨b, hb⟩ + algebraMap k _ (evalAt k ζ ⟨a, ha⟩) * d, ?_⟩
    rw [e, map_mul, map_mul]
    linear_combination (⟨b, hb⟩ : laurentSubalgebra k k) * hc +
      algebraMap k _ (evalAt k ζ ⟨a, ha⟩) * hd

end Scalars

/-- The conditions on the value `ζ` for the braid operators hold if the order of `ζ ^ 2` exceeds
every `d_i`. -/
theorem isGoodValue {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k] {ζ : kˣ}
    (hC : C.IsFiniteType) (hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1) : IsGoodValue C ζ where
  sub_inv_ne_zero i h := by
    refine hζ i (C.d i) (C.d_pos i) le_rfl ?_
    rw [two_mul, pow_add]
    exact mul_eq_one_iff_eq_inv.mpr (Units.ext (sub_eq_zero.mp h))
  qFactorial_ne_zero i j hij m hm := by
    refine qFactorial_ne_zero_of_lt (ζ ^ C.d i) (p := (-C.cartan i j).toNat + 1)
      (fun s hs hs' => ?_) (Nat.lt_succ_of_le hm)
    have h4 := hC.cartan_mul_cartan_lt_four hij
    have h1 := C.cartan_nonpos i j hij
    have h2 := C.cartan_nonpos j i hij.symm
    have h3 := C.symm i j
    rw [← pow_mul, mul_left_comm]
    have hne : C.cartan i j ≠ 0 := fun h0 => by omega
    have hne' : C.cartan j i ≠ 0 := fun h0 => hne ((C.cartan_eq_zero_iff j i).1 h0)
    by_cases h : C.cartan i j = -1
    · have : s = 1 := by omega
      rw [this, mul_one]
      exact hζ i _ (C.d_pos i) le_rfl
    · have h5 : C.cartan j i = -1 := by
        by_contra h6
        have h7 : C.cartan i j ≤ -2 := by omega
        have h8 : C.cartan j i ≤ -2 := by omega
        nlinarith
      refine hζ j _ (Nat.mul_pos (C.d_pos i) hs) ?_
      have h6 : (C.d i : ℤ) * s ≤ C.d i * -C.cartan i j :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      rw [h5] at h3
      have h7 : (C.d i : ℤ) * s ≤ C.d j := by linarith
      exact_mod_cast h7

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} (k : Type v) [Field k]

/-- **The form of De Concini and Procesi** of the simply connected quantum group: the smallest
subalgebra over `k[q, q⁻¹]` that contains the elements `(q_i - q_i⁻¹) E_i`, `(q_i - q_i⁻¹) F_i` and
`K_λ` and that the braid automorphisms map onto itself. -/
def form (hC : C.IsFiniteType) :
    Subalgebra (laurentSubalgebra k k) (Uq (RatFunc k) (genericParameter k) C.weightDatum) :=
  sInf {S | (∀ i, gap C k i • Uq.E _ _ _ i ∈ S ∧ gap C k i • Uq.F _ _ _ i ∈ S) ∧
    (∀ x, Uq.K _ _ _ x ∈ S) ∧
    ∀ i x, WeightBraid.braid hC genericParameter_not_root i x ∈ S ↔ x ∈ S}

variable {k} {ζ : kˣ}

omit [Fintype I] [DecidableEq I] in
/-- The image in the quantum group of the weight lattice of an element of the form over the
functions regular at `ζ` has a multiple in the form over the Laurent polynomials. -/
theorem ofRootLattice_mem_near {x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hx : x ∈ dckForm (regularAt k (ζ : k)) (genericParameter k) C) :
    ofRootLattice (genericParameter k) C.weightDatum x ∈
      near (evalAt k ζ) (deConciniKacForm k k C.weightDatum) := by
  obtain ⟨p, hp, hpx⟩ := exists_smul_mem_formBase hx
  let y : laurentSubalgebra k k := ⟨_, zpow_mem k 1⟩
  have hy : ((Polynomial.aeval y p : laurentSubalgebra k k) : RatFunc k) =
      algebraMap _ (RatFunc k) p := by
    have h1 : ((genericParameter k ^ (1 : ℤ) : (RatFunc k)ˣ) : RatFunc k) = RatFunc.X :=
      congrArg Units.val (zpow_one (genericParameter k))
    rw [← RatFunc.aeval_X_left_eq_algebraMap, ← h1]
    exact (Polynomial.aeval_algHom_apply (laurentSubalgebra k k).val y p).symm
  refine ⟨Polynomial.aeval y p, ?_, ?_⟩
  · rw [← Polynomial.aeval_algHom_apply, evalAt_zpow, zpow_one, Polynomial.coe_aeval_eq_eval]
    exact hp
  · have h := ofRootLattice_mem_formBase C.weightDatum hpx
    rw [map_smul, ← hy] at h
    exact h

omit [Fintype I] [DecidableEq I] in
/-- A map of the quantum group of the weight lattice that permutes the `K_λ` and sends the other
generators into the form over the functions regular at `ζ` preserves the elements near the form. -/
theorem map_mem_near_of_generators
    {φ : Uq (RatFunc k) (genericParameter k) C.weightDatum →ₐ[RatFunc k]
      Uq (RatFunc k) (genericParameter k) C.weightDatum}
    {T : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) →
      Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hφ : ∀ x, φ (ofRootLattice _ _ x) = ofRootLattice _ _ (T x))
    (hT : ∀ x ∈ dckForm (regularAt k (ζ : k)) (genericParameter k) C,
      T x ∈ dckForm (regularAt k (ζ : k)) (genericParameter k) C)
    (hK : ∀ x, ∃ y, φ (Uq.K _ _ _ x) = Uq.K _ _ _ y)
    {x : Uq (RatFunc k) (genericParameter k) C.weightDatum}
    (hx : x ∈ near (evalAt k ζ) (deConciniKacForm k k C.weightDatum)) :
    φ x ∈ near (evalAt k ζ) (deConciniKacForm k k C.weightDatum) := by
  refine map_mem_near (φ.restrictScalars (laurentSubalgebra k k)) (fun y hy => ?_) hx
  have h : deConciniKacForm k k C.weightDatum ≤
      (near (evalAt k ζ) (deConciniKacForm k k C.weightDatum)).comap
        (φ.restrictScalars (laurentSubalgebra k k)) := by
    refine Algebra.adjoin_le ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨z, rfl⟩)
    · have := ofRootLattice_mem_near (hT _ (E_mem_dckForm i))
      rwa [← hφ, ofRootLattice_E] at this
    · have := ofRootLattice_mem_near (hT _ (F_mem_dckForm i))
      rwa [← hφ, ofRootLattice_F] at this
    · obtain ⟨y, hy⟩ := hK z
      have := le_near (evalAt k ζ) _ (K_mem_deConciniKacFormBase k C.weightDatum y)
      rwa [← hy] at this
  exact h hy

variable (hC : C.IsFiniteType)

/-- The scaled generators and the `K_λ` lie in the form of De Concini and Procesi. -/
theorem generators_mem_form :
    (∀ i, gap C k i • Uq.E _ _ _ i ∈ form k hC ∧ gap C k i • Uq.F _ _ _ i ∈ form k hC) ∧
      ∀ x, Uq.K _ _ _ x ∈ form k hC :=
  ⟨fun i => ⟨Algebra.mem_sInf.mpr fun _ hS => (hS.1 i).1,
    Algebra.mem_sInf.mpr fun _ hS => (hS.1 i).2⟩,
    fun x => Algebra.mem_sInf.mpr fun _ hS => hS.2.1 x⟩

/-- At a good value the form of De Concini and Procesi lies near that of De Concini and Kac. -/
theorem form_le (hg : IsGoodValue C ζ) :
    form k hC ≤ near (evalAt k ζ) (deConciniKacForm k k C.weightDatum) := by
  have hS := isFormRing_regularAt hg
  have hle := le_near (evalAt k ζ) (deConciniKacForm k k C.weightDatum)
  refine sInf_le ⟨fun i => ⟨?_, ?_⟩, fun x => ?_, fun i x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact Subalgebra.smul_mem _ (hle (E_mem_deConciniKacFormBase k C.weightDatum i)) _
  · exact Subalgebra.smul_mem _ (hle (F_mem_deConciniKacFormBase k C.weightDatum i)) _
  · exact hle (K_mem_deConciniKacFormBase k C.weightDatum x)
  · have h := map_mem_near_of_generators
      (φ := (WeightBraid.braid hC genericParameter_not_root i).symm.toAlgHom)
      (WeightBraid.braid_symm_ofRootLattice hC genericParameter_not_root i)
      (fun _ => braid_symm_mem_dckForm hS hC genericParameter_not_root i)
      (fun x => ⟨_, WeightBraid.braid_symm_K hC genericParameter_not_root i x⟩) hx
    have e := (WeightBraid.braid hC (genericParameter_not_root (k := k)) i).symm_apply_apply x
    exact e ▸ h
  · exact map_mem_near_of_generators
      (φ := (WeightBraid.braid hC genericParameter_not_root i).toAlgHom)
      (WeightBraid.braid_ofRootLattice hC genericParameter_not_root i)
      (fun _ => braid_mem_dckForm hS hC genericParameter_not_root i)
      (fun x => ⟨_, WeightBraid.braid_K hC genericParameter_not_root i x⟩) hx

/-- At a good value the form of De Concini and Kac lies near that of De Concini and Procesi. -/
theorem le_form (hg : IsGoodValue C ζ) :
    deConciniKacForm k k C.weightDatum ≤ near (evalAt k ζ) (form k hC) := by
  have hgap : ∀ i, evalAt k ζ (gap C k i) ≠ 0 := fun i => by
    rw [evalAt_gap]
    exact hg.sub_inv_ne_zero i
  refine Algebra.adjoin_le ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩)
  · exact ⟨_, hgap i, ((generators_mem_form hC).1 i).1⟩
  · exact ⟨_, hgap i, ((generators_mem_form hC).1 i).2⟩
  · exact le_near _ _ ((generators_mem_form hC).2 x)

/-- **The specialisation of the De Concini–Procesi form.** If the order of `ζ ^ 2` exceeds every
`d_i`, the quotient of the form of De Concini and Procesi by `q - ζ` is the algebra `U_ζ`: a
surjective map with kernel the multiples of `q - ζ` sends `(q_i - q_i⁻¹) E_i` to
`(ζ_i - ζ_i⁻¹) E_i`, `(q_i - q_i⁻¹) F_i` to `(ζ_i - ζ_i⁻¹) F_i` and `K_λ` to `K_λ`. -/
theorem exists_specialization (hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1) :
    ∃ π : form k hC →ₐ[k] simplyConnectedSpecialization k C ζ hζ, Function.Surjective π ∧
      (∀ x, π x = 0 ↔ ∃ y, x = parameterSub k ζ • y) ∧
      (∀ i, π ⟨_, ((generators_mem_form hC).1 i).1⟩ =
        (((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k)) •
          simplyConnectedSpecialization.E k C ζ hζ i) ∧
      (∀ i, π ⟨_, ((generators_mem_form hC).1 i).2⟩ =
        (((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k)) •
          simplyConnectedSpecialization.F k C ζ hζ i) ∧
      ∀ x, π ⟨_, (generators_mem_form hC).2 x⟩ = simplyConnectedSpecialization.K k C ζ hζ x := by
  have hg := isGoodValue hC hζ
  let f : deConciniKacForm k k C.weightDatum →ₐ[k] simplyConnectedSpecialization k C ζ hζ :=
    simplyConnectedSpecialization.mk k C ζ hζ
  have hf : ∀ (a : laurentSubalgebra k k) (x : deConciniKacForm k k C.weightDatum),
      f (a • x) = evalAt k ζ a • f x := fun a x =>
    simplyConnectedSpecialization.mk_smul k C ζ hζ a.2 x (a • x) rfl
  have hker : ∀ x, f x = 0 → ∃ y, x = parameterSub k ζ • y := fun x hx => by
    obtain ⟨w, hw⟩ := (simplyConnectedSpecialization.mk_eq_mk_iff k C ζ hζ x 0).mp
      (hx.trans (map_zero (simplyConnectedSpecialization.mk k C ζ hζ)).symm)
    have ht : algebraMap (RatFunc k) (Uq (RatFunc k) (genericParameter k) C.weightDatum)
        (parameterSub k ζ : RatFunc k) = algebraMap (RatFunc k) _ RatFunc.X -
          algebraMap k _ (ζ : k) := by
      rw [IsScalarTower.algebraMap_apply k (RatFunc k), ← map_sub]
      refine congrArg _ (congrArg (· - _) ?_)
      exact congrArg Units.val (zpow_one (genericParameter k))
    refine ⟨w, Subtype.ext ?_⟩
    have h := congrArg Subtype.val ((sub_zero x).symm.trans hw)
    refine h.trans (Eq.trans (congrArg (· * (w : Uq _ _ _)) ht.symm) ?_)
    exact (Algebra.smul_def _ _).symm
  obtain ⟨π, hπ⟩ := exists_reduction hf (form_le hC hg)
  refine ⟨π,
    surjective hf (le_form hC hg) (simplyConnectedSpecialization.mk_surjective k C ζ hζ) hπ,
    apply_eq_zero_iff (evalAt_parameterSub k ζ) (exists_eq_add_parameterSub_mul k ζ) hf hker
      (form_le hC hg) (le_form hC hg) hπ, fun i => ?_, fun i => ?_, fun x => ?_⟩
  · have h := hπ ⟨_, ((generators_mem_form hC).1 i).1⟩ 1
      (gap C k i • ⟨_, E_mem_deConciniKacFormBase k C.weightDatum i⟩) (one_smul _ _).symm
    rw [hf, map_one, one_smul, evalAt_gap] at h
    exact h.symm
  · have h := hπ ⟨_, ((generators_mem_form hC).1 i).2⟩ 1
      (gap C k i • ⟨_, F_mem_deConciniKacFormBase k C.weightDatum i⟩) (one_smul _ _).symm
    rw [hf, map_one, one_smul, evalAt_gap] at h
    exact h.symm
  · have h := hπ ⟨_, (generators_mem_form hC).2 x⟩ 1
      ⟨_, K_mem_deConciniKacFormBase k C.weightDatum x⟩ (one_smul _ _).symm
    rw [map_one, one_smul] at h
    exact h.symm

end FurtherNotions.DeConciniProcesi

end
