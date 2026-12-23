import Canon.Lemmas.Lie.FixedPointFreePair.Fixed
import Canon.Lemmas.Lie.FixedPointFreePair.FiniteOrder
import Canon.Lemmas.Lie.TrigonometricRMatrix.FixedEngel
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopFrame
import Canon.Lemmas.Lie.TwistedRMatrix.CoxeterTriple
import Canon.Lemmas.LinearAlgebra.TriangularSpectrum

/-!
# The dimension formula of a Coxeter automorphism

A Coxeter automorphism has an eigenvector for `exp (2 π i / h)` that acts semisimply and commutes
with no nonzero fixed point.  Its centraliser is a Cartan subalgebra, and on its image every
eigenvalue has the multiplicity of `1`.

## Main results

* `FurtherNotions.IsCoxeterAutomorphism.exists_semisimple`: the eigenvector.
* `FurtherNotions.IsCoxeterAutomorphism.finrank_eq`: the dimension of the algebra.
-/

noncomputable section

open Module Module.End

namespace LieAlgebra

section Engel

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {s : L}

/-- The Engel subalgebra of a semisimple element is its centraliser. -/
theorem mem_engel_iff_lie_eq_zero (hs : ∀ y : L, ⁅s, ⁅s, y⁆⁆ = 0 → ⁅s, y⁆ = 0) {y : L} :
    y ∈ LieSubalgebra.engel ℂ s ↔ ⁅s, y⁆ = 0 := by
  rw [LieSubalgebra.mem_engel_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ⟨1, by simpa using h⟩⟩
  induction n with
  | zero => rw [show y = 0 from hn, lie_zero]
  | succ n ih =>
    rcases n with - | n
    · simpa using hn
    · refine ih ?_
      rw [pow_succ', Module.End.mul_apply, ad_apply] at hn ⊢
      rw [pow_succ', Module.End.mul_apply, ad_apply] at hn
      exact hs _ hn

/-- A solvable Engel subalgebra of a semisimple element is a Cartan subalgebra. -/
theorem isCartanSubalgebra_engel_of_isSolvable [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (hs : ∀ y : L, ⁅s, ⁅s, y⁆⁆ = 0 → ⁅s, y⁆ = 0) [IsSolvable (LieSubalgebra.engel ℂ s)] :
    (LieSubalgebra.engel ℂ s).IsCartanSubalgebra := by
  have hmem := fun {y : L} ↦ mem_engel_iff_lie_eq_zero hs (y := y)
  have htop : LinearMap.ker (ad ℂ L s) ⊔ LinearMap.range (ad ℂ L s) = ⊤ := by
    refine Submodule.eq_top_of_disjoint _ _ ?_ (Submodule.disjoint_def.2 ?_)
    · rw [add_comm, LinearMap.finrank_range_add_finrank_ker]
    · rintro _ hy ⟨z, rfl⟩
      exact hs z hy
  have habel : ∀ y ∈ LieSubalgebra.engel ℂ s, ∀ z ∈ LieSubalgebra.engel ℂ s, ⁅y, z⁆ = 0 := by
    intro y hy z hz
    refine (IsKilling.killingForm_nondegenerate ℂ L).2 _ fun w ↦ ?_
    obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := w))
    rw [map_add, LinearMap.add_apply]
    have h1 := isNilpotent_toEnd_mul_toEnd_lie (M := L) (⟨a, hmem.2 ha⟩ : LieSubalgebra.engel ℂ s)
      ⟨y, hy⟩ ⟨z, hz⟩
    have h2 : killingForm ℂ L a ⁅y, z⁆ = 0 :=
      (LinearMap.isNilpotent_trace_of_isNilpotent h1).eq_zero
    have h3 : ⁅s, ⁅y, z⁆⁆ = 0 := hmem.1 ((LieSubalgebra.engel ℂ s).lie_mem hy hz)
    rw [h2, zero_add, ad_apply, ← lie_skew, map_neg, LinearMap.neg_apply,
      LieModule.traceForm_apply_lie_apply, h3, map_zero, neg_zero]
  have : IsLieAbelian (LieSubalgebra.engel ℂ s) :=
    ⟨fun y z ↦ Subtype.ext (habel y y.2 z z.2)⟩
  exact { nilpotent := inferInstance, self_normalizing := LieSubalgebra.normalizer_engel _ _ }

end Engel

/-- An operator of degree one, injective on its image and on the degree zero, has the rank of `N`
copies of the degree zero. -/
theorem IsPeriodicGrading.finrank_range {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] {B : LinearMap.BilinForm K L} {N : ℕ} {V : ℤ → Submodule K L}
    (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate) {S : Module.End K L}
    (hS : ∀ n, ∀ y ∈ V n, S y ∈ V (n + 1)) (hs : ∀ y, S (S y) = 0 → S y = 0)
    (h0 : ∀ y ∈ V 0, S y = 0 → y = 0) :
    finrank K (LinearMap.range S) = N * finrank K (V 0) := by
  have : NeZero N := ⟨hV.ne_zero⟩
  have hinj : ∀ p : Submodule K L, (∀ y ∈ p, S y = 0 → y = 0) →
      finrank K (p.map S) = finrank K p := fun p hp ↦ by
    rw [← LinearMap.range_domRestrict]
    refine LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ?_)
    exact (Submodule.eq_bot_iff _).2 fun y hy ↦ Subtype.ext (hp y y.2 hy)
  have hmono : Monotone fun n ↦ finrank K ((V n).map S) := by
    refine monotone_int_of_le_succ fun n ↦ ?_
    rw [← hinj ((V n).map S)]
    · refine Submodule.finrank_mono (Submodule.map_mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact hS n y hy
    · rintro _ ⟨y, -, rfl⟩ h
      exact hs y h
  have hconst : ∀ i : Fin N, finrank K ((V (i : ℕ)).map S) = finrank K (V 0) := fun i ↦ by
    rw [← hinj _ h0]
    refine le_antisymm ((hmono (Nat.cast_le.2 i.2.le)).trans_eq ?_) (hmono (Nat.cast_nonneg _))
    exact congrArg (fun W : Submodule K L ↦ finrank K (W.map S)) (by simpa using hV.add_period 0)
  have hI := hV.isInternal hB
  have hind : iSupIndep fun i : Fin N ↦ (V (i : ℕ)).map S := by
    refine (hI.submodule_iSupIndep.comp (f := fun i : Fin N ↦ i + 1)
      (add_left_injective 1)).mono fun i ↦ ?_
    rintro _ ⟨y, hy, rfl⟩
    change _ ∈ V (((i + 1 : Fin N) : ℕ) : ℤ)
    rw [hV.eq_of_dvd (n := i + 1)]
    · exact hS _ y hy
    · refine ⟨-((i + 1 : ℕ) / N : ℕ), ?_⟩
      have h1 := Nat.mod_add_div (i + 1) N
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, sub_eq_iff_eq_add]
      zify at h1 ⊢
      linear_combination h1
  rw [← Submodule.map_top, ← hI.submodule_iSup_eq_top, Submodule.map_iSup,
    ← Finset.sup_univ_eq_iSup, finrank_sup_of_iSupIndep hind,
    Finset.sum_congr rfl fun i _ ↦ hconst i]
  simp

namespace IsPrincipalGrading

variable {K L ι : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsSimple K L] {N : ℕ} {V : ℤ → Submodule K L} {h : LieSubalgebra K L}
  {γ : ι → L} {s y : L} [Fintype ι] (hV : IsPrincipalGrading N V h)
  (hγ : IsPrincipalLabelling V h γ)
include hV hγ

/-- A sum of vectors of all weights of degree one does not act nilpotently. -/
theorem exists_not_isNilpotent : ∃ e ∈ V 1, ¬_root_.IsNilpotent (ad K L e) := by
  choose e he he0 using fun i ↦ (hγ.isLoopWeight i).exists_mem
  have heV : ∑ i, e i ∈ V 1 := sum_mem fun i _ ↦ (mem_loopWeight.1 (he i)).1
  refine ⟨∑ i, e i, heV, fun hn ↦ ?_⟩
  have hB := IsKilling.killingForm_nondegenerate K L
  -- a nilpotent vector is a bracket with the torus
  obtain ⟨k, hk, hke⟩ := hV.grading.mem_of_orthogonal hB ⟨LieModule.traceForm_comm K L L⟩
    (W := (V 0).map (ad K L (∑ i, e i))) (n := 1) (by
      rintro _ ⟨k, hk, rfl⟩
      exact hV.grading.lie_mem heV hk) heV fun y hy h0 ↦ by
    have hbr : ⁅∑ i, e i, y⁆ = 0 := hV.grading.eq_zero_of_orthogonal hB (n := 0)
      (by simpa using hV.grading.lie_mem heV hy) fun k hk ↦ by
        have h1 := h0 _ ⟨k, by simpa using hk, rfl⟩
        rw [ad_apply, ← lie_skew, map_neg, LinearMap.neg_apply, neg_eq_zero,
          LieModule.traceForm_apply_lie_apply, LieModule.traceForm_comm] at h1
        exact h1
    have hc : Commute (ad K L (∑ i, e i)) (ad K L y) := LinearMap.ext fun z ↦ by
      rw [Module.End.mul_apply, Module.End.mul_apply, ad_apply, ad_apply, ad_apply, ad_apply,
        leibniz_lie, hbr, zero_lie, zero_add]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (hc.isNilpotent_mul_right hn)).eq_zero
  have hval : ∀ j, killingForm K L (γ j) k = -1 := fun j ↦ by
    obtain ⟨f, hf, hef⟩ := hV.exists_killingForm_ne_zero (hγ.isLoopWeight j).1 (he j) (he0 j)
    have hsum : killingForm K L (∑ i, e i) f = killingForm K L (e j) f := by
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j _ (by simp)]
      intro i _ hij
      refine hV.killingForm_eq_zero_of_add_ne_zero (hγ.isLoopWeight i).1
        (h.neg_mem (hγ.isLoopWeight j).1) (he i) hf fun h0 ↦ hij (hγ.injective ?_)
      rwa [← sub_eq_add_neg, sub_eq_zero] at h0
    have h1 := congrArg (fun x ↦ killingForm K L x f) hke
    simp only [ad_apply] at h1
    rw [LieModule.traceForm_apply_lie_apply, (mem_loopWeight.1 hf).2 k (hV.mem_of_zero k hk),
      map_smul, hsum, map_neg, LinearMap.neg_apply, smul_eq_mul] at h1
    have h2 := mul_right_cancel₀ hef (h1.trans (one_mul _).symm)
    rw [← h2, neg_neg]
  obtain ⟨a, -, ha, haN⟩ := hV.exists_relation hγ
  have h1 := congrArg (fun x ↦ killingForm K L x k) ha
  simp only [map_sum, map_nsmul, LinearMap.sum_apply, LinearMap.smul_apply, hval, map_zero,
    LinearMap.zero_apply] at h1
  rw [← Finset.sum_smul, haN] at h1
  exact hV.grading.ne_zero (by simpa using h1)

/-- A nonzero semisimple vector of degree one commutes with no nonzero element of the torus. -/
theorem eq_zero_of_lie_eq_zero (hs1 : s ∈ V 1) (hs0 : s ≠ 0)
    (hs : ∀ x : L, ⁅s, ⁅s, x⁆⁆ = 0 → ⁅s, x⁆ = 0) (hy : y ∈ h) (hsy : ⁅s, y⁆ = 0) : y = 0 := by
  by_contra hy0
  obtain ⟨j, hj⟩ : ∃ j, killingForm K L (γ j) y ≠ 0 := by
    by_contra! h0
    exact hy0 (eq_zero_of_lieSpan_eq_top hV.lieSpan_one fun e he ↦
      hV.induction_one hγ (p := fun e ↦ ⁅e, y⁆ = 0) (by simp)
        (fun u v hu hv ↦ by rw [add_lie, hu, hv, add_zero]) (fun i v hv ↦ by
          rw [← lie_skew, (mem_loopWeight.1 hv).2 y hy, h0, zero_smul, neg_zero]) he)
  classical
  obtain ⟨a, ha, haγ, haN⟩ := hV.exists_relation hγ
  obtain ⟨x, hx, c, hxc⟩ := (hV.isObtuseFamily hγ).exists_apply_eq (n := fun _ ↦ 1)
    (f := (Int.castAddHom ℚ).comp (AddMonoidHom.snd L ℤ)) (fun i ↦ by simp)
    fun i ↦ 1 - if i = j then (N / a j : K) else 0
  have haj : (a j : K) ≠ 0 := Nat.cast_ne_zero.2 (ha j).ne'
  have hc : c = 0 := by
    have h1 : ∑ i, (a i : K) * (killingForm K L (γ i) x + (1 : ℤ) * c) = N * c := by
      have h2 := congrArg (fun z ↦ killingForm K L z x) haγ
      simp only [map_sum, map_nsmul, LinearMap.sum_apply, LinearMap.smul_apply, nsmul_eq_mul,
        map_zero, LinearMap.zero_apply] at h2
      rw [← haN, Nat.cast_sum, Finset.sum_mul]
      simp [mul_add, Finset.sum_add_distrib, h2]
    simp only [hxc, mul_sub, Finset.sum_sub_distrib, mul_one, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    rw [← Nat.cast_sum, haN, mul_div_cancel₀ _ haj, sub_self, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_left (Nat.cast_ne_zero.2 hV.grading.ne_zero)
  have hxs : ∀ v ∈ V 1, ⁅y, v⁆ = 0 → ⁅x, v⁆ = v := fun v hv1 hyv ↦ by
    have hmem := hV.mem_iSup_inf_loopWeight (W := V 1 ⊓ LinearMap.ker (ad K L y)) (n := 1)
      (x := v) (fun k hk z hz ↦ ⟨by simpa using hV.grading.lie_mem (hV.le_zero k hk) hz.1, ?_⟩)
      inf_le_left ⟨hv1, hyv⟩
    · clear hv1 hyv
      induction hmem using Submodule.iSup_induction' with
      | zero => simp
      | add u v _ _ hu hv => rw [lie_add, hu, hv]
      | mem t v hv =>
        by_cases hv0 : v = 0
        · simp [hv0]
        obtain ⟨i, hi⟩ := hγ.exists_eq t (isLoopWeight_of_mem t.2 hv.2 hv0)
        have h1 : ⁅y, v⁆ = 0 := hv.1.2
        rw [(mem_loopWeight.1 hv.2).2 y hy, ← hi, smul_eq_zero, or_iff_left hv0] at h1
        have h2 := hxc i
        rw [hc, mul_zero, add_zero, if_neg (fun e : i = j ↦ hj (e ▸ h1)), sub_zero] at h2
        rw [(mem_loopWeight.1 hv.2).2 x hx, ← hi, h2, one_smul]
    · change ⁅y, ⁅k, z⁆⁆ = 0
      rw [leibniz_lie, hV.lie_eq_zero y hy k hk, zero_lie, zero_add, show ⁅y, z⁆ = 0 from hz.2,
        lie_zero]
  have h1 := hxs s hs1 (by rw [← lie_skew, hsy, neg_zero])
  have h2 : ⁅s, x⁆ = -s := by rw [← lie_skew, h1]
  refine hs0 (neg_eq_zero.1 ?_)
  rw [← h2]
  exact hs x (by rw [h2, lie_neg, lie_self, neg_zero])

end IsPrincipalGrading

end LieAlgebra

namespace FurtherNotions.IsCoxeterAutomorphism

open LieAlgebra Complex

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g} (hC : IsCoxeterAutomorphism C h H)
include hC

/-- There is a nonzero semisimple vector of degree one. -/
theorem exists_semisimple : ∃ s ∈ coxeterDegree C h 1, s ≠ 0 ∧
    ∀ x : g, ⁅s, ⁅s, x⁆⁆ = 0 → ⁅s, x⁆ = 0 := by
  obtain ⟨γ, -, hγ⟩ := hC.exists_labelling
  have := hC.finite_simpleWeights
  have : Fintype (simpleWeights hC) := Fintype.ofFinite _
  obtain ⟨e, he, hn⟩ := hC.isPrincipalGrading.exists_not_isNilpotent hγ
  set ζ : ℂ := exp (2 * Real.pi * I / h)
  have hζ : ζ ≠ 0 := exp_ne_zero _
  have hCe : C e = ζ • e := by simpa using mem_coxeterDegree.1 he
  set E : ℂ → Submodule ℂ g := fun a ↦ maxGenEigenspace (ad ℂ g e) a
  have htop : ∀ y, y ∈ ⨆ a, E a := fun y ↦ by
    rw [show ⨆ a, E a = ⊤ from iSup_maxGenEigenspace_eq_top _]; trivial
  obtain ⟨s, hs⟩ := exists_ad_eq_smul E (independent_maxGenEigenspace _)
    (iSup_maxGenEigenspace_eq_top _) id fun a b u hu v hv _ ↦
      ⟨a + b, LieModule.lie_mem_maxGenEigenspace_toEnd hu hv, rfl⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · have hCE : ∀ a, ∀ y ∈ E a, C y ∈ E (ζ⁻¹ * a) := fun a y hy ↦ by
      obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hy
      refine (mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
      have hsc : SemiconjBy (C : g →ₗ[ℂ] g) (ζ⁻¹ • (ad ℂ g e - a • 1))
          (ad ℂ g e - (ζ⁻¹ * a) • 1) := LinearMap.ext fun z ↦ by
        change C (ζ⁻¹ • (⁅e, z⁆ - a • z)) = ⁅e, C z⁆ - (ζ⁻¹ * a) • C z
        rw [map_smul, map_sub, map_smul, LieEquiv.map_lie, hCe, smul_lie, smul_sub,
          inv_smul_smul₀ hζ, smul_smul]
      have h1 := LinearMap.congr_fun (hsc.pow_right k).eq y
      rw [Module.End.mul_apply, Module.End.mul_apply, smul_pow, LinearMap.smul_apply, hk, smul_zero,
        map_zero] at h1
      exact h1.symm
    refine mem_coxeterDegree.2 (eq_of_forall_lie_eq fun v ↦ ?_)
    obtain ⟨y, rfl⟩ : ∃ y, C y = v := C.surjective v
    induction htop y using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, lie_add, hu, hv]
    | mem a y hy =>
      rw [← LieEquiv.map_lie, hs a y hy, map_smul, zpow_one, smul_lie, hs _ _ (hCE a y hy), id, id,
        smul_smul, mul_inv_cancel_left₀ hζ]
  · rintro rfl
    refine hn ⟨finrank ℂ g, LinearMap.ext fun y ↦ ?_⟩
    have h0 : y ∈ E 0 := by
      refine (iSup_le fun a ↦ ?_ : ⨆ a, E a ≤ E 0) (htop y)
      rcases eq_or_ne a 0 with rfl | ha
      · exact le_rfl
      · intro y hy
        have h1 := hs a y hy
        rw [zero_lie, eq_comm, id, smul_eq_zero, or_iff_right ha] at h1
        rw [h1]
        exact zero_mem _
    have h1 := (maxGenEigenspace_eq_genEigenspace_finrank (ad ℂ g e) 0).le h0
    simpa [mem_genEigenspace_nat] using h1
  · obtain ⟨D, hD⟩ := exists_apply_eq_smul (ad ℂ g e) fun a ↦ a⁻¹
    have hDs : ∀ x : g, D ⁅s, ⁅s, x⁆⁆ = ⁅s, x⁆ := fun x ↦ by
      induction htop x using Submodule.iSup_induction' with
      | zero => simp
      | add u v _ _ hu hv => simp only [map_add, lie_add, hu, hv]
      | mem a y hy =>
        rw [hs a y hy, lie_smul, hs a y hy, map_smul, map_smul, hD a y hy, id]
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        · rw [smul_inv_smul₀ ha]
    exact fun x hx ↦ by rw [← hDs, hx, map_zero]

/-- **The dimension formula of a Coxeter automorphism.** -/
theorem finrank_eq : finrank ℂ g = h * finrank ℂ H + rank ℂ g := by
  obtain ⟨s, hs1, hs0, hs⟩ := hC.exists_semisimple
  obtain ⟨γ, -, hγ⟩ := hC.exists_labelling
  have := hC.finite_simpleWeights
  have : Fintype (simpleWeights hC) := Fintype.ofFinite _
  have hV := hC.isPrincipalGrading
  have hCs : C s = exp (2 * Real.pi * I / h) • s := by simpa using mem_coxeterDegree.1 hs1
  have hfix : ∀ y, C y = y → ⁅s, y⁆ = 0 → y = 0 := fun y hy hsy ↦
    hV.eq_zero_of_lie_eq_zero hγ hs1 hs0 hs ((hC.mem_iff y).2 hy) hsy
  have hmem := fun {y : g} ↦ mem_engel_iff_lie_eq_zero hs (y := y)
  have hCE : ∀ y ∈ LieSubalgebra.engel ℂ s, C y ∈ LieSubalgebra.engel ℂ s := fun y hy ↦ hmem.2 (by
    have h1 := congrArg C (hmem.1 hy)
    rwa [LieEquiv.map_lie, hCs, smul_lie, map_zero, smul_eq_zero,
      or_iff_right (exp_ne_zero _)] at h1)
  let φ : LieSubalgebra.engel ℂ s →ₗ⁅ℂ⁆ LieSubalgebra.engel ℂ s :=
    { toFun := fun y ↦ ⟨C y, hCE y y.2⟩
      map_add' := fun y z ↦ Subtype.ext (map_add C (y : g) z)
      map_smul' := fun c y ↦ Subtype.ext (map_smul C c (y : g))
      map_lie' := fun {y z} ↦ Subtype.ext (LieEquiv.map_lie C (y : g) z) }
  have : IsSolvable (LieSubalgebra.engel ℂ s) := isSolvable_of_forall_apply_eq_self φ
    (fun y z e ↦ Subtype.ext (C.injective (congrArg Subtype.val e)))
    fun y _ hy ↦ Subtype.ext (hfix y (congrArg Subtype.val hy) (hmem.1 y.2))
  have := isCartanSubalgebra_engel_of_isSolvable hs
  have hker : LinearMap.ker (ad ℂ g s) = (LieSubalgebra.engel ℂ s).toSubmodule :=
    Submodule.ext fun y ↦ hmem.symm
  have hH : coxeterDegree C h 0 = H.toSubmodule :=
    Submodule.ext fun y ↦ mem_coxeterDegree_zero.trans (hC.mem_iff y).symm
  rw [← LinearMap.finrank_range_add_finrank_ker (ad ℂ g s), hker,
    hV.grading.finrank_range (IsKilling.killingForm_nondegenerate ℂ g)
      (fun n y hy ↦ by simpa [add_comm] using hV.grading.lie_mem hs1 hy) hs
      fun y hy ↦ hfix y (mem_coxeterDegree_zero.1 hy), hH]
  exact congrArg _ (finrank_cartan_eq_rank (LieSubalgebra.engel ℂ s))

end FurtherNotions.IsCoxeterAutomorphism
