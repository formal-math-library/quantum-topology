/-
The splitting of the surgery cones along the classes of labels, with degrees.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.ConeGrading
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeLabels
import Canon.Lemmas.KnotFloer.SurgeryFormula.FlipChange
import Canon.Lemmas.KnotFloer.SurgeryFormula.FlipTransfer
import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# The graded splitting of the surgery cones

The cone with the labels themselves and the step `n > 0` is the sum of the cones with the labels
`i + n k` and the step `1`, for `0 ≤ i < n`, with its degrees.  For the step `-n` it is the sum of
those with the labels `-i - n k`, whose degrees are one lower.  For a knot in the three-sphere any
two flip equivalences give isomorphic homology.

## Main results

* `FurtherTheory.SurgeryCone.exists_equiv_classes`: the splitting for every step other than zero.
* `FurtherTheory.SurgeryCone.exists_equiv_classes_integer`,
  `FurtherTheory.SurgeryCone.exists_equiv_classes_neg_integer`: the labels themselves.
* `FurtherTheory.SurgeryCone.exists_equiv_of_hasSphereColumn`: the flip equivalence is immaterial.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology KnotFloer KnotFloer.SurgeryFormula
open scoped DirectSum Polynomial

namespace FurtherTheory.SurgeryCone

/-- A finite partition of a basis that `U` and `δ` respect splits the homology, and a class has a
degree if its parts have it. -/
theorem exists_equiv_partition {R ι B : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} {U δ : Module.End R (B →₀ R)} {V d : ∀ i, Module.End R (β i →₀ R)}
    (h : Commute U δ) {f : ∀ i, β i → B} (hf : Function.Bijective fun p : Σ i, β i => f p.1 p.2)
    (hV : ∀ i v, mapDomain (f i) (V i v) = U (mapDomain (f i) v))
    (hd : ∀ i v, mapDomain (f i) (d i v) = δ (mapDomain (f i) v)) :
    ∃ Φ : polynomialHomology U δ ≃ₗ[R[X]] ⨁ i, polynomialHomology (V i) (d i),
      ∀ (gr : B → ℤ) k x, x ∈ homologyPiece U δ gr k ↔
        ∀ i, Φ x i ∈ homologyPiece (V i) (d i) (gr ∘ f i) k := by
  let E : (B →₀ R) ≃ₗ[R] ∀ i, β i →₀ R :=
    (Finsupp.domLCongr (Equiv.ofBijective _ hf).symm).trans (sigmaFinsuppLEquivPiFinsupp R)
  have hE : ∀ v i b, E v i b = v (f i b) := fun _ _ _ => rfl
  have hEf : ∀ j w, E (mapDomain (f j) w) = Pi.single j w := fun j w => by
    have hinj : ∀ {i b b'}, f i b = f j b' → (⟨i, b⟩ : Σ i, β i) = ⟨j, b'⟩ := fun e => hf.1 e
    refine funext fun i => Finsupp.ext fun b => ?_
    rw [hE]
    rcases eq_or_ne i j with rfl | hij
    · rw [Pi.single_eq_same]
      exact mapDomain_apply (fun b b' e => eq_of_heq (Sigma.mk.inj_iff.1 (hinj e)).2) w b
    · rw [Pi.single_eq_of_ne hij]
      exact mapDomain_of_notMem_range _ _ fun ⟨b', e⟩ => hij (congrArg Sigma.fst (hinj e.symm))
  have hET : ∀ {T : Module.End R (B →₀ R)} {t : ∀ i, Module.End R (β i →₀ R)},
      (∀ i v, mapDomain (f i) (t i v) = T (mapDomain (f i) v)) →
        ∀ v i, E (T v) i = t i (E v i) := fun {T t} ht v i => by
    have hv : v = ∑ j, mapDomain (f j) (E v j) := E.injective (by
      simp only [map_sum, hEf, Finset.univ_sum_single])
    conv_lhs => rw [hv]
    simp only [map_sum, ← ht, hEf, Finset.univ_sum_single fun j => t j (E v j)]
  have hcomm : ∀ i, Commute (V i) (d i) := fun i => LinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ : ∃ v, E v i = w := ⟨mapDomain (f i) w, by rw [hEf, Pi.single_eq_same]⟩
    simp only [Module.End.mul_apply, ← hET hV, ← hET hd]
    rw [← Module.End.mul_apply, h.eq, Module.End.mul_apply]
  choose ψ hψ using fun i => FloerAnalysis.PolynomialHomology.exists_map h (hcomm i)
    (LinearMap.proj i ∘ₗ E.toLinearMap)
    (fun v hv => (hET hd v i).symm.trans (by rw [hv, map_zero]; rfl))
    (fun v => ⟨E v i, (hET hd v i).symm⟩)
    (fun v _ => by
      rw [show (LinearMap.proj i ∘ₗ E.toLinearMap) (U v) = V i (E v i) from hET hV v i]
      exact ⟨0, by simp⟩)
  have hbd : ∀ v, (∀ i, E v i ∈ LinearMap.range (d i)) → v ∈ LinearMap.range δ := fun v hv => by
    choose u hu using hv
    exact ⟨E.symm u, E.injective (funext fun i => by rw [hET hd, E.apply_symm_apply, hu])⟩
  have hcyc : ∀ v, (∀ i, d i (E v i) = 0) → δ v = 0 := fun v hv =>
    E.injective (funext fun i => by rw [hET hd, hv, map_zero]; rfl)
  have hbij : Function.Bijective (LinearMap.pi ψ) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h x
      refine (cycleClass_eq_zero h).2 (hbd v fun i => ?_)
      exact (cycleClass_eq_zero (hcomm i)).1 ((hψ i v hv).symm.trans (congrFun hx i))
    · choose w hw hwy using fun i => exists_cycleClass_eq (hcomm i) (y i)
      refine ⟨cycleClass h (E.symm w) (hcyc _ fun i => by rw [E.apply_symm_apply, hw]),
        funext fun i => (hψ i _ _).trans ((cycleClass_eq (hcomm i) ?_).trans (hwy i))⟩
      simp
  refine ⟨(LinearEquiv.ofBijective _ hbij).trans (DirectSum.linearEquivFunOnFintype R[X] ι _).symm,
    fun gr k x => ⟨fun hx i => ?_, fun hx => ?_⟩⟩
  · obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece h hx
    show ψ i _ ∈ _
    rw [hψ]
    exact cycleClass_mem_piece (hcomm i) ((mem_supported' R _).2 fun b hb =>
      (mem_supported' R v).1 hs (f i b) hb)
  · choose w hw hs hwx using fun i => exists_of_mem_piece (hcomm i) (hx i)
    have hv := hcyc (E.symm w) fun i => by rw [E.apply_symm_apply, hw]
    rw [show x = cycleClass h (E.symm w) hv from hbij.1 (funext fun i =>
      (hwx i).symm.trans ((cycleClass_eq (hcomm i) (by simp)).trans (hψ i _ hv).symm))]
    refine cycleClass_mem_piece h ((mem_supported' R _).2 fun b hb => ?_)
    obtain ⟨⟨i, a⟩, rfl⟩ := hf.2 b
    rw [← hE, E.apply_symm_apply]
    exact (mem_supported' R _).1 (hs i) a hb

variable {G : Type*} (C : KnotComplex G) (e : FlipEquivalence C) {s : ℤ → ℤ} {n r : ℤ}

/-- The grading on the copies whose labels are congruent to `r`, for `r` between `0`, included, and
the step `n`. -/
theorem coneGrading_relabel (hn : n ≠ 0) (hr : r.fdiv n = 0)
    (b : ConeBasis C fun k => s (r + n * k)) :
    coneGrading C s n (relabel C s (fun k => r + n * k) b) =
      coneGrading C (fun k => s (r + n * k)) 1 b + if n < 0 then 1 else 0 := by
  have h : ∀ k, coneShift s n (r + n * k) = coneShift (fun k => s (r + n * k)) 1 k := fun k => by
    have hr' : r.fmod n = r := by rw [← Int.fmod_add_mul_fdiv r n, hr]; simp
    simp only [coneShift, Int.add_fdiv_of_dvd_right (dvd_mul_right n k), hr, zero_add,
      Int.mul_fdiv_cancel_left _ hn, Int.add_mul_fmod_self_left, hr', Int.fdiv_one, Int.fmod_one,
      one_mul]
  rcases b with ⟨k, p⟩ | ⟨k, p⟩ <;>
    simp only [coneGrading, relabel, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, h] <;>
    simp

/-- Renaming the labels commutes with the differentials of the cones of any flip when it commutes
with the steps. -/
theorem mapDomain_relabel_differential {φ : ℤ → ℤ} {step step' : ℤ}
    (hφ : ∀ k, φ (k + step') = φ k + step) (v : ConeBasis C (fun k => s (φ k)) →₀ ZMod 2) :
    mapDomain (relabel C s φ) (coneDifferential C e (fun k => s (φ k)) step' v) =
      coneDifferential C e s step (mapDomain (relabel C s φ) v) := by
  suffices h : lmapDomain (ZMod 2) (ZMod 2) (relabel C s φ) ∘ₗ
      coneDifferential C e (fun k => s (φ k)) step' =
        coneDifferential C e s step ∘ₗ lmapDomain (ZMod 2) (ZMod 2) (relabel C s φ) from
    LinearMap.congr_fun h v
  refine cone_hom_ext C _ (fun k v => ?_) fun k v => ?_ <;>
    simp only [LinearMap.comp_apply, lmapDomain_apply]
  · rw [coneDifferential_inclA, mapDomain_add, mapDomain_add, mapDomain_relabel_inclA,
      mapDomain_relabel_inclB, mapDomain_relabel_inclB, mapDomain_relabel_inclA,
      coneDifferential_inclA, hφ]
  · rw [coneDifferential_inclB, mapDomain_relabel_inclB, mapDomain_relabel_inclB,
      coneDifferential_inclB]

/-- The numbers from zero to `|n| - 1` represent the residues modulo `n`. -/
theorem existsUnique_dvd_sub {n : ℤ} (hn : n ≠ 0) (m : ℤ) :
    ∃! i : Fin n.natAbs, n ∣ m - i := by
  refine ⟨⟨(m % n).toNat, ?_⟩, ?_, fun i hi => Fin.ext ?_⟩
  · have := Int.emod_lt m hn
    have := Int.emod_nonneg m hn
    omega
  · simp only [Int.toNat_of_nonneg (Int.emod_nonneg m hn)]
    exact Int.dvd_self_sub_emod
  · obtain ⟨k, hk⟩ := hi
    have hi := i.isLt
    have : m % n = i := by
      rw [show m = i + n * k by linear_combination hk, Int.add_mul_emod_self_left, ← Int.emod_abs]
      exact Int.emod_eq_of_lt (by omega) (by rw [Int.abs_eq_natAbs]; omega)
    simp [this]

/-- **The splitting of a cone with its degrees.**  For a step `n ≠ 0` and representatives `r i` of
the residues that lie between `0`, included, and `n` the cone is the sum of those with the labels
`r i + n k`, whose degrees are the same for positive and one lower for negative `n`. -/
theorem exists_equiv_classes (hn : n ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℤ}
    (hr : ∀ m, ∃! i, n ∣ m - r i) (hr' : ∀ i, (r i).fdiv n = 0) :
    ∃ Φ : coneHomology C e s n ≃ₗ[(ZMod 2)[X]]
        ⨁ i, coneHomology C e (fun k => s (r i + n * k)) 1,
      ∀ k x, x ∈ coneHomologyDegree C e s n k ↔ ∀ i, Φ x i ∈
        coneHomologyDegree C e (fun k => s (r i + n * k)) 1 (k - if n < 0 then 1 else 0) := by
  have hinj : ∀ i, Function.Injective fun k : ℤ => r i + n * k :=
    fun i k l h => mul_left_cancel₀ hn (add_left_cancel h)
  have huniq : ∀ (i j : ι) (k l : ℤ), r i + n * k = r j + n * l → i = j := fun i j k l h =>
    (hr (r i)).unique (by simp) ⟨l - k, by linear_combination h⟩
  have hbij : Function.Bijective fun p : Σ i, ConeBasis C fun k => s (r i + n * k) =>
      relabel C s (fun k => r p.1 + n * k) p.2 := by
    constructor
    · rintro ⟨i, b⟩ ⟨j, b'⟩ h
      obtain rfl : i = j := by
        rcases b with ⟨k, p⟩ | ⟨k, p⟩ <;> rcases b' with ⟨l, q⟩ | ⟨l, q⟩ <;>
          simp only [relabel, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq] at h
        · exact huniq i j k l (congrArg Sigma.fst h)
        · exact huniq i j k l (congrArg Prod.fst h)
      exact congrArg _ (relabel_injective C s (hinj i) h)
    · rintro (⟨m, p⟩ | ⟨m, p⟩) <;> obtain ⟨i, ⟨k, hk⟩, -⟩ := hr m <;>
        obtain rfl : m = r i + n * k := by linear_combination hk
      · exact ⟨⟨i, Sum.inl ⟨k, p⟩⟩, rfl⟩
      · exact ⟨⟨i, Sum.inr (k, p)⟩, rfl⟩
  obtain ⟨Φ, hΦ⟩ := exists_equiv_partition (commute_coneU C e s n)
    (V := fun i => coneU C fun k => s (r i + n * k))
    (d := fun i => coneDifferential C e (fun k => s (r i + n * k)) 1) hbij
    (fun i => mapDomain_relabel_coneU C s _)
    fun i => mapDomain_relabel_differential C e (φ := fun k => r i + n * k) fun k => by ring
  refine ⟨Φ, fun k x => (hΦ _ k x).trans (forall_congr' fun i => Eq.to_iff ?_)⟩
  have hset : {b | (coneGrading C s n ∘ relabel C s fun k => r i + n * k) b = k} =
      {b | coneGrading C (fun k => s (r i + n * k)) 1 b = k - if n < 0 then 1 else 0} := by
    ext b
    exact (Eq.congr_left (coneGrading_relabel C hn (hr' i) b)).trans eq_sub_iff_add_eq.symm
  simp only [coneHomologyDegree, homologyPiece, hset]
  rfl

/-- **The splitting of `X⁺(n)`.**  For `n > 0` the cone is the sum of those with the labels
`i + n k`, for `0 ≤ i < n`, with its degrees. -/
theorem exists_equiv_classes_integer (hn : 0 < n) :
    ∃ Φ : coneHomology C e id n ≃ₗ[(ZMod 2)[X]]
        ⨁ i : Fin n.natAbs, coneHomology C e (fun k => (i : ℤ) + n * k) 1,
      ∀ k x, x ∈ coneHomologyDegree C e id n k ↔ ∀ i : Fin n.natAbs,
        Φ x i ∈ coneHomologyDegree C e (fun k => (i : ℤ) + n * k) 1 k := by
  have h := exists_equiv_classes C e (s := id) hn.ne' (existsUnique_dvd_sub hn.ne')
    fun i => Int.fdiv_eq_zero_of_lt (by omega) (by omega)
  simpa only [if_neg hn.not_gt, sub_zero, id] using h

/-- **The splitting of `X⁺(-n)`.**  For `n > 0` the cone is the sum of those with the labels
`-i - n k`, for `0 ≤ i < n`, whose degrees are one lower. -/
theorem exists_equiv_classes_neg_integer (hn : 0 < n) :
    ∃ Φ : coneHomology C e id (-n) ≃ₗ[(ZMod 2)[X]]
        ⨁ i : Fin n.natAbs, coneHomology C e (fun k => -(i : ℤ) - n * k) 1,
      ∀ k x, x ∈ coneHomologyDegree C e id (-n) k ↔ ∀ i : Fin n.natAbs,
        Φ x i ∈ coneHomologyDegree C e (fun k => -(i : ℤ) - n * k) 1 (k - 1) := by
  have key : ∀ f : Fin n.natAbs → ℤ → ℤ, (∀ i, f i = fun k => id (-(i : ℤ) + -n * k)) →
      ∃ Φ : coneHomology C e id (-n) ≃ₗ[(ZMod 2)[X]] ⨁ i, coneHomology C e (f i) 1,
        ∀ k x, x ∈ coneHomologyDegree C e id (-n) k ↔
          ∀ i, Φ x i ∈ coneHomologyDegree C e (f i) 1 (k - 1) := fun f hf => by
    obtain rfl : f = fun (i : Fin n.natAbs) k => id (-(i : ℤ) + -n * k) := funext hf
    have h := exists_equiv_classes C e (s := id) (neg_ne_zero.2 hn.ne')
      (r := fun i : Fin n.natAbs => -(i : ℤ)) (fun m => by
        obtain ⟨i, hi, hu⟩ := existsUnique_dvd_sub hn.ne' (-m)
        have hdvd : ∀ j : Fin n.natAbs, -n ∣ m - -(j : ℤ) ↔ n ∣ -m - j := fun j => by
          rw [neg_dvd, ← dvd_neg]; ring_nf
        exact ⟨i, (hdvd i).2 hi, fun j hj => hu j ((hdvd j).1 hj)⟩)
      fun i => by rw [Int.neg_fdiv_neg, Int.fdiv_eq_zero_of_lt (by omega) (by omega)]
    simpa only [if_pos (neg_neg_of_pos hn)] using h
  exact key _ fun i => funext fun k => by rw [id, neg_mul, sub_eq_add_neg]

variable {C}

/-- **The flip is immaterial.**  When any two flips are homotopic, they give isomorphic homology of
every cone with a step other than zero, with its degrees. -/
theorem exists_equiv_of_isHomotopic
    (he : ∀ e₁ e₂ : FlipEquivalence C, IsHomotopic (bComplex' C) (bComplex C) 0 e₁.1 e₂.1)
    (e₁ e₂ : FlipEquivalence C) (s : ℤ → ℤ) (hn : n ≠ 0) :
    ∃ φ : coneHomology C e₁ s n ≃ₗ[(ZMod 2)[X]] coneHomology C e₂ s n,
      ∀ k x, x ∈ coneHomologyDegree C e₁ s n k ↔ φ x ∈ coneHomologyDegree C e₂ s n k := by
  have h1 : ∀ s : ℤ → ℤ, ∃ φ : coneHomology C e₁ s 1 ≃ₗ[(ZMod 2)[X]] coneHomology C e₂ s 1,
      ∀ k x, x ∈ coneHomologyDegree C e₁ s 1 k ↔ φ x ∈ coneHomologyDegree C e₂ s 1 k := fun s => by
    obtain ⟨Φ, hd, hU, hh⟩ := exists_coneEquiv_of_isHomotopic e₁ e₂ (he e₁ e₂) s 1
    obtain ⟨φ, hφ⟩ := exists_gradedEquiv_of_quasiIso (commute_coneU C e₁ s 1)
      (commute_coneU C e₂ s 1) (isHomogeneous_coneDifferential_of_ne_zero e₁ one_ne_zero)
      (isHomogeneous_coneDifferential_of_ne_zero e₂ one_ne_zero) Φ.toLinearMap hd hU (hh rfl)
      (fun v _ ⟨w, hw⟩ => ⟨Φ.symm w, Φ.injective ((hd _).trans (by rw [Φ.apply_symm_apply]; exact hw))⟩)
      fun w hw => ⟨Φ.symm w, Φ.injective ((hd _).trans (by
        rw [Φ.apply_symm_apply, map_zero]; exact hw)), 0, by simp⟩
    exact ⟨φ, fun k x => (hφ k x).trans (by rw [add_zero]; exact Iff.rfl)⟩
  have hr : ∀ m, ∃! i : Fin n.natAbs, n ∣ m - n.sign * i := fun m => by
    have hs : n.sign * n.sign = 1 := by
      rcases hn.lt_or_gt with h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; rfl
      · rw [Int.sign_eq_one_of_pos h]; rfl
    refine (existsUnique_congr fun i => ?_).1 (existsUnique_dvd_sub hn (n.sign * m))
    rw [show n.sign * m - i = n.sign * (m - n.sign * i) by linear_combination (i : ℤ) * hs]
    exact (IsUnit.of_mul_eq_one _ hs).dvd_mul_left
  have hr' : ∀ i : Fin n.natAbs, (n.sign * i).fdiv n = 0 := fun i => by
    rcases hn.lt_or_gt with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, neg_one_mul, ← Int.neg_fdiv_neg, neg_neg,
        Int.fdiv_eq_zero_of_lt (by omega) (by omega)]
    · rw [Int.sign_eq_one_of_pos h, one_mul, Int.fdiv_eq_zero_of_lt (by omega) (by omega)]
  obtain ⟨Φ₁, hΦ₁⟩ := exists_equiv_classes C e₁ (s := s) hn hr hr'
  obtain ⟨Φ₂, hΦ₂⟩ := exists_equiv_classes C e₂ (s := s) hn hr hr'
  choose φ hφ using fun i : Fin n.natAbs => h1 fun k => s (n.sign * i + n * k)
  refine ⟨(Φ₁.trans (DFinsupp.mapRange.linearEquiv φ)).trans Φ₂.symm, fun k x => ?_⟩
  rw [hΦ₁, hΦ₂, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact forall_congr' fun i => hφ i _ _

/-- **The flip is immaterial.**  When the column has the homology of the three-sphere, any two flips
give isomorphic homology of every cone, with its degrees for a step other than zero. -/
theorem exists_equiv_of_hasSphereColumn (hcol : HasSphereColumn C) (e₁ e₂ : FlipEquivalence C)
    (s : ℤ → ℤ) (n : ℤ) :
    ∃ φ : coneHomology C e₁ s n ≃ₗ[(ZMod 2)[X]] coneHomology C e₂ s n,
      n ≠ 0 → ∀ k x, x ∈ coneHomologyDegree C e₁ s n k ↔ φ x ∈ coneHomologyDegree C e₂ s n k := by
  have he := isHomotopic_of_hasSphereColumn hcol
  rcases eq_or_ne n 0 with rfl | hn
  · have hC : HasFlipEquivalence C := ⟨e₁.1, isCanonicalFlip_of_hasSphereColumn hcol e₁⟩
    obtain ⟨φ₁⟩ := nonempty_coneHomology_equiv_flip hC e₁ s 0
    obtain ⟨φ₂⟩ := nonempty_coneHomology_equiv_flip hC e₂ s 0
    exact ⟨φ₁.symm.trans φ₂, fun h => absurd rfl h⟩
  · obtain ⟨φ, hφ⟩ := exists_equiv_of_isHomotopic he e₁ e₂ s hn
    exact ⟨φ, fun _ => hφ⟩

end FurtherTheory.SurgeryCone
