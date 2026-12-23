/-
The charts of the Hilbert schemes of the plane and of their nested forms are smooth.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.SmoothIdeals
import Canon.FurtherNotions.HilbertAction.KTheory
import Mathlib.RingTheory.Smooth.Basic

/-!
# The charts of flags of ideals are smooth

Maps of the ring of functions of a chart to an algebra are the flags of ideals with bases of
monomials over this algebra.  As these lift along ideals of square zero, the ring is smooth, for one
ideal and for pairs whose colengths differ by one.

## Main results

* `Supplements.HilbertKTheory.formallySmooth_singleton`: the Hilbert schemes of points.
* `Supplements.HilbertKTheory.formallySmooth_pair`: the nested Hilbert schemes.
-/

noncomputable section

open MvPolynomial

namespace Supplements.HilbertKTheory

section Ideals

variable {A : Type*} [CommRing A]

/-- The product of two monomials. -/
theorem mon_add (m e : ℕ × ℕ) : mon A (m + e) = mon A m * mon A e := by
  simp only [mon, Prod.fst_add, Prod.snd_add, pow_add]
  ring

/-- The ideal with given coefficients of the monomials. -/
theorem exists_ideal_of_coeff {B : Finset (ℕ × ℕ)} {c : ℕ × ℕ → B → A}
    (hb : ∀ b b' : B, c b b' = if b = b' then 1 else 0)
    (hm : ∀ m e b', c (m + e) b' = ∑ b : B, c m b * c (b + e) b') :
    ∃ I : Ideal (MvPolynomial (Fin 2) A), HasMonomialBasis B I ∧
      ∀ m, mon A m - ∑ b, c m b • mon A b ∈ I := by
  obtain ⟨nf, hnf⟩ : ∃ nf : MvPolynomial (Fin 2) A →ₗ[A] (B → A),
      ∀ s : Fin 2 →₀ ℕ, nf (monomial s 1) = c (s 0, s 1) :=
    ⟨(basisMonomials (Fin 2) A).constr A fun s => c (s 0, s 1), fun s => by
      have h := (basisMonomials (Fin 2) A).constr_basis A (fun s => c (s 0, s 1)) s
      rwa [coe_basisMonomials] at h⟩
  have hmon : ∀ m, nf (mon A m) = c m := fun m => by
    have h := hnf (Finsupp.single 0 m.1 + Finsupp.single 1 m.2)
    rw [monomial_eq_mon] at h
    simpa using h
  have hmul : ∀ e f, nf (mon A e * f) = ∑ b : B, nf f b • c (b + e) := fun e f => by
    refine LinearMap.congr_fun (f := nf ∘ₗ LinearMap.mulLeft A (mon A e))
      (g := ∑ b : B, (LinearMap.proj b ∘ₗ nf).smulRight (c (b + e)))
      ((basisMonomials (Fin 2) A).ext fun s => ?_) f |>.trans (by simp [LinearMap.sum_apply])
    rw [coe_basisMonomials]
    ext b'
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, monomial_eq_mon, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, hmon, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [mul_comm, ← mon_add, hmon, hm]
  let I : Ideal (MvPolynomial (Fin 2) A) :=
    { carrier := {f | nf f = 0}
      zero_mem' := map_zero nf
      add_mem' := fun {f g} hf hg => (map_add nf f g).trans (by
        rw [show nf f = 0 from hf, show nf g = 0 from hg, add_zero])
      smul_mem' := fun g f hf => by
        refine LinearMap.congr_fun (f := nf ∘ₗ LinearMap.mulRight A f) (g := 0)
          ((basisMonomials (Fin 2) A).ext fun s => ?_) g
        rw [coe_basisMonomials]
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, monomial_eq_mon, hmul]
        rw [show nf f = 0 from hf]
        simp }
  have hsum : ∀ d : B → A, nf (∑ b, d b • mon A b) = d := fun d => by
    ext b'
    simp [hmon, hb, Finset.sum_apply]
  have hmem : ∀ f (d : B → A), f - ∑ b, d b • mon A b ∈ I ↔ nf f = d := fun f d => by
    change nf (f - ∑ b, d b • mon A b) = 0 ↔ _
    rw [map_sub, hsum, sub_eq_zero]
  exact ⟨I, fun f => ⟨nf f, (hmem _ _).2 rfl, fun d hd => ((hmem _ _).1 hd).symm⟩,
    fun m => (hmem _ _).2 (hmon m)⟩

/-- An ideal with a basis of monomials is contained in every ideal that has its relations. -/
theorem le_of_forall_sub_mem {B : Finset (ℕ × ℕ)} {c : ℕ × ℕ → B → A}
    {I J : Ideal (MvPolynomial (Fin 2) A)} (hI : HasMonomialBasis B I)
    (h : ∀ m, mon A m - ∑ b, c m b • mon A b ∈ I)
    (h' : ∀ m, mon A m - ∑ b, c m b • mon A b ∈ J) : I ≤ J := fun f hf => by
  have key : ∀ f, ∃ d : B → A, f - ∑ b, d b • mon A b ∈ I ⊓ J := fun f => by
    induction f using MvPolynomial.induction_on' with
    | monomial s a =>
      refine ⟨a • c (s 0, s 1), ?_⟩
      have e : monomial s a - ∑ b, (a • c (s 0, s 1)) b • mon A b =
          a • (mon A (s 0, s 1) - ∑ b, c (s 0, s 1) b • mon A b) := by
        rw [smul_sub, Finset.smul_sum, ← monomial_eq_mon, smul_monomial, smul_eq_mul, mul_one]
        simp [smul_smul]
      rw [e]
      exact Submodule.smul_of_tower_mem _ _ ⟨h _, h' _⟩
    | add f g hf hg =>
      obtain ⟨d, hd⟩ := hf
      obtain ⟨e, he⟩ := hg
      refine ⟨d + e, ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [add_sub_add_comm]
      exact add_mem hd he
  obtain ⟨d, hd⟩ := key f
  have hd0 : d = 0 := by
    obtain ⟨e, -, he⟩ := hI f
    exact (he d hd.1).trans (he 0 (by simpa using hf)).symm
  simpa [hd0] using hd.2

/-- The coefficients of the monomials modulo ideals with bases of monomials. -/
theorem exists_coeff_of_ideals {M : Finset (Finset (ℕ × ℕ))}
    {I : M → Ideal (MvPolynomial (Fin 2) A)} (hI : ∀ B, HasMonomialBasis B.1 (I B))
    (hle : ∀ B B' : M, B'.1.card ≤ B.1.card → I B ≤ I B') :
    ∃ c : (B : M) → ℕ × ℕ → B.1 → A, (∀ B (b b' : B.1), c B b b' = if b = b' then 1 else 0) ∧
      (∀ B B' : M, B'.1.card ≤ B.1.card → ∀ m e b',
        c B' (m + e) b' = ∑ b : B.1, c B m b * c B' (b + e) b') ∧
      ∀ B m, mon A m - ∑ b, c B m b • mon A b ∈ I B := by
  choose nf h0 h1 h2 using fun B => (hI B).exists_normalForm
  refine ⟨fun B m => nf B (mon A m), fun B b b' => ?_, fun B B' h m e b' => ?_, fun B m => h1 B _⟩
  · beta_reduce
    rw [h2]
    simp [Pi.single_apply, eq_comm]
  · have h3 := (h0 B' _).2 ((I B').mul_mem_right (mon A e) (hle B B' h (h1 B (mon A m))))
    rw [sub_mul, map_sub, sub_eq_zero, ← mon_add, Finset.sum_mul, map_sum] at h3
    beta_reduce
    rw [h3]
    simp [Finset.sum_apply, mon_add]

end Ideals

section Lift

variable {M : Finset (Finset (ℕ × ℕ))}

/-- The flag of ideals of a map of the ring of functions. -/
theorem exists_ideals_of_algHom {A : Type*} [CommRing A] [Algebra ℂ A] (g : Functions M →ₐ[ℂ] A) :
    ∃ I : M → Ideal (MvPolynomial (Fin 2) A), (∀ B, HasMonomialBasis B.1 (I B)) ∧
      (∀ B B' : M, B'.1.card ≤ B.1.card → I B ≤ I B') ∧
      ∀ B m, mon A m - ∑ b, g (Functions.coeff B m b) • mon A b ∈ I B := by
  have hideal := fun B : M => exists_ideal_of_coeff (c := fun m b => g (Functions.coeff B m b))
    (fun b b' => by rw [Functions.coeff_basis]; split_ifs <;> simp)
    (fun m e b' => by rw [Functions.coeff_add B B le_rfl]; simp)
  choose I hI hmem using hideal
  refine ⟨I, hI, fun B B' hB => le_of_forall_sub_mem (hI B) (hmem B) fun m => ?_, hmem⟩
  have h1 := sub_mem (hmem B' m) (Submodule.sum_mem (I B') fun b (_ : b ∈ Finset.univ) =>
    Submodule.smul_of_tower_mem (I B') (g (Functions.coeff B m b)) (hmem B' (b : ℕ × ℕ)))
  have h2 : ∀ b', g (Functions.coeff B' m b') =
      ∑ b : B.1, g (Functions.coeff B m b) * g (Functions.coeff B' b b') := fun b' => by
    have h3 := Functions.coeff_add B B' hB m 0 b'
    simp only [add_zero] at h3
    rw [h3, map_sum]
    simp
  simp only [smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, h2, Finset.sum_smul,
    smul_smul] at h1
  rw [Finset.sum_comm] at h1
  simpa using h1

/-- If the ideals of the flags lift, then so do the maps of the ring of functions. -/
theorem exists_comp_eq {A A₀ : Type*} [CommRing A] [Algebra ℂ A] [CommRing A₀] [Algebra ℂ A₀]
    (π : A →ₐ[ℂ] A₀)
    (h : ∀ I₀ : M → Ideal (MvPolynomial (Fin 2) A₀), (∀ B, HasMonomialBasis B.1 (I₀ B)) →
      (∀ B B' : M, B'.1.card ≤ B.1.card → I₀ B ≤ I₀ B') →
      ∃ I : M → Ideal (MvPolynomial (Fin 2) A), (∀ B, HasMonomialBasis B.1 (I B)) ∧
        (∀ B B' : M, B'.1.card ≤ B.1.card → I B ≤ I B') ∧
        ∀ B, (I B).map (MvPolynomial.map (π : A →+* A₀)) = I₀ B)
    (g : Functions M →ₐ[ℂ] A₀) : ∃ f : Functions M →ₐ[ℂ] A, π.comp f = g := by
  obtain ⟨I₀, hI₀, hle₀, hmem₀⟩ := exists_ideals_of_algHom g
  obtain ⟨I, hI, hle, hmap⟩ := h I₀ hI₀ hle₀
  obtain ⟨c, hb, hm, hc⟩ := exists_coeff_of_ideals hI hle
  refine ⟨Functions.lift c hb hm, Functions.algHom_ext fun B m b => ?_⟩
  rw [AlgHom.comp_apply, Functions.lift_coeff]
  have h1 : mon A₀ m - ∑ b, π (c B m b) • mon A₀ b ∈ I₀ B := by
    rw [← hmap]
    have h2 := Ideal.mem_map_of_mem (MvPolynomial.map (π : A →+* A₀)) (hc B m)
    simpa [smul_eq_C_mul, mon] using h2
  obtain ⟨d, -, hd⟩ := hI₀ B (mon A₀ m)
  exact congrFun ((hd (fun b => π (c B m b)) h1).trans (hd _ (hmem₀ B m)).symm) b

/-- **The charts of the Hilbert schemes of points of the plane are smooth.** -/
theorem formallySmooth_singleton (B : Finset (ℕ × ℕ)) :
    Algebra.FormallySmooth ℂ (Functions {B}) := by
  refine .of_comp_surjective fun A _ _ N hN g => exists_comp_eq _ (fun I₀ hI₀ _ => ?_) g
  let _ : Algebra ℚ A := RingHom.toAlgebra ((algebraMap ℂ A).comp (algebraMap ℚ ℂ))
  have hker : RingHom.ker (Ideal.Quotient.mkₐ ℂ N : A →+* A ⧸ N) ^ 2 = ⊥ := by
    rw [← hN]
    congr 1
    exact Ideal.mk_ker
  obtain ⟨I, hI, hmap⟩ := exists_lift_ideal Ideal.Quotient.mk_surjective hker
    (hI₀ ⟨B, Finset.mem_singleton_self B⟩)
  have hB : ∀ B' : ({B} : Finset (Finset (ℕ × ℕ))), B' = ⟨B, Finset.mem_singleton_self B⟩ :=
    fun B' => Subtype.ext (Finset.mem_singleton.1 B'.2)
  exact ⟨fun _ => I, fun B' => hB B' ▸ hI, fun _ _ _ => le_rfl, fun B' => hB B' ▸ hmap⟩

/-- **The charts of the nested Hilbert schemes of the plane are smooth.** -/
theorem formallySmooth_pair {D B : Finset (ℕ × ℕ)} (hcard : B.card = D.card + 1) :
    Algebra.FormallySmooth ℂ (Functions {D, B}) := by
  refine .of_comp_surjective fun A _ _ N hN g => exists_comp_eq _ (fun I₀ hI₀ hle => ?_) g
  let _ : Algebra ℚ A := RingHom.toAlgebra ((algebraMap ℂ A).comp (algebraMap ℚ ℂ))
  have hker : RingHom.ker (Ideal.Quotient.mkₐ ℂ N : A →+* A ⧸ N) ^ 2 = ⊥ := by
    rw [← hN]
    congr 1
    exact Ideal.mk_ker
  let β : ({D, B} : Finset (Finset (ℕ × ℕ))) := ⟨B, by simp⟩
  let δ : ({D, B} : Finset (Finset (ℕ × ℕ))) := ⟨D, by simp⟩
  obtain ⟨J, I, hJI, hJ, hI, hJmap, hImap⟩ := exists_lift_pair Ideal.Quotient.mk_surjective hker
    (hle β δ (by simp [β, δ, hcard])) (hI₀ β) (hI₀ δ) hcard
  have hne : δ ≠ β := fun h => by
    have := congrArg (fun C : ({D, B} : Finset (Finset (ℕ × ℕ))) => C.1.card) h
    simp only [β, δ] at this
    omega
  have hcases : ∀ C : ({D, B} : Finset (Finset (ℕ × ℕ))), C = β ∨ C = δ := fun C => by
    rcases Finset.mem_insert.1 C.2 with h | h
    · exact Or.inr (Subtype.ext h)
    · exact Or.inl (Subtype.ext (Finset.mem_singleton.1 h))
  refine ⟨fun C => if C = β then J else I, fun C => ?_, fun C C' h => ?_, fun C => ?_⟩
  · rcases hcases C with rfl | rfl
    · simpa using hJ
    · simpa [hne] using hI
  · rcases hcases C with rfl | rfl <;> rcases hcases C' with rfl | rfl
    · exact le_rfl
    · simpa [hne] using hJI
    · simp only [β, δ] at h
      omega
    · exact le_rfl
  · rcases hcases C with rfl | rfl
    · beta_reduce
      rw [if_pos rfl]
      exact hJmap
    · beta_reduce
      rw [if_neg hne]
      exact hImap

end Lift

end Supplements.HilbertKTheory

end
