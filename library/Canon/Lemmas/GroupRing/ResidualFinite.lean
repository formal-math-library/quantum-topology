import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Residual finiteness of the group ring of a finitely generated commutative group

Let `H` be a finitely generated commutative group and `J` an ideal of `ℤ[H]`.  An element of `ℤ[H]`
whose image in `ℤ[H ⧸ N]` lies in the image of `J` for every subgroup `N` of finite index lies in
`J` (`GroupRing.mem_of_forall_finiteIndex_mem_map`).

The proof: `A = ℤ[H] ⧸ J` is a finitely generated commutative ring.  A non-zero element `a` of such
a ring survives in a finite quotient ring (`GroupRing.exists_finite_quotient_notMem`): its
annihilator lies in a maximal ideal `m`, Krull's intersection theorem gives `a ∉ m ^ n` for some
`n`, and `A ⧸ m ^ n` is finite because the field `A ⧸ m` is
(`GroupRing.finite_of_field_of_finiteType_int`).  The group `H` acts on a finite quotient ring
through a finite quotient group `H ⧸ N`, so that the quotient map factors through `ℤ[H ⧸ N]`.
-/

namespace GroupRing

/-- The ring of integers is a Jacobson ring: the zero ideal is the intersection of the maximal
ideals, and every other prime ideal is maximal. -/
theorem isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hb : P = ⊥
  · subst hb
    refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
    rcases Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 hx 3) with h | h <;>
      · rw [Ideal.mem_bot]; omega
  · have := hP.isMaximal hb
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A field that is finitely generated as a ring is finite. -/
theorem finite_of_field_of_finiteType_int (K : Type*) [Field K] [Algebra ℤ K]
    [Algebra.FiniteType ℤ K] : Finite K := by
  have := isJacobsonRing_int
  have hfin : @Module.Finite ℤ K _ _ Algebra.toModule :=
    finite_of_finite_type_of_isJacobsonRing ℤ K
  have hint : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
  have hninj : ¬ Function.Injective (algebraMap ℤ K) := fun hinj =>
    Int.not_isField (isField_of_isIntegral_of_isField hinj (Field.toIsField K))
  obtain ⟨n, hn, hn0⟩ : ∃ n : ℤ, algebraMap ℤ K n = 0 ∧ n ≠ 0 := by
    rw [injective_iff_map_eq_zero] at hninj
    push Not at hninj
    exact hninj
  refine @Module.finite_of_fg_torsion K _ Algebra.toModule hfin
    fun x => ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn0⟩, ?_⟩
  exact (Algebra.smul_def n x).trans (by rw [hn, zero_mul])

/-- In a finitely generated commutative ring, the quotient by a power of a maximal ideal is
finite. -/
theorem finite_quotient_pow_of_isMaximal (A : Type*) [CommRing A] [Algebra ℤ A]
    [Algebra.FiniteType ℤ A] (m : Ideal A) [hm : m.IsMaximal] (n : ℕ) : Finite (A ⧸ m ^ n) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  have hft : @Algebra.FiniteType ℤ (A ⧸ m) _ _ (Ideal.Quotient.algebra ℤ) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) (Ideal.Quotient.mkₐ_surjective ℤ m)
  have : Finite (A ⧸ m) :=
    @finite_of_field_of_finiteType_int (A ⧸ m) (Ideal.Quotient.field m)
      (Ideal.Quotient.algebra ℤ) hft
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian m) n

/-- A finitely generated commutative ring is residually finite: a non-zero element has non-zero
image in some finite quotient ring. -/
theorem exists_finite_quotient_notMem (A : Type*) [CommRing A] [Algebra ℤ A]
    [Algebra.FiniteType ℤ A] {a : A} (ha : a ≠ 0) : ∃ I : Ideal A, Finite (A ⧸ I) ∧ a ∉ I := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  -- the annihilator of `a` is a proper ideal
  let ann : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A A a)
  have hann : ∀ r : A, r ∈ ann ↔ r * a = 0 := fun r => by
    simp [ann, LinearMap.mem_ker]
  have hne : ann ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, hann, one_mul]
    exact ha
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal ann hne
  -- Krull's intersection theorem
  have hnot : a ∉ (⨅ i : ℕ, m ^ i • ⊤ : Submodule A A) := by
    rw [Ideal.mem_iInf_smul_pow_eq_bot_iff]
    rintro ⟨r, hr⟩
    have h1 : (1 - (r : A)) ∈ ann := by
      rw [hann, sub_mul, one_mul, sub_eq_zero]
      exact hr.symm
    have h2 : (1 : A) ∈ m := by
      have := m.add_mem (hle h1) r.2
      simpa using this
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h2)
  rw [Submodule.mem_iInf, not_forall] at hnot
  obtain ⟨i, hi⟩ := hnot
  refine ⟨m ^ i, finite_quotient_pow_of_isMaximal A m i, ?_⟩
  simpa using hi

/-- **Residual finiteness** of quotients of the group ring of a finitely generated commutative
group `H`: an element `y` of `ℤ[H]` whose image in `ℤ[H ⧸ N]` lies in the image of the ideal `J`,
for every subgroup `N` of finite index, lies in `J`. -/
theorem mem_of_forall_finiteIndex_mem_map {H : Type*} [CommGroup H] [Group.FG H]
    (J : Ideal (MonoidAlgebra ℤ H)) (y : MonoidAlgebra ℤ H)
    (h : ∀ N : Subgroup H, N.FiniteIndex →
      MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' N) y ∈
        Ideal.map (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' N)) J) : y ∈ J := by
  by_contra hy
  have hft : @Algebra.FiniteType ℤ (MonoidAlgebra ℤ H ⧸ J) _ _ (Ideal.Quotient.algebra ℤ) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ J) (Ideal.Quotient.mkₐ_surjective ℤ J)
  have ha : Ideal.Quotient.mk J y ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨I, hI, hyI⟩ :=
    @exists_finite_quotient_notMem (MonoidAlgebra ℤ H ⧸ J) _ (Ideal.Quotient.algebra ℤ) hft _ ha
  -- the finite ring `B` and the quotient map `ψ : ℤ[H] → B`
  let ψ : MonoidAlgebra ℤ H →+* (MonoidAlgebra ℤ H ⧸ J) ⧸ I :=
    (Ideal.Quotient.mk I).comp (Ideal.Quotient.mk J)
  have hψJ : ∀ x ∈ J, ψ x = 0 := fun x hx => by
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  have hψy : ψ y ≠ 0 := by
    simpa [ψ, Ideal.Quotient.eq_zero_iff_mem] using hyI
  -- `H` acts through a finite quotient
  let φ₀ : H →* (MonoidAlgebra ℤ H ⧸ J) ⧸ I :=
    (ψ : MonoidAlgebra ℤ H →* _).comp (MonoidAlgebra.of ℤ H)
  let φ : H →* ((MonoidAlgebra ℤ H ⧸ J) ⧸ I)ˣ := φ₀.toHomUnits
  have hN : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
  have hker : φ.ker ≤ φ₀.ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    have := congrArg (Units.val) hg
    simpa [φ] using this
  -- `ψ` factors through `ℤ[H ⧸ N]`
  let ψ' : MonoidAlgebra ℤ (H ⧸ φ.ker) →+* (MonoidAlgebra ℤ H ⧸ J) ⧸ I :=
    (MonoidAlgebra.lift ℤ _ (H ⧸ φ.ker) (QuotientGroup.lift φ.ker φ₀ hker) :
      MonoidAlgebra ℤ (H ⧸ φ.ker) →ₐ[ℤ] (MonoidAlgebra ℤ H ⧸ J) ⧸ I)
  have hfac : ψ'.comp (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' φ.ker)) = ψ := by
    refine MonoidAlgebra.ringHom_ext (fun r => ?_) (fun g => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int
        ((ψ'.comp (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' φ.ker))).comp
          MonoidAlgebra.singleOneRingHom) (ψ.comp MonoidAlgebra.singleOneRingHom)) r
    · simp [ψ', φ₀, MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single]
  apply hψy
  have h2 := Ideal.mem_map_of_mem ψ' (h φ.ker hN)
  rw [Ideal.map_map, hfac, (Ideal.map_eq_bot_iff_le_ker ψ).mpr fun x hx => hψJ x hx,
    Ideal.mem_bot] at h2
  rw [← hfac]
  exact h2

end GroupRing
