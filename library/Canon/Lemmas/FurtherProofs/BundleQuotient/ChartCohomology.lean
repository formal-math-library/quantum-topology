import Canon.Lemmas.ClassicalLanglands.BunG.Euler.TwoChart
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Coefficients

/-!
# The cohomology of a bundle on two charts

Let `t` be a non-constant element of a curve field.  The first cohomology of a lattice family is the
space of vectors regular where both `t` and `t⁻¹` are finite, modulo those regular where one of them
is.  For the multiples of the poles of the coordinate of a two-chart curve this is the cokernel of
the difference of functions on the charts, and the kernel is the space of sections.

## Main results

* `CurveField.exists_poles`: the poles of an element.
* `CurveField.nonempty_quotient_equiv_H1`: the first cohomology of a lattice family.
* `ClassicalLanglands.Picard.TwoChartCurve.mem_range_iff`: the functions on the overlap.
* `ClassicalLanglands.Picard.TwoChartCurve.nonempty_ker_equiv_H0`,
  `ClassicalLanglands.Picard.TwoChartCurve.nonempty_quotient_equiv_H1`: divisors at infinity.
-/

open AlgebraicSet Module

universe u

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Where `t` is finite, its poles do not change the lattice. -/
theorem mem_divisorLattice_smul_iff₀ {P : Place k K →₀ ℤ} {x : Place k K} (hx : P x = 0) (m : ℤ)
    (z : K) : z ∈ divisorLattice (m • P) x ↔ z ∈ x.ring := by
  rw [divisorLattice, Finsupp.smul_apply, hx, smul_zero, neg_zero, ordGE_zero, mem_regular]

/-- Where `t⁻¹` is finite, the poles of `t` scale the lattice by `t`. -/
theorem mem_divisorLattice_smul_iff₁ {t : K} (ht : t ≠ 0) {P : Place k K →₀ ℤ} {x : Place k K}
    (hx : P x = -ord x t) (m : ℤ) (z : K) :
    z ∈ divisorLattice (m • P) x ↔ (t ^ m)⁻¹ * z ∈ x.ring := by
  rw [divisorLattice, Finsupp.smul_apply, hx, mem_ordGE]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [zero_mem]
  have h := inv_ne_zero (zpow_ne_zero m ht)
  rw [mem_ring_iff x (mul_ne_zero h hz), ord_mul x h hz, ord_inv, ord_zpow, or_iff_right hz,
    smul_eq_mul]
  constructor <;> intro h <;> linarith

variable [IsAlgClosed k] [IsCurveField k K]

/-- An element has a divisor of poles. -/
theorem exists_poles (t : K) : ∃ P : Place k K →₀ ℤ, (∀ x, 0 ≤ P x) ∧
    (∀ x, t ∈ x.ring → P x = 0) ∧ ∀ x, t⁻¹ ∈ x.ring → P x = -ord x t := by
  classical
  refine ⟨Finsupp.ofSupportFinite (fun x => max 0 (-ord x t))
    ((finite_setOf_ord_ne_zero (k := k) t).subset fun x hx h => hx (by simp [h])),
    fun x => le_max_left _ _, fun x hx => ?_, fun x hx => ?_⟩
  · rcases eq_or_ne t 0 with rfl | h0
    · simp [Finsupp.ofSupportFinite]
    · exact max_eq_left (by have := (mem_ring_iff x h0).1 hx; omega)
  · rcases eq_or_ne t 0 with rfl | h0
    · simp [Finsupp.ofSupportFinite]
    · refine max_eq_right ?_
      have := (mem_ring_iff x (inv_ne_zero h0)).1 hx
      rwa [ord_inv] at this

variable {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V}

/-- **The first cohomology on two charts.** -/
theorem nonempty_quotient_equiv_H1 (hL : IsLatticeFamily L) {t : K} (ht : Transcendental k t)
    {E E₀ E₁ : Submodule k V}
    (hE : ∀ e, e ∈ E ↔ ∀ x : Place k K, t ∈ x.ring → t⁻¹ ∈ x.ring → e ∈ L x)
    (hE₀ : ∀ e, e ∈ E₀ ↔ ∀ x : Place k K, t ∈ x.ring → e ∈ L x)
    (hE₁ : ∀ e, e ∈ E₁ ↔ ∀ x : Place k K, t⁻¹ ∈ x.ring → e ∈ L x) :
    Nonempty ((E ⧸ (E₀ ⊔ E₁).comap E.subtype) ≃ₗ[k] H1 L) := by
  classical
  have hinv : ∀ x : Place k K, t ∉ x.ring → t⁻¹ ∈ x.ring := fun x hx =>
    (x.ring.mem_or_inv_mem t).resolve_left hx
  have ht' : Transcendental k t⁻¹ := fun h => ht (inv_inv t ▸ h.inv)
  have hpoles := finite_setOf_notMem (k := k) t
  let Φ : V →ₗ[k] Place k K → V :=
    LinearMap.pi fun x => if t ∈ x.ring then 0 else LinearMap.id
  have hΦt : ∀ x, t ∈ x.ring → ∀ a, Φ a x = 0 := fun x hx a => by simp [Φ, hx]
  have hΦs : ∀ x, t ∉ x.ring → ∀ a, Φ a x = a := fun x hx a => by simp [Φ, hx]
  have hΦ : ∀ a, Φ a ∈ adeles L := fun a => mem_adeles.2 <| hpoles.subset fun x hx hxt => hx (by
    rw [hΦt x hxt]; exact zero_mem _)
  let ψ : E →ₗ[k] H1 L :=
    Submodule.mkQ _ ∘ₗ (Φ.codRestrict (adeles L) hΦ).comp E.subtype
  have hker : LinearMap.ker ψ = (E₀ ⊔ E₁).comap E.subtype := by
    ext ⟨e, he⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    change Φ e ∈ principalPart L ↔ e ∈ E₀ ⊔ E₁
    constructor
    · intro h
      obtain ⟨β, hβ, _, ⟨v, rfl⟩, hsum⟩ := Submodule.mem_sup.1 h
      have hβx : ∀ x, β x = Φ e x - v := fun x => eq_sub_of_add_eq (congrFun hsum x)
      have hv : v ∈ E₀ := (hE₀ v).2 fun x hx => by
        have := mem_boundedAdeles.1 hβ x
        rw [hβx, hΦt x hx, zero_sub] at this
        exact neg_mem_iff.1 this
      refine Submodule.mem_sup.2 ⟨v, hv, e - v, (hE₁ _).2 fun x hx' => ?_, add_sub_cancel _ _⟩
      by_cases hx : t ∈ x.ring
      · exact sub_mem ((hE e).1 he x hx hx') ((hE₀ v).1 hv x hx)
      · have := mem_boundedAdeles.1 hβ x
        rwa [hβx, hΦs x hx] at this
    · intro h
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 h
      refine Submodule.mem_sup.2 ⟨Φ (u + w) - diag k K V u, mem_boundedAdeles.2 fun x => ?_,
        _, ⟨u, rfl⟩, sub_add_cancel _ _⟩
      rw [Pi.sub_apply, diag_apply]
      by_cases hx : t ∈ x.ring
      · rw [hΦt x hx, zero_sub]
        exact neg_mem ((hE₀ u).1 hu x hx)
      · rw [hΦs x hx, add_sub_cancel_left]
        exact (hE₁ w).1 hw x (hinv x hx)
  have hsurj : Function.Surjective ψ := fun q => by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨v, hv⟩ := exists_forall_sub_mem_lattice hL ht ha
    let a' : Place k K → V := fun x => if t ∈ x.ring then 0 else a x - v
    have ha' : a' ∈ adeles L := mem_adeles.2 <| hpoles.subset fun x hx hxt => hx (by
      simp only [a', if_pos hxt]; exact zero_mem _)
    obtain ⟨e, he⟩ := exists_forall_sub_mem_lattice hL ht' ha'
    have heE : e ∈ E := (hE e).2 fun x hx hx' => by
      have := he x hx'
      simpa only [a', if_pos hx, sub_zero] using this
    refine ⟨⟨e, heE⟩, (Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 ?_)⟩
    change Φ e - a ∈ principalPart L
    refine Submodule.mem_sup.2 ⟨Φ e - a + diag k K V v, mem_boundedAdeles.2 fun x => ?_,
      -diag k K V v, neg_mem ⟨v, rfl⟩, add_neg_cancel_right _ _⟩
    simp only [Pi.add_apply, Pi.sub_apply, diag_apply]
    by_cases hx : t ∈ x.ring
    · rw [hΦt x hx, zero_sub, ← sub_eq_neg_add]
      exact hv x hx
    · have := he x (hinv x hx)
      simp only [a', if_neg hx] at this
      rw [hΦs x hx]
      convert this using 1
      abel
  exact ⟨Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ ψ.quotKerEquivOfSurjective hsurj⟩

end CurveField

open CurveField

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] (C : TwoChartCurve k) (K : Type u) [Field K]
  [Algebra k K] [Algebra C.A K] [IsScalarTower k C.A K] [IsFractionRing C.A K] [IsCurveField k K]

/-- The functions on the overlap. -/
theorem mem_range_iff (z : K) : z ∈ Set.range (algebraMap C.A K) ↔
    ∀ x : Place k K, C.coordField K ∈ x.ring → (C.coordField K)⁻¹ ∈ x.ring → z ∈ x.ring := by
  set t := C.coordField K with htdef
  have ht0 : t ≠ 0 := C.coordField_ne_zero K
  constructor
  · rintro ⟨a, rfl⟩ x hx hx'
    obtain ⟨N, hN⟩ := C.exists_isRegularAway_pow_mul₀ K a
    have h := mul_mem (pow_mem hx' N) (hN x hx)
    rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, one_mul] at h
  · intro hz
    let N : ℕ := ∑ x ∈ (finite_setOf_notMem (k := k) t⁻¹).toFinset, (ord x z).natAbs
    obtain ⟨b, hb⟩ := (C.mem_range_iff₀ K (z * t ^ N)).2 fun x hx => by
      by_cases hx' : t⁻¹ ∈ x.ring
      · exact mul_mem (hz x hx hx') (pow_mem hx N)
      · refine mul_mem_ring_of_le x (N := N) ?_ (Or.inr ?_)
        · have h₁ : (ord x z).natAbs ≤ N := Finset.single_le_sum (f := fun x => (ord x z).natAbs)
            (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset _).2 hx')
          omega
        · have h := ord_neg_of_notMem x hx'
          rw [ord_inv] at h
          rw [ord_pow]
          exact le_mul_of_one_le_right (by positivity) (by omega)
    refine ⟨C.i₁ C.s ^ N * C.i₀ b, ?_⟩
    rw [map_mul, map_pow, ← C.coordField_inv, show algebraMap C.A K (C.i₀ b) = z * t ^ N from hb,
      mul_comm z, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, one_mul]

omit [IsAlgClosed k] [Algebra k K] [IsScalarTower k C.A K] [IsFractionRing C.A K]
  [IsCurveField k K] in
/-- The powers of the coordinate in the function field. -/
theorem algebraMap_overlapUnit_zpow (m : ℤ) :
    algebraMap C.A K ↑(C.overlapUnit ^ m) = C.coordField K ^ m := by
  have h := Units.val_zpow_eq_zpow_val (Units.map (algebraMap C.A K : C.A →* K) C.overlapUnit) m
  rwa [← map_zpow] at h

variable {K} {P : Place k K →₀ ℤ} (hP₀ : ∀ x, C.coordField K ∈ x.ring → P x = 0)
  (hP₁ : ∀ x, (C.coordField K)⁻¹ ∈ x.ring → P x = -ord x (C.coordField K)) (m : ℤ)

include hP₁ in
/-- The functions on the second chart, twisted. -/
theorem mem_range_twisted_iff (z : K) :
    (∃ b, algebraMap C.A K (↑(C.overlapUnit ^ m) * C.i₁ b) = z) ↔
      ∀ x : Place k K, (C.coordField K)⁻¹ ∈ x.ring → z ∈ divisorLattice (m • P) x := by
  have ht0 := zpow_ne_zero m (C.coordField_ne_zero K)
  have h : (∃ b, algebraMap C.A K (↑(C.overlapUnit ^ m) * C.i₁ b) = z) ↔
      (C.coordField K ^ m)⁻¹ * z ∈ Set.range fun b => algebraMap C.A K (C.i₁ b) := by
    refine exists_congr fun b => ?_
    rw [map_mul, algebraMap_overlapUnit_zpow, eq_inv_mul_iff_mul_eq₀ ht0]
  rw [h, C.mem_range_iff₁ K]
  exact forall₂_congr fun x hx =>
    (mem_divisorLattice_smul_iff₁ (C.coordField_ne_zero K) (hP₁ x hx) m z).symm

include hP₀ hP₁

/-- **The functions with bounded poles on two charts.** -/
theorem nonempty_ker_equiv_H0 :
    Nonempty (LinearMap.ker (C.twistedDifference m) ≃ₗ[k] H0 (divisorLattice (m • P))) := by
  let l : C.A →ₗ[k] K := (IsScalarTower.toAlgHom k C.A K).toLinearMap
  have hl : Function.Injective l := IsFractionRing.injective C.A K
  let f : LinearMap.ker (C.twistedDifference m) →ₗ[k] K :=
    l ∘ₗ C.i₀.toLinearMap ∘ₗ LinearMap.fst k C.A₀ C.A₁ ∘ₗ Submodule.subtype _
  have hker (p : LinearMap.ker (C.twistedDifference m)) :
      C.i₀ p.1.1 = ↑(C.overlapUnit ^ m) * C.i₁ p.1.2 := sub_eq_zero.1 p.2
  have hf : Function.Injective f := fun p q hpq => by
    have h := C.injective₀ (hl hpq)
    refine Subtype.ext (Prod.ext h (C.injective₁
      ((C.overlapUnit ^ m).isUnit.mul_right_injective ?_)))
    exact (hker p).symm.trans ((congrArg C.i₀ h).trans (hker q))
  have hr : LinearMap.range f = H0 (divisorLattice (m • P)) := by
    ext z
    rw [mem_H0]
    constructor
    · rintro ⟨p, rfl⟩ x
      rcases x.ring.mem_or_inv_mem (C.coordField K) with hx | hx
      · exact (mem_divisorLattice_smul_iff₀ (hP₀ x hx) m _).2
          ((C.mem_range_iff₀ K _).1 ⟨p.1.1, rfl⟩ x hx)
      · exact (C.mem_range_twisted_iff hP₁ m _).1 ⟨p.1.2, congrArg l (hker p).symm⟩ x hx
    · intro hz
      obtain ⟨a, ha⟩ := (C.mem_range_iff₀ K z).2 fun x hx =>
        (mem_divisorLattice_smul_iff₀ (hP₀ x hx) m _).1 (hz x)
      obtain ⟨b, hb⟩ := (C.mem_range_twisted_iff hP₁ m z).2 fun x _ => hz x
      exact ⟨⟨(a, b), sub_eq_zero.2 (hl (ha.trans hb.symm))⟩, ha⟩
  exact ⟨(LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)⟩

/-- **The first cohomology of a divisor at infinity on two charts.** -/
theorem nonempty_quotient_equiv_H1 :
    Nonempty ((C.A ⧸ LinearMap.range (C.twistedDifference m)) ≃ₗ[k]
      H1 (divisorLattice (m • P))) := by
  let l : C.A →ₗ[k] K := (IsScalarTower.toAlgHom k C.A K).toLinearMap
  have hl : Function.Injective l := IsFractionRing.injective C.A K
  let i₁ : C.A₁ →ₗ[k] C.A := LinearMap.mulLeft k (↑(C.overlapUnit ^ m) : C.A) ∘ₗ C.i₁.toLinearMap
  obtain ⟨e⟩ := CurveField.nonempty_quotient_equiv_H1 (isLatticeFamily_divisorLattice (m • P))
    (C.transcendental_coordField K) (E := LinearMap.range l)
    (E₀ := LinearMap.range (l ∘ₗ C.i₀.toLinearMap)) (E₁ := LinearMap.range (l ∘ₗ i₁))
    (fun z => (C.mem_range_iff K z).trans (forall₂_congr fun x hx => forall_congr' fun _ =>
      (mem_divisorLattice_smul_iff₀ (hP₀ x hx) m z).symm))
    (fun z => (C.mem_range_iff₀ K z).trans (forall₂_congr fun x hx =>
      (mem_divisorLattice_smul_iff₀ (hP₀ x hx) m z).symm))
    fun z => C.mem_range_twisted_iff hP₁ m z
  have hr : LinearMap.range (C.twistedDifference m) =
      LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range i₁ := by
    rw [← LinearMap.range_neg i₁, ← LinearMap.range_coprod]
    congr 1
    ext p <;> simp [i₁]
  refine ⟨(Submodule.Quotient.equiv _ _ (LinearEquiv.ofInjective l hl) ?_).trans e⟩
  rw [hr]
  ext ⟨_, x, rfl⟩
  rw [Submodule.mem_map_equiv, Submodule.mem_comap, LinearMap.range_comp _ l,
    LinearMap.range_comp _ l, ← Submodule.map_sup, Submodule.coe_subtype]
  have hx : (LinearEquiv.ofInjective l hl).symm ⟨l x, LinearMap.mem_range_self l x⟩ = x :=
    (LinearEquiv.ofInjective l hl).symm_apply_apply x
  rw [hx]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, he⟩ => hl he ▸ hy⟩

end ClassicalLanglands.Picard.TwoChartCurve
