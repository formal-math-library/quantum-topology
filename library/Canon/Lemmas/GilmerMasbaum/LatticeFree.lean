/-
Freeness of lattices with coordinates in `ℤ[ζ, 1/(1 - ζ)]`.
-/
import Canon.Lemmas.RingTheory.Lattice.MaximalPowers
import Canon.Lemmas.WRT.IntegralRing

/-!
# Freeness of lattices squeezed by powers of `1 - ζ`

Let `p` be an odd prime, `A` a primitive `2p`-th root of unity, `ζ = A²` and `h = 1 - ζ`.  A set
of vectors whose coordinates in a basis are, each up to a unit of `O_p`, in `ℤ[ζ, 1/h]`, become
integral after multiplication by one power of `h`, and generate the basis over `ℤ[ζ, 1/h]`, spans
a free `O_p`-module on a basis of the space.

## Main definitions

* `WRT.localizedRing A`: the ring `ℤ[ζ, 1/h]`.

## Main results

* `WRT.mem_localizedRing_iff`, `WRT.inv_sub_inv_mem_localizedRing`: the elements of this ring.
* `WRT.exists_basis_span_eq_of_localized`: freeness.
-/

open Set Module

noncomputable section

namespace WRT

/-- The ring `ℤ[ζ, 1/(1 - ζ)]`, `ζ = A²`. -/
def localizedRing (A : ℂˣ) : Subring ℂ :=
  Subring.closure {(A : ℂ) ^ 2, (1 - (A : ℂ) ^ 2)⁻¹}

variable {p : ℕ} {A : ℂˣ}

/-- The ring `ℤ[ζ]` lies in `ℤ[ζ, 1/h]`. -/
theorem closure_sq_le_localizedRing : Subring.closure {(A : ℂ) ^ 2} ≤ localizedRing A :=
  Subring.closure_mono (singleton_subset_iff.2 (mem_insert _ _))

/-- The inverse of `h` lies in `ℤ[ζ, 1/h]`. -/
theorem inv_one_sub_sq_mem_localizedRing : (1 - (A : ℂ) ^ 2)⁻¹ ∈ localizedRing A :=
  Subring.subset_closure (mem_insert_of_mem _ rfl)

variable [hp : Fact p.Prime]

omit hp in
/-- `h` is not zero. -/
theorem one_sub_sq_ne_zero (hp1 : 1 < p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    1 - (A : ℂ) ^ 2 ≠ 0 :=
  sub_ne_zero.2 ((hA.pow (by omega) rfl).ne_one hp1).symm

omit hp in
/-- An element of `ℤ[ζ, 1/h]` times a power of `h` lies in `ℤ[ζ]`. -/
theorem mem_localizedRing_iff (hne : 1 - (A : ℂ) ^ 2 ≠ 0) {x : ℂ} :
    x ∈ localizedRing A ↔ ∃ j, (1 - (A : ℂ) ^ 2) ^ j * x ∈ Subring.closure {(A : ℂ) ^ 2} := by
  have hh : 1 - (A : ℂ) ^ 2 ∈ Subring.closure {(A : ℂ) ^ 2} :=
    sub_mem (one_mem _) (Subring.subset_closure (mem_singleton _))
  constructor
  · intro hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨0, by rw [pow_zero, one_mul]; exact Subring.subset_closure (mem_singleton _)⟩
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hne]; exact one_mem _⟩
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨j, hj⟩ := ihx
      obtain ⟨k, hk⟩ := ihy
      refine ⟨j + k, ?_⟩
      rw [show (1 - (A : ℂ) ^ 2) ^ (j + k) * (x + y) = (1 - (A : ℂ) ^ 2) ^ k *
        ((1 - (A : ℂ) ^ 2) ^ j * x) + (1 - (A : ℂ) ^ 2) ^ j * ((1 - (A : ℂ) ^ 2) ^ k * y) by ring]
      exact add_mem (mul_mem (pow_mem hh _) hj) (mul_mem (pow_mem hh _) hk)
    | neg x _ ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨j, by simpa using neg_mem hj⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨j, hj⟩ := ihx
      obtain ⟨k, hk⟩ := ihy
      exact ⟨j + k, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem hj hk⟩
  · rintro ⟨j, hj⟩
    rw [show x = (1 - (A : ℂ) ^ 2)⁻¹ ^ j * ((1 - (A : ℂ) ^ 2) ^ j * x) by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, one_mul]]
    exact mul_mem (pow_mem inv_one_sub_sq_mem_localizedRing _) (closure_sq_le_localizedRing hj)

/-- `A` lies in `ℤ[ζ, 1/h]`. -/
theorem coe_mem_localizedRing (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    (A : ℂ) ∈ localizedRing A :=
  closure_sq_le_localizedRing (coe_mem_closure_sq hp2 hA)

/-- The inverse of `A` lies in `ℤ[ζ, 1/h]`. -/
theorem inv_mem_localizedRing (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ((A⁻¹ : ℂˣ) : ℂ) ∈ localizedRing A := by
  have h : ((A⁻¹ : ℂˣ) : ℂ) = (A : ℂ) ^ (2 * p - 1) := by
    rw [Units.val_inv_eq_inv_val]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel (by have := hp.out.pos; omega), hA.pow_eq_one]
  rw [h]
  exact pow_mem (coe_mem_localizedRing hp2 hA) _

/-- The differences `A ^ d - A ^ (-d)`, `p ∤ d`, are units of `ℤ[ζ, 1/h]`. -/
theorem inv_sub_inv_mem_localizedRing (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {d : ℕ}
    (hd : ¬ p ∣ d) : ((A : ℂ) ^ d - ((A⁻¹ : ℂˣ) : ℂ) ^ d)⁻¹ ∈ localizedRing A := by
  set q : ℂ := (A : ℂ) ^ 2
  have hq : IsPrimitiveRoot q p := hA.pow (by have := hp.out.pos; omega) rfl
  obtain ⟨e, he'⟩ : ∃ e, (q ^ d) ^ e = q := by
    have hqd : IsPrimitiveRoot (q ^ d) p :=
      hq.pow_of_coprime d ((hp.out.coprime_iff_not_dvd.2 hd).symm)
    obtain ⟨i, -, hi⟩ := hqd.eq_pow_of_pow_eq_one hq.pow_eq_one
    exact ⟨i, hi⟩
  have hs : (∑ i ∈ Finset.range e, (q ^ d) ^ i) * (q ^ d - 1) = q - 1 := by
    rw [geom_sum_mul, he']
  have hne : q - 1 ≠ 0 := sub_ne_zero.2 (hq.ne_one hp.out.one_lt)
  have hd0 : q ^ d - 1 ≠ 0 := fun h => hne (by rw [← hs, h, mul_zero])
  have hA0 : (A : ℂ) ^ d ≠ 0 := pow_ne_zero _ A.ne_zero
  have key : ((A : ℂ) ^ d - ((A⁻¹ : ℂˣ) : ℂ) ^ d)⁻¹ =
      -((A : ℂ) ^ d * (∑ i ∈ Finset.range e, (q ^ d) ^ i) * (1 - (A : ℂ) ^ 2)⁻¹) := by
    have hmul : ((A : ℂ) ^ d - ((A⁻¹ : ℂˣ) : ℂ) ^ d) * (A : ℂ) ^ d = q ^ d - 1 := by
      rw [sub_mul, ← mul_pow ((A⁻¹ : ℂˣ) : ℂ), Units.inv_mul, one_pow, ← pow_add, ← two_mul,
        pow_mul]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_neg, ← mul_assoc, ← mul_assoc, hmul, mul_comm (q ^ d - 1), hs,
      show 1 - (A : ℂ) ^ 2 = -(q - 1) from (neg_sub _ _).symm, inv_neg, mul_neg, neg_neg,
      mul_inv_cancel₀ hne]
  rw [key]
  refine neg_mem (mul_mem (mul_mem (pow_mem (coe_mem_localizedRing hp2 hA) _)
    (sum_mem fun i _ => pow_mem (pow_mem ?_ _) _)) inv_one_sub_sq_mem_localizedRing)
  exact closure_sq_le_localizedRing (Subring.subset_closure rfl)

/-- An element of `O_p` that lies in `ℤ[ζ, 1/h]` lies in `ℤ[ζ]`. -/
theorem mem_closure_sq_of_mem_localizedRing (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {x : ℂ} (hx : x ∈ integralRing p A) (hx' : x ∈ localizedRing A) :
    x ∈ Subring.closure {(A : ℂ) ^ 2} := by
  have hne := one_sub_sq_ne_zero hp.out.one_lt hA
  obtain ⟨j, hj⟩ := (mem_localizedRing_iff hne).1 hx'
  obtain ⟨π, hπ1, hπ⟩ := exists_retraction_integralRing hp2 hA
  set r : Subring.closure {(A : ℂ) ^ 2} :=
    ⟨1 - (A : ℂ) ^ 2, sub_mem (one_mem _) (Subring.subset_closure rfl)⟩ with hr
  have hfix : ∀ s, π (Subring.inclusion (closure_sq_le_integralRing hA) s) = s := fun s => by
    have := hπ s 1
    rwa [mul_one, hπ1, mul_one] at this
  have h : (r : ℂ) ^ j * (π ⟨x, hx⟩ : ℂ) = (r : ℂ) ^ j * x := by
    have e : Subring.inclusion (closure_sq_le_integralRing hA) ⟨_, hj⟩ =
        Subring.inclusion (closure_sq_le_integralRing hA) (r ^ j) * ⟨x, hx⟩ := Subtype.ext (by simp [hr])
    have := (hfix ⟨_, hj⟩).symm.trans ((congrArg π e).trans (hπ _ _))
    simpa [hr] using (congrArg Subtype.val this).symm
  exact (mul_left_cancel₀ (pow_ne_zero j (show (r : ℂ) ≠ 0 from hne)) h) ▸ SetLike.coe_mem _

/-- Elements of `ℤ[ζ, 1/h]` lie in the field of fractions of `O_p`. -/
theorem localizedRing_le_coefficientField (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    localizedRing A ≤ (coefficientField p A).toSubring := by
  refine Subring.closure_le.2 ?_
  have h : (A : ℂ) ^ 2 ∈ coefficientField p A := Subfield.subset_closure (sq_mem_integralRing hA)
  rintro _ (rfl | rfl)
  · exact h
  · exact (coefficientField p A).inv_mem (sub_mem (one_mem _) h)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι]

/-- **Freeness.** Let `b` be a basis of a complex space in which the vectors of `G` have, each up
to a unit of `O_p`, coordinates in `ℤ[ζ, 1/h]`, and coordinates in `O_p` after multiplication by
one power of `h`, and let `b` lie in the `ℤ[ζ, 1/h]`-span of `G`.  Then the `O_p`-span of `G` is
free on a basis of the space, whose span over the coefficient field holds every vector with
coordinates in that field. -/
theorem exists_basis_span_eq_of_localized (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (b : Basis ι ℂ V) (G : Set V) {M : ℕ}
    (hunit : ∀ v ∈ G, ∃ ε : (integralRing p A)ˣ,
      ∀ i, ((ε : integralRing p A) : ℂ) * b.repr v i ∈ localizedRing A)
    (hbound : ∀ v ∈ G, ∀ i, (1 - (A : ℂ) ^ 2) ^ M * b.repr v i ∈ integralRing p A)
    (hspan : ∀ i, b i ∈ Submodule.span (localizedRing A) G) :
    ∃ (n : ℕ) (e : Basis (Fin n) ℂ V),
      Submodule.span (integralRing p A) (range e) = Submodule.span (integralRing p A) G ∧
        ∀ v, (∀ i, b.repr v i ∈ coefficientField p A) →
          v ∈ Submodule.span (coefficientField p A) (range e) := by
  classical
  set R₀ := Subring.closure {(A : ℂ) ^ 2}
  set h : ℂ := 1 - (A : ℂ) ^ 2
  have hne : h ≠ 0 := one_sub_sq_ne_zero hp.out.one_lt hA
  let _ : Algebra R₀ (integralRing p A) :=
    (Subring.inclusion (closure_sq_le_integralRing hA)).toAlgebra
  have : IsScalarTower R₀ (integralRing p A) V := ⟨fun r s v => by
    show (((Subring.inclusion (closure_sq_le_integralRing hA) r * s : integralRing p A) : ℂ)) • v =
      (r : ℂ) • ((s : ℂ) • v)
    rw [smul_smul]
    rfl⟩
  obtain ⟨π, hπ1, hπ⟩ := exists_retraction_integralRing hp2 hA
  let π' : integralRing p A →ₗ[R₀] R₀ :=
    { toFun := π
      map_add' := π.map_add
      map_smul' := fun r x => hπ r x }
  choose ε hε using hunit
  set S : Set V := range fun v : G => ((ε v.1 v.2 : integralRing p A) : ℂ) • v.1
  -- the spans of the two sets agree
  have hSG : Submodule.span (integralRing p A) S = Submodule.span (integralRing p A) G := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 fun v hv => ?_)
    · rintro _ ⟨⟨v, hv⟩, rfl⟩
      exact Submodule.smul_mem _ (ε v hv : integralRing p A) (Submodule.subset_span hv)
    · have := Submodule.smul_mem _ ((ε v hv)⁻¹ : (integralRing p A)ˣ).val
        (Submodule.subset_span (R := integralRing p A) (s := S) ⟨⟨v, hv⟩, rfl⟩)
      rwa [show (((ε v hv)⁻¹ : (integralRing p A)ˣ).val) •
          (((ε v hv : integralRing p A) : ℂ) • v) =
          ((((ε v hv)⁻¹ : (integralRing p A)ˣ).val * (ε v hv : integralRing p A) :
            integralRing p A) : ℂ) • v by rw [Subring.coe_mul, ← smul_smul]; rfl,
        Units.inv_mul, Subring.coe_one, one_smul] at this
  -- the basis divided by the power of `h`
  let b' : Basis ι ℂ V := b.unitsSMul fun _ => (Units.mk0 h hne ^ M)⁻¹
  have hb' : ∀ i, b i = h ^ M • b' i := fun i => by
    simp only [b', Basis.unitsSMul_apply, Units.smul_def, smul_smul]
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0,
      mul_inv_cancel₀ (pow_ne_zero _ hne), one_smul]
  have hS : S ⊆ Submodule.span R₀ (range b') := by
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    have hc : ∀ i, h ^ M * (((ε v hv : integralRing p A) : ℂ) * b.repr v i) ∈ R₀ := fun i => by
      refine mem_closure_sq_of_mem_localizedRing hp2 hA ?_ (mul_mem (pow_mem
        (closure_sq_le_localizedRing (sub_mem (one_mem _) (Subring.subset_closure rfl))) _)
          (hε v hv i))
      rw [mul_left_comm]
      exact mul_mem (SetLike.coe_mem _) (hbound v hv i)
    have e : ((ε v hv : integralRing p A) : ℂ) • v = ∑ i, (⟨_, hc i⟩ : R₀) • b' i := by
      refine (congrArg (fun w => ((ε v hv : integralRing p A) : ℂ) • w)
        (b.sum_repr v).symm).trans ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb', Subring.smul_def, smul_smul, smul_smul]
      ring_nf
    show ((ε v hv : integralRing p A) : ℂ) • v ∈ Submodule.span R₀ (range b')
    rw [e]
    exact Submodule.sum_smul_mem _ _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  set r : R₀ := ⟨h, sub_mem (one_mem _) (Subring.subset_closure rfl)⟩
  have hN : ∀ v ∈ Submodule.span (localizedRing A) G,
      ∃ j, r ^ j • v ∈ Submodule.span (integralRing p A) G := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact ⟨0, by rw [pow_zero, one_smul]; exact Submodule.subset_span hv⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨j, hj⟩ := ihx
      obtain ⟨k, hk⟩ := ihy
      refine ⟨j + k, ?_⟩
      rw [smul_add]
      refine add_mem ?_ ?_
      · rw [add_comm, pow_add, mul_smul]
        exact Submodule.smul_of_tower_mem _ _ hj
      · rw [pow_add, mul_smul]
        exact Submodule.smul_of_tower_mem _ _ hk
    | smul c v _ ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨j, hj⟩ := (mem_localizedRing_iff hne).1 c.2
      refine ⟨j + k, ?_⟩
      rw [show r ^ (j + k) • c • v = (⟨_, hj⟩ : R₀) • r ^ k • v by
        simp only [Subring.smul_def, Subring.coe_pow, smul_smul, r]
        congr 1
        ring]
      exact Submodule.smul_of_tower_mem _ _ hk
  choose k hk using fun i => hN _ (hspan i)
  let N := Finset.univ.sup k + M
  have hNb : ∀ i, r ^ N • b' i ∈ Submodule.span (integralRing p A) S := fun i => by
    rw [hSG, show N = (Finset.univ.sup k - k i) + (k i + M) by
      have := Finset.le_sup (f := k) (Finset.mem_univ i); omega, pow_add, mul_smul,
      pow_add, mul_smul]
    refine Submodule.smul_of_tower_mem _ _ ?_
    rw [show r ^ M • b' i = b i by rw [hb', Subring.smul_def]; rfl]
    exact hk i
  obtain ⟨e, he, hes⟩ := Submodule.exists_linearIndependent_span_eq_of_retraction π'
    hπ1 (h := r) (by
      have := isMaximal_span_one_sub (p := p) hA
      convert this using 4
      exact Subtype.ext (by simp [r, h]))
    (fun h0 => hne (congrArg Subtype.val h0))
    (b'.linearIndependent.restrict_scalars
      (fun x y hxy => Subtype.ext (by simpa [Subring.smul_def] using hxy)))
    hS hNb
  -- the new family is a basis
  have hG : G ⊆ Submodule.span (integralRing p A) (range e) := fun v hv => by
    rw [hes, hSG]
    exact Submodule.subset_span hv
  have hb : ∀ i, b i ∈ Submodule.span (coefficientField p A) (range e) := fun i => by
    have hle : (Submodule.span (localizedRing A) G : Set V) ⊆
        Submodule.span (coefficientField p A) (range e) := fun v hv => by
      induction hv using Submodule.span_induction with
      | mem v hv =>
        have hv' := hG hv
        clear hv
        induction hv' using Submodule.span_induction with
        | mem v hv => exact Submodule.subset_span hv
        | zero => exact zero_mem _
        | add _ _ _ _ hx hy => exact add_mem hx hy
        | smul c v _ ih =>
          exact Submodule.smul_mem _ (⟨c, Subfield.subset_closure c.2⟩ : coefficientField p A) ih
      | zero => exact zero_mem _
      | add _ _ _ _ hx hy => exact add_mem hx hy
      | smul c v _ ih =>
        exact Submodule.smul_mem _
          (⟨c, localizedRing_le_coefficientField hA c.2⟩ : coefficientField p A) ih
    exact hle (hspan i)
  have htop : ⊤ ≤ Submodule.span ℂ (range e) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.span_le_restrictScalars (coefficientField p A) ℂ _ (hb i)
  let eC : Basis ι ℂ V := basisOfTopLeSpanOfCardEqFinrank e htop
    (Module.finrank_eq_card_basis b).symm
  refine ⟨Fintype.card ι, eC.reindex (Fintype.equivFin ι), ?_, fun v hv => ?_⟩
  · rw [Basis.range_reindex, coe_basisOfTopLeSpanOfCardEqFinrank, hes, hSG]
  · rw [Basis.range_reindex, coe_basisOfTopLeSpanOfCardEqFinrank, ← b.sum_repr v]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (⟨_, hv i⟩ : coefficientField p A) (hb i)

end WRT
