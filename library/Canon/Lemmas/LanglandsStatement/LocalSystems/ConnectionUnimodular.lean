import Canon.Lemmas.ClassicalLanglands.BunG.Euler.ChartModule
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionChart

/-!
# A bundle with connection on two charts

Let `t` be a non-constant element of a curve field and `E₀`, `E₁` unimodular modules on the parts
where `t` and `t⁻¹` are finite with one localisation, that is a vector bundle with trivialised
determinant given on two charts. A connection regular on both charts is regular at every place,
so one twist `m`, depending only on the rank and the curve, makes `E₀ + t ^ m E₁` the whole
localisation and gives `E₀ ∩ t ^ m E₁` a dimension depending only on `m`, the rank and the curve.

## Main results

* `CurveField.exists_latticeFamily_of_isUnimodular`: the lattices of a bundle on two charts.
* `CurveField.exists_ord_eq_forall_le`: a function with one prescribed order.
* `CurveField.exists_add_eq_of_isUnimodular_connection`,
  `CurveField.finrank_inf_of_isUnimodular_connection`.
-/

open Module AlgebraicSet Function

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- On the places where `t` is finite some element has order exactly `D x` at a given one of them
and at least `D y` at the others. -/
theorem exists_ord_eq_forall_le {t : K} (ht : Transcendental k t) (D : Place k K →₀ ℤ)
    {x : Place k K} (hx : t ∈ x.ring) :
    ∃ h : K, h ≠ 0 ∧ ord x h = D x ∧ ∀ y : Place k K, t ∈ y.ring → h ∈ ordGE y (D y) := by
  classical
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  let E : Place k K →₀ ℤ := -D - Finsupp.single x 1
  have hEx : -E x = D x + 1 := by simp [E]; ring
  have hEy : ∀ y, y ≠ x → -E y = D y := fun y hy => by simp [E, hy]
  let a : Place k K → K := fun y => if y = x then π ^ D x else 0
  obtain ⟨h, hh⟩ := exists_forall_sub_mem_lattice (isLatticeFamily_divisorLattice E) ht
    (a := a) (mem_adeles.2 ((Set.finite_singleton x).subset fun y hy => by
      by_contra h
      exact hy (by simp [a, show y ≠ x from h])))
  have hax : ord x (a x) = D x := by simp [a, ord_zpow, hπ]
  have ha0 : a x ≠ 0 := by simpa [a] using zpow_ne_zero (D x) hπ0
  have hd := hh x hx
  rw [divisorLattice, hEx, mem_ordGE] at hd
  obtain ⟨h0, hord⟩ : h ≠ 0 ∧ ord x h = D x := by
    rcases hd with hd | hd
    · rw [sub_eq_zero] at hd
      exact hd ▸ ⟨ha0, hax⟩
    · rcases eq_or_ne (h - a x) 0 with h' | h'
      · rw [sub_eq_zero] at h'
        exact h' ▸ ⟨ha0, hax⟩
      have hlt : ord x (a x) < ord x (h - a x) := by omega
      have hne : h ≠ 0 := fun h0 => by
        rw [h0, zero_sub, ord_neg] at hlt
        exact lt_irrefl _ hlt
      refine ⟨hne, ?_⟩
      have := ord_add_eq_of_lt x ha0 h' hlt
      rw [add_sub_cancel, hax] at this
      exact this.2
  refine ⟨h, h0, hord, fun y hy => ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · exact mem_ordGE.2 (Or.inr hord.ge)
  · have := hh y hy
    rwa [divisorLattice, hEy y hyx, show a y = 0 by simp [a, hyx], sub_zero] at this

variable {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [FiniteDimensional K V] {n : ℕ} {t : K} {ω : V [⋀^Fin n]→ₗ[K] K} {E₀ E₁ : Submodule k V}

/-- The lattices of a unimodular bundle given on two charts. -/
theorem exists_latticeFamily_of_isUnimodular (hn : finrank K V = n) (ht : Transcendental k t)
    (h₀ : IsUnimodular t ω E₀) (h₁ : IsUnimodular t⁻¹ ω E₁)
    (hloc : ∀ e, (∃ N : ℕ, t ^ N • e ∈ E₀) ↔ ∃ N : ℕ, t⁻¹ ^ N • e ∈ E₁) :
    ∃ L : Place k K → Submodule k V, IsLatticeFamily L ∧
      (⨅ x ∈ {x : Place k K | t ∈ x.ring}, L x) = E₀ ∧
      (⨅ x ∈ {x : Place k K | t⁻¹ ∈ x.ring}, L x) = E₁ ∧
      (∀ x : Place k K, t ∈ x.ring → ∃ b : Basis (Fin n) K V,
        (∀ i, b i ∈ E₀) ∧ L x = basisLattice b x) ∧
      ∀ x : Place k K, t⁻¹ ∈ x.ring → ∃ b : Basis (Fin n) K V,
        (∀ i, b i ∈ E₁) ∧ L x = basisLattice b x := by
  classical
  subst hn
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hch : ∀ x : Place k K, ∃ b : Basis (Fin (finrank K V)) K V,
      (∀ i, b i ∈ (if t ∈ x.ring then E₀ else E₁)) ∧ ω b ≠ 0 ∧ (ω b)⁻¹ ∈ x.ring := fun x => by
    by_cases hx : t ∈ x.ring
    · obtain ⟨b, hb, hb0, -, hbi⟩ := h₀.exists_basis rfl x hx
      exact ⟨b, fun i => by rw [if_pos hx]; exact hb i, hb0, hbi⟩
    · obtain ⟨b, hb, hb0, -, hbi⟩ :=
        h₁.exists_basis rfl x ((x.ring.mem_or_inv_mem t).resolve_left hx)
      exact ⟨b, fun i => by rw [if_neg hx]; exact hb i, hb0, hbi⟩
  choose bx hbx hbx0 hbxi using hch
  let L : Place k K → Submodule k V := fun x => basisLattice (bx x) x
  have hstable : ∀ (b : Basis (Fin (finrank K V)) K V) (x : Place k K),
      ∀ f ∈ x.ring, ∀ v ∈ basisLattice b x, f • v ∈ basisLattice b x :=
    fun b x f hf v hv => smul_mem_basisLattice b hf hv
  -- at a place where both `t` and `t⁻¹` are finite the two charts give the same lattice
  have hcross : ∀ (x : Place k K) (b : Basis (Fin (finrank K V)) K V),
      (∀ e ∈ E₀, e ∈ basisLattice b x) → t ∈ x.ring → t⁻¹ ∈ x.ring →
      ∀ e ∈ E₁, e ∈ basisLattice b x := fun x b hb hx hx' e he => by
    obtain ⟨N, hN⟩ := (hloc e).2 ⟨0, by simpa using he⟩
    rw [show e = t⁻¹ ^ N • t ^ N • e by
      rw [smul_smul, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, one_smul]]
    exact hstable b x _ (pow_mem hx' N) _ (hb _ hN)
  have hbx₀ : ∀ x, t ∈ x.ring → ∀ i, bx x i ∈ E₀ := fun x hx i => by
    have := hbx x i
    rwa [if_pos hx] at this
  have hA₀ : ∀ x, t ∈ x.ring → ∀ e ∈ E₀, e ∈ L x := fun x hx e he =>
    h₀.mem_basisLattice (hbx₀ x hx) hx (hbx0 x) (hbxi x) he
  have hA₁ : ∀ x, t⁻¹ ∈ x.ring → ∀ e ∈ E₁, e ∈ L x := fun x hx' e he => by
    by_cases hx : t ∈ x.ring
    · exact hcross x _ (hA₀ x hx) hx hx' e he
    · exact h₁.mem_basisLattice (fun i => by
        have := hbx x i
        rwa [if_neg hx] at this) hx' (hbx0 x) (hbxi x) he
  have hL₁ : ∀ x, t⁻¹ ∈ x.ring → ∀ b : Basis (Fin (finrank K V)) K V, (∀ i, b i ∈ E₁) →
      ω b ≠ 0 → (ω b)⁻¹ ∈ x.ring → L x = basisLattice b x := fun x hx' b hb hb0 hbi => by
    refine le_antisymm (basisLattice_le _ x (hstable b x) fun i => ?_)
      (basisLattice_le b x (hstable _ x) fun i => hA₁ x hx' _ (hb i))
    by_cases hx : t ∈ x.ring
    · obtain ⟨M, hM⟩ := (hloc (bx x i)).1 ⟨0, by simpa using hbx₀ x hx i⟩
      rw [show bx x i = t ^ M • t⁻¹ ^ M • bx x i by
        rw [smul_smul, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, one_smul]]
      exact hstable b x _ (pow_mem hx M) _ (h₁.mem_basisLattice hb hx' hb0 hbi hM)
    · exact h₁.mem_basisLattice hb hx' hb0 hbi (by have := hbx x i; rwa [if_neg hx] at this)
  obtain ⟨bg, hbg, hbg0⟩ : ∃ b : Basis (Fin (finrank K V)) K V,
      (∀ i, b i ∈ E₀) ∧ ω b ≠ 0 := by
    obtain ⟨m, c, v, -, hv, hsum⟩ := h₀.exists_sum
    obtain ⟨j, hj⟩ : ∃ j, ω (v j) ≠ 0 := by
      by_contra! hne
      simp [hne] at hsum
    obtain ⟨b, hb⟩ := exists_basis_of_volume_ne_zero rfl ω hj
    exact ⟨b, fun i => hb ▸ hv j i, hb ▸ hj⟩
  refine ⟨L, ⟨fun x => ⟨bx x, rfl⟩, bg, ?_⟩, ?_, ?_, fun x hx => ⟨bx x, hbx₀ x hx, rfl⟩,
    fun x hx => ?_⟩
  · refine ((finite_setOf_notMem (k := k) t).union
      (finite_setOf_ord_ne_zero (k := k) (ω bg))).subset fun x hx => ?_
    by_contra hne
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hne
    obtain ⟨hxt, hxo⟩ := hne
    exact hx (le_antisymm
      (basisLattice_le _ x (hstable bg x) fun i => h₀.mem_basisLattice hbg hxt hbg0
        (mem_ring_of_ord_nonneg x (by rw [ord_inv, hxo, neg_zero])) (hbx₀ x hxt i))
      (basisLattice_le bg x (hstable _ x) fun i => hA₀ x hxt _ (hbg i)))
  · refine le_antisymm (fun w hw => h₀.mem_of_forall rfl fun x hx b hb hb0 _ hbi => ?_)
      (le_iInf₂ fun x hx e he => hA₀ x hx e he)
    exact basisLattice_le _ x (hstable b x)
      (fun i => h₀.mem_basisLattice hb hx hb0 hbi (hbx₀ x hx i))
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw x) hx)
  · refine le_antisymm (fun w hw => h₁.mem_of_forall rfl fun x hx b hb hb0 _ hbi => ?_)
      (le_iInf₂ fun x hx e he => hA₁ x hx e he)
    rw [← hL₁ x hx b hb hb0 hbi]
    exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw x) hx
  · obtain ⟨b, hb, hb0, -, hbi⟩ := h₁.exists_basis rfl x hx
    exact ⟨b, hb, hL₁ x hx b hb hb0 hbi⟩

variable [CharZero k] {η : Ω[K⁄k]} {δ : Derivation k K K} {c : Place k K →₀ ℤ} {nabla : V →+ V}

omit [CharZero k] [FiniteDimensional K V] in
/-- A connection that is regular on a chart is regular at each of its places. -/
theorem smul_connection_mem_basisLattice
    (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v) {x : Place k K}
    {b : Basis (Fin n) K V} {h₀ : K} (h0 : h₀ ≠ 0) (hord : ord x h₀ = c x)
    (hb : ∀ i, h₀ • nabla (b i) ∈ basisLattice b x) {v : V} (hv : v ∈ basisLattice b x) {h : K}
    (hh : h ∈ ordGE x (c x)) : h • nabla v ∈ basisLattice b x := by
  have hquot : h / h₀ ∈ x.ring := by
    rcases eq_or_ne h 0 with rfl | hne
    · rw [zero_div]; exact zero_mem x.ring
    refine mem_ring_of_ord_nonneg x ?_
    rw [div_eq_mul_inv, ord_mul x hne (inv_ne_zero h0), ord_inv, hord]
    have := (mem_ordGE.1 hh).resolve_left hne
    omega
  have hsum : nabla v = ∑ i, (δ (b.repr v i) • b i + b.repr v i • nabla (b i)) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hnabla _ _
  rw [hsum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_add, smul_smul, smul_smul]
  refine add_mem (smul_mem_basisLattice b ?_ (self_mem_basisLattice b x i)) ?_
  · rw [← nonneg_placeOrd_iff, (placeOrd x).map_mul]
    refine le_trans (le_of_eq ?_) (add_le_add ((le_placeOrd_iff x _ _).2 hh)
      (neg_le_formDerivation hδ hc x _ ((nonneg_placeOrd_iff x _).2 (hv i))))
    rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
  · rw [show h * b.repr v i = b.repr v i * (h / h₀) * h₀ by field_simp, mul_smul]
    exact smul_mem_basisLattice b (mul_mem (hv i) hquot) (hb i)

omit [CharZero k] in
/-- The lattices of a unimodular bundle with connection on two charts and the regularity of the
connection at every place. -/
theorem exists_regular_latticeFamily (hn : finrank K V = n) (ht : Transcendental k t)
    (h₀ : IsUnimodular t ω E₀) (h₁ : IsUnimodular t⁻¹ ω E₁)
    (hloc : ∀ e, (∃ N : ℕ, t ^ N • e ∈ E₀) ↔ ∃ N : ℕ, t⁻¹ ^ N • e ∈ E₁)
    (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hE₀ : ∀ h, (∀ y : Place k K, t ∈ y.ring → h ∈ ordGE y (c y)) → ∀ e ∈ E₀, h • nabla e ∈ E₀)
    (hE₁ : ∀ h, (∀ y : Place k K, t⁻¹ ∈ y.ring → h ∈ ordGE y (c y)) →
      ∀ e ∈ E₁, h • nabla e ∈ E₁) :
    ∃ L : Place k K → Submodule k V, IsLatticeFamily L ∧
      (∀ x, ∀ v ∈ L x, ∀ h ∈ ordGE x (c x), h • nabla v ∈ L x) ∧
      (⨅ x ∈ {x : Place k K | t ∈ x.ring}, L x) = E₀ ∧
      (⨅ x ∈ {x : Place k K | t⁻¹ ∈ x.ring}, L x) = E₁ := by
  obtain ⟨L, hL, hL₀, hL₁, hb₀, hb₁⟩ := exists_latticeFamily_of_isUnimodular hn ht h₀ h₁ hloc
  refine ⟨L, hL, fun x v hv h hh => ?_, hL₀, hL₁⟩
  by_cases hx : t ∈ x.ring
  · obtain ⟨b, hb, hLx⟩ := hb₀ x hx
    obtain ⟨g, hg0, hgx, hg⟩ := exists_ord_eq_forall_le ht c hx
    rw [hLx] at hv ⊢
    refine smul_connection_mem_basisLattice hδ hc hnabla hg0 hgx (fun i => hLx ▸ ?_) hv hh
    exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hL₀ ▸ hE₀ g hg _ (hb i)) x) hx
  · have hx' := (x.ring.mem_or_inv_mem t).resolve_left hx
    obtain ⟨b, hb, hLx⟩ := hb₁ x hx'
    have ht' : Transcendental k t⁻¹ := fun h => ht (inv_inv t ▸ h.inv)
    obtain ⟨g, hg0, hgx, hg⟩ := exists_ord_eq_forall_le ht' c hx'
    rw [hLx] at hv ⊢
    refine smul_connection_mem_basisLattice hδ hc hnabla hg0 hgx (fun i => hLx ▸ ?_) hv hh
    exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hL₁ ▸ hE₁ g hg _ (hb i)) x) hx'

/-- The divisor of poles of `t`. -/
noncomputable def poleDivisor (t : K) : Place k K →₀ ℤ :=
  (principal t).mapRange (fun z => max (-z) 0) (by simp)

omit [CharZero k] in
/-- The divisor of poles vanishes where `t` is finite, is `-ord t` where `t⁻¹` is, and has
positive degree when `t` is transcendental. -/
theorem poleDivisor_spec (ht : Transcendental k t) :
    (∀ x : Place k K, t ∈ x.ring → poleDivisor t x = 0) ∧
      (∀ x : Place k K, t⁻¹ ∈ x.ring → poleDivisor t x = -ord x t) ∧
        0 < degree (poleDivisor (k := k) t) := by
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have := (mem_ring_iff x ht0).1 hx
    simp only [poleDivisor, Finsupp.mapRange_apply, principal_apply]
    omega
  · have := (mem_ring_iff x (inv_ne_zero ht0)).1 hx
    rw [ord_inv] at this
    simp only [poleDivisor, Finsupp.mapRange_apply, principal_apply]
    omega
  · obtain ⟨x, hx⟩ := exists_notMem_ring (K := K) ht
    have hpos : 0 < poleDivisor t x := by
      have := ord_neg_of_notMem x hx
      simp only [poleDivisor, Finsupp.mapRange_apply, principal_apply]
      omega
    refine Finset.sum_pos' (fun y _ => ?_) ⟨x, Finsupp.mem_support_iff.2 hpos.ne', hpos⟩
    simp [poleDivisor]

/-- **One twist makes the two charts generate.** -/
theorem exists_add_eq_of_isUnimodular_connection (hη : η ≠ 0) (hn : finrank K V = n)
    (ht : Transcendental k t) (h₀ : IsUnimodular t ω E₀) (h₁ : IsUnimodular t⁻¹ ω E₁)
    (hloc : ∀ e, (∃ N : ℕ, t ^ N • e ∈ E₀) ↔ ∃ N : ℕ, t⁻¹ ^ N • e ∈ E₁)
    (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hE₀ : ∀ h, (∀ y : Place k K, t ∈ y.ring → h ∈ ordGE y (c y)) → ∀ e ∈ E₀, h • nabla e ∈ E₀)
    (hE₁ : ∀ h, (∀ y : Place k K, t⁻¹ ∈ y.ring → h ∈ ordGE y (c y)) →
      ∀ e ∈ E₁, h • nabla e ∈ E₁)
    {m : ℤ} (hm : (n + 2 : ℕ) * max (degree c) 0 < 2 * m) {e : V}
    (he : ∃ N : ℕ, t ^ N • e ∈ E₀) : ∃ p ∈ E₀, ∃ q ∈ E₁, p - t ^ m • q = e := by
  obtain ⟨L, hL, hreg, hL₀, hL₁⟩ :=
    exists_regular_latticeFamily hn ht h₀ h₁ hloc hδ hc hnabla hE₀ hE₁
  obtain ⟨hD₀, hD₁, hdeg⟩ := poleDivisor_spec (k := k) ht
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨N, hN⟩ := he
  have hea : ∀ x ∈ {x : Place k K | t ∈ x.ring} ∩ {x | t⁻¹ ∈ x.ring}, e ∈ L x := fun x hx => by
    obtain ⟨b, hb⟩ := hL.exists_basis x
    rw [show e = t⁻¹ ^ N • t ^ N • e by
      rw [smul_smul, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, one_smul], hb]
    refine smul_mem_basisLattice b (pow_mem hx.2 N) ?_
    rw [← hb]
    exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hL₀ ▸ hN) x) hx.1
  obtain ⟨p, q, hp, hq, heq⟩ := exists_sub_smul_eq_of_connection hη hδ hc hL hnabla hreg
    ((finite_setOf_notMem (k := k) t).subset fun x hx => hx) ht0 hD₀ hD₁ hdeg
    (by rwa [hn]) hea
  refine ⟨p, ?_, q, ?_, heq⟩
  · rw [← hL₀]
    exact (Submodule.mem_iInf _).2 fun x => (Submodule.mem_iInf _).2 fun hx => hp x hx
  · rw [← hL₁]
    exact (Submodule.mem_iInf _).2 fun x => (Submodule.mem_iInf _).2 fun hx => hq x hx

/-- **The twisted sections have a dimension depending only on the rank and the twist.** -/
theorem finrank_inf_of_isUnimodular_connection (hη : η ≠ 0) (hn : finrank K V = n)
    (ht : Transcendental k t) (h₀ : IsUnimodular t ω E₀) (h₁ : IsUnimodular t⁻¹ ω E₁)
    (hloc : ∀ e, (∃ N : ℕ, t ^ N • e ∈ E₀) ↔ ∃ N : ℕ, t⁻¹ ^ N • e ∈ E₁)
    (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hE₀ : ∀ h, (∀ y : Place k K, t ∈ y.ring → h ∈ ordGE y (c y)) → ∀ e ∈ E₀, h • nabla e ∈ E₀)
    (hE₁ : ∀ h, (∀ y : Place k K, t⁻¹ ∈ y.ring → h ∈ ordGE y (c y)) →
      ∀ e ∈ E₁, h • nabla e ∈ E₁)
    {m : ℤ} (hm : (n + 2 : ℕ) * max (degree c) 0 < 2 * m) :
    (finrank k ↥(E₀ ⊓ E₁.map ((LinearEquiv.smulOfUnit (R := K) (M := V) (Units.mk0 (t ^ m)
      (zpow_ne_zero m fun h => ht (h ▸ isAlgebraic_zero)))).restrictScalars k).toLinearMap) : ℤ) =
      n * (1 - genus k K + m * degree (poleDivisor (k := k) t) : ℤ) := by
  obtain ⟨L, hL, hreg, hL₀, hL₁⟩ :=
    exists_regular_latticeFamily hn ht h₀ h₁ hloc hδ hc hnabla hE₀ hE₁
  obtain ⟨hD₀, hD₁, hdeg⟩ := poleDivisor_spec (k := k) ht
  rw [← hL₀, ← hL₁]
  subst hn
  exact finrank_inf_of_connection hη hδ hc hL hnabla hreg
    (Set.eq_univ_of_forall fun x => x.ring.mem_or_inv_mem t)
    (fun h : t = 0 => ht (h ▸ isAlgebraic_zero))
    hD₀ hD₁ hdeg hm

end CurveField
