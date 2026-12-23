/-
Galois cocycles with values in a torus are trivial if norms are surjective.
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Cocycles with values in a torus

Let a finite group `G` act on a lattice `L` and on an abelian group `A`. If the first cohomology of
`A` vanishes and every invariant is a norm, for `G` and for its subgroups, then cocycles with values
in the homomorphisms `L → A` are coboundaries. For a group of prime power order the cocycle is a
coboundary on a multiple of the lattice, and stays one on larger sublattices, because the group
fixes an element of every finite quotient; Sylow subgroups give the general case. For a Galois
group acting on the units of the field the conditions are Hilbert 90 and the surjectivity of norms.

## Main results

* `CurveTorsor.exists_eq_of_isPGroup`, `CurveTorsor.exists_eq_of_forall_subgroup`: finite groups.
* `CurveTorsor.exists_forall_eq_div`: tori.
-/

namespace CurveTorsor

variable {G A L : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A] [AddCommGroup L]
  [DistribMulAction G L] {c : G → L →+ A}

/-- A cocycle that is trivial on a subgroup is trivial up to the index. -/
theorem exists_index_nsmul_eq (hc : ∀ g h x, c (g * h) x = c g (h • x) + g • c h x)
    (H : Subgroup G) [H.FiniteIndex] {s : L →+ A} (hs : ∀ h ∈ H, ∀ x, c h x = s (h • x) - h • s x) :
    ∃ s' : L →+ A, ∀ g x, H.index • c g x = s' (g • x) - g • s' x := by
  have := H.fintypeQuotientOfFiniteIndex
  let φ : G → L →+ A := fun g =>
    (c g).comp (DistribSMul.toAddMonoidHom L g⁻¹) - s +
      (DistribSMul.toAddMonoidHom A g).comp (s.comp (DistribSMul.toAddMonoidHom L g⁻¹))
  have hφ : ∀ g x, φ g x = c g (g⁻¹ • x) - s x + g • s (g⁻¹ • x) := fun _ _ => rfl
  have hφH : ∀ g, ∀ h ∈ H, φ (g * h) = φ g := fun g h hh => by
    ext x
    rw [hφ, hφ, hc, hs h hh, mul_inv_rev, mul_smul, mul_smul, smul_inv_smul, smul_sub]
    abel
  have hφg : ∀ g τ x, φ (g * τ) (g • x) = c g x - s (g • x) + g • s x + g • φ τ x :=
    fun g τ x => by
      rw [hφ, hφ, hc, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul, smul_inv_smul, smul_add,
        smul_sub]
      abel
  refine ⟨∑ q : G ⧸ H, φ q.out + H.index • s, fun g x => ?_⟩
  have hsum : ∑ q : G ⧸ H, φ q.out (g • x) =
      H.index • (c g x - s (g • x) + g • s x) + g • ∑ q : G ⧸ H, φ q.out x := by
    rw [← Equiv.sum_comp (MulAction.toPerm g), Finset.smul_sum, Subgroup.index,
      Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq : MulAction.toPerm g q = ((g * q.out : G) : G ⧸ H) := by
      conv_lhs => rw [← q.out_eq']
      rfl
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (g * q.out)
    rw [hq, hh, hφH _ _ h.2, hφg]
  simp only [AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.nsmul_apply,
    smul_add, smul_sub, hsum, smul_comm g H.index]
  abel

/-- A cocycle on a lattice that is trivial on a sublattice is trivial on one more element. -/
theorem exists_extend [Fintype G]
    (h1 : ∀ f : G → A, (∀ g h, f (g * h) = f g + g • f h) → ∃ a, ∀ g, f g = a - g • a)
    (h0 : ∀ b : A, (∀ g : G, g • b = b) → ∃ a, ∑ g : G, g • a = b)
    (hc : ∀ g h x, c (g * h) x = c g (h • x) + g • c h x)
    {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] [DistribMulAction G M]
    {i : M →+ L} (hi : ∀ (g : G) x, i (g • x) = g • i x) (hinj : Function.Injective i)
    {s : M →+ A} (hs : ∀ g x, c g (i x) = s (g • x) - g • s x) [IsAddTorsionFree L]
    {p : ℕ} (hp : p.Prime) {x₀ : L} (hx₀ : x₀ ∉ i.range) {y : M} (hy : i y = p • x₀) {d : G → M}
    (hd : ∀ g, g • x₀ = x₀ + i (d g)) :
    ∃ (s' : M →+ A) (a : A), (∀ g x, c g (i x) = s' (g • x) - g • s' x) ∧ s' y = p • a ∧
      ∀ g, c g x₀ = s' (d g) + a - g • a := by
  have hdm : ∀ g h, d (g * h) = d g + g • d h := fun g h => hinj <| by
    have := hd (g * h)
    rw [mul_smul, hd h, smul_add, hd g, ← hi, add_assoc, ← map_add] at this
    exact (add_left_cancel this).symm
  have hdy : ∀ g, g • y = y + p • d g := fun g => hinj <| by
    rw [hi, hy, smul_comm, hd, smul_add, map_add, hy, map_nsmul]
  obtain ⟨l, hl⟩ : ∃ l : M →ₗ[ℤ] ℤ, ¬ (p : ℤ) ∣ l y := by
    by_contra! h
    let b := Module.Free.chooseBasis ℤ M
    choose m hm using fun j => h (b.coord j)
    refine hx₀ ⟨∑ j, m j • b j, nsmul_right_injective hp.ne_zero ?_⟩
    change p • _ = p • _
    rw [← hy, ← map_nsmul, ← b.sum_repr y, Finset.smul_sum]
    refine congrArg i (Finset.sum_congr rfl fun j _ => ?_)
    rw [← Module.Basis.coord_apply, hm, mul_smul, natCast_zsmul]
  obtain ⟨m, n, hmn⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hl)
  obtain ⟨a₁, ha₁⟩ := h1 (fun g => c g x₀ - s (d g)) fun g h => by
    rw [hc, hd, map_add, hs, hdm, map_add, smul_sub]
    abel
  have ha₁' : ∀ g : G, g • a₁ = a₁ - c g x₀ + s (d g) := fun g => by
    have := ha₁ g
    rw [sub_eq_sub_iff_add_eq_add] at this
    rw [← sub_eq_zero, ← sub_eq_zero.2 this]
    abel
  obtain ⟨a₂, ha₂⟩ := h0 (p • a₁ - s y) fun g => by
    have := hs g y
    rw [hy, map_nsmul, hdy, map_add, map_nsmul, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq'] at this
    rw [smul_sub, smul_comm, ha₁', this]
    simp only [smul_add, smul_sub]
    abel
  let u : M →+ A := AddMonoidHom.mk' (fun x => -((n * l x) • a₂)) fun x x' => by
    rw [map_add, mul_add, add_smul, neg_add]
  let h₀ : M →+ A := ∑ g : G,
    (DistribSMul.toAddMonoidHom A g).comp (u.comp (DistribSMul.toAddMonoidHom M g⁻¹))
  have hh₀ : ∀ x, h₀ x = ∑ g : G, g • u (g⁻¹ • x) := fun x => by
    simp [h₀, AddMonoidHom.finsetSum_apply]
  let a₀ : A := ∑ g : G, g • (m • a₂ + u (d g⁻¹))
  have e1 : ∀ (g : G) x, h₀ (g • x) = g • h₀ x := fun g x => by
    rw [hh₀, hh₀, ← Equiv.sum_comp (Equiv.mulLeft g), Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Equiv.coe_mulLeft, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
  have e2 : ∀ g : G, h₀ (d g) + a₀ = g • a₀ := fun g => by
    rw [hh₀, ← Finset.sum_add_distrib, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft g)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have := hdm (g * τ)⁻¹ g
    rw [mul_inv_rev, inv_mul_cancel_right] at this
    rw [Equiv.coe_mulLeft, ← smul_add, mul_smul, mul_inv_rev, this, map_add]
    congr 2
    abel
  have e3 : p • a₀ - h₀ y = p • a₁ - s y := by
    rw [← ha₂, hh₀, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [smul_comm, ← smul_sub, hdy, map_add, map_nsmul, smul_add, add_sub_add_right_eq_sub,
      show u y = -((n * l y) • a₂) from rfl, sub_neg_eq_add, ← natCast_zsmul, smul_smul, ← add_smul,
      mul_comm (p : ℤ), hmn, one_smul]
  refine ⟨s - h₀, a₁ - a₀, fun g x => ?_, ?_, fun g => ?_⟩
  · rw [hs]
    simp only [AddMonoidHom.sub_apply, e1, smul_sub]
    abel
  · rw [AddMonoidHom.sub_apply, smul_sub, ← sub_eq_zero, ← sub_eq_zero.2 e3]
    abel
  · rw [AddMonoidHom.sub_apply, smul_sub, ← e2, ha₁']
    abel

omit [AddCommGroup A] [DistribMulAction G A] in
/-- A group of prime power order fixes an element of order `p` modulo a sublattice. -/
theorem exists_smul_sub_mem {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) [Module.Finite ℤ L]
    {M : Submodule ℤ L} (hM : ∀ g : G, ∀ x ∈ M, g • x ∈ M) (hne : M ≠ ⊤) {n : ℕ}
    (hn : ∀ x : L, p ^ n • x ∈ M) :
    ∃ x₀ ∉ M, p • x₀ ∈ M ∧ ∀ g : G, g • x₀ - x₀ ∈ M := by
  have hp : p.Prime := Fact.out
  have : Finite (L ⧸ M) := by
    refine Module.finite_of_fg_torsion _ fun q => ?_
    obtain ⟨x, rfl⟩ := M.mkQ_surjective q
    refine ⟨⟨(p ^ n : ℕ), mem_nonZeroDivisors_of_ne_zero (by simp [hp.ne_zero])⟩, ?_⟩
    change ((p ^ n : ℕ) : ℤ) • M.mkQ x = 0
    rw [natCast_zsmul, ← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero _).2 (hn x)
  let T : G → (L ⧸ M) →+ L ⧸ M := fun g =>
    (M.mapQ M (DistribSMul.toAddMonoidHom L g).toIntLinearMap (hM g)).toAddMonoidHom
  have hT : ∀ g x, T g (M.mkQ x) = M.mkQ (g • x) := fun _ _ => rfl
  let W := {q : L ⧸ M // p • q = 0}
  let _ : MulAction G W :=
    { smul g q := ⟨T g q, by rw [← map_nsmul, q.2, map_zero]⟩
      one_smul q := Subtype.ext <| by
        obtain ⟨x, hx⟩ := M.mkQ_surjective q
        change T 1 q = q
        rw [← hx, hT, one_smul]
      mul_smul g h q := Subtype.ext <| by
        obtain ⟨x, hx⟩ := M.mkQ_surjective q
        change T (g * h) q = T g (T h q)
        rw [← hx, hT, hT, hT, mul_smul] }
  have hcard : p ∣ Nat.card W := by
    classical
    obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hne)
    have hex : ∃ k, p ^ k • x ∈ M := ⟨n, hn x⟩
    have hk1 := Nat.find_spec hex
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h => hx ?_
      rwa [h, pow_zero, one_smul] at hk1
    have hk2 := Nat.find_min hex (m := k) (by omega)
    rw [hk, pow_succ', mul_smul] at hk1
    let v : (nsmulAddMonoidHom p : L ⧸ M →+ L ⧸ M).ker := ⟨M.mkQ (p ^ k • x), by
      change p • M.mkQ (p ^ k • x) = 0
      rw [← map_nsmul]
      exact (Submodule.Quotient.mk_eq_zero _).2 hk1⟩
    have hv : addOrderOf v = p := addOrderOf_eq_prime (Subtype.ext v.2) fun h =>
      hk2 ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h))
    rw [← hv]
    exact addOrderOf_dvd_natCard v
  obtain ⟨⟨q, hq⟩, hqG, hq0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hcard
    (a := ⟨0, smul_zero p⟩) fun g => Subtype.ext (map_zero (T g))
  obtain ⟨x, rfl⟩ := M.mkQ_surjective q
  refine ⟨x, fun hx => hq0 (Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 hx).symm), ?_,
    fun g => ?_⟩
  · rw [← map_nsmul] at hq
    exact (Submodule.Quotient.mk_eq_zero _).1 hq
  · exact (Submodule.Quotient.eq M).1 (congrArg Subtype.val (hqG g))

/-- **Cocycles of a group of prime power order.** -/
theorem exists_eq_of_isPGroup [Fintype G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (h1 : ∀ f : G → A, (∀ g h, f (g * h) = f g + g • f h) → ∃ a, ∀ g, f g = a - g • a)
    (h0 : ∀ b : A, (∀ g : G, g • b = b) → ∃ a, ∑ g : G, g • a = b)
    [Module.Free ℤ L] [Module.Finite ℤ L]
    (hc : ∀ g h x, c (g * h) x = c g (h • x) + g • c h x) :
    ∃ s : L →+ A, ∀ g x, c g x = s (g • x) - g • s x := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  have hc1 : ∀ x, c 1 x = 0 := fun x => by simpa using hc 1 1 x
  obtain ⟨s, hs⟩ := exists_index_nsmul_eq hc ⊥ (s := 0) fun h hh x => by
    simp [Subgroup.mem_bot.1 hh, hc1]
  rw [Subgroup.index_bot, hn] at hs
  -- the sublattices on which the cocycle is trivial
  let S : Set (Submodule ℤ L) := {M | (∀ x : L, p ^ n • x ∈ M) ∧
    ∃ (hM : ∀ g : G, ∀ x ∈ M, g • x ∈ M) (s : M →+ A),
      ∀ g (x : M), c g x = s ⟨g • x.1, hM g x x.2⟩ - g • s x}
  have hfree : IsAddTorsionFree L := .of_isTorsionFree ℤ _
  have hS : S.Nonempty := by
    let f : L →ₗ[ℤ] L := (nsmulAddMonoidHom (p ^ n)).toIntLinearMap
    have hf : Function.Injective f := nsmul_right_injective (pow_ne_zero n hp.ne_zero)
    let e := LinearEquiv.ofInjective f hf
    have hgf : ∀ (g : G) x, g • f x = f (g • x) := fun g x => smul_comm g (p ^ n) x
    refine ⟨LinearMap.range f, fun x => ⟨x, rfl⟩, ?_, s.comp e.symm.toLinearMap.toAddMonoidHom, ?_⟩
    · rintro g _ ⟨x, rfl⟩
      exact ⟨g • x, (hgf g x).symm⟩
    · intro g z
      obtain ⟨x, rfl⟩ := e.surjective z
      change c g (f x) = s (e.symm ⟨g • f x, _⟩) - g • s (e.symm (e x))
      rw [e.symm_apply_apply, e.symm_apply_eq.2 (Subtype.ext (hgf g x)), ← hs]
      exact map_nsmul _ _ _
  obtain ⟨M, ⟨hnM, hM, s, hs⟩, hmax⟩ := WellFounded.has_min (α := Submodule ℤ L) wellFounded_gt S hS
  by_cases hne : M = ⊤
  · subst hne
    exact ⟨s.comp Submodule.topEquiv.symm.toLinearMap.toAddMonoidHom, fun g x => hs g ⟨x, trivial⟩⟩
  obtain ⟨x₀, hx₀, hpx, hfix⟩ := exists_smul_sub_mem hG hM hne hnM
  let _ : DistribMulAction G M :=
    { smul g x := ⟨g • x.1, hM g x x.2⟩
      one_smul x := Subtype.ext (one_smul G x.1)
      mul_smul g h x := Subtype.ext (mul_smul g h x.1)
      smul_zero g := Subtype.ext (smul_zero g)
      smul_add g x y := Subtype.ext (smul_add g x.1 y.1) }
  obtain ⟨s', a, hs', hya, ha⟩ := exists_extend h1 h0 hc (i := M.subtype.toAddMonoidHom)
    (fun g x => rfl) Subtype.val_injective hs hp (x₀ := x₀) (y := ⟨p • x₀, hpx⟩)
    (by rintro ⟨x, rfl⟩; exact hx₀ x.2) rfl (d := fun g => ⟨g • x₀ - x₀, hfix g⟩)
    fun g => (add_sub_cancel _ _).symm
  -- the cocycle is trivial on the lattice generated by `M` and `x₀`
  let M' : Submodule ℤ L := M ⊔ Submodule.span ℤ {x₀}
  have hmem : ∀ (m : M) (k : ℤ), m.1 + k • x₀ ∈ M' := fun m k =>
    Submodule.add_mem_sup m.2 (Submodule.smul_mem _ k (Submodule.mem_span_singleton_self x₀))
  let π : M × ℤ →+ M' := AddMonoidHom.mk' (fun z => ⟨z.1 + z.2 • x₀, hmem z.1 z.2⟩) fun z w =>
    Subtype.ext (by simp [add_smul, add_add_add_comm])
  have hπ : Function.Surjective π := by
    rintro ⟨z, hz⟩
    obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨(⟨m, hm⟩, k), rfl⟩
  let t : M × ℤ →+ A := s'.coprod (zmultiplesHom A a)
  have ht : π.ker ≤ t.ker := by
    rintro ⟨m, k⟩ hmk
    have hmk' : m.1 + k • x₀ = 0 := congrArg Subtype.val hmk
    have hk : k • x₀ ∈ M := by
      rw [← neg_eq_of_add_eq_zero_right hmk']
      exact M.neg_mem m.2
    obtain ⟨j, rfl⟩ : (p : ℤ) ∣ k := by
      by_contra h
      obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 h
      refine hx₀ ?_
      rw [← one_smul ℤ x₀, ← huv, add_smul, mul_smul, mul_smul, natCast_zsmul]
      exact M.add_mem (M.smul_mem u hpx) (M.smul_mem v hk)
    obtain rfl : m = -(j • (⟨p • x₀, hpx⟩ : M)) := Subtype.ext <| by
      rw [mul_comm, mul_smul, natCast_zsmul] at hmk'
      exact eq_neg_of_add_eq_zero_left hmk'
    change s' (-(j • (⟨p • x₀, hpx⟩ : M))) + ((p : ℤ) * j) • a = 0
    rw [map_neg, map_zsmul, hya, mul_comm, mul_smul, natCast_zsmul, neg_add_cancel]
  let s'' : M' →+ A := π.liftOfSurjective hπ ⟨t, ht⟩
  have hs'' : ∀ m k h, s'' ⟨m.1 + k • x₀, h⟩ = s' m + k • a := fun m k h =>
    π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hπ) ⟨t, ht⟩ (m, k)
  have hgx : ∀ (g : G) (m : M) (k : ℤ), g • (m.1 + k • x₀) =
      (g • m + k • (⟨g • x₀ - x₀, hfix g⟩ : M) : M).1 + k • x₀ := fun g m k => by
    change _ = g • m.1 + k • (g • x₀ - x₀) + k • x₀
    rw [smul_add, smul_comm, smul_sub, add_assoc, sub_add_cancel]
  refine absurd (hmax M' ⟨fun x => Submodule.mem_sup_left (hnM x), fun g z hz => ?_, s'',
    fun g z => ?_⟩) (not_not.2 (lt_of_le_of_ne le_sup_left fun h => hx₀ ?_))
  · obtain ⟨⟨m, k⟩, hmk⟩ := hπ ⟨z, hz⟩
    obtain rfl : m.1 + k • x₀ = z := congrArg Subtype.val hmk
    rw [hgx]
    exact hmem _ _
  · obtain ⟨⟨m, k⟩, rfl⟩ := hπ z
    change c g (m.1 + k • x₀) = s'' ⟨g • (m.1 + k • x₀), _⟩ - g • s'' ⟨m.1 + k • x₀, _⟩
    simp only [hgx]
    rw [hs'', hs'', map_add, map_zsmul, map_add, map_zsmul, ha, smul_add, smul_comm g k]
    have := hs' g m
    change c g m = _ at this
    rw [this]
    simp only [smul_add, smul_sub]
    abel
  · rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₀)

/-- **Cocycles of a finite group** with values in the homomorphisms of a lattice are trivial if
the two conditions hold for all subgroups. -/
theorem exists_eq_of_forall_subgroup [Finite G]
    (h1 : ∀ (H : Subgroup G) (f : H → A), (∀ g h, f (g * h) = f g + g • f h) →
      ∃ a, ∀ g, f g = a - g • a)
    (h0 : ∀ (H : Subgroup G) [Fintype H] (b : A), (∀ g : H, g • b = b) → ∃ a, ∑ g : H, g • a = b)
    [Module.Free ℤ L] [Module.Finite ℤ L]
    (hc : ∀ g h x, c (g * h) x = c g (h • x) + g • c h x) :
    ∃ s : L →+ A, ∀ g x, c g x = s (g • x) - g • s x := by
  let I : Ideal ℤ :=
    { carrier := {n | ∃ s : L →+ A, ∀ g x, n • c g x = s (g • x) - g • s x}
      add_mem' := by
        rintro m n ⟨s, hs⟩ ⟨t, ht⟩
        refine ⟨s + t, fun g x => ?_⟩
        rw [add_smul, hs, ht, AddMonoidHom.add_apply, AddMonoidHom.add_apply, smul_add]
        abel
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro m n ⟨s, hs⟩
        refine ⟨m • s, fun g x => ?_⟩
        rw [smul_eq_mul, mul_smul, hs, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, smul_sub,
          smul_comm g m] }
  have hI : ∀ p : ℕ, p.Prime → ∃ n : ℕ, (n : ℤ) ∈ I ∧ ¬p ∣ n := fun p hp => by
    have := Fact.mk hp
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have := Fintype.ofFinite P
    obtain ⟨s, hs⟩ := exists_eq_of_isPGroup P.isPGroup' (h1 P) (h0 P) (c := fun g : P => c g)
      fun g h x => hc g h x
    obtain ⟨s', hs'⟩ := exists_index_nsmul_eq hc P fun h hh => hs ⟨h, hh⟩
    exact ⟨_, ⟨s', fun g x => by rw [natCast_zsmul, hs']⟩, P.not_dvd_index⟩
  have h1I : (1 : ℤ) ∈ I := by
    obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
    have hd1 : d.natAbs = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp hpd => by
      obtain ⟨n, hn, hpn⟩ := hI p hp
      rw [hd] at hn
      exact hpn (Int.natCast_dvd_natCast.1
        ((Int.natCast_dvd.2 hpd).trans (Ideal.mem_span_singleton.1 hn)))
    rw [hd]
    exact Ideal.mem_span_singleton.2 (Int.isUnit_iff_natAbs_eq.2 hd1).dvd
  obtain ⟨s, hs⟩ := h1I
  exact ⟨s, fun g x => by rw [← hs, one_smul]⟩

section Field

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

omit [IsGalois K E] in
/-- **Hilbert 90** for the subgroups of a Galois group. -/
theorem exists_eq_div_smul (H : Subgroup (E ≃ₐ[K] E)) (f : H → Eˣ)
    (hf : ∀ g h, f (g * h) = f g * g • f h) : ∃ a, ∀ g, f g = a / g • a := by
  let e := IntermediateField.subgroupEquivAlgEquiv H
  have he : ∀ g (a : Eˣ), e g • a = g • a := fun _ _ => rfl
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
    (f ∘ e.symm) fun g h => by
      rw [Function.comp_apply, map_mul, hf, ← he, e.apply_symm_apply, mul_comm]
      rfl
  refine ⟨β⁻¹, fun g => ?_⟩
  rw [smul_inv', div_inv_eq_mul, mul_comm, ← div_eq_mul_inv, ← he, hβ, Function.comp_apply,
    e.symm_apply_apply]

/-- If norms are surjective, a unit fixed by a subgroup of the Galois group is a product of
conjugates. -/
theorem exists_prod_smul_eq
    (hN : ∀ F : IntermediateField K E, Function.Surjective (Algebra.norm F : E → F))
    (H : Subgroup (E ≃ₐ[K] E)) [Fintype H] (b : Eˣ) (hb : ∀ g : H, g • b = b) :
    ∃ a : Eˣ, ∏ g : H, g • a = b := by
  let e := IntermediateField.subgroupEquivAlgEquiv H
  obtain ⟨a, ha⟩ := hN (IntermediateField.fixedField H)
    ⟨b, fun g => congrArg Units.val (hb g)⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero] at ha
    exact b.ne_zero (congrArg Subtype.val ha).symm
  refine ⟨Units.mk0 a ha0, Units.ext ?_⟩
  have h := congrArg (algebraMap (IntermediateField.fixedField H) E) ha
  rw [Algebra.norm_eq_prod_automorphisms, ← Equiv.prod_comp e.toEquiv] at h
  rw [Units.coe_prod]
  exact h

/-- **Cocycles with values in a torus** are trivial if norms are surjective; `X` is the lattice of
characters, on which the Galois group acts through `ρ`. -/
theorem exists_forall_eq_div {X : Type*}
    (hN : ∀ F : IntermediateField K E, Function.Surjective (Algebra.norm F : E → F))
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : (E ≃ₐ[K] E) →* (X ≃ₗ[ℤ] X))
    (t : (E ≃ₐ[K] E) → Multiplicative X →* Eˣ)
    (ht : ∀ σ τ x, t (σ * τ) (.ofAdd x) =
      t σ (.ofAdd x) * Units.map (σ : E →* E) (t τ (.ofAdd (ρ σ⁻¹ x)))) :
    ∃ s : Multiplicative X →* Eˣ, ∀ σ x, t σ (.ofAdd x) =
      s (.ofAdd x) / Units.map (σ : E →* E) (s (.ofAdd (ρ σ⁻¹ x))) := by
  let _ : DistribMulAction (E ≃ₐ[K] E) X :=
    { smul σ x := ρ σ x
      one_smul x := by change ρ 1 x = x; rw [map_one]; rfl
      mul_smul σ τ x := by change ρ (σ * τ) x = _; rw [map_mul]; rfl
      smul_zero σ := map_zero (ρ σ)
      smul_add σ := map_add (ρ σ) }
  let _ : DistribMulAction (E ≃ₐ[K] E) (Additive Eˣ) :=
    { smul σ a := .ofMul (σ • a.toMul)
      one_smul a := one_smul _ a.toMul
      mul_smul σ τ a := mul_smul σ τ a.toMul
      smul_zero σ := congrArg Additive.ofMul (smul_one σ)
      smul_add σ a b := smul_mul' σ a.toMul b.toMul }
  have hρ : ∀ σ x, ρ σ (ρ σ⁻¹ x) = x := fun σ x => smul_inv_smul σ x
  obtain ⟨s, hs⟩ := exists_eq_of_forall_subgroup (G := E ≃ₐ[K] E) (A := Additive Eˣ)
    (c := fun σ => (t σ).toAdditiveRight.comp (ρ σ).toLinearMap.toAddMonoidHom)
    (fun H f hf => exists_eq_div_smul H (fun g => (f g).toMul) hf)
    (fun H _ b hb => exists_prod_smul_eq hN H b.toMul hb) (fun σ τ x => by
      refine congrArg Additive.ofMul ((ht σ τ _).trans ?_)
      change _ = t σ (.ofAdd (ρ σ (ρ τ x))) * σ • t τ (.ofAdd (ρ τ x))
      rw [show (ρ (σ * τ)).toLinearMap.toAddMonoidHom x = ρ σ (ρ τ x) from mul_smul σ τ x,
        show ρ σ⁻¹ (ρ σ (ρ τ x)) = ρ τ x from inv_smul_smul σ (ρ τ x)]
      rfl)
  refine ⟨AddMonoidHom.toMultiplicativeLeft s, fun σ x => ?_⟩
  have h := hs σ (ρ σ⁻¹ x)
  change Additive.ofMul (t σ (.ofAdd (ρ σ (ρ σ⁻¹ x)))) = s (ρ σ (ρ σ⁻¹ x)) - _ at h
  rw [hρ] at h
  exact h

end Field

end CurveTorsor
