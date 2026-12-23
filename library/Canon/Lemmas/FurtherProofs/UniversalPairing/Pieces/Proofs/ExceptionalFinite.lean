/-
Finitely many exceptional fibres up to conjugation.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.ConeOrders
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.FiniteRoots
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.EdgeClasses
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.Gluing

/-!
# Finitely many exceptional fibres

A group acts on a tree of tori whose vertices are hyperbolic, Seifert or Klein.  An exceptional
fibre fixes exactly one vertex.  At a Seifert vertex it is a root of the fibre, and the image of
such a root modulo the fibre has finite order in a free product of cyclic groups.  At a Klein vertex
it exchanges the two neighbours, and its image modulo the centre is conjugate to one of four
elements.  There is none at a hyperbolic vertex.  So there are finitely many up to conjugation.

## Main results

* `UniversalPairing.IsSeifertVertex.exists_finite_roots`,
  `UniversalPairing.IsKleinVertex.exists_finite_roots`: the exceptional fibres at one vertex.
* `UniversalPairing.exists_finite_isExceptionalMarking`: all exceptional fibres.
-/

open Function SimpleGraph MulAction Subgroup LowDimensionalTopology.SeifertBordered LowDimensionalTopology.Splitting
open Canon.TreeSplitting Monoid

namespace UniversalPairing

/-- The elements of finite order of a free product of cyclic groups are finitely many up to
conjugation. -/
theorem exists_finite_isOfFinOrder {ε : Bool} {g r m : ℕ} {α : Fin r → ℕ} (hα : ∀ i, α i ≠ 0) :
    ∃ F : Set (FactorProduct ε g m α), F.Finite ∧ ∀ x, IsOfFinOrder x → ∃ u, u * x * u⁻¹ ∈ F := by
  classical
  let M := fun x => Multiplicative (ZMod (factorOrder ε g m α x))
  refine ⟨insert 1 (⋃ i, Set.range (CoprodI.of (M := M) (i := .inl i))),
    .insert _ (Set.finite_iUnion fun i => ?_), fun x hx => ?_⟩
  · have : NeZero (α i) := ⟨hα i⟩
    have : Finite (M (.inl i)) := inferInstanceAs (Finite (ZMod (α i)))
    exact Set.finite_range _
  · rcases isEmpty_or_nonempty (Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) with h | h
    · exact ⟨1, .inl (CoprodI.induction_on x (by simp) (fun i => h.elim i) fun a b ha hb => by
        simp_all)⟩
    obtain ⟨f, a, u, rfl⟩ := CoprodI.exists_conj_of_isOfFinOrder (G := M) hx
    refine ⟨u⁻¹, ?_⟩
    rw [show u⁻¹ * (u * CoprodI.of (M := M) a * u⁻¹) * u⁻¹⁻¹ = CoprodI.of (M := M) a by group]
    rcases f with i | f
    · exact .inr (Set.mem_iUnion.2 ⟨i, a, rfl⟩)
    · refine .inl ?_
      have ha : IsOfFinOrder a := by
        rw [← MulAut.conj_apply, ← orderOf_pos_iff, MulEquiv.orderOf_eq,
          orderOf_injective _ (CoprodI.of_injective _), orderOf_pos_iff] at hx
        exact hx
      have ha1 : a = 1 := IsOfFinOrder.eq_one' (G := Multiplicative ℤ) ha
      rw [ha1, map_one]

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v w w' : V} {g t : X}

/-- **The roots of the fibre of a Seifert vertex** that generate their centralisers are finitely
many up to conjugation. -/
theorem IsSeifertVertex.exists_finite_roots (hT : IsTorusTree X T) (hv : IsSeifertVertex T v t) :
    ∃ F : Set X, F.Finite ∧ ∀ x : X, x • v = v → PowerClass.mk x = .mk t →
      centralizer {x} ≤ zpowers x → ∃ h, h * x * h⁻¹ ∈ F := by
  have ht := hv.ne_one
  obtain ⟨ε, γ, r, n, α, β, e, a, hL, -, rfl, -⟩ := hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL.bordered
  obtain ⟨ρ, hρ, hker, -⟩ := exists_toFreeProduct ε γ m α β
  obtain ⟨F, hF, hF'⟩ := exists_finite_isOfFinOrder (ε := ε) (g := γ) (m := m) (α := α)
    fun i => by have := hL.two_le i; omega
  obtain ⟨E, hE, hE'⟩ := exists_finite_of_ker_le (ρ := ρ.comp e.toMonoidHom)
    (hρ.comp e.surjective) hF
  refine ⟨(↑) '' E, hE.image _, fun x hx hxt hc => ?_⟩
  obtain ⟨p, q, hp, hq, h⟩ := PowerClass.mk_eq_mk.1 hxt
  let x' : stabilizer X v := ⟨x, hx⟩
  set t' : stabilizer X v := e.symm fibre
  have h' : x' ^ p = t' ^ q := Subtype.ext h
  have hpow : ∀ n : ℤ, t' ^ n = 1 → n = 0 := fun n hn => hL.fibre_zpow_eq_one (β := β) (by
    rw [← e.apply_symm_apply fibre, ← map_zpow, hn, map_one])
  -- the fibre is a power of the root
  have hcomm : x' * t' = t' * x' := by
    have h1 : x' * t' * x'⁻¹ = t' ^ (sign (e x') : ℤ) := e.injective (by
      rw [map_mul, map_mul, map_inv, map_zpow, e.apply_symm_apply, conj_fibre_bordered])
    have h2 : t' ^ (((sign (e x') : ℤ) - 1) * q) = 1 := by
      rw [sub_one_mul, zpow_sub, zpow_mul, ← h1, conj_zpow, ← h', ← zpow_one_add, add_comm,
        zpow_add_one, mul_inv_cancel_right, mul_inv_cancel]
    have h3 := (mul_eq_zero.1 (hpow _ h2)).resolve_right hq
    rw [sub_eq_zero.1 h3, zpow_one] at h1
    exact mul_inv_eq_iff_eq_mul.1 h1
  obtain ⟨k, hk⟩ := hc (mem_centralizer_singleton_iff.2 (congrArg Subtype.val hcomm).symm)
  have hk' : x' ^ k = t' := Subtype.ext hk
  have hx1 : ¬ IsOfFinOrder x' := fun hfin => hT.mk_ne_mk_one ht (by
    rw [← hxt, hT.torsionFree x ((stabilizer X v).subtype.isOfFinOrder hfin)])
  have hρt : ρ (e t') = 1 := by
    rw [e.apply_symm_apply, ← MonoidHom.mem_ker, hker]
    exact mem_zpowers _
  have hρx : IsOfFinOrder (ρ (e x')) := isOfFinOrder_iff_zpow_eq_one.2 ⟨p, hp, by
    rw [← map_zpow, ← map_zpow, h', map_zpow, map_zpow, hρt, one_zpow]⟩
  have hle : (ρ.comp e.toMonoidHom).ker ≤ zpowers x' := fun y hy => by
    obtain ⟨j, hj⟩ := hker.le hy
    refine ⟨k * j, e.injective ?_⟩
    change e (x' ^ (k * j)) = e y
    rw [zpow_mul, hk', map_zpow, e.apply_symm_apply]
    exact hj
  obtain ⟨h, hh⟩ := hE' x' hx1 hle (hF' _ hρx)
  exact ⟨h, _, hh, rfl⟩

/-- Let `k` exchange the two cosets of a commutative subgroup that has finitely many elements up to
squares.  Then the elements of the other coset are finitely many up to conjugation and the
centre. -/
theorem exists_finite_modCenter {H : Type*} [Group H] {E : Subgroup H}
    (hE : ∀ a ∈ E, ∀ b ∈ E, Commute a b) {R : Set H} (hR : R.Finite) (hRE : R ⊆ E)
    (hsq : ∀ e ∈ E, ∃ r ∈ R, ∃ d ∈ E, e = r * (d * d)) {k : H}
    (hk : ∀ h, h ∈ E ∨ k⁻¹ * h ∈ E) (hkk : k * k ∈ E) (hkE : ∀ e ∈ E, k⁻¹ * e * k ∈ E) :
    ∃ F : Set (H ⧸ center H), F.Finite ∧ ∀ x ∉ E, ∃ u, u * (x : H ⧸ center H) * u⁻¹ ∈ F := by
  refine ⟨(fun r => ((k * r : H) : H ⧸ center H)) '' R, hR.image _, fun x hx => ?_⟩
  obtain ⟨r, hr, d, hd, e⟩ := hsq _ ((hk x).resolve_left hx)
  refine ⟨(d : H), r, hr, ?_⟩
  have hc : k⁻¹ * d * k * d ∈ center H := by
    have h1 : k * d * k = k * k * (k⁻¹ * d * k) := by group
    have h2 : k * d * k * d = d * (k * d * k) := by
      rw [h1]
      exact hE _ (mul_mem hkk (hkE d hd)) _ hd
    have hkc : Commute k (k⁻¹ * d * k * d) := mul_left_cancel (a := k) (by
      calc k * (k * (k⁻¹ * d * k * d)) = k * d * k * d := by group
        _ = d * (k * d * k) := h2
        _ = k * (k⁻¹ * d * k * d * k) := by group)
    refine mem_center_iff.2 fun h => ?_
    rcases hk h with h1 | h1
    · exact hE _ h1 _ (mul_mem (hkE d hd) hd)
    · have := hkc.mul_left (hE _ h1 _ (mul_mem (hkE d hd) hd))
      rwa [mul_inv_cancel_left] at this
  have hx' : x = k * (r * (d * d)) := by rw [← e, mul_inv_cancel_left]
  refine QuotientGroup.eq.2 (?_ : (k * r)⁻¹ * (d * x * d⁻¹) ∈ center H)
  have h3 : r * d = d * r := hE _ (hRE hr) _ hd
  convert hc using 1
  rw [hx']
  calc (k * r)⁻¹ * (d * (k * (r * (d * d))) * d⁻¹) = r⁻¹ * (k⁻¹ * d * k) * (r * d) := by group
    _ = r⁻¹ * ((k⁻¹ * d * k * d) * r) := by rw [h3]; group
    _ = k⁻¹ * d * k * d := by
      rw [← hE _ (hRE hr) _ (mul_mem (hkE d hd) hd), inv_mul_cancel_left]

/-- **The elements of a Klein vertex** that exchange its neighbours and generate their centralisers
are finitely many up to conjugation. -/
theorem IsKleinVertex.exists_finite_roots (hT : IsTorusTree X T) (hv : IsKleinVertex X T v) :
    ∃ F : Set X, F.Finite ∧ ∀ x : X, x • v = v → (∀ w, T.Adj v w → x • w ≠ w) →
      centralizer {x} ≤ zpowers x → ∃ h, h * x * h⁻¹ ∈ F := by
  obtain ⟨k, b, hk, hb, hkb, hall, -⟩ := hv
  obtain ⟨ε⟩ := hT.edge hb
  let f : Multiplicative (ℤ × ℤ) →* stabilizer X v :=
    (inclusion inf_le_left).comp ε.symm.toMonoidHom
  have hf : ∀ h : stabilizer X v, h ∈ f.range ↔ (h : X) • b = b := fun h => by
    constructor
    · rintro ⟨z, rfl⟩
      exact (ε.symm z).2.2
    · exact fun hh => ⟨ε ⟨h, h.2, hh⟩, Subtype.ext (congrArg
        (fun z : ↥(stabilizer X v ⊓ stabilizer X b) => (z : X)) (ε.symm_apply_apply _))⟩
  have hadj : ∀ (h : stabilizer X v) {w}, T.Adj v w → T.Adj v ((h : X) • w) := fun h w hw => by
    have := hT.smul_adj (h : X) hw
    rwa [mem_stabilizer_iff.1 h.2] at this
  let k' : stabilizer X v := ⟨k, hk⟩
  obtain ⟨F, hF, hF'⟩ := exists_finite_modCenter (E := f.range) (k := k')
    (R := f '' ((fun z : ℤ × ℤ => .ofAdd z) '' ({0, 1} ×ˢ {0, 1}))) (by
      rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩
      exact (Commute.all y z).map f) (((Set.toFinite _).image _).image _) (by
      rintro _ ⟨z, -, rfl⟩
      exact ⟨z, rfl⟩) (by
      rintro _ ⟨z, rfl⟩
      obtain ⟨⟨p, q⟩, rfl⟩ := Multiplicative.ofAdd.surjective z
      refine ⟨_, ⟨_, ⟨(p % 2, q % 2), ⟨Int.emod_two_eq p, Int.emod_two_eq q⟩, rfl⟩, rfl⟩,
        f (.ofAdd (p / 2, q / 2)), ⟨_, rfl⟩, ?_⟩
      rw [← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add]
      congr 2
      ext <;> simp <;> omega) (fun h => by
      rw [hf, hf]
      rcases hall _ (hadj h hb) with h1 | h1
      · exact .inl h1
      · refine .inr ?_
        rw [coe_mul, mul_smul, h1, coe_inv, inv_smul_smul]) (by
      rw [hf, coe_mul, mul_smul]
      exact (hall _ (hadj k' (hadj k' hb))).resolve_right fun h => hkb (smul_left_cancel k h)) (by
      intro e he
      rw [hf] at he ⊢
      have h1 : (e : X) • k • b = k • b := (hall _ (hadj e (hadj k' hb))).resolve_left fun h =>
        hkb (smul_left_cancel (e : X) (h.trans he.symm))
      rw [coe_mul, coe_mul, mul_smul, mul_smul, h1, coe_inv, inv_smul_smul])
  obtain ⟨E, hE, hE'⟩ := exists_finite_of_ker_le (QuotientGroup.mk'_surjective _) hF
  refine ⟨(↑) '' E, hE.image _, fun x hx hxw hc => ?_⟩
  let x' : stabilizer X v := ⟨x, hx⟩
  have hx1 : ¬ IsOfFinOrder x' := fun hfin => hxw b hb (by
    rw [hT.torsionFree x ((stabilizer X v).subtype.isOfFinOrder hfin), one_smul])
  have hle : (QuotientGroup.mk' (center (stabilizer X v))).ker ≤ zpowers x' := fun y hy => by
    rw [QuotientGroup.ker_mk', mem_center_iff] at hy
    obtain ⟨j, hj⟩ := hc (mem_centralizer_singleton_iff.2 (congrArg Subtype.val (hy x')).symm)
    exact ⟨j, Subtype.ext hj⟩
  obtain ⟨h, hh⟩ := hE' x' hx1 hle (hF' x' ((hf x').not.2 (hxw b hb)))
  exact ⟨h, _, hh, rfl⟩

variable (hT : IsTorusTree X T)
  (hV : ∀ v, IsLatticeVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
  {C : Set (PowerClass X)} (hC : ∀ c ∈ C, ∃ v t, IsSeifertVertex T v t ∧ c = PowerClass.mk t)
include hT hV hC

/-- The exceptional fibres at one vertex are finitely many up to conjugation. -/
theorem exists_finite_exceptional_at (u : V) : ∃ F : Set X, F.Finite ∧ ∀ x : X, .mk x ∈ C →
    centralizer {x} ≤ zpowers x → (∀ w : V, x • w = w ↔ w = u) → ∃ h, h * x * h⁻¹ ∈ F := by
  -- a member of the class fixes two neighbours of the vertex
  have key : ∀ x : X, .mk x ∈ C → (∀ w : V, x • w = w ↔ w = u) →
      (∃ t, IsSeifertVertex T u t ∧ PowerClass.mk x = .mk t) ∨ ∃ (g : X) (a b : V), g ≠ 1 ∧
        PowerClass.mk x = .mk g ∧ g • u = u ∧ T.Adj u a ∧ T.Adj u b ∧ a ≠ b ∧ g • a = a ∧
          g • b = b := fun x hx hu => by
    obtain ⟨v, t, hv, e⟩ := hC _ hx
    rcases eq_or_ne u v with rfl | huv
    · exact .inl ⟨t, hv, e⟩
    obtain ⟨m, hm, hxm⟩ := (PowerClass.meets_mk (K := stabilizer X v)).1 ⟨t, hv.smul_eq, e.symm⟩
    have hxu : x • u = u := (hu u).2 rfl
    obtain ⟨a, ha, -, hfix⟩ := hT.exists_adj huv
    have hga : x ^ m • a = a := hfix _ (zpow_mem (mem_stabilizer_iff.2 hxu) m) hxm
    refine .inr ⟨x ^ m, a, x • a, fun h => huv ?_, (PowerClass.mk_zpow x hm).symm,
      zpow_mem (mem_stabilizer_iff.2 hxu) m, ha, ?_, fun h => ha.ne ((hu a).1 h.symm).symm, hga, ?_⟩
    · rw [← (hu v).1]
      rw [hT.torsionFree x (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, h⟩), one_smul]
    · have := hT.smul_adj x ha
      rwa [hxu] at this
    · rw [smul_smul, ← zpow_add_one, add_comm, zpow_one_add, mul_smul, hga]
  rcases hV u with h | ⟨s, h⟩ | h
  · refine ⟨∅, Set.finite_empty, fun x hx _ hu => False.elim ?_⟩
    obtain ⟨t, ht, -⟩ | ⟨g, a, b, hg, -, hgu, ha, hb, hab, hga, hgb⟩ := key x hx hu
    · exact h.isEmpty_fibreClass.false ht.exists_fibreClass.choose
    · exact hab (h.eq_of_smul_eq ha hb hg hgu hga hgb)
  · obtain ⟨F, hF, hF'⟩ := h.exists_finite_roots hT
    refine ⟨F, hF, fun x hx hc hu => hF' x ((hu u).2 rfl) ?_ hc⟩
    obtain ⟨t, ht, e⟩ | ⟨g, a, b, hg, e, hgu, ha, hb, hab, hga, hgb⟩ := key x hx hu
    · exact e.trans (ht.mk_eq h)
    · exact e.trans (h.mk_eq_mk ha hb hab hg hgu hga hgb)
  · obtain ⟨F, hF, hF'⟩ := h.exists_finite_roots hT
    exact ⟨F, hF, fun x hx hc hu => hF' x ((hu u).2 rfl) (fun w hw e => hw.ne ((hu w).1 e).symm) hc⟩

/-- **There are finitely many exceptional fibres up to conjugation.** -/
theorem exists_finite_isExceptionalMarking (hCs : ∀ (g : X), ∀ c ∈ C, g • c ∈ C) :
    ∃ F : Set (Multiplicative ℤ →* X), F.Finite ∧ ∀ θ, IsExceptionalMarking C θ →
      ∃ g : X, (MulAut.conj g).toMonoidHom.comp θ ∈ F := by
  have := hT.finite_quotient
  choose F hF hF' using fun u => exists_finite_exceptional_at hT hV hC u
  refine ⟨zpowersHom X '' ⋃ q : orbitRel.Quotient X V, F q.out,
    (Set.finite_iUnion fun q => hF _).image _, fun θ hθ => ?_⟩
  set x := θ (.ofAdd 1)
  have hE : ∀ ⦃v w : V⦄, T.Adj v w → ¬ IsCyclic ↥(stabilizer X v ⊓ stabilizer X w) :=
    fun v w h hcyc => by
      obtain ⟨e⟩ := hT.edge h
      exact not_isAddCyclic_prod_of_infinite_nontrivial ℤ ℤ
        (isCyclic_multiplicative_iff.1 (isCyclic_of_surjective e e.surjective))
  obtain ⟨v, t, hv, e⟩ := hC _ hθ.mem
  obtain ⟨u, hu, huniq⟩ := hθ.existsUnique_smul_eq hT.isCommutativeTree hE
    (fun g _ _ h => hT.smul_ne g h) (v := v) ⟨t, hv.smul_eq, e.symm⟩
  obtain ⟨g, hg⟩ : ∃ g : X, g • u = (Quotient.mk (orbitRel X V) u).out :=
    orbitRel_apply.1 (Quotient.mk_out u)
  have hc : centralizer {g * x * g⁻¹} ≤ zpowers (g * x * g⁻¹) := fun y hy => by
    rw [mem_centralizer_singleton_iff] at hy
    obtain ⟨k, hk⟩ := mem_zpowers_of_mem_range (hθ.centralizer_eq.le (x := g⁻¹ * y * g)
      (mem_centralizer_singleton_iff.2 (by
        calc g⁻¹ * y * g * x = g⁻¹ * (y * (g * x * g⁻¹)) * g := by group
          _ = x * (g⁻¹ * y * g) := by rw [hy]; group)))
    refine ⟨k, (conj_zpow ..).trans ?_⟩
    rw [show x ^ k = g⁻¹ * y * g from hk]
    group
  have hfix : ∀ w : V, (g * x * g⁻¹) • w = w ↔ w = (Quotient.mk (orbitRel X V) u).out := fun w => by
    rw [← hg, ← inv_smul_eq_iff, mul_smul, mul_smul, ← eq_inv_smul_iff (g := g)]
    exact ⟨fun h => huniq _ h, fun h => by rw [h, hu]⟩
  obtain ⟨h, hh⟩ := hF' _ _ (hCs g _ hθ.mem) hc hfix
  refine ⟨h * g, _, Set.mem_iUnion.2 ⟨_, hh⟩, MonoidHom.ext_mint ?_⟩
  simp [mul_assoc]

end UniversalPairing
