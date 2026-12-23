/-
The flats of the vertex groups of a tree of tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.CyclicCentraliser
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.CyclicExtension
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.DiscreteTranslations
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.CrossingTori
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FibreKinds

/-!
# Flats of the vertex groups

The group of a three-manifold acts on the tree of a least family of tori.  This file finds the flats
in the stabilisers of the vertices.  At a hyperbolic vertex a flat is in the group of one edge.  At
a Klein vertex it is the group of the two edges.  At a Seifert vertex an element that is in no class
of the fibre is in at most one flat: modulo the fibre its centraliser is cyclic.

## Main results

* `UniversalPairing.IsFlat.eq_of_hom`: flats of a group that maps to a cyclic one.
* `UniversalPairing.IsLatticeVertex.exists_adj`, `UniversalPairing.IsSeifertVertex.eq_of_isFlat`,
  `UniversalPairing.IsKleinVertex.smul_eq_of_isFlat`: the three kinds of vertices.
-/

open Function SimpleGraph MulAction LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

section Groups

variable {G : Type*} [Group G]

/-- A flat contains what commutes with it. -/
theorem IsFlat.mem {P : Subgroup G} (hP : IsFlat P) {a : G} (h : ∀ b ∈ P, Commute b a) : a ∈ P :=
  hP.centralizer_eq.le fun b hb => h b hb

/-- Flats that commute with each other are equal. -/
theorem IsFlat.eq_of_commute {P Q : Subgroup G} (hP : IsFlat P) (hQ : IsFlat Q)
    (h : ∀ p ∈ P, ∀ q ∈ Q, Commute p q) : P = Q :=
  le_antisymm (fun p hp => hQ.mem fun q hq => (h p hp q hq).symm)
    fun q hq => hP.mem fun p hp => h p hp q hq

/-- **Flats over a cyclic group.**  Let a subgroup `Z` of a torsion free group map to a cyclic group
so that the elements of the kernel commute and have common powers.  Then `Z` contains at most one
flat. -/
theorem IsFlat.eq_of_hom (htf : ∀ g : G, IsOfFinOrder g → g = 1) {Z : Subgroup G} {C : Type*}
    [Group C] [IsCyclic C] (φ : Z →* C) (hcomm : ∀ a b, φ a = 1 → φ b = 1 → Commute a b)
    (hpow : ∀ a b, φ a = 1 → φ b = 1 → a ≠ 1 → b ≠ 1 → PowerClass.mk (a : G) = .mk b)
    {P Q : Subgroup G} (hP : IsFlat P) (hQ : IsFlat Q) (hPZ : P ≤ Z) (hQZ : Q ≤ Z) : P = Q := by
  -- a flat contains the kernel
  have key : ∀ {P : Subgroup G}, IsFlat P → P ≤ Z → ∀ n, φ n = 1 → (n : G) ∈ P := by
    intro P hP hPZ n hn
    obtain ⟨e, heP, he, he1⟩ : ∃ e : Z, (e : G) ∈ P ∧ φ e = 1 ∧ e ≠ 1 := by
      by_contra! h
      refine hP.not_isCyclic (isCyclic_of_injective (φ.comp (Subgroup.inclusion hPZ))
        ((injective_iff_map_eq_one _).2 fun p hp => Subgroup.inclusion_injective hPZ ?_))
      exact (h (Subgroup.inclusion hPZ p) p.2 hp).trans (map_one _).symm
    rcases eq_or_ne n 1 with rfl | hn1
    · exact one_mem P
    obtain ⟨i, j, hi, -, hij⟩ := PowerClass.mk_eq_mk.1 (hpow n e hn he hn1 he1)
    refine hP.mem fun p hp => ?_
    have h1 : Commute (p * n * p⁻¹) (n : G) :=
      (hcomm (⟨p, hPZ hp⟩ * n * ⟨p, hPZ hp⟩⁻¹) n (by simp [hn]) hn).map Z.subtype
    refine mul_inv_eq_iff_eq_mul.1 (eq_of_zpow_eq htf h1 hi ?_)
    rw [conj_zpow, hij, ((hP.commute hp heP).zpow_right j).eq, mul_inv_cancel_right]
  suffices h : ∀ {P Q : Subgroup G}, IsFlat P → IsFlat Q → P ≤ Z → Q ≤ Z → P ≤ Q from
    (h hP hQ hPZ hQZ).antisymm (h hQ hP hQZ hPZ)
  intro P Q hP hQ hPZ hQZ p hp
  refine hQ.mem fun q hq => ?_
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨a, ha⟩ := hg (φ ⟨p, hPZ hp⟩)
  obtain ⟨b, hb⟩ := hg (φ ⟨q, hQZ hq⟩)
  simp only at ha hb
  rcases eq_or_ne b 0 with rfl | hb0
  · exact (hP.commute hp (key hP hPZ ⟨q, hQZ hq⟩ (by rw [← hb, zpow_zero]))).symm
  refine (commute_of_commute_zpow htf hb0 ?_ ?_).symm
  · have h1 := key hQ hQZ (⟨p, hPZ hp⟩ ^ b * (⟨q, hQZ hq⟩ ^ a)⁻¹) (by
      rw [map_mul, map_inv, map_zpow, map_zpow, ← ha, ← hb, ← zpow_mul, ← zpow_mul, mul_comm a b,
        mul_inv_cancel])
    refine hQ.commute ?_ hq
    simpa using mul_mem h1 (zpow_mem hq a)
  · have h1 := key hP hPZ (⟨q, hQZ hq⟩ * ⟨p, hPZ hp⟩ * ⟨q, hQZ hq⟩⁻¹ * ⟨p, hPZ hp⟩⁻¹) (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← ha, ← hb, ← zpow_add, ← zpow_neg,
        ← zpow_neg, ← zpow_add, ← zpow_add]
      simp)
    refine hP.commute ?_ hp
    simpa using mul_mem h1 hp

/-- The homomorphisms from a free abelian group of rank two to the integers whose kernel is the line
of a given element. -/
theorem exists_hom_of_int_prod {A : Type*} [Group A] (ε : A ≃* Multiplicative (ℤ × ℤ)) (x : A) :
    ∃ D : A →* Multiplicative ℤ, ∀ a, a ≠ 1 → D a = 1 → ∃ i j : ℤ, i ≠ 0 ∧ x ^ i = a ^ j := by
  obtain ⟨⟨x₁, x₂⟩, hx⟩ : ∃ p, ε x = .ofAdd p := ⟨_, rfl⟩
  let D : ℤ × ℤ →+ ℤ :=
    { toFun := fun p => p.1 * x₂ - p.2 * x₁
      map_zero' := by simp
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add]; ring }
  refine ⟨(AddMonoidHom.toMultiplicative D).comp ε.toMonoidHom, fun a ha h => ?_⟩
  obtain ⟨⟨a₁, a₂⟩, ha'⟩ : ∃ p, ε a = .ofAdd p := ⟨_, rfl⟩
  have h1 : a₁ * x₂ - a₂ * x₁ = 0 := by
    have h2 : D (ε a).toAdd = 0 := h
    rwa [ha'] at h2
  have key : ∀ i j : ℤ, i * x₁ = j * a₁ → i * x₂ = j * a₂ → x ^ i = a ^ j := fun i j h2 h3 => by
    refine ε.injective ?_
    rw [map_zpow, map_zpow, hx, ha', ← ofAdd_zsmul, ← ofAdd_zsmul]
    exact congrArg Multiplicative.ofAdd (Prod.ext (by simpa using h2) (by simpa using h3))
  rcases eq_or_ne a₁ 0 with h2 | h2
  · refine ⟨a₂, x₂, fun h3 => ha (ε.injective ?_), key _ _ (by linarith) (mul_comm _ _)⟩
    rw [ha', h2, h3, map_one]
    rfl
  · exact ⟨a₁, x₁, h2, key _ _ (mul_comm _ _) (by linarith)⟩

end Groups

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v w : V} {g l t : X}

/-- **A commutative subgroup of a hyperbolic vertex** is cyclic or in the group of an edge. -/
theorem IsLatticeVertex.exists_adj (hT : IsTorusTree X T) (hv : IsLatticeVertex X T v)
    {P : Subgroup X} (hPv : P ≤ stabilizer X v) (hcomm : ∀ a ∈ P, ∀ b ∈ P, Commute a b)
    (hP : ¬ IsCyclic P) : ∃ w, T.Adj v w ∧ ∀ g ∈ P, g • w = w := by
  obtain ⟨ρ, c, hρ, hΓ, -, -, -, hH⟩ := id hv
  obtain ⟨a, b, hab⟩ := (isCyclic_or_exists_independent_of_discrete hΓ.free hΓ.finite_le
    (fun a b : P => Subtype.ext (hcomm a a.2 b b.2)) (ρ.comp (Subgroup.inclusion hPv))
    (hρ.comp (Subgroup.inclusion_injective hPv)) fun a => ⟨_, rfl⟩).resolve_left hP
  let i := Subgroup.inclusion hPv
  have hi : Commute (i a) (i b) := Subtype.ext (hcomm a a.2 b b.2)
  let f : Multiplicative (ℤ × ℤ) →* stabilizer X v :=
    { toFun := fun p => i a ^ p.toAdd.1 * i b ^ p.toAdd.2
      map_one' := by simp
      map_mul' := fun p q => by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add,
          (hi.zpow_zpow _ _).symm.mul_mul_mul_comm] }
  have hf : Injective f := (injective_iff_map_eq_one f).2 fun p hp => by
    obtain ⟨h1, h2⟩ := hab p.toAdd.1 p.toAdd.2 (Subgroup.inclusion_injective hPv (by
      rw [map_mul, map_zpow, map_zpow, map_one]
      exact hp))
    exact Multiplicative.toAdd.injective (Prod.ext h1 h2)
  obtain ⟨w, hw, hfix⟩ := hH f.range ⟨(MonoidHom.ofInjective hf).symm⟩
  refine ⟨w, hw, fun g hg => ?_⟩
  have ha : (a : X) • w = w := hfix (i a) ⟨.ofAdd (1, 0), by simp [f]⟩
  have ha1 : (a : X) ≠ 1 := fun h => one_ne_zero (hab 1 0 (by
    rw [zpow_one, zpow_zero, mul_one]
    exact Subtype.ext h)).1
  have hgw := hT.smul_adj g hw
  rw [hPv hg] at hgw
  refine hv.eq_of_smul_eq hgw hw ha1 (hPv a.2) ?_ ha
  rw [← mul_smul, (hcomm a a.2 g hg).eq, mul_smul, ha]

/-- **Flats of a Seifert vertex.**  When the centraliser of an element that is not in the class of
the fibre fixes the vertex, the element is in at most one flat. -/
theorem IsSeifertVertex.eq_of_isFlat (hT : IsTorusTree X T) (hv : IsSeifertVertex T v t)
    (hl1 : l ≠ 1) (hlt : PowerClass.mk l ≠ .mk t) (hl : Subgroup.centralizer {l} ≤ stabilizer X v)
    {P Q : Subgroup X} (hP : IsFlat P) (hQ : IsFlat Q) (hlP : l ∈ P) (hlQ : l ∈ Q) : P = Q := by
  classical
  obtain ⟨ε, γ, r, n, α, β, e, -, hL, -, rfl, -⟩ := hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL.bordered
  obtain ⟨ρ, -, hker, -⟩ := exists_toFreeProduct ε γ m α β
  have hlv : l ∈ stabilizer X v := hl (Subgroup.mem_centralizer_singleton_iff.2 rfl)
  let f : stabilizer X v →* FactorProduct ε γ m α := ρ.comp e.toMonoidHom
  -- the kernel
  have hf : ∀ x, f x = 1 → ∃ k : ℤ, x = e.symm fibre ^ k := fun x hx => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hker ▸ MonoidHom.mem_ker.2 hx :
      e x ∈ Subgroup.zpowers fibre)
    exact ⟨k, by rw [← map_zpow, hk, e.symm_apply_apply]⟩
  have hmk : ∀ x, f x = 1 → x ≠ 1 → PowerClass.mk (x : X) = .mk (e.symm fibre : X) := by
    rintro x hx hx1
    obtain ⟨k, rfl⟩ := hf x hx
    exact PowerClass.mk_zpow (e.symm fibre : X) fun hk => hx1 (by rw [hk, zpow_zero])
  have hu : ∀ k : ℤ, k ≠ 0 → f ⟨l, hlv⟩ ^ k ≠ 1 := fun k hk h => by
    rw [← map_zpow] at h
    refine hlt ((PowerClass.mk_zpow l hk).symm.trans (hmk _ h fun h' => ?_))
    exact hl1 (hT.torsionFree l (isOfFinOrder_iff_zpow_eq_one.2 ⟨k, hk, congrArg Subtype.val h'⟩))
  have := isCyclic_centralizer_coprodI hu
  let φ : Subgroup.centralizer {l} →* Subgroup.centralizer {f ⟨l, hlv⟩} :=
    (f.comp (Subgroup.inclusion hl)).codRestrict _ fun x =>
      Subgroup.mem_centralizer_singleton_iff.2 (by
        rw [MonoidHom.comp_apply, ← map_mul, ← map_mul]
        exact congrArg f (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 x.2)))
  have hφ : ∀ x, φ x = 1 → f (Subgroup.inclusion hl x) = 1 := fun x hx => congrArg Subtype.val hx
  have hle : ∀ {P : Subgroup X}, IsFlat P → l ∈ P → P ≤ Subgroup.centralizer {l} :=
    fun hP h x hx => Subgroup.mem_centralizer_singleton_iff.2 (hP.commute hx h).eq
  refine IsFlat.eq_of_hom hT.torsionFree φ (fun a b ha hb => ?_) (fun a b ha hb ha1 hb1 => ?_)
    hP hQ (hle hP hlP) (hle hQ hlQ)
  · obtain ⟨i, hi⟩ := hf _ (hφ a ha)
    obtain ⟨j, hj⟩ := hf _ (hφ b hb)
    refine Subgroup.inclusion_injective hl ?_
    rw [map_mul, map_mul, hi, hj]
    exact ((Commute.refl _).zpow_zpow i j).eq
  · have h1 : ∀ {x}, x ≠ 1 → Subgroup.inclusion hl x ≠ 1 := fun hx h =>
      hx (Subgroup.inclusion_injective hl (h.trans (map_one _).symm))
    exact (hmk _ (hφ a ha) (h1 ha1)).trans (hmk _ (hφ b hb) (h1 hb1)).symm

/-- An element that fixes a Klein vertex and moves an edge there exchanges the two edges, and does
not commute with their group. -/
theorem IsKleinVertex.exists_mul_ne (hT : IsTorusTree X T) (hv : IsKleinVertex X T v)
    (hg : g • v = v) (hw : T.Adj v w) (hgw : g • w ≠ w) :
    (∀ c, T.Adj v c → c = w ∨ c = g • w) ∧ ∃ x : X, x • v = v ∧ x • w = w ∧ ¬ Commute x g := by
  obtain ⟨k, b, hk, hb, hkb, hall, x, hxv, hxb, hxk⟩ := hv
  have h1 : ∀ {y : X} {u}, y • v = v → T.Adj v u → T.Adj v (y • u) := fun {y u} hy h => by
    have := hT.smul_adj y h
    rwa [hy] at this
  have hcomm : ∀ {y : X}, y • v = v → y • b = b → Commute x y := fun h2 h3 =>
    hT.isCommutativeTree.commute hb _ _ hxv hxb h2 h3
  rcases hall w hw with rfl | rfl
  · have h2 := (hall _ (h1 hg hw)).resolve_left hgw
    refine ⟨fun c hc => h2 ▸ hall c hc, x, hxv, hxb, fun h => hxk ?_⟩
    have h3 : Commute x (g⁻¹ * k) := hcomm (by rw [mul_smul, hk, inv_smul_eq_iff, hg])
      (by rw [mul_smul, ← h2, inv_smul_smul])
    simpa using (h.mul_right h3).eq
  · have h2 := (hall _ (h1 hg hw)).resolve_right hgw
    refine ⟨fun c hc => h2.symm ▸ (hall c hc).symm, x, hxv, ?_, fun h => hxk ?_⟩
    · exact (hall _ (h1 hxv hw)).resolve_left fun h => hkb (smul_left_cancel x (h.trans hxb.symm))
    · have h3 : Commute x (g * k) := hcomm (by rw [mul_smul, hk, hg]) (by rw [mul_smul, h2])
      simpa using (h.inv_right.mul_right h3).eq

/-- **The flat of a Klein vertex** is the group of its edges. -/
theorem IsKleinVertex.smul_eq_of_isFlat (hT : IsTorusTree X T) (hv : IsKleinVertex X T v)
    {P : Subgroup X} (hP : IsFlat P) (hPv : P ≤ stabilizer X v) (hw : T.Adj v w) (hg : g ∈ P) :
    g • w = w := by
  by_contra hgw
  obtain ⟨hall, x, hxv, hxw, hxg⟩ := hv.exists_mul_ne hT (hPv hg) hw hgw
  have h1 : ∀ {y : X} {u}, y • v = v → T.Adj v u → T.Adj v (y • u) := fun {y u} hy h => by
    have := hT.smul_adj y h
    rwa [hy] at this
  have hgg : g • g • w = w := (hall _ (h1 (hPv hg) (h1 (hPv hg) hw))).resolve_right fun h =>
    hgw (smul_left_cancel g h)
  have hsq : ∀ y ∈ P, (y * y) • w = w := fun y hy => by
    rcases hall _ (h1 (hPv hy) hw) with h | h
    · rw [mul_smul, h, h]
    · rw [mul_smul, h, ← mul_smul, (hP.commute hy hg).eq, mul_smul, h, hgg]
  obtain ⟨ε⟩ := hT.edge hw
  obtain ⟨D, hD⟩ := exists_hom_of_int_prod ε ⟨x, hxv, hxw⟩
  let sq : P →* ↥(stabilizer X v ⊓ stabilizer X w) :=
    { toFun := fun y => ⟨y * y, mul_mem (hPv y.2) (hPv y.2), hsq y y.2⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun y z => Subtype.ext ((hP.commute z.2 y.2).mul_mul_mul_comm _ _) }
  refine hP.not_isCyclic (isCyclic_of_injective (D.comp sq)
    ((injective_iff_map_eq_one _).2 fun y hy => ?_))
  by_contra hy1
  obtain ⟨i, j, hi, hij⟩ := hD (sq y) (fun h => hy1 (Subtype.ext (hT.torsionFree y
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two]; exact congrArg Subtype.val h⟩))))
    hy
  replace hij : x ^ i = ((y : X) * y) ^ j := congrArg Subtype.val hij
  refine hxg (commute_of_commute_zpow hT.torsionFree hi ?_ ?_)
  · rw [hij]
    exact hP.commute (zpow_mem (mul_mem y.2 y.2) j) hg
  · have hxgw : x • g • w = g • w := (hall _ (h1 hxv (h1 (hPv hg) hw))).resolve_left fun h =>
      hgw (smul_left_cancel x (h.trans hxw.symm))
    refine hT.isCommutativeTree.commute (h1 (hPv hg) hw) _ _ ?_ ?_ hxv hxgw
    · rw [mul_smul, mul_smul, inv_smul_eq_iff.2 (hPv hg).symm, hxv, hPv hg]
    · rw [mul_smul, mul_smul, inv_smul_smul, hxw]

end UniversalPairing
