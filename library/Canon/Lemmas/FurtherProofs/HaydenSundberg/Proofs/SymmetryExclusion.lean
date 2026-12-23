import Canon.Lemmas.BorderedFloer.CurvePosition.NoBigon
import Canon.Lemmas.Braid.ConjugatorProduct
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.LinkPattern

/-!
# Symmetries that act on the cusps by signs

Let a group have the pattern of a knot with four rings about it. An element that normalises the
group and acts on every pair of a meridian and a longitude by a sign, up to conjugation, lies in
the group, when the group is that of a hyperbolic link: the class of the knot in the complement of
two rings is not conjugate to the class read backwards, so the sign of the knot is positive; this
class is no proper power, so after a correction by a longitude the element acts trivially on the
free group; and the linking number with a ring that is not linked with the knot then shows that it
is a power of the meridian of the knot.

## Main results

* `FurtherProofs.HaydenSundberg.Pattern.mem_of_signs_of_mem_normalizer`: such an element lies in
  the group.
-/

namespace FurtherProofs.HaydenSundberg

open FreeGroup Knot.GenusOneFibred

/-- The endomorphism of the free group on two generators that inverts both generators. -/
def invertHom : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := lift fun i => (of i)⁻¹

@[simp]
theorem invertHom_of (i : Fin 2) : invertHom (of i) = (of i)⁻¹ := lift_apply_of

theorem invertHom_comp_self : invertHom.comp invertHom = MonoidHom.id _ := by ext i; simp

/-- Inverting both generators inverts the abelianisation. -/
theorem abelianMap_invertHom (g : FreeGroup (Fin 2)) :
    abelianMap (invertHom g) = (abelianMap g)⁻¹ := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of i => simp
  | inv_of i _ => simp
  | mul x y hx hy => rw [_root_.map_mul, _root_.map_mul, hx, hy, _root_.map_mul, mul_inv]

/-- An automorphism of the free group on two generators that inverts the abelianisation is the
inversion of both generators followed by an inner automorphism. -/
theorem exists_eq_conj_invertHom (φ : MulAut (FreeGroup (Fin 2)))
    (h : ∀ g, abelianMap (φ g) = (abelianMap g)⁻¹) :
    ∃ c, ∀ g, φ g = c * invertHom g * c⁻¹ := by
  have hi : ∀ g, invertHom (invertHom g) = g := DFunLike.congr_fun invertHom_comp_self
  obtain ⟨c, hc⟩ := exists_eq_conj_of_abelianMap_eq
    (φ * MonoidHom.toMulEquiv _ _ invertHom_comp_self invertHom_comp_self) fun g => by
      rw [MulAut.mul_apply, h]
      exact (congrArg _ (abelianMap_invertHom g)).trans (inv_inv _)
  refine ⟨c, fun g => ?_⟩
  rw [← hc, MulAut.mul_apply]
  exact congrArg φ (hi g).symm

theorem commute_of_conj_eq {G : Type*} [Group G] {t x : G} (h : t * x * t⁻¹ = x) : Commute t x :=
  mul_inv_eq_iff_eq_mul.1 h

/-- A surjection carries an automorphism that preserves its kernel to an automorphism. -/
theorem exists_mulAut_of_surjective {N F : Type*} [Group N] [Group F] {ψ : N →* F}
    (hψ : Function.Surjective ψ) (α : MulAut N) (h : ∀ x, ψ (α x) = 1 ↔ ψ x = 1) :
    ∃ φ : MulAut F, ∀ x, φ (ψ x) = ψ (α x) := by
  have hle : ψ.ker ≤ (ψ.comp α.toMonoidHom).ker := fun x hx => (h x).2 hx
  have key : ∀ x, ψ.liftOfSurjective hψ ⟨ψ.comp α.toMonoidHom, hle⟩ (ψ x) = ψ (α x) :=
    fun x => ψ.liftOfRightInverse_comp_apply _ _ ⟨ψ.comp α.toMonoidHom, hle⟩ x
  refine ⟨MulEquiv.ofBijective (ψ.liftOfSurjective hψ ⟨ψ.comp α.toMonoidHom, hle⟩) ⟨?_, ?_⟩, key⟩
  · refine (injective_iff_map_eq_one _).2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := hψ y
    exact (h x).1 ((key x).symm.trans hy)
  · intro y
    obtain ⟨x, rfl⟩ := hψ y
    exact ⟨ψ (α.symm x), (key _).trans (by simp)⟩

section Powers

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]

/-- The powers of `n t` differ from those of `t` by elements of the normal subgroup `N`, with the
expected value under a character that `t` preserves. -/
theorem exists_pow_eq_mul_pow {χ : N →* Multiplicative ℤ} {t : G}
    (ht : ∀ x, χ (MulAut.conjNormal t x) = χ x) (n : N) (j : ℕ) :
    ∃ y : N, ((n : G) * t) ^ j = y * t ^ j ∧ χ y = χ n ^ j := by
  induction j with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨y, hy, hχ⟩ := ih
    refine ⟨n * MulAut.conjNormal t y, ?_, by rw [_root_.map_mul, ht, hχ, pow_succ']⟩
    rw [pow_succ', hy, pow_succ', Subgroup.coe_mul, MulAut.conjNormal_apply]
    group

end Powers

/-- The word of the knot generates its centraliser. -/
theorem mem_zpowers_of_commute_knotWord {z : FreeGroup (Fin 2)} (h : Commute z knotWord) :
    z ∈ Subgroup.zpowers knotWord := by
  obtain ⟨u, m, n, hm, hn⟩ := BorderedFloer.CurvePosition.exists_common_root h
  have h1 := congrFun (toAdd_abelianMap_knotWord.symm.trans
    (congrArg (fun x => (abelianMap x).toAdd) hn)) 1
  simp only [_root_.map_zpow, toAdd_zpow, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1.symm with rfl | rfl
  · exact ⟨m, by rw [hm, hn]; simp⟩
  · exact ⟨-m, by rw [hm, hn]; simp⟩

/-- The word of the knot is not conjugate to the word read backwards. -/
theorem not_isConj_invertHom_knotWord : ¬IsConj (invertHom knotWord) knotWord⁻¹ := by
  intro h
  let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) :=
    lift ![.swap 3 4 * .swap 2 3 * .swap 1 2, .swap 0 1 * .swap 2 3]
  have h1 : IsConj (f (invertHom knotWord)) 1 := by
    have h2 : f knotWord⁻¹ = 1 := by decide
    exact h2 ▸ f.map_isConj h
  exact absurd (isConj_one_left.1 h1) (by decide)

namespace Pattern

section Word

variable {N : Type*} [Group N]

/-- The word of the knot generates its centraliser. -/
theorem mem_zpowers_of_commute (P : Pattern N) {z : FreeGroup (Fin 2)}
    (h : Commute z (P.word (P.l 0))) : z ∈ Subgroup.zpowers (P.word (P.l 0)) := by
  obtain ⟨u, hu⟩ := isConj_iff.1 P.word_l_zero.symm
  rw [← hu] at h ⊢
  have h1 : Commute (u⁻¹ * z * u) knotWord := by
    have := h.map (MulAut.conj u⁻¹).toMonoidHom
    simpa [mul_assoc] using this
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_commute_knotWord h1)
  exact ⟨n, by simp only [conj_zpow, hn]; group⟩

/-- The class of the knot has nonzero exponent sums. -/
theorem exponent_ne (P : Pattern N) (i : Fin 2) :
    (abelianMap (P.word (P.l 0))).toAdd i ≠ 0 := by
  rw [abelianMap_eq_of_isConj P.word_l_zero, toAdd_abelianMap_knotWord]
  fin_cases i <;> decide

/-- The class of the knot is not conjugate to the class read backwards. -/
theorem not_isConj_invertHom (P : Pattern N) :
    ¬IsConj (invertHom (P.word (P.l 0))) (P.word (P.l 0))⁻¹ := by
  intro h
  refine not_isConj_invertHom_knotWord
    ((invertHom.map_isConj P.word_l_zero).symm.trans (h.trans ?_))
  obtain ⟨u, hu⟩ := isConj_iff.1 P.word_l_zero
  exact isConj_iff.2 ⟨u, by rw [← hu]; group⟩

end Word

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal] (P : Pattern N) {c : G}
  {ε : Fin 5 → ℤˣ} {g : Fin 5 → N}

/-- An element that acts on every peripheral pair by a sign moves every meridian to a conjugate of
itself or of its inverse. -/
theorem isConj_conjNormal
    (hm : ∀ i, MulAut.conjNormal (g i * c : G) (P.m i) = P.m i ^ (ε i : ℤ)) (i : Fin 5) :
    IsConj (MulAut.conjNormal c (P.m i)) (P.m i ^ (ε i : ℤ)) := by
  refine isConj_iff.2 ⟨g i, ?_⟩
  rw [← hm i]
  ext
  simp [mul_assoc]

/-- An automorphism that moves the meridians to conjugates of powers keeps the kernel of the
class in the complement of the rings `1` and `3`. -/
theorem word_eq_one {N : Type*} [Group N] (P : Pattern N) {β : MulAut N}
    (hβ : ∀ i, ∃ e : ℤ, IsConj (β (P.m i)) (P.m i ^ e)) {x : N} (hx : P.word x = 1) :
    P.word (β x) = 1 := by
  have hle : Subgroup.normalClosure {P.m 0, P.m 2, P.m 4} ≤ (P.word.comp β.toMonoidHom).ker := by
    have key : ∀ i, P.word (P.m i) = 1 → P.word (β (P.m i)) = 1 := fun i hi => by
      obtain ⟨e, he⟩ := hβ i
      have h1 := P.word.map_isConj he
      rwa [_root_.map_zpow, hi, one_zpow, isConj_one_left] at h1
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (rfl | rfl | rfl)
    exacts [key _ P.word_m_zero, key _ P.word_m_two, key _ P.word_m_four]
  exact hle (P.ker_word hx)

theorem isConj_zpow_units {N : Type*} [Group N] {x y : N} {e : ℤˣ} (h : IsConj x (y ^ (e : ℤ))) :
    IsConj (x ^ (e : ℤ)) y := by
  obtain ⟨u, hu⟩ := isConj_iff.1 h
  refine isConj_iff.2 ⟨u, ?_⟩
  rw [← conj_zpow, hu, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]

/-- An automorphism that moves every meridian to a conjugate of itself or its inverse induces an
automorphism of the group of the complement of the rings `1` and `3`. -/
theorem exists_mulAut {N : Type*} [Group N] (P : Pattern N) {β : MulAut N} {ε : Fin 5 → ℤˣ}
    (hβ : ∀ i, IsConj (β (P.m i)) (P.m i ^ (ε i : ℤ))) :
    ∃ φ : MulAut (FreeGroup (Fin 2)), ∀ x, φ (P.word x) = P.word (β x) := by
  refine exists_mulAut_of_surjective P.word_surjective β fun x => ⟨fun h => ?_, fun h =>
    P.word_eq_one (fun i => ⟨_, hβ i⟩) h⟩
  have := P.word_eq_one (β := β⁻¹) (fun i => ⟨ε i, ?_⟩) h
  · simpa using this
  · have h1 := (β⁻¹).toMonoidHom.map_isConj (isConj_zpow_units (hβ i))
    rw [_root_.map_zpow] at h1
    have h2 : (β⁻¹).toMonoidHom (β (P.m i)) = P.m i := by simp
    rw [h2] at h1
    exact h1.symm

/-- The exponent sums of the class of the knot force equal signs on the knot and the two rings that
the class records. -/
theorem abelianMap_eq_zpow {N : Type*} [Group N] (P : Pattern N) {β : MulAut N} {ε : Fin 5 → ℤˣ}
    (hβ : ∀ i, IsConj (β (P.m i)) (P.m i ^ (ε i : ℤ)))
    (hl : IsConj (β (P.l 0)) (P.l 0 ^ (ε 0 : ℤ)))
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : ∀ x, φ (P.word x) = P.word (β x)) (y) :
    abelianMap (φ y) = abelianMap y ^ (ε 0 : ℤ) := by
  have hof : ∀ i j, IsConj (P.word (P.m j)) (of i) →
      abelianMap (φ (of i)) = abelianMap (of i) ^ (ε j : ℤ) := by
    intro i j h
    have h1 : IsConj (φ (P.word (P.m j))) (φ (of i)) := φ.toMonoidHom.map_isConj h
    rw [← abelianMap_eq_of_isConj h1, ← abelianMap_eq_of_isConj h, hφ,
      abelianMap_eq_of_isConj (P.word.map_isConj (hβ j)), _root_.map_zpow, _root_.map_zpow]
  have hval : ∀ y, (abelianMap (φ y)).toAdd =
      ![ε 1 * (abelianMap y).toAdd 0, ε 3 * (abelianMap y).toAdd 1] := by
    intro y
    induction y using FreeGroup.induction_on with
    | C1 => ext i; fin_cases i <;> simp
    | of i =>
      fin_cases i
      · exact (congrArg _ (hof 0 _ P.word_m_one)).trans
          (by ext i; fin_cases i <;> simp [abelianMap])
      · exact (congrArg _ (hof 1 _ P.word_m_three)).trans
          (by ext i; fin_cases i <;> simp [abelianMap])
    | inv_of i h =>
      rw [_root_.map_inv, _root_.map_inv, toAdd_inv, h, _root_.map_inv]
      ext i; fin_cases i <;> simp
    | mul x y hx hy =>
      rw [_root_.map_mul, _root_.map_mul, toAdd_mul, hx, hy, _root_.map_mul]
      ext i; fin_cases i <;> simp [mul_add]
  have hw : (abelianMap (φ (P.word (P.l 0)))).toAdd =
      (ε 0 : ℤ) • (abelianMap (P.word (P.l 0))).toAdd := by
    rw [hφ, abelianMap_eq_of_isConj (P.word.map_isConj hl), _root_.map_zpow, _root_.map_zpow,
      toAdd_zpow]
  rw [hval] at hw
  have ha : (ε 1 : ℤ) = ε 0 := mul_right_cancel₀ (P.exponent_ne 0) (congrFun hw 0)
  have hb : (ε 3 : ℤ) = ε 0 := mul_right_cancel₀ (P.exponent_ne 1) (congrFun hw 1)
  refine Multiplicative.toAdd.injective ?_
  rw [hval, ha, hb, toAdd_zpow]
  ext i; fin_cases i <;> simp

/-- An element `t` that commutes with the meridian and the longitude of the knot and acts trivially
on the group of the complement of the rings `1` and `3` lies in `N`, when it acts on the pair of the
ring `4` by a sign. -/
theorem mem_of_commute (hcomm : Commute (P.m 0) (P.l 0)) {t : G} (hCm : Commute t (P.m 0))
    (hCl : Commute t (P.l 0))
    (ht : ∀ i, IsConj (MulAut.conjNormal t (P.m i)) (P.m i ^ (ε i : ℤ))) (hε : ε 0 = 1)
    (htw : ∀ x, P.word (MulAut.conjNormal t x) = P.word x) {n : N}
    (hm : MulAut.conjNormal (n * t : G) (P.m 4) = P.m 4 ^ (ε 4 : ℤ))
    (hl : MulAut.conjNormal (n * t : G) (P.l 4) = P.l 4 ^ (ε 4 : ℤ))
    {p : ℕ} (hp : 0 < p) (htp : t ^ p ∈ N)
    (hcent : ∀ i, ∀ x : N, Commute x (P.m i) → Commute x (P.l i) →
      ∃ r s : ℤ, x = P.m i ^ r * P.l i ^ s)
    (htor : ∀ t : G, Commute t (P.m 0) → Commute t (P.l 0) → ∀ n : ℕ, 0 < n → t ^ n = 1 →
      t = 1)
    (hinv : ∀ t : G, MulAut.conjNormal t (P.m 4) = (P.m 4)⁻¹ →
      MulAut.conjNormal t (P.l 4) = (P.l 4)⁻¹ → t ^ 2 = 1) : t ∈ N := by
  -- `t` preserves linking numbers
  have htχ : ∀ x, P.linking 0 (MulAut.conjNormal t x) = P.linking 0 x :=
    DFunLike.congr_fun (P.character_ext (f := (P.linking 0).comp (MulAut.conjNormal t).toMonoidHom)
      fun i => (isConj_iff_eq.1 ((P.linking 0).map_isConj (ht i))).trans (by
        rw [_root_.map_zpow]
        by_cases hi : i = 0
        · rw [hi, hε, Units.val_one, zpow_one]
        · rw [P.linking_m 0 i (Ne.symm hi), one_zpow]))
  obtain ⟨T, hT⟩ : ∃ T : N, (T : G) = t ^ (2 * p) :=
    ⟨⟨_, mul_comm p 2 ▸ pow_mul t p 2 ▸ N.pow_mem htp 2⟩, rfl⟩
  obtain ⟨r, s, hrs⟩ := hcent 0 T (Subtype.ext (by simpa [hT] using (hCm.pow_left _).eq))
    (Subtype.ext (by simpa [hT] using (hCl.pow_left _).eq))
  -- the longitude does not occur in the power of `t`
  have hs : s = 0 := by
    have htriv : ∀ (j : ℕ) (x : N), P.word (MulAut.conjNormal (t ^ j) x) = P.word x := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => intro x; rw [pow_succ, _root_.map_mul, MulAut.mul_apply, ih, htw]
    have hwo : P.word T = P.word (P.l 0) ^ s := by
      rw [hrs, _root_.map_mul, _root_.map_zpow, _root_.map_zpow,
        P.word_m_zero, one_zpow, one_mul]
    have hc0 : Commute (P.word (P.l 0) ^ s) (of 0) := by
      obtain ⟨y, hy⟩ := P.word_surjective (of 0)
      have := htriv (2 * p) y
      rw [← hT, MulAut.conjNormal_val, MulAut.conj_apply, _root_.map_mul, _root_.map_mul,
        _root_.map_inv, hwo, hy] at this
      exact commute_of_conj_eq this
    obtain ⟨e, he⟩ := exists_zpow_eq_of_commute_of hc0
    have h2 : s * (abelianMap (P.word (P.l 0))).toAdd 1 = e * (abelianMap (of 0)).toAdd 1 := by
      simpa only [_root_.map_zpow, toAdd_zpow, Pi.smul_apply, smul_eq_mul] using
        congrFun (congrArg (fun z => (abelianMap z).toAdd) he) 1
    have h3 : (abelianMap (of 0)).toAdd 1 = 0 := by simp [abelianMap]
    rw [h3, mul_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_right (P.exponent_ne 1)
  rw [hs, zpow_zero, mul_one] at hrs
  -- the linking number of a power of `n t` vanishes
  obtain ⟨y, hy, hχy⟩ := exists_pow_eq_mul_pow htχ n (2 * p)
  have hyT : ((y * T : N) : G) = (n * t) ^ (2 * p) := by rw [hy, ← hT]; rfl
  have hzero : P.linking 0 (y * T) = 1 := by
    rcases Int.units_eq_one_or (ε 4) with h2 | h2
    · rw [h2, Units.val_one, zpow_one] at hm hl
      have hc1 : Commute ((n : G) * t) (P.m 4) := commute_of_conj_eq (congrArg Subtype.val hm)
      have hc2 : Commute ((n : G) * t) (P.l 4) := commute_of_conj_eq (congrArg Subtype.val hl)
      have hc3 : Commute ((y * T : N) : G) (P.m 4) := hyT ▸ hc1.pow_left _
      have hc4 : Commute ((y * T : N) : G) (P.l 4) := hyT ▸ hc2.pow_left _
      obtain ⟨r', s', h⟩ := hcent 4 (y * T) (Subtype.ext hc3.eq) (Subtype.ext hc4.eq)
      rw [h, _root_.map_mul, _root_.map_zpow, _root_.map_zpow, P.linking_m 0 4 (by decide),
        P.linking_zero_l 4 (by decide)]
      simp [ringLinking]
    · have h3 := hinv (n * t) (by rw [hm, h2]; simp) (by rw [hl, h2]; simp)
      rw [pow_mul, h3, one_pow] at hyT
      rw [show y * T = 1 from Subtype.ext hyT, _root_.map_one]
  -- so `t` is a power of the meridian of the knot
  set q := (P.linking 0 n).toAdd with hq
  have hr : r = -(q * (2 * p : ℕ)) := by
    rw [_root_.map_mul, hχy, hrs, _root_.map_zpow, P.linking_self 0] at hzero
    have := congrArg Multiplicative.toAdd hzero
    simp only [toAdd_mul, toAdd_pow, toAdd_zpow, toAdd_ofAdd, toAdd_one, smul_eq_mul,
      nsmul_eq_mul, mul_one] at this
    rw [← hq] at this
    linarith
  have hv : t * (P.m 0 : G) ^ q = 1 := by
    have hml : Commute (P.m 0 : G) (P.l 0) := hcomm.map N.subtype
    refine htor _ (hCm.mul_left ((Commute.refl _).zpow_left _)) (hCl.mul_left (hml.zpow_left _))
      (2 * p) (by positivity) ?_
    rw [(hCm.zpow_right q).mul_pow, ← hT, hrs, hr, ← zpow_natCast, ← zpow_mul]
    simp
  rw [eq_inv_of_mul_eq_one_left hv]
  exact N.inv_mem (N.zpow_mem (P.m 0).2 _)

/-- **No symmetry acts on the cusps by signs.**  Let `N` be normal in `G`, with the pattern of a
knot with four rings, and let `c` act on the meridian and the longitude of each component by a
sign, up to conjugation in `N`.  Suppose that `c` has finite order modulo `N`, that these pairs
generate their centralisers in `N`, that the centraliser of the pair of the knot in `G` has no
torsion, and that elements that invert the pair of the ring `4` are involutions.  Then `c` lies
in `N`. -/
theorem mem_of_signs
    (hm : ∀ i, MulAut.conjNormal (g i * c : G) (P.m i) = P.m i ^ (ε i : ℤ))
    (hl : ∀ i, MulAut.conjNormal (g i * c : G) (P.l i) = P.l i ^ (ε i : ℤ))
    (hcomm : Commute (P.m 0) (P.l 0)) {p : ℕ} (hp : 0 < p) (hcp : c ^ p ∈ N)
    (hcent : ∀ i, ∀ x : N, Commute x (P.m i) → Commute x (P.l i) →
      ∃ r s : ℤ, x = P.m i ^ r * P.l i ^ s)
    (htor : ∀ t : G, Commute t (P.m 0) → Commute t (P.l 0) → ∀ n : ℕ, 0 < n → t ^ n = 1 →
      t = 1)
    (hinv : ∀ t : G, MulAut.conjNormal t (P.m 4) = (P.m 4)⁻¹ →
      MulAut.conjNormal t (P.l 4) = (P.l 4)⁻¹ → t ^ 2 = 1) :
    c ∈ N := by
  have hβ := P.isConj_conjNormal hm
  have hlo : IsConj (MulAut.conjNormal c (P.l 0)) (P.l 0 ^ (ε 0 : ℤ)) := by
    refine isConj_iff.2 ⟨g 0, ?_⟩
    rw [← hl 0]
    ext
    simp [mul_assoc]
  obtain ⟨φ, hφ⟩ := P.exists_mulAut hβ
  have hab := P.abelianMap_eq_zpow hβ hlo hφ
  rcases Int.units_eq_one_or (ε 0) with h1 | h1
  · -- `c` acts on the free group by an inner automorphism
    obtain ⟨h, hh⟩ := exists_eq_conj_of_abelianMap_eq φ (by simpa [h1] using hab)
    have hmo := hm 0
    have hlo' := hl 0
    rw [h1, Units.val_one, zpow_one] at hmo hlo'
    have hgc : ∀ (n : N) (t : G) (x : N), MulAut.conjNormal (n * t : G) x =
        n * MulAut.conjNormal t x * n⁻¹ := fun n t x => by
      rw [_root_.map_mul, MulAut.mul_apply, MulAut.conjNormal_val, MulAut.conj_apply]
    have hword : ∀ x, P.word (MulAut.conjNormal (g 0 * c : G) x) =
        (P.word (g 0) * h) * P.word x * (P.word (g 0) * h)⁻¹ := by
      intro x
      rw [hgc, _root_.map_mul, _root_.map_mul, ← hφ, hh, _root_.map_inv]
      group
    -- after a correction by a power of the longitude it acts trivially
    have hcw : Commute (P.word (g 0) * h) (P.word (P.l 0)) := by
      have := hword (P.l 0)
      rw [hlo'] at this
      exact commute_of_conj_eq this.symm
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (P.mem_zpowers_of_commute hcw)
    have hCm : Commute (g 0 * c : G) (P.m 0) := commute_of_conj_eq (congrArg Subtype.val hmo)
    have hCl : Commute (g 0 * c : G) (P.l 0) := commute_of_conj_eq (congrArg Subtype.val hlo')
    set t : G := (P.l 0 ^ (-k) : N) * (g 0 * c) with ht
    have htn : t = (P.l 0 ^ (-k) * g 0 : N) * c := by rw [ht, Subgroup.coe_mul, mul_assoc]
    have hn : ∀ i, ((g i * (P.l 0 ^ (-k) * g 0)⁻¹ : N) : G) * t = g i * c := fun i => by
      rw [htn, ← mul_assoc, ← Subgroup.coe_mul, inv_mul_cancel_right]
    have htN : t ∈ N := by
      refine P.mem_of_commute (ε := ε) (n := g 4 * (P.l 0 ^ (-k) * g 0)⁻¹) hcomm ?_ ?_
        (fun i => ?_) h1 (fun x => ?_) ?_ ?_ hp ?_ hcent htor hinv
      · exact Commute.mul_left ((hcomm.symm.zpow_left _).map N.subtype) hCm
      · exact Commute.mul_left (((Commute.refl (P.l 0)).zpow_left _).map N.subtype) hCl
      · rw [htn, hgc]
        exact (isConj_iff.2 ⟨_, rfl⟩ : IsConj (MulAut.conjNormal c (P.m i)) _).symm.trans (hβ i)
      · rw [ht, hgc, _root_.map_mul, _root_.map_mul, hword, ← hk, _root_.map_inv, _root_.map_zpow]
        group
      · rw [hn]; exact hm _
      · rw [hn]; exact hl _
      · rw [← QuotientGroup.eq_one_iff, htn, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
          (QuotientGroup.eq_one_iff _).2 (Subtype.prop _), one_mul, ← QuotientGroup.mk_pow,
          (QuotientGroup.eq_one_iff _).2 hcp]
    rw [← one_mul c, ← inv_mul_cancel ((P.l 0 ^ (-k) * g 0 : N) : G), mul_assoc, ← htn]
    exact N.mul_mem (N.inv_mem (Subtype.prop _)) htN
  · exfalso
    obtain ⟨h, hh⟩ := exists_eq_conj_invertHom φ (by simpa [h1] using hab)
    have e1 : IsConj (φ (P.word (P.l 0))) (P.word (P.l 0))⁻¹ := by
      rw [hφ]
      simpa [h1] using P.word.map_isConj hlo
    exact P.not_isConj_invertHom ((isConj_iff.2 ⟨h, (hh _).symm⟩ : IsConj _ (φ _)).trans e1)

/-- **No symmetry acts on the cusps by signs**, for an element `c` of a larger group that normalises
the group `Γ` with the pattern of a knot with four rings. -/
theorem mem_of_signs_of_mem_normalizer {Γ : Subgroup G} (P : Pattern Γ)
    {c : G} (hc : c ∈ Subgroup.normalizer (Γ : Set G)) {ε : Fin 5 → ℤˣ} {g : Fin 5 → Γ}
    (hm : ∀ i, (g i * c : G) * P.m i * (g i * c : G)⁻¹ = P.m i ^ (ε i : ℤ))
    (hl : ∀ i, (g i * c : G) * P.l i * (g i * c : G)⁻¹ = P.l i ^ (ε i : ℤ))
    (hcomm : Commute (P.m 0) (P.l 0)) {p : ℕ} (hp : 0 < p) (hcp : c ^ p ∈ Γ)
    (hcent : ∀ i, ∀ x : Γ, Commute x (P.m i) → Commute x (P.l i) →
      ∃ r s : ℤ, x = P.m i ^ r * P.l i ^ s)
    (htor : ∀ t : G, Commute t (P.m 0) → Commute t (P.l 0) → ∀ n : ℕ, 0 < n → t ^ n = 1 →
      t = 1)
    (hinv : ∀ t : G, t * P.m 4 * t⁻¹ = (P.m 4 : G)⁻¹ → t * P.l 4 * t⁻¹ = (P.l 4 : G)⁻¹ →
      t ^ 2 = 1) : c ∈ Γ := by
  let e : Γ ≃* Γ.subgroupOf (Subgroup.normalizer (Γ : Set G)) :=
    (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).symm
  have := (P.transport e).mem_of_signs (c := ⟨c, hc⟩) (ε := ε) (g := fun i => e (g i))
    (fun i => ?_) (fun i => ?_) (hcomm.map e) hp ?_ (fun i x h1 h2 => ?_) (fun t h1 h2 n hn h => ?_)
    (fun t h1 h2 => ?_)
  · exact this
  · exact Subtype.ext (Subtype.ext (hm i))
  · exact Subtype.ext (Subtype.ext (hl i))
  · exact hcp
  · have h3 := h1.map e.symm
    have h4 := h2.map e.symm
    rw [show e.symm ((P.transport e).m i) = P.m i from e.symm_apply_apply _] at h3
    rw [show e.symm ((P.transport e).l i) = P.l i from e.symm_apply_apply _] at h4
    obtain ⟨r, s, h⟩ := hcent i (e.symm x) h3 h4
    exact ⟨r, s, by rw [← e.apply_symm_apply x, h]; simp [transport]⟩
  · exact Subtype.ext (htor t (congrArg Subtype.val h1) (congrArg Subtype.val h2) n hn
      (congrArg Subtype.val h))
  · exact Subtype.ext (hinv t (congrArg Subtype.val (congrArg Subtype.val h1))
      (congrArg Subtype.val (congrArg Subtype.val h2)))

end Pattern

end FurtherProofs.HaydenSundberg
