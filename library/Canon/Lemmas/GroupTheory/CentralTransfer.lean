import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Transfer lemmas for central extensions

Three facts of pure group theory used for central covers of `SL(2, ℤ/M)`:

* `Subgroup.pow_index_mem_commutator_of_mem_center`: a central product of commutators of `G` has
  its `H.index`-th power in the commutator subgroup of a subgroup `H` of finite index (transfer);
* `Subgroup.exists_conj_mul_inv_eq_of_mem_commutator`: if `A` is abelian and normalised by `g`,
  every product of commutators of a subgroup of `A ⟨g⟩` is `g * a * g⁻¹ * a⁻¹` with `a` in `A`;
* `Subgroup.eq_one_of_mem_commutator_comap_closure_pair`: in a central extension, the preimage
  of a dicyclic subgroup has no nontrivial product of commutators in the kernel.
-/

/-- (GT1) Transfer: a central element of `G` that is a product of commutators has its
`H.index`-th power in the commutator subgroup of `H`. -/
theorem Subgroup.pow_index_mem_commutator_of_mem_center {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] {z : G} (hz : z ∈ Subgroup.center G) (hz' : z ∈ _root_.commutator G) :
    z ^ H.index ∈ ⁅H, H⁆ := by
  have key : ∀ (k : ℕ) (g₀ : G), g₀⁻¹ * z ^ k * g₀ ∈ H → g₀⁻¹ * z ^ k * g₀ = z ^ k := by
    intro k g₀ _
    have hc : g₀ * z ^ k = z ^ k * g₀ :=
      Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz k) g₀
    rw [mul_assoc, ← hc, inv_mul_cancel_left]
  have h1 : MonoidHom.transfer (Abelianization.of : H →* Abelianization H) z =
      Abelianization.of ⟨z ^ H.index, MonoidHom.transfer_eq_pow_aux z key⟩ :=
    MonoidHom.transfer_eq_pow _ z key
  have h2 : MonoidHom.transfer (Abelianization.of : H →* Abelianization H) z = 1 :=
    Abelianization.commutator_subset_ker _ hz'
  have h3 : (⟨z ^ H.index, MonoidHom.transfer_eq_pow_aux z key⟩ : H) ∈ _root_.commutator H := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← h1, h2]
  rw [← Subgroup.map_subtype_commutator]
  exact ⟨_, h3, rfl⟩

/-- Conjugation by an integer power of `g` preserves a subgroup that `g` and `g⁻¹` normalise. -/
theorem Subgroup.zpow_mul_mul_zpow_inv_mem {G : Type*} [Group G] {A : Subgroup G} {g : G}
    (hg : ∀ a ∈ A, g * a * g⁻¹ ∈ A) (hg' : ∀ a ∈ A, g⁻¹ * a * g ∈ A) (m : ℤ) {b : G}
    (hb : b ∈ A) : g ^ m * b * (g ^ m)⁻¹ ∈ A := by
  induction m using Int.induction_on with
  | zero => simpa using hb
  | succ n ih =>
    have h := hg _ ih
    have e : g ^ ((n : ℤ) + 1) * b * (g ^ ((n : ℤ) + 1))⁻¹ =
        g * (g ^ (n : ℤ) * b * (g ^ (n : ℤ))⁻¹) * g⁻¹ := by
      rw [add_comm, zpow_one_add, mul_inv_rev]
      simp only [mul_assoc]
    rw [e]
    exact h
  | pred n ih =>
    have h := hg' _ ih
    have e : g ^ (-(n : ℤ) - 1) * b * (g ^ (-(n : ℤ) - 1))⁻¹ =
        g⁻¹ * (g ^ (-(n : ℤ)) * b * (g ^ (-(n : ℤ)))⁻¹) * g := by
      have e1 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [e1, zpow_add, zpow_neg_one, mul_inv_rev, inv_inv]
      simp only [mul_assoc]
    rw [e]
    exact h

/-- The elements `g * a * g⁻¹ * a⁻¹`, with `a` in an abelian subgroup `A` normalised by `g`,
form a subgroup. -/
def Subgroup.conjMulInvSubgroup {G : Type*} [Group G] (A : Subgroup G)
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (g : G) (hg : ∀ a ∈ A, g * a * g⁻¹ ∈ A) :
    Subgroup G where
  carrier := {x | ∃ a ∈ A, x = g * a * g⁻¹ * a⁻¹}
  one_mem' := ⟨1, A.one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, A.mul_mem ha hb, ?_⟩
    have h1 : a⁻¹ * (g * b * g⁻¹ * b⁻¹) = g * b * g⁻¹ * b⁻¹ * a⁻¹ :=
      hA _ (A.inv_mem ha) _ (A.mul_mem (hg b hb) (A.inv_mem hb))
    calc g * a * g⁻¹ * a⁻¹ * (g * b * g⁻¹ * b⁻¹)
        = g * a * g⁻¹ * (a⁻¹ * (g * b * g⁻¹ * b⁻¹)) := by simp only [mul_assoc]
      _ = g * a * g⁻¹ * (g * b * g⁻¹ * b⁻¹ * a⁻¹) := by rw [h1]
      _ = g * (a * b) * g⁻¹ * (a * b)⁻¹ := by group
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨a⁻¹, A.inv_mem ha, ?_⟩
    have h1 : a * (g * a⁻¹ * g⁻¹) = g * a⁻¹ * g⁻¹ * a := hA _ ha _ (hg _ (A.inv_mem ha))
    calc (g * a * g⁻¹ * a⁻¹)⁻¹ = a * (g * a⁻¹ * g⁻¹) := by group
      _ = g * a⁻¹ * g⁻¹ * a := h1
      _ = g * a⁻¹ * g⁻¹ * a⁻¹⁻¹ := by group

/-- For `b` in an abelian subgroup `A` normalised by `g`, the element
`g ^ m * b * (g ^ m)⁻¹ * b⁻¹` has the form `g * a * g⁻¹ * a⁻¹` with `a` in `A`. -/
theorem Subgroup.zpow_mul_mul_zpow_inv_mul_inv_mem {G : Type*} [Group G] {A : Subgroup G}
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) {g : G} (hg : ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hg' : ∀ a ∈ A, g⁻¹ * a * g ∈ A) (m : ℤ) {b : G} (hb : b ∈ A) :
    g ^ m * b * (g ^ m)⁻¹ * b⁻¹ ∈ A.conjMulInvSubgroup hA g hg := by
  induction m using Int.induction_on with
  | zero =>
    rw [zpow_zero, inv_one, one_mul, mul_one, mul_inv_cancel]
    exact Subgroup.one_mem _
  | succ n ih =>
    have hc := Subgroup.zpow_mul_mul_zpow_inv_mem hg hg' (n : ℤ) hb
    have h1 : g * (g ^ (n : ℤ) * b * (g ^ (n : ℤ))⁻¹) * g⁻¹ *
        (g ^ (n : ℤ) * b * (g ^ (n : ℤ))⁻¹)⁻¹ ∈ A.conjMulInvSubgroup hA g hg := ⟨_, hc, rfl⟩
    have e : g ^ ((n : ℤ) + 1) * b * (g ^ ((n : ℤ) + 1))⁻¹ * b⁻¹ =
        g * (g ^ (n : ℤ) * b * (g ^ (n : ℤ))⁻¹) * g⁻¹ * (g ^ (n : ℤ) * b * (g ^ (n : ℤ))⁻¹)⁻¹ *
          (g ^ (n : ℤ) * b * (g ^ (n : ℤ))⁻¹ * b⁻¹) := by
      rw [add_comm, zpow_one_add]
      group
    rw [e]
    exact Subgroup.mul_mem _ h1 ih
  | pred n ih =>
    have hc := Subgroup.zpow_mul_mul_zpow_inv_mem hg hg' (-(n : ℤ) - 1) hb
    have h1 : g * (g ^ (-(n : ℤ) - 1) * b * (g ^ (-(n : ℤ) - 1))⁻¹) * g⁻¹ *
        (g ^ (-(n : ℤ) - 1) * b * (g ^ (-(n : ℤ) - 1))⁻¹)⁻¹ ∈
        A.conjMulInvSubgroup hA g hg := ⟨_, hc, rfl⟩
    have e : g ^ (-(n : ℤ) - 1) * b * (g ^ (-(n : ℤ) - 1))⁻¹ * b⁻¹ =
        (g * (g ^ (-(n : ℤ) - 1) * b * (g ^ (-(n : ℤ) - 1))⁻¹) * g⁻¹ *
          (g ^ (-(n : ℤ) - 1) * b * (g ^ (-(n : ℤ) - 1))⁻¹)⁻¹)⁻¹ *
          (g ^ (-(n : ℤ)) * b * (g ^ (-(n : ℤ)))⁻¹ * b⁻¹) := by
      have e1 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [e1, zpow_add, zpow_neg_one]
      group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h1) ih

/-- (GT2) Commutators of a group of the form `A ⟨g⟩` with `A` abelian and normalised by `g`. -/
theorem Subgroup.exists_conj_mul_inv_eq_of_mem_commutator {G : Type*} [Group G] {A H : Subgroup G}
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (g : G) (hg : ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hg' : ∀ a ∈ A, g⁻¹ * a * g ∈ A) (hH : H ≤ A ⊔ Subgroup.zpowers g) {x : G}
    (hx : x ∈ ⁅H, H⁆) : ∃ a ∈ A, x = g * a * g⁻¹ * a⁻¹ := by
  -- every element of `A ⊔ zpowers g` is `a * g ^ n`
  let T : Subgroup G :=
    { carrier := {k | ∃ a ∈ A, ∃ n : ℤ, k = a * g ^ n}
      one_mem' := ⟨1, A.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, m, rfl⟩ ⟨b, hb, n, rfl⟩
        refine ⟨a * (g ^ m * b * (g ^ m)⁻¹),
          A.mul_mem ha (Subgroup.zpow_mul_mul_zpow_inv_mem hg hg' m hb), m + n, ?_⟩
        rw [zpow_add]
        group
      inv_mem' := by
        rintro _ ⟨a, ha, m, rfl⟩
        refine ⟨g ^ (-m) * a⁻¹ * (g ^ (-m))⁻¹,
          Subgroup.zpow_mul_mul_zpow_inv_mem hg hg' (-m) (A.inv_mem ha), -m, ?_⟩
        group }
  have hT : A ⊔ Subgroup.zpowers g ≤ T := by
    refine sup_le (fun a ha => ⟨a, ha, 0, by simp⟩) ?_
    rw [Subgroup.zpowers_le]
    exact ⟨1, A.one_mem, 1, by simp⟩
  have hD : ⁅H, H⁆ ≤ A.conjMulInvSubgroup hA g hg := by
    rw [Subgroup.commutator_le]
    intro k₁ hk₁ k₂ hk₂
    rw [commutatorElement_def]
    obtain ⟨a, ha, m, rfl⟩ := hT (hH hk₁)
    obtain ⟨b, hb, n, rfl⟩ := hT (hH hk₂)
    have hP : g ^ m * b * (g ^ m)⁻¹ ∈ A := Subgroup.zpow_mul_mul_zpow_inv_mem hg hg' m hb
    have hQ : g ^ n * a⁻¹ * (g ^ n)⁻¹ ∈ A :=
      Subgroup.zpow_mul_mul_zpow_inv_mem hg hg' n (A.inv_mem ha)
    have e2 : a * (g ^ m * b * (g ^ m)⁻¹) = g ^ m * b * (g ^ m)⁻¹ * a := hA a ha _ hP
    have e3 : a * (g ^ n * a⁻¹ * (g ^ n)⁻¹) * b⁻¹ = b⁻¹ * (a * (g ^ n * a⁻¹ * (g ^ n)⁻¹)) :=
      hA _ (A.mul_mem ha hQ) _ (A.inv_mem hb)
    have e4 : a * g ^ m * (b * g ^ n) * (a * g ^ m)⁻¹ * (b * g ^ n)⁻¹ =
        g ^ m * b * (g ^ m)⁻¹ * b⁻¹ * (g ^ n * a * (g ^ n)⁻¹ * a⁻¹)⁻¹ := by
      calc a * g ^ m * (b * g ^ n) * (a * g ^ m)⁻¹ * (b * g ^ n)⁻¹
          = a * (g ^ m * b * (g ^ m)⁻¹) * (g ^ n * a⁻¹ * (g ^ n)⁻¹ * b⁻¹) := by group
        _ = g ^ m * b * (g ^ m)⁻¹ * (a * (g ^ n * a⁻¹ * (g ^ n)⁻¹) * b⁻¹) := by
            rw [e2]
            simp only [mul_assoc]
        _ = g ^ m * b * (g ^ m)⁻¹ * (b⁻¹ * (a * (g ^ n * a⁻¹ * (g ^ n)⁻¹))) := by rw [e3]
        _ = g ^ m * b * (g ^ m)⁻¹ * b⁻¹ * (g ^ n * a * (g ^ n)⁻¹ * a⁻¹)⁻¹ := by group
    rw [e4]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mul_mul_zpow_inv_mul_inv_mem hA hg hg' m hb)
      (Subgroup.inv_mem _ (Subgroup.zpow_mul_mul_zpow_inv_mul_inv_mem hA hg hg' n ha))
  exact hD hx

/-- (GT3) Central extensions of a dicyclic group `⟨c, w | w c w⁻¹ = c⁻¹, w² = c ^ h⟩`, `c` of order
`2 h`: no nontrivial element of the kernel is a product of commutators. -/
theorem Subgroup.eq_one_of_mem_commutator_comap_closure_pair {E G : Type*} [Group E] [Group G]
    (π : E →* G) (hπ : π.ker ≤ Subgroup.center E) (c w : E) (h : ℕ)
    (hord : orderOf (π c) = 2 * h) (hconj : π w * π c * (π w)⁻¹ = (π c)⁻¹)
    (hsq : π w ^ 2 = π c ^ h) {x : E}
    (hx : x ∈ ⁅(Subgroup.closure {π c, π w}).comap π, (Subgroup.closure {π c, π w}).comap π⁆)
    (hx1 : π x = 1) : x = 1 := by
  set A : Subgroup E := (Subgroup.zpowers (π c)).comap π with hAdef
  have hmemA : ∀ a, a ∈ A ↔ ∃ i : ℤ, π c ^ i = π a := fun a => by
    rw [hAdef, Subgroup.mem_comap, Subgroup.mem_zpowers_iff]
  have hcen : ∀ z : E, π z = 1 → ∀ y : E, Commute z y := fun z hz y =>
    (Subgroup.mem_center_iff.mp (hπ (MonoidHom.mem_ker.mpr hz)) y).symm
  have hdec : ∀ a ∈ A, ∃ i : ℤ, ∃ z : E, π z = 1 ∧ a = z * c ^ i := by
    intro a ha
    obtain ⟨i, hi⟩ := (hmemA a).mp ha
    refine ⟨i, a * (c ^ i)⁻¹, ?_, by group⟩
    rw [map_mul, map_inv, map_zpow, hi, mul_inv_cancel]
  have hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    intro a ha b hb
    obtain ⟨i, z, hz, rfl⟩ := hdec a ha
    obtain ⟨j, z', hz', rfl⟩ := hdec b hb
    have h1 : Commute (c ^ i) (c ^ j) := (Commute.refl c).zpow_zpow i j
    exact (hcen z hz _).mul_left ((hcen z' hz' _).symm.mul_right h1)
  have hconj' : (π w)⁻¹ * π c * π w = (π c)⁻¹ := by
    have e : π c = (π w)⁻¹ * (π c)⁻¹ * π w := by
      rw [← hconj]
      group
    calc (π w)⁻¹ * π c * π w = ((π w)⁻¹ * (π c)⁻¹ * π w)⁻¹ := by group
      _ = (π c)⁻¹ := by rw [← e]
  have hw : ∀ a ∈ A, w * a * w⁻¹ ∈ A := by
    intro a ha
    obtain ⟨i, hi⟩ := (hmemA a).mp ha
    refine (hmemA _).mpr ⟨-i, ?_⟩
    rw [map_mul, map_mul, map_inv, ← hi, ← conj_zpow, hconj, inv_zpow, zpow_neg]
  have hw' : ∀ a ∈ A, w⁻¹ * a * w ∈ A := by
    intro a ha
    obtain ⟨i, hi⟩ := (hmemA a).mp ha
    refine (hmemA _).mpr ⟨-i, ?_⟩
    have e : (π w)⁻¹ * π c ^ i * π w = ((π w)⁻¹ * π c * π w) ^ i := by
      have e' := conj_zpow (i := i) (a := (π w)⁻¹) (b := π c)
      rw [inv_inv] at e'
      exact e'.symm
    rw [map_mul, map_mul, map_inv, ← hi, e, hconj', inv_zpow, zpow_neg]
  have hH : (Subgroup.closure {π c, π w}).comap π ≤ A ⊔ Subgroup.zpowers w := by
    have hker : π.ker ≤ A ⊔ Subgroup.zpowers w := fun z hz =>
      Subgroup.mem_sup_left ((hmemA z).mpr ⟨0, by rw [zpow_zero, MonoidHom.mem_ker.mp hz]⟩)
    rw [← Subgroup.comap_map_eq_self hker]
    refine Subgroup.comap_mono ?_
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact Subgroup.mem_map_of_mem π (Subgroup.mem_sup_left ((hmemA c).mpr ⟨1, zpow_one _⟩))
    · exact Subgroup.mem_map_of_mem π (Subgroup.mem_sup_right (Subgroup.mem_zpowers w))
  obtain ⟨a, ha, rfl⟩ :=
    Subgroup.exists_conj_mul_inv_eq_of_mem_commutator hAcomm w hw hw' hH hx
  obtain ⟨i, z, hz, rfl⟩ := hdec a ha
  have hz1 : π (c * (w * c * w⁻¹)) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, hconj, mul_inv_cancel]
  have hu' : w * c * w⁻¹ = c⁻¹ * (c * (w * c * w⁻¹)) := by group
  have hcz : Commute c⁻¹ (c * (w * c * w⁻¹)) := (hcen _ hz1 _).symm
  have e1 : w * (z * c ^ i) * w⁻¹ * (z * c ^ i)⁻¹ = (w * c * w⁻¹) ^ i * (c ^ i)⁻¹ := by
    rw [conj_zpow]
    have hzw : z * w = w * z := (hcen z hz w).eq
    calc w * (z * c ^ i) * w⁻¹ * (z * c ^ i)⁻¹
        = (w * z) * (c ^ i * w⁻¹ * (c ^ i)⁻¹ * z⁻¹) := by group
      _ = z * (w * c ^ i * w⁻¹ * (c ^ i)⁻¹) * z⁻¹ := by
          rw [← hzw]
          group
      _ = w * c ^ i * w⁻¹ * (c ^ i)⁻¹ * z * z⁻¹ := by rw [(hcen z hz _).eq]
      _ = w * c ^ i * w⁻¹ * (c ^ i)⁻¹ := by group
  have e2 : (w * c * w⁻¹) ^ i = c⁻¹ ^ i * (c * (w * c * w⁻¹)) ^ i := by
    conv_lhs => rw [hu']
    exact hcz.mul_zpow i
  have hpx : π c ^ (-i + -i) = 1 := by
    have h0 := hx1
    rw [e1, e2, map_mul, map_mul, map_zpow, map_zpow, hz1, map_inv, map_inv, map_zpow, one_zpow,
      mul_one, inv_zpow, ← zpow_neg, ← zpow_add] at h0
    exact h0
  have hdvd : (h : ℤ) ∣ i := by
    have h1 : ((orderOf (π c) : ℕ) : ℤ) ∣ -i + -i := orderOf_dvd_iff_zpow_eq_one.mpr hpx
    rw [hord] at h1
    have h2 : (2 : ℤ) * h ∣ 2 * i := by
      have e : -i + -i = -(2 * i) := by ring
      rw [e, dvd_neg] at h1
      simpa using h1
    exact (mul_dvd_mul_iff_left (two_ne_zero)).mp h2
  obtain ⟨j, rfl⟩ := hdvd
  have hz2 : π (w ^ 2 * (c ^ h)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow, map_pow, hsq, mul_inv_cancel]
  have hwc : Commute w (c ^ h) := by
    have e : c ^ h = (w ^ 2 * (c ^ h)⁻¹)⁻¹ * w ^ 2 := by group
    rw [e]
    exact ((hcen _ hz2 w).symm.inv_right).mul_right ((Commute.refl w).pow_right 2)
  have hrel : (c * (w * c * w⁻¹)) ^ h = c ^ h * c ^ h := by
    have h1 : (w * c * w⁻¹) ^ h = c ^ h := by
      rw [conj_pow, hwc.eq, mul_inv_cancel_right]
    have h2 : (w * c * w⁻¹) ^ h = c⁻¹ ^ h * (c * (w * c * w⁻¹)) ^ h := by
      conv_lhs => rw [hu']
      exact hcz.mul_pow h
    rw [h1] at h2
    calc (c * (w * c * w⁻¹)) ^ h = c ^ h * (c⁻¹ ^ h * (c * (w * c * w⁻¹)) ^ h) := by
          rw [inv_pow, mul_inv_cancel_left]
      _ = c ^ h * c ^ h := by rw [← h2]
  rw [e1, e2, zpow_mul (c * (w * c * w⁻¹)), zpow_natCast, hrel, inv_zpow, ← zpow_neg,
    ← zpow_natCast c h, ← zpow_add, ← zpow_mul, ← zpow_add, ← zpow_add]
  have e : -((h : ℤ) * j) + ((h : ℤ) + h) * j + -((h : ℤ) * j) = 0 := by ring
  rw [e, zpow_zero]
