import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.CuspPermutation
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.CuspTranslations
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.SlopeMatrix
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.SymmetryExclusion

/-!
# Fillings of the rings have no common symmetry

Let the group of a hyperbolic link have the pattern of a knot with four rings, and fill the rings
along slopes `(1, t n i)` that grow at different rates, except that the slopes of the rings `1` and
`2` have a constant sum. An isometry that normalises the group and respects infinitely many of
these fillings lies in the group: it acts on the slopes by signs or exchanges the rings `1` and `2`,
linking numbers exclude the exchange, and no symmetry acts on all the cusps by signs.

## Main results

* `FurtherProofs.HaydenSundberg.Pattern.exists_signs_of_isFillingMap`: the signs.
* `FurtherProofs.HaydenSundberg.Pattern.mem_of_isFillingMap`: the isometry lies in the group.
-/

noncomputable section

open Filter Hyperbolic

namespace FurtherProofs.HaydenSundberg

namespace Pattern

variable {N : Type*} [Group N] (P : Pattern N)

/-- A character is the combination of the linking numbers with its values at the meridians. -/
theorem toAdd_character (θ : N →* Multiplicative ℤ) (x : N) :
    (θ x).toAdd = ∑ i, (θ (P.m i)).toAdd * (P.linking i x).toAdd := by
  have h : θ = ∏ i, P.linking i ^ (θ (P.m i)).toAdd := P.character_ext fun j => by
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single j]
    · rw [MonoidHom.zpow_apply, P.linking_self]
      exact Multiplicative.toAdd.injective (by simp)
    · intro i _ hij
      rw [MonoidHom.zpow_apply, P.linking_m i j hij, one_zpow]
    · simp
  conv_lhs => rw [h]
  simp

/-- The value of a character at the longitude of a ring. -/
theorem toAdd_character_l (θ : N →* Multiplicative ℤ) {i : Fin 5} (hi : i ≠ 0) :
    (θ (P.l i)).toAdd = ringLinking i * (θ (P.m 0)).toAdd := by
  rw [P.toAdd_character, Finset.sum_eq_single 0]
  · rw [P.linking_zero_l i hi, toAdd_ofAdd, mul_comm]
  · intro j _ hj
    rw [P.linking_l j i hj hi]
    simp
  · simp

/-- The value of a character at the longitude of the knot. -/
theorem toAdd_character_l_zero (θ : N →* Multiplicative ℤ) :
    (θ (P.l 0)).toAdd = (θ (P.m 0)).toAdd * (P.linking 0 (P.l 0)).toAdd +
      (2 * (θ (P.m 1)).toAdd + 2 * (θ (P.m 2)).toAdd + (θ (P.m 3)).toAdd) := by
  rw [P.toAdd_character, Fin.sum_univ_five, P.linking_l_zero 1 (by decide),
    P.linking_l_zero 2 (by decide), P.linking_l_zero 3 (by decide), P.linking_l_zero 4 (by decide)]
  simp [ringLinking]
  ring

/-- The number of meridians that a filling along the slopes `(1, t i)` of the rings adds to the
longitude of the knot. -/
def framing (t : Fin 5 → ℤ) : ℤ :=
  4 * (t 1 + t 2) + t 3 - (P.linking 0 (P.l 0)).toAdd

variable {t : Fin 5 → ℤ}

/-- A character that kills the slopes of a filling kills the longitude of the filled knot. -/
theorem toAdd_character_l_zero_of_slope {θ : N →* Multiplicative ℤ}
    (h : ∀ i, i ≠ 0 → θ (P.m i * P.l i ^ t i) = 1) :
    (θ (P.l 0)).toAdd = -(P.framing t * (θ (P.m 0)).toAdd) := by
  have key : ∀ i, i ≠ 0 → (θ (P.m i)).toAdd = -(t i * (ringLinking i * (θ (P.m 0)).toAdd)) :=
    fun i hi => by
      have h1 := congrArg Multiplicative.toAdd (h i hi)
      rw [_root_.map_mul, _root_.map_zpow, toAdd_mul, toAdd_zpow, P.toAdd_character_l θ hi] at h1
      exact eq_neg_of_add_eq_zero_left h1
  rw [P.toAdd_character_l_zero, key 1 (by decide), key 2 (by decide), key 3 (by decide)]
  simp only [ringLinking, framing, Matrix.cons_val]
  ring

/-- The homology of a filling of the rings has a character with the value one at the meridian of
the knot. -/
theorem exists_character_of_slope (t : Fin 5 → ℤ) : ∃ χ : N →* Multiplicative ℤ,
    χ (P.m 0) = .ofAdd 1 ∧ ∀ i, i ≠ 0 → χ (P.m i * P.l i ^ t i) = 1 := by
  set χ : N →* Multiplicative ℤ :=
    P.linking 0 * ∏ i, P.linking i ^ (-(t i * ringLinking i)) with hχ
  have hm : ∀ j, (χ (P.m j)).toAdd =
      (P.linking 0 (P.m j)).toAdd - t j * ringLinking j := fun j => by
    rw [hχ, MonoidHom.mul_apply, MonoidHom.finsetProd_apply, Finset.prod_eq_single j]
    · rw [MonoidHom.zpow_apply, P.linking_self]
      simp [sub_eq_add_neg]
    · intro i _ hij
      rw [MonoidHom.zpow_apply, P.linking_m i j hij, one_zpow]
    · simp
  have h0 : (χ (P.m 0)).toAdd = 1 := by rw [hm, P.linking_self]; simp [ringLinking]
  refine ⟨χ, Multiplicative.toAdd.injective h0, fun i hi => Multiplicative.toAdd.injective ?_⟩
  rw [_root_.map_mul, _root_.map_zpow, toAdd_mul, toAdd_zpow, P.toAdd_character_l χ hi, hm, h0,
    P.linking_m 0 i hi.symm]
  simp

section Cusps

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {P : Pattern S.Γ}
  (hP : S.IsCuspBasis P.m P.l)

/-- The meridians and longitudes of the pattern as a basis of the cusps. -/
abbrev cuspBasis : S.CuspBasis 5 := ⟨P.m, P.l, hP⟩

theorem toAdd_character_cuspElement (θ : S.Γ →* Multiplicative ℤ) (i : Fin 5) (d : ℤ × ℤ) :
    (θ (cuspElement (cuspBasis hP) i d)).toAdd =
      d.1 * (θ (P.m i)).toAdd + d.2 * (θ (P.l i)).toAdd := by
  rw [cuspElement, _root_.map_mul, _root_.map_zpow, _root_.map_zpow]
  rfl

/-- The values of a character after an automorphism that acts on the cusps. -/
theorem toAdd_character_map {θ : S.Γ →* Multiplicative ℤ} {ψ : S.Γ ≃* S.Γ} {i j : Fin 5}
    {γ : S.Γ} {A : (ℤ × ℤ) ≃+ (ℤ × ℤ)} (hA : ∀ d, γ * ψ (cuspElement (cuspBasis hP) i d) * γ⁻¹ =
      cuspElement (cuspBasis hP) j (A d)) (d : ℤ × ℤ) :
    (θ (ψ (cuspElement (cuspBasis hP) i d))).toAdd =
      (A d).1 * (θ (P.m j)).toAdd + (A d).2 * (θ (P.l j)).toAdd := by
  rw [← toAdd_character_cuspElement hP, ← hA]
  exact congrArg _ (isConj_iff_eq.1 (θ.map_isConj (isConj_iff.2 ⟨γ, rfl⟩)))

/-- An automorphism that preserves the kernel of a filling of the rings preserves the longitude of
the filled knot, up to sign. -/
theorem map_framing {G : Type*} [Group G] {ρ : S.Γ →* G} {t : Fin 5 → ℤ}
    (hρ : IsFillingMap P.m P.l {i | i ≠ 0} (fun i => (1, t i)) ρ) {ψ : S.Γ ≃* S.Γ}
    (hψ : ∀ g, ρ (ψ g) = 1 ↔ ρ g = 1) {γ : S.Γ} {A : (ℤ × ℤ) ≃+ (ℤ × ℤ)}
    (hA : ∀ d, γ * ψ (cuspElement (cuspBasis hP) 0 d) * γ⁻¹ = cuspElement (cuspBasis hP) 0 (A d)) :
    A (P.framing t, 1) = (P.framing t, 1) ∨ A (P.framing t, 1) = -(P.framing t, 1) := by
  obtain ⟨χ, h0, hχ⟩ := P.exists_character_of_slope t
  have hker : ρ.ker ≤ χ.ker := by
    rw [hρ.ker_eq]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, hi, rfl⟩
    simpa using hχ i hi
  have hslope : ∀ i, i ≠ 0 → ρ (P.m i * P.l i ^ t i) = 1 := fun i hi => by
    have : P.m i * P.l i ^ t i ∈ ρ.ker := hρ.ker_eq ▸
      Subgroup.subset_normalClosure ⟨i, hi, by simp⟩
    exact this
  have h1 := P.toAdd_character_l_zero_of_slope (θ := χ.comp ψ.toMonoidHom) (t := t)
    fun i hi => hker ((hψ _).2 (hslope i hi))
  have h2 := P.toAdd_character_l_zero_of_slope hχ
  have h3 := toAdd_character_cuspElement hP (χ.comp ψ.toMonoidHom) 0 (P.framing t, 1)
  rw [h1, one_mul, add_neg_cancel] at h3
  have h4 := toAdd_character_map hP (θ := χ) hA (P.framing t, 1)
  rw [h2, h0, toAdd_ofAdd, mul_one, mul_one] at h4
  have h5 : A (P.framing t, 1) = (A (P.framing t, 1)).2 • (P.framing t, 1) := by
    ext
    · change _ = (A (P.framing t, 1)).2 * P.framing t
      linear_combination h4.symm.trans h3
    · exact (mul_one _).symm
  have h6 := congrArg (fun d => (A.symm d).2) h5
  rw [A.symm_apply_apply, map_zsmul] at h6
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h6.symm with h | h
  · exact Or.inl (by rw [h5, h, one_smul])
  · exact Or.inr (by rw [h5, h, neg_smul, one_smul])

/-- An automorphism that is a sign on the knot and preserves or exchanges the slopes of the rings
does not exchange them. -/
theorem false_of_exchange {ψ : S.Γ ≃* S.Γ} {j : Fin 5 → Fin 5} {γ : Fin 5 → S.Γ}
    {A : Fin 5 → (ℤ × ℤ) ≃+ (ℤ × ℤ)}
    (hA : ∀ i d, γ i * ψ (cuspElement (cuspBasis hP) i d) * (γ i)⁻¹ =
      cuspElement (cuspBasis hP) (j i) (A i d)) {e₀ : ℤˣ} (h0 : j 0 = 0)
    (hA0 : ∀ d, A 0 d = (e₀ : ℤ) • d) (h3 : j 3 = 3) {e₃ : ℤˣ} (hA3 : ∀ d, A 3 d = (e₃ : ℤ) • d)
    {a b : Fin 5} (hab : a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) (hj : j a = b) {e : ℤˣ} {g : ℤ}
    (hAa : ∀ d, A a d = (e : ℤ) • (d.1, g * d.1 - d.2))
    (hb : (j b = b ∧ ∃ e : ℤˣ, ∀ d, A b d = (e : ℤ) • d) ∨ j b = a) : False := by
  have key : ∀ (θ : S.Γ →* Multiplicative ℤ) i d,
      ((θ.comp ψ.toMonoidHom) (cuspElement (cuspBasis hP) i d)).toAdd =
        (A i d).1 * (θ (P.m (j i))).toAdd + (A i d).2 * (θ (P.l (j i))).toAdd := fun θ i d =>
    toAdd_character_map hP (hA i) d
  have hm : ∀ (θ : S.Γ →* Multiplicative ℤ) i, ((θ.comp ψ.toMonoidHom) (P.m i)).toAdd =
      (A i (1, 0)).1 * (θ (P.m (j i))).toAdd + (A i (1, 0)).2 * (θ (P.l (j i))).toAdd :=
    fun θ i => by simpa [cuspElement] using key θ i (1, 0)
  have hl : ∀ (θ : S.Γ →* Multiplicative ℤ) i, ((θ.comp ψ.toMonoidHom) (P.l i)).toAdd =
      (A i (0, 1)).1 * (θ (P.m (j i))).toAdd + (A i (0, 1)).2 * (θ (P.l (j i))).toAdd :=
    fun θ i => by simpa [cuspElement] using key θ i (0, 1)
  have ha0 : a ≠ 0 := by rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hb0 : b ≠ 0 := by rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hba : ringLinking a = 2 ∧ ringLinking b = 2 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  -- the linking number with the knot gives opposite signs
  have h1 := P.toAdd_character_l ((P.linking 0).comp ψ.toMonoidHom) ha0
  rw [hl, hm, hA0, hAa, hj, h0, P.linking_zero_l b hb0, P.linking_self, P.linking_m 0 b hb0.symm,
    hba.1, hba.2] at h1
  -- the linking number with the second ring gives equal signs
  have ha : (((P.linking b).comp ψ.toMonoidHom) (P.m a)).toAdd = e := by
    rw [hm, hj, hAa, P.linking_self, P.linking_l b b hb0 hb0]
    simp
  obtain ⟨x, hx, hb⟩ : ∃ x : ℤ, (x = 0 ∨ x = 1 ∨ x = -1) ∧
      (((P.linking b).comp ψ.toMonoidHom) (P.m b)).toAdd = x := by
    refine ⟨_, ?_, rfl⟩
    rw [hm]
    rcases hb with ⟨hb, e', he'⟩ | hb
    · rw [hb, he', P.linking_self, P.linking_l b b hb0 hb0]
      rcases Int.units_eq_one_or e' with rfl | rfl <;> simp
    · rw [hb, P.linking_m b a (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide),
        P.linking_l b a hb0 ha0]
      simp
  have h2 := P.toAdd_character_l_zero ((P.linking b).comp ψ.toMonoidHom)
  have hsum : 2 * (((P.linking b).comp ψ.toMonoidHom) (P.m 1)).toAdd +
      2 * (((P.linking b).comp ψ.toMonoidHom) (P.m 2)).toAdd = 2 * e + 2 * x := by
    rw [← ha, ← hb]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  rw [hsum, hl, hm, hm, hA0, hA0, hA3, h0, h3, P.linking_l_zero b hb0, P.linking_m b 0 hb0, hba.2,
    P.linking_m b 3 (by rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide),
    P.linking_l b 3 hb0 (by decide)] at h2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toAdd_one, toAdd_ofAdd, mul_zero, zero_mul,
    mul_one, add_zero, zero_add, zero_sub, mul_neg, neg_mul] at h1 h2
  have he : (e : ℤ) = 1 ∨ (e : ℤ) = -1 := (Int.units_eq_one_or e).imp (by simp [·]) (by simp [·])
  omega

/-- **An automorphism that preserves infinitely many fillings acts on the cusps by signs.**  The
rings are filled along slopes `(1, t n i)`, which grow at different rates, except that the sum of
the slopes of the rings `1` and `2` is constant. -/
theorem exists_signs_of_isFillingMap (hΓ : Function.Surjective (moebius.subgroupComap S.Γ))
    {t : ℕ → Fin 5 → ℤ} {g : ℤ} (ht : ∀ i, i ≠ 0 → Tendsto (fun n => |t n i|) atTop atTop)
    (hg : ∀ n, t n 1 + t n 2 = g)
    (hne : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ¬(i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) →
      Tendsto (fun n => |(|t n i| - |t n j|)|) atTop atTop)
    {G : ℕ → Type*} [∀ n, Group (G n)] {ρ : ∀ n, S.Γ →* G n} {ψ : S.Γ ≃* S.Γ}
    (h : ∃ᶠ n in atTop, IsFillingMap P.m P.l {i | i ≠ 0} (fun i => (1, t n i)) (ρ n) ∧
      ∀ x, ρ n (ψ x) = 1 ↔ ρ n x = 1) :
    ∃ (e : Fin 5 → ℤˣ) (γ : Fin 5 → S.Γ), ∀ i d,
      γ i * ψ (cuspElement (cuspBasis hP) i d) * (γ i)⁻¹ =
        cuspElement (cuspBasis hP) i ((e i : ℤ) • d) := by
  choose j γ A hA using exists_cuspMap (cuspBasis hP) hΓ ψ
  have hmap : ∃ᶠ n in atTop, ∀ i, (i ≠ 0 ↔ j i ≠ 0) ∧ (i ≠ 0 →
      A i (1, t n i) = (1, t n (j i)) ∨ A i (1, t n i) = -(1, t n (j i))) := h.mono fun n hn i =>
    mem_iff_and_map_slope (B := cuspBasis hP) hn.1 (fun i _ h => one_ne_zero (congrArg Prod.fst h))
      hn.2 (hA i)
  have hj : ∀ i, i ≠ 0 ↔ j i ≠ 0 := fun i => (hmap.exists.choose_spec i).1
  have hj0 : j 0 = 0 := of_not_not fun h0 => (hj 0).2 h0 rfl
  -- the knot
  obtain ⟨e₀, he₀⟩ : ∃ e : ℤˣ, ∀ d, A 0 d = (e : ℤ) • d := by
    have hq : Tendsto (fun n => |P.framing (t n)|) atTop atTop := by
      set c := 4 * g - (P.linking 0 (P.l 0)).toAdd with hc
      refine tendsto_atTop_mono (fun n => ?_)
        (tendsto_atTop_add_const_right _ (-|c|) (ht 3 (by decide)))
      have h1 := abs_sub_abs_le_abs_sub (t n 3) (-c)
      rwa [abs_neg, sub_eq_add_neg, show t n 3 - -c = P.framing (t n) by
        rw [framing, hg, hc]; ring] at h1
    obtain ⟨e, he⟩ := exists_eq_smul_of_frequently_map_slope
      (A := (AddEquiv.prodComm.trans (A 0)).trans AddEquiv.prodComm) hq (h.mono fun n hn => by
        have := map_framing hP hn.1 hn.2 (hj0 ▸ hA 0)
        exact this.imp (congrArg Prod.swap) (congrArg Prod.swap))
    exact ⟨e, fun d => congrArg Prod.swap (he d.swap)⟩
  have hcases : ∀ i, i ≠ 0 → (j i = i ∧ ∃ e : ℤˣ, ∀ d, A i d = (e : ℤ) • d) ∨
      ((i = 1 ∧ j i = 2 ∨ i = 2 ∧ j i = 1) ∧
        ∃ e : ℤˣ, ∀ d, A i d = (e : ℤ) • (d.1, g * d.1 - d.2)) := fun i hi => by
    have hfreq := hmap.mono fun n hn => (hn i).2 hi
    by_cases hji : j i = i
    · exact Or.inl ⟨hji, exists_eq_smul_of_frequently_map_slope (ht i hi) (by rwa [hji] at hfreq)⟩
    by_cases hij : i = 1 ∧ j i = 2 ∨ i = 2 ∧ j i = 1
    · refine Or.inr ⟨hij, exists_eq_of_frequently_map_slope_sub (ht i hi) ?_⟩
      have : ∀ n, t n (j i) = g - t n i := fun n => by
        rw [← hg n]
        rcases hij with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> rw [h2] <;> ring
      simpa only [this] using hfreq
    · exact (false_of_frequently_map_slope (ht i hi)
        (hne i (j i) hi ((hj i).1 hi) (Ne.symm hji) hij) hfreq).elim
  obtain ⟨h3, e₃, he₃⟩ := (hcases 3 (by decide)).resolve_right fun h => by
    rcases h.1 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
  have hsign : ∀ i, j i = i ∧ ∃ e : ℤˣ, ∀ d, A i d = (e : ℤ) • d := fun i => by
    by_cases hi : i = 0
    · exact hi ▸ ⟨hj0, e₀, he₀⟩
    refine (hcases i hi).resolve_right fun ⟨hij, e, he⟩ => ?_
    refine false_of_exchange hP hA hj0 he₀ h3 he₃ (a := i) (b := j i) (by tauto) rfl he ?_
    refine (hcases (j i) ((hj i).1 hi)).imp id fun h => ?_
    rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact absurd (h2.symm.trans h3) (by decide)
    · exact h4.trans h1.symm
    · exact h4.trans h1.symm
    · exact absurd (h2.symm.trans h3) (by decide)
  choose hji e he using hsign
  exact ⟨e, γ, fun i d => by rw [hA, hji, he]⟩

/-- An isometry that normalises the group and acts on the cusps by signs lies in the group. -/
theorem mem_of_cusp_signs (hΓ : Function.Surjective (moebius.subgroupComap S.Γ))
    {c : UpperHalfSpace ≃ᵢ UpperHalfSpace} {ψ : S.Γ ≃* S.Γ} (hc : ∀ γ, (ψ γ).1 = c * γ * c⁻¹)
    {e : Fin 5 → ℤˣ} {γ : Fin 5 → S.Γ} (hγ : ∀ i d,
      γ i * ψ (cuspElement (cuspBasis hP) i d) * (γ i)⁻¹ =
        cuspElement (cuspBasis hP) i ((e i : ℤ) • d)) : c ∈ S.Γ := by
  have hcN : c ∈ Subgroup.normalizer (S.Γ : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)) := by
    refine Subgroup.mem_normalizer_iff.2 fun x => ⟨fun hx => hc ⟨x, hx⟩ ▸ (ψ _).2, fun hx => ?_⟩
    have h := hc (ψ.symm ⟨_, hx⟩)
    rw [ψ.apply_symm_apply] at h
    exact mul_left_cancel (mul_right_cancel h) ▸ (ψ.symm _).2
  have hconj : ∀ i x, (γ i * c : UpperHalfSpace ≃ᵢ UpperHalfSpace) * x * (γ i * c)⁻¹ =
      (γ i * ψ x * (γ i)⁻¹ : S.Γ) := fun i x => by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hc, Subgroup.coe_inv]
    group
  have hm : ∀ i, (γ i * c : UpperHalfSpace ≃ᵢ UpperHalfSpace) * P.m i * (γ i * c)⁻¹ =
      P.m i ^ (e i : ℤ) := fun i => by
    have := hγ i (1, 0)
    rw [hconj]
    exact congrArg Subtype.val (by simpa [cuspElement] using this)
  have hl : ∀ i, (γ i * c : UpperHalfSpace ≃ᵢ UpperHalfSpace) * P.l i * (γ i * c)⁻¹ =
      P.l i ^ (e i : ℤ) := fun i => by
    have := hγ i (0, 1)
    rw [hconj]
    exact congrArg Subtype.val (by simpa [cuspElement] using this)
  have hcent : ∀ i, ∀ x : S.Γ, Commute x (P.m i) → Commute x (P.l i) →
      ∃ r s : ℤ, x = P.m i ^ r * P.l i ^ s := fun i x h1 _ => by
    obtain ⟨d, hd⟩ := (cuspBasis hP).exists_eq_of_conj_eq i hΓ (γ := x) (d := (1, 0)) (d' := (1, 0))
      (by simp) (by simpa using mul_inv_eq_iff_eq_mul.2 h1.eq)
    exact ⟨d.1, d.2, hd⟩
  have hcomm : Commute (P.m 0) (P.l 0) := (cuspBasis hP).meridian_mul_longitude 0
  obtain ⟨g, a, b, hab, ha, hb, hprec, -⟩ := hP
  have hp : ∃ p, 0 < p ∧ (γ 0 * c : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p ∈ S.Γ := by
    rcases Int.units_eq_one_or (e 0) with h | h
    · have h1 := hm 0
      have h2 := hl 0
      rw [h, Units.val_one, zpow_one] at h1 h2
      refine exists_pow_mem S.properlyDiscontinuous (hab 0) (ha 0) (hb 0) (P.m 0).2 (P.l 0).2
        (fun δ hδ => ?_) (commute_of_conj_eq h1) (commute_of_conj_eq h2) (P.m 1).2 ?_
      · exact hconj 0 ⟨δ, hδ⟩ ▸ Subtype.prop _
      · rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
        intro hne
        -- the meridian of the ring `1` has an odd linking number with this ring
        have hle : Subgroup.closure {(P.m 0 : UpperHalfSpace ≃ᵢ UpperHalfSpace), ↑(P.l 0)} ≤
            ((Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))).comap (P.linking 1)).map
              S.Γ.subtype := by
          rw [Subgroup.closure_le]
          rintro _ (rfl | rfl)
          · refine ⟨P.m 0, ?_, rfl⟩
            simp [P.linking_m 1 0 (by decide)]
          · refine ⟨P.l 0, ?_, rfl⟩
            simp [P.linking_l_zero 1 (by decide), ringLinking]
        obtain ⟨x, hx, hx1⟩ := hle (hprec 0 0 _ (P.m 1).2 hne).2
        obtain rfl : x = P.m 1 := Subtype.ext hx1
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_comap.1 hx)
        rw [P.linking_self] at hn
        have := congrArg Multiplicative.toAdd hn
        simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at this
        omega
    · have h1 := hm 0
      have h2 := hl 0
      rw [h, Units.val_neg, Units.val_one, zpow_neg_one] at h1 h2
      exact ⟨2, two_pos, sq_eq_one_of_conj_eq_inv (hab 0) (ha 0) (hb 0) h1 h2 ▸ S.Γ.one_mem⟩
  obtain ⟨p, hp, hcp⟩ := hp
  have hpow : ∀ n : ℕ, ∃ δ : S.Γ, (γ 0 * c : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ n = δ * c ^ n := by
    intro n
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨δ, hδ⟩ := ih
      refine ⟨γ 0 * ψ δ, ?_⟩
      rw [pow_succ', hδ, Subgroup.coe_mul, hc, pow_succ']
      group
  refine P.mem_of_signs_of_mem_normalizer hcN hm hl hcomm hp ?_ hcent
    (fun t h1 h2 n hn h => ?_) fun t h1 h2 => ?_
  · obtain ⟨δ, hδ⟩ := hpow p
    exact (S.Γ.mul_mem_cancel_left δ.2).1 (hδ ▸ hcp)
  · obtain ⟨v, hv⟩ := exists_isShift_of_commute (hab 0) (ha 0) (hb 0) h1 h2
    have h0 := (h ▸ hv.pow n).eq_zero
    rw [(mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 hn.ne')] at hv
    exact hv.eq IsShift.one
  · exact sq_eq_one_of_conj_eq_inv (hab 4) (ha 4) (hb 4) h1 h2

include hP in
/-- **Fillings of the rings have no common symmetry.**  The rings are filled along slopes
`(1, t n i)`, which grow at different rates, except that the sum of the slopes of the rings `1` and
`2` is constant. An isometry that normalises the group of the link and preserves the kernels of
infinitely many of these fillings lies in the group. -/
theorem mem_of_isFillingMap (hΓ : Function.Surjective (moebius.subgroupComap S.Γ))
    {t : ℕ → Fin 5 → ℤ} {g : ℤ} (ht : ∀ i, i ≠ 0 → Tendsto (fun n => |t n i|) atTop atTop)
    (hg : ∀ n, t n 1 + t n 2 = g)
    (hne : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ¬(i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) →
      Tendsto (fun n => |(|t n i| - |t n j|)|) atTop atTop)
    {G : ℕ → Type*} [∀ n, Group (G n)] {ρ : ∀ n, S.Γ →* G n} {ψ : S.Γ ≃* S.Γ}
    {c : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hc : ∀ γ, (ψ γ).1 = c * γ * c⁻¹)
    (h : ∃ᶠ n in atTop, IsFillingMap P.m P.l {i | i ≠ 0} (fun i => (1, t n i)) (ρ n) ∧
      ∀ x, ρ n (ψ x) = 1 ↔ ρ n x = 1) : c ∈ S.Γ :=
  have ⟨_, _, hγ⟩ := exists_signs_of_isFillingMap hP hΓ ht hg hne h
  mem_of_cusp_signs hP hΓ hc hγ

end Cusps

end Pattern

end FurtherProofs.HaydenSundberg
