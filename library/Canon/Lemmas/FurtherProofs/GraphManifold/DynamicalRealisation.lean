/-
Left orders and homeomorphisms of the line.
-/
import Canon.GroupTheory.OrderableGroup
import Mathlib.Data.Prod.Lex
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Order.CountableDenseLinearOrder

/-!
# The dynamical realisation of a left order

A countable group with a left order acts on the line.  If a central element exceeds each element
after some powers, the action can be chosen so that this element is the translation by one, and the
group acts by homeomorphisms that commute with it.

## Main results

* `exists_coordinate`: a countable dense order with an automorphism without bounded orbits has a
  coordinate in which it is the translation by one.
* `exists_monoidHom_of_orderIso`: automorphisms that commute with it become homeomorphisms of the
  line.
* `exists_monoidHom_of_isPositiveCone`: the dynamical realisation.
-/

open Set Function

noncomputable section

namespace FurtherProofs.GraphManifold

variable {S : Type*} [LinearOrder S]

/-- A countable dense order with an automorphism that moves every point up, and past each other
point after some steps, has a coordinate in which the automorphism is the translation by one. -/
theorem exists_coordinate [Nonempty S] [Countable S] [DenselyOrdered S] (σ : S ≃o S)
    (h1 : ∀ s, s < σ s) (h2 : ∀ s t, ∃ n : ℕ, t < (σ ^ n) s) :
    ∃ j : S → ℝ, StrictMono j ∧ (∀ s, j (σ s) = j s + 1) ∧ DenseRange j := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hpow : ∀ s, StrictMono fun n : ℤ => (σ ^ n) s := fun s =>
    strictMono_int_of_lt_succ fun n => by
      rw [zpow_add_one]
      exact (σ ^ n).strictMono (h1 s)
  have hν : ∀ s, ∃ n : ℤ, (σ ^ n) s₀ ≤ s ∧ s < (σ ^ (n + 1)) s₀ := fun s => by
    obtain ⟨a, ha⟩ := h2 s₀ s
    obtain ⟨b, hb⟩ := h2 s s₀
    obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd (P := fun n : ℤ => (σ ^ n) s₀ ≤ s)
      ⟨a, fun z hz => (hpow s₀).le_iff_le.1 (hz.trans (by simpa using ha.le))⟩ ⟨-b, by
        have := (σ ^ (-b : ℤ)).strictMono hb
        rw [← RelIso.mul_apply, zpow_neg, zpow_natCast, inv_mul_cancel] at this
        simpa using this.le⟩
    exact ⟨n, hn, lt_of_not_ge fun h => (lt_add_one n).not_ge (hmax _ h)⟩
  choose ν hν1 hν2 using hν
  have hν3 : ∀ (n : ℤ) s, (σ ^ n) s₀ ≤ s → s < (σ ^ (n + 1)) s₀ → ν s = n := fun n s h h' =>
    le_antisymm (Int.lt_add_one_iff.1 ((hpow s₀).lt_iff_lt.1 ((hν1 s).trans_lt h')))
      (Int.lt_add_one_iff.1 ((hpow s₀).lt_iff_lt.1 (h.trans_lt (hν2 s))))
  have : Nonempty (Ioo s₀ (σ s₀)) := nonempty_Ioo_subtype (h1 s₀)
  have : Nonempty (Ioo (0 : ℚ) 1) := nonempty_Ioo_subtype one_pos
  obtain ⟨e⟩ := Order.iso_of_countable_dense (Ioo s₀ (σ s₀)) (Ioo (0 : ℚ) 1)
  -- the coordinate on the fundamental domain
  obtain ⟨u, hu, hu0, hu1, hu2⟩ : ∃ u : S → ℝ, StrictMonoOn u (Ico s₀ (σ s₀)) ∧
      (∀ s ∈ Ico s₀ (σ s₀), 0 ≤ u s) ∧ (∀ s ∈ Ico s₀ (σ s₀), u s < 1) ∧
      ∀ q : ℚ, 0 ≤ q → q < 1 → ∃ s ∈ Ico s₀ (σ s₀), u s = q := by
    classical
    set u : S → ℝ := fun s => if h : s ∈ Ioo s₀ (σ s₀) then ((e ⟨s, h⟩ : ℚ) : ℝ) else 0 with hu
    have hus : u s₀ = 0 := dif_neg fun h => h.1.false
    have hue : ∀ s (h : s ∈ Ioo s₀ (σ s₀)), u s = (e ⟨s, h⟩ : ℚ) := fun s h => dif_pos h
    refine ⟨u, fun s hs t ht hst => ?_, fun s hs => ?_, fun s hs => ?_, fun q hq hq1 => ?_⟩
    · have ht' : t ∈ Ioo s₀ (σ s₀) := ⟨hs.1.trans_lt hst, ht.2⟩
      rw [hue t ht']
      rcases hs.1.eq_or_lt with rfl | h
      · rw [hus]
        exact_mod_cast (e ⟨t, ht'⟩).2.1
      · rw [hue s ⟨h, hs.2⟩]
        exact_mod_cast e.strictMono (show (⟨s, ⟨h, hs.2⟩⟩ : Ioo s₀ (σ s₀)) < ⟨t, ht'⟩ from hst)
    · rcases hs.1.eq_or_lt with rfl | h
      · exact hus.ge
      · rw [hue s ⟨h, hs.2⟩]
        exact_mod_cast (e ⟨s, ⟨h, hs.2⟩⟩).2.1.le
    · rcases hs.1.eq_or_lt with rfl | h
      · rw [hus]
        exact one_pos
      · rw [hue s ⟨h, hs.2⟩]
        exact_mod_cast (e ⟨s, ⟨h, hs.2⟩⟩).2.2
    · rcases hq.eq_or_lt with rfl | h
      · exact ⟨s₀, ⟨le_rfl, h1 s₀⟩, by simpa using hus⟩
      · refine ⟨e.symm ⟨q, h, hq1⟩, Ioo_subset_Ico_self (e.symm ⟨q, h, hq1⟩).2, ?_⟩
        rw [hue _ (e.symm ⟨q, h, hq1⟩).2]
        simp
  have hdom : ∀ s, (σ ^ (-ν s)) s ∈ Ico s₀ (σ s₀) := fun s => by
    constructor
    · have := (σ ^ (-ν s)).monotone (hν1 s)
      rwa [← RelIso.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero] at this
    · have := (σ ^ (-ν s)).strictMono (hν2 s)
      rwa [← RelIso.mul_apply, ← zpow_add, neg_add_cancel_left, zpow_one] at this
  refine ⟨fun s => ν s + u ((σ ^ (-ν s)) s), fun s t hst => ?_, fun s => ?_, ?_⟩
  · have h : ν s ≤ ν t := Int.lt_add_one_iff.1
      ((hpow s₀).lt_iff_lt.1 ((hν1 s).trans_lt (hst.trans (hν2 t))))
    rcases h.eq_or_lt with h | h
    · simp only
      rw [h]
      refine add_lt_add_right (hu ?_ (hdom t) ((σ ^ (-ν t)).strictMono hst)) _
      rw [← h]
      exact hdom s
    · have h3 : ((ν s + 1 : ℤ) : ℝ) ≤ ν t := Int.cast_le.2 (Int.add_one_le_iff.2 h)
      push_cast at h3
      simp only
      linarith [hu1 _ (hdom s), hu0 _ (hdom t)]
  · have h3 : ν (σ s) = ν s + 1 := hν3 _ _
      (by
        rw [add_comm, zpow_one_add]
        exact σ.monotone (hν1 s))
      (by
        rw [add_comm, zpow_one_add]
        exact σ.strictMono (hν2 s))
    simp only
    rw [h3, neg_add, zpow_add, zpow_neg_one, RelIso.mul_apply, RelIso.inv_apply_self]
    push_cast
    ring
  · refine Rat.isDenseEmbedding_coe_real.dense.mono ?_
    rintro _ ⟨q, rfl⟩
    obtain ⟨s, hs, hq⟩ := hu2 (Int.fract q) (Int.fract_nonneg q) (Int.fract_lt_one q)
    have h3 : ν ((σ ^ ⌊q⌋) s) = ⌊q⌋ := hν3 _ _ ((σ ^ ⌊q⌋).monotone hs.1) (by
      rw [zpow_add_one]
      exact (σ ^ ⌊q⌋).strictMono hs.2)
    refine ⟨(σ ^ ⌊q⌋) s, ?_⟩
    simp only
    rw [h3, ← RelIso.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, RelIso.one_apply, hq]
    exact_mod_cast Int.floor_add_fract q

/-- Two monotone functions agree if they agree on the values of `j` and take a dense set of values
there. -/
theorem eq_of_monotone {ι : Type*} {u v : ℝ → ℝ} (hu : Monotone u) (hv : Monotone v) {j : ι → ℝ}
    (h : ∀ s, u (j s) = v (j s)) (hd : DenseRange fun s => u (j s)) : u = v := by
  have key : ∀ u v : ℝ → ℝ, Monotone u → Monotone v → (∀ s, u (j s) = v (j s)) →
      (DenseRange fun s => u (j s)) → ∀ x, v x ≤ u x := fun u v hu hv h hd x => by
    by_contra! hx
    obtain ⟨_, ⟨s, rfl⟩, h1, h2⟩ := hd.exists_between hx
    rcases le_total (j s) x with h3 | h3
    · exact (hu h3).not_gt h1
    · exact ((hv h3).trans_eq (h s).symm).not_gt h2
  exact funext fun x => le_antisymm
    (key v u hv hu (fun s => (h s).symm) (by simpa only [h] using hd) x) (key u v hu hv h hd x)

/-- An automorphism of an order is in a dense coordinate the restriction of a monotone map of the
line. -/
theorem exists_monotone_lift {j : S → ℝ} (hj : StrictMono j) (hd : DenseRange j) (τ : S ≃o S) :
    ∃ F : ℝ → ℝ, Monotone F ∧ ∀ s, F (j s) = j (τ s) := by
  have hbdd : ∀ x, BddAbove ((fun s => j (τ s)) '' {s | j s ≤ x}) := fun x => by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hd.exists_gt x
    refine ⟨j (τ t), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hj.monotone (τ.monotone (hj.le_iff_le.1 (le_trans hs ht.le)))
  have hne : ∀ x, ((fun s => j (τ s)) '' {s | j s ≤ x}).Nonempty := fun x => by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hd.exists_lt x
    exact ⟨_, t, ht.le, rfl⟩
  refine ⟨fun x => sSup ((fun s => j (τ s)) '' {s | j s ≤ x}), fun x y hxy =>
    csSup_le_csSup (hbdd y) (hne x) (image_mono fun s hs => le_trans hs hxy), fun s => ?_⟩
  refine le_antisymm (csSup_le (hne _) ?_) (le_csSup (hbdd _) ⟨s, le_refl (j s), rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  exact hj.monotone (τ.monotone (hj.le_iff_le.1 ht))

/-- An automorphism of the order that commutes with the translation is in the coordinate the
restriction of a monotone map of the line that commutes with the translation by one. -/
theorem exists_lift {σ : S ≃o S} {j : S → ℝ} (hj : StrictMono j) (hσ : ∀ s, j (σ s) = j s + 1)
    (hd : DenseRange j) {τ : S ≃o S} (hτ : ∀ s, τ (σ s) = σ (τ s)) :
    ∃ F : CircleDeg1Lift, ∀ s, F (j s) = j (τ s) := by
  obtain ⟨F, hmono, hFj⟩ := exists_monotone_lift hj hd τ
  have hadd : (fun x => F (x + 1)) = fun x => F x + 1 := by
    have h : ∀ s, F (j s + 1) = F (j s) + 1 := fun s => by
      rw [← hσ, hFj, hFj, hτ, hσ]
    refine eq_of_monotone (fun x y hxy => hmono (by gcongr)) (fun x y hxy => by
      gcongr
      exact hmono hxy) h ?_
    simp only [← hσ, hFj]
    exact (congrArg Dense ((σ.trans τ).surjective.range_comp j)).mpr hd
  exact ⟨⟨⟨F, hmono⟩, fun x => congrFun hadd x⟩, hFj⟩

/-- A group of automorphisms of a countable dense order that commute with an automorphism that moves
every point up, and past each other point after some steps, acts on the line by homeomorphisms that
commute with the translation by one. -/
theorem exists_monoidHom_of_orderIso {G : Type*} [Group G] [Nonempty S] [Countable S]
    [DenselyOrdered S] (θ : G →* (S ≃o S)) {h : G} (hc : ∀ g, Commute g h) (h1 : ∀ s, s < θ h s)
    (h2 : ∀ s t, ∃ n : ℕ, t < θ (h ^ n) s) :
    ∃ (ρ : G →* CircleDeg1Liftˣ) (j : S → ℝ), StrictMono j ∧ (∀ g s, ρ g (j s) = j (θ g s)) ∧
      ρ h = CircleDeg1Lift.translate (.ofAdd 1) := by
  obtain ⟨j, hj, hσ, hd⟩ := exists_coordinate (θ h) h1 (by simpa only [map_pow] using h2)
  have hθ : ∀ g s, θ g (θ h s) = θ h (θ g s) := fun g s => by
    rw [← RelIso.mul_apply, ← RelIso.mul_apply, ← map_mul, ← map_mul, (hc g).eq]
  choose F hF using fun g => exists_lift hj hσ hd (hθ g)
  have huniq : ∀ (g : G) (F' : CircleDeg1Lift), (∀ s, F' (j s) = j (θ g s)) → F' = F g :=
    fun g F' h => DFunLike.coe_injective <| eq_of_monotone F'.monotone (F g).monotone
      (fun s => (h s).trans (hF g s).symm) (by
        simp only [h]
        exact (congrArg Dense ((θ g).surjective.range_comp j)).mpr hd)
  let ρ : G →* CircleDeg1Lift :=
    { toFun := F
      map_one' := (huniq 1 1 fun s => by simp).symm
      map_mul' := fun g g' => (huniq _ _ fun s => by
        rw [CircleDeg1Lift.mul_apply, hF, hF, map_mul, RelIso.mul_apply]).symm }
  refine ⟨ρ.toHomUnits, j, hj, hF, Units.ext (huniq h _ fun s => ?_).symm⟩
  rw [hσ, CircleDeg1Lift.translate_apply, add_comm]

open Group in
/-- A group with a left order acts on its lexicographic product with the rational numbers. -/
theorem exists_lexAction {G : Type*} [Group G] {P : Set G} (hP : IsPositiveCone P) :
    ∃ (_ : LinearOrder G) (θ : G →* (G ×ₗ ℚ ≃o G ×ₗ ℚ)), (∀ a b : G, a < b ↔ a⁻¹ * b ∈ P) ∧
      ∀ g a q, θ g (toLex (a, q)) = toLex (g * a, q) := by
  classical
  obtain ⟨hmul, hone, hinv, htot⟩ := hP
  have : IsStrictTotalOrder G (ConeOrder P) :=
    { irrefl := fun g => by simpa [ConeOrder] using hone
      trans := fun a b c h1 h2 => by simpa [ConeOrder, mul_assoc] using hmul _ h1 _ h2
      trichotomous := fun a b h1 h2 => by
        rcases htot (a⁻¹ * b) with h | h | h
        · exact (inv_mul_eq_one.1 h)
        · exact (h1 h).elim
        · exact (h2 (by simpa [ConeOrder] using h)).elim }
  let _ : LinearOrder G := linearOrderOfSTO (ConeOrder P)
  have hlt : ∀ a b : G, a < b ↔ a⁻¹ * b ∈ P := fun a b => Iff.rfl
  have hleft : ∀ g a b : G, g * a < g * b ↔ a < b := fun g a b => by
    rw [hlt, hlt, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let θ : G →* (G ×ₗ ℚ ≃o G ×ₗ ℚ) :=
    { toFun := fun g => StrictMono.orderIsoOfRightInverse
        (fun s => toLex (g * (ofLex s).1, (ofLex s).2))
        (fun s t hst => by
          rw [Prod.Lex.toLex_lt_toLex, hleft, mul_right_inj]
          exact Prod.Lex.lt_iff.1 hst)
        (fun s => toLex (g⁻¹ * (ofLex s).1, (ofLex s).2)) fun s => by simp
      map_one' := by
        ext s
        simp
      map_mul' := fun g g' => RelIso.ext fun s =>
        congrArg (fun a => toLex (a, (ofLex s).2)) (mul_assoc g g' (ofLex s).1) }
  exact ⟨_, θ, hlt, fun g a q => rfl⟩

open Group in
/-- **The dynamical realisation.**  A countable group with a left order, in which a central element
exceeds each element after some powers, acts on the line by homeomorphisms that commute with the
translation by one, which is the action of that central element, and some point is moved up by all
positive elements. -/
theorem exists_monoidHom_of_isPositiveCone {G : Type*} [Group G] [Countable G] {P : Set G}
    (hP : IsPositiveCone P) {h : G} (hc : ∀ g, Commute g h) (hh : h ∈ P)
    (hb : ∀ g, ∃ n : ℕ, g⁻¹ * h ^ n ∈ P) :
    ∃ ρ : G →* CircleDeg1Liftˣ, ρ h = CircleDeg1Lift.translate (.ofAdd 1) ∧
      ∃ x, ∀ g ∈ P, x < ρ g x := by
  obtain ⟨_, θ, hlt, hθ⟩ := exists_lexAction hP
  have : Countable (G ×ₗ ℚ) := inferInstanceAs (Countable (G × ℚ))
  have h1 : ∀ a q, toLex (a, q) < θ h (toLex (a, q)) := fun a q => by
    rw [hθ, Prod.Lex.toLex_lt_toLex, hlt, ← (hc a).eq]
    exact Or.inl (by simpa using hh)
  have h2 : ∀ a q b r, ∃ n : ℕ, toLex (b, r) < θ (h ^ n) (toLex (a, q)) := fun a q b r => by
    obtain ⟨n, hn⟩ := hb (a⁻¹ * b)
    refine ⟨n, ?_⟩
    rw [hθ, Prod.Lex.toLex_lt_toLex, hlt, ← ((hc a).pow_right n).eq]
    exact Or.inl (by simpa [mul_assoc] using hn)
  obtain ⟨ρ, j, hj, hρ, hρh⟩ := exists_monoidHom_of_orderIso θ hc
    (fun s => h1 (ofLex s).1 (ofLex s).2) fun s t => h2 _ _ _ _
  refine ⟨ρ, hρh, j (toLex (1, 0)), fun g hg => ?_⟩
  rw [hρ, hθ]
  exact hj (Prod.Lex.toLex_lt_toLex.2 (Or.inl ((hlt _ _).2 (by simpa using hg))))

end FurtherProofs.GraphManifold
