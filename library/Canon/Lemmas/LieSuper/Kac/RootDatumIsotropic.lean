/-
Root data of Lie superalgebras all of whose odd roots have length zero.
-/
import Canon.Lemmas.LieSuper.Kac.RootComponents

/-!
# Root data whose odd roots all have length zero

General facts on a root datum of a Lie superalgebra (`LieSuperalgebraB.SuperRootDatum`) in which
every odd root `a` has `(a, a) = 0`.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.two_mul_form_eq_of_forall_isotropic`: the Cartan number of an
  odd root with respect to an even root is `0`, `1` or `-1`.
* `LieSuperalgebraB.SuperRootDatum.sub_mem_even_or_add_mem_even`: two odd roots of length zero
  that are not orthogonal are exchanged, up to sign, by the reflection in an even root, their
  difference or their sum.
* `LieSuperalgebraB.SuperRootDatum.odd_subset_and_exists_form_ne_zero`: the odd roots are
  connected by non-orthogonality, and no even root is orthogonal to all of them.
* `LieSuperalgebraB.SuperRootDatum.exists_odd_sub_eq_of_mem_even`: if there is an odd root,
  every even root is a difference of two odd roots.
* `LieSuperalgebraB.SuperRootDatum.add_eq_zero_or_two_smul_sub_mem_even`: the pair rule for two
  orthogonal moves `a - g`, `a - g'` of an odd root `a`.
* `LieSuperalgebraB.SuperRootDatum.mem_orbit_or_neg_mem_orbit`: every odd root or its opposite
  is in the orbit of a given odd root under the reflections in the even roots.
* `LieSuperalgebraB.SuperRootDatum.exists_mem_component_form_ne_zero`: an odd root is not
  orthogonal to any component of the even roots.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  (D : SuperRootDatum K V) {a b g g' : V}

/-- If all odd roots have length zero, the Cartan number of an odd root `a` with respect to an
even root `g` is `0`, `1` or `-1`: `(a, g) = 0` or `2 (a, g) = ± (g, g)`. -/
theorem two_mul_form_eq_of_forall_isotropic [CharZero K] (h : ∀ c ∈ D.odd, D.form c c = 0)
    (ha : a ∈ D.odd) (hg : g ∈ D.even) : D.form a g = 0 ∨ 2 * D.form a g = D.form g g ∨
      2 * D.form a g = -D.form g g := by
  obtain ⟨p, q, hstr, hform⟩ := D.string_odd g hg a ha
  have hgg := D.form_self_ne_zero g hg
  -- the members of the string have length zero
  have key : ∀ k : ℤ, -(q : ℤ) ≤ k → k ≤ p → (k : K) * (k + q - p) = 0 := by
    intro k hk1 hk2
    have h1 := h _ ((hstr k).mpr ⟨hk1, hk2⟩)
    have h2 : D.form (a + k • g) (a + k • g) = (k : K) * (k + q - p) * D.form g g := by
      rw [← Int.cast_smul_eq_zsmul K k g]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h a ha, D.form_symm g a]
      linear_combination (k : K) * hform
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_right hgg
  have hp : 1 ≤ p → p = q + 1 := by
    intro hp
    have h1 := key 1 (by omega) (by omega)
    have h2 : ((1 + q - p : ℤ) : K) = 0 := by
      push_cast
      simpa using h1
    have h3 := Int.cast_eq_zero.mp h2
    omega
  have hq : 1 ≤ q → q = p + 1 := by
    intro hq
    have h1 := key (-1) (by omega) (by omega)
    push_cast at h1
    have h2 : ((-1 + q - p : ℤ) : K) = 0 := by
      push_cast
      linear_combination -h1
    have h3 := Int.cast_eq_zero.mp h2
    omega
  rcases Nat.eq_zero_or_pos p with hp0 | hp0 <;> rcases Nat.eq_zero_or_pos q with hq0 | hq0
  · left
    rw [hp0, hq0, sub_self, zero_mul] at hform
    exact (mul_eq_zero.mp hform).resolve_left two_ne_zero
  · right; left
    have := hq hq0
    rw [this, hp0] at hform
    simpa using hform
  · right; right
    have := hp hp0
    rw [this, hq0] at hform
    simpa using hform
  · have h1 := hp hp0
    have h2 := hq hq0
    omega

/-- Two odd roots `a`, `b` of length zero that are not orthogonal: either `b - a` is an even
root `g` with `2 (a, g) = -(g, g)`, so that `b` is the reflection of `a` in `g`, or `b + a` is
an even root `g` with `2 (a, g) = (g, g)`, so that `-b` is the reflection of `a` in `g`. -/
theorem sub_mem_even_or_add_mem_even (ha : a ∈ D.odd) (haa : D.form a a = 0) (hb : b ∈ D.odd)
    (hbb : D.form b b = 0) (hab : D.form a b ≠ 0) :
    (b - a ∈ D.even ∧ 2 * D.form a (b - a) = -D.form (b - a) (b - a)) ∨
      (b + a ∈ D.even ∧ 2 * D.form a (b + a) = D.form (b + a) (b + a)) := by
  have hba := D.form_symm b a
  rcases D.isotropic_odd a ha haa b hb hab with ⟨h1, -⟩ | ⟨h1, -⟩
  · refine Or.inr ⟨h1, ?_⟩
    simp only [map_add, LinearMap.add_apply, haa, hbb, hba]
    ring
  · refine Or.inl ⟨h1, ?_⟩
    simp only [map_sub, LinearMap.sub_apply, haa, hbb, hba]
    ring

/-- If all odd roots have length zero, the odd roots are connected by non-orthogonality: a set
`O` that contains an odd root and, with every odd root in it, the odd roots not orthogonal to
it, contains all the odd roots; moreover every even root is not orthogonal to some odd root
in `O`. -/
theorem odd_subset_and_exists_form_ne_zero (h : ∀ c ∈ D.odd, D.form c c = 0) {O : Set V}
    (ha : a ∈ D.odd) (haO : a ∈ O)
    (hO : ∀ b ∈ O, b ∈ D.odd → ∀ b' ∈ D.odd, D.form b b' ≠ 0 → b' ∈ O) :
    D.odd ⊆ O ∧ ∀ g ∈ D.even, ∃ b ∈ O, b ∈ D.odd ∧ D.form b g ≠ 0 := by
  set S : Set V := {v | (v ∈ O ∧ v ∈ D.odd) ∨ (v ∈ D.even ∧ ∃ b ∈ O, b ∈ D.odd ∧ D.form b v ≠ 0)}
    with hS
  -- a root not orthogonal to a member of `S` is not orthogonal to an odd root in `O`
  have hS1 : ∀ s ∈ S, ∀ t : V, D.form s t ≠ 0 → ∃ b ∈ O, b ∈ D.odd ∧ D.form b t ≠ 0 := by
    rintro s (⟨hsO, hs⟩ | ⟨hs, b, hbO, hb, hbs⟩) t hst
    · exact ⟨s, hsO, hs, hst⟩
    · by_cases hbt : D.form b t = 0
      · rcases D.isotropic_even b hb (h b hb) s hs hbs with ⟨h1, -⟩ | ⟨h1, -⟩
        · refine ⟨s + b, hO b hbO hb _ h1 ?_, h1, ?_⟩
          · rwa [map_add, h b hb, add_zero]
          · rwa [map_add, LinearMap.add_apply, hbt, add_zero]
        · refine ⟨s - b, hO b hbO hb _ h1 ?_, h1, ?_⟩
          · rwa [map_sub, h b hb, sub_zero]
          · rwa [map_sub, LinearMap.sub_apply, hbt, sub_zero]
      · exact ⟨b, hbO, hb, hbt⟩
  have hS2 : ∀ s ∈ S, s ∈ D.even ∪ D.odd → ∀ t ∉ S, t ∈ D.even ∪ D.odd → D.form s t = 0 := by
    intro s hs _ t ht ht'
    by_contra hst
    obtain ⟨b, hbO, hb, hbt⟩ := hS1 s hs t hst
    rcases ht' with ht' | ht'
    · exact ht (Or.inr ⟨ht', b, hbO, hb, hbt⟩)
    · exact ht (Or.inl ⟨hO b hbO hb t ht' hbt, ht'⟩)
  have hall := D.mem_of_orthogonal S hS2 a (Or.inl ⟨haO, ha⟩) (Or.inr ha)
  refine ⟨fun b hb => ?_, fun g hg => ?_⟩
  · rcases hall b (Or.inr hb) with h1 | h1
    · exact h1.1
    · exact absurd hb (D.notMem_odd b h1.1)
  · rcases hall g (Or.inl hg) with h1 | h1
    · exact absurd h1.2 (D.notMem_odd g hg)
    · exact h1.2

/-- If there is an odd root and all odd roots have length zero, every even root is the
difference of two odd roots that are not orthogonal. -/
theorem exists_odd_sub_eq_of_mem_even (h : ∀ c ∈ D.odd, D.form c c = 0) (hodd : D.odd.Nonempty)
    (hg : g ∈ D.even) :
    ∃ b ∈ D.odd, ∃ b' ∈ D.odd, D.form b b' ≠ 0 ∧ g = b' - b := by
  obtain ⟨a, ha⟩ := hodd
  obtain ⟨b, -, hb, hbg⟩ := (D.odd_subset_and_exists_form_ne_zero h (O := Set.univ) ha
    (Set.mem_univ a) (fun _ _ _ _ _ _ => Set.mem_univ _)).2 g hg
  rcases D.isotropic_even b hb (h b hb) g hg hbg with ⟨h1, -⟩ | ⟨h1, -⟩
  · refine ⟨b, hb, g + b, h1, ?_, by abel⟩
    rwa [map_add, h b hb, add_zero]
  · refine ⟨-b, D.neg_mem_odd b hb, g - b, h1, ?_, by abel⟩
    rw [map_neg, LinearMap.neg_apply, map_sub, h b hb, sub_zero]
    exact neg_ne_zero.mpr hbg

/-- The pair rule.  Let all odd roots have length zero, and let `a`, `a - g` and `a - g'` be
odd roots with `g` orthogonal to `g'` and `g - g'` not an even root.  Then `g` and `g'` have
opposite lengths, or `2 a - g - g'` is an even root. -/
theorem add_eq_zero_or_two_smul_sub_mem_even (h : ∀ c ∈ D.odd, D.form c c = 0) (ha : a ∈ D.odd)
    (hg : a - g ∈ D.odd) (hg' : a - g' ∈ D.odd) (horth : D.form g g' = 0)
    (hsub : g - g' ∉ D.even) :
    D.form g g + D.form g' g' = 0 ∨ (2 : K) • a - g - g' ∈ D.even := by
  by_contra hcon
  rw [not_or] at hcon
  have h1 := h _ hg
  have h2 := h _ hg'
  have haa := h a ha
  simp only [map_sub, LinearMap.sub_apply, haa, D.form_symm g a] at h1
  simp only [map_sub, LinearMap.sub_apply, haa, D.form_symm g' a] at h2
  have h3 : D.form (a - g) (a - g') ≠ 0 := by
    simp only [map_sub, LinearMap.sub_apply, haa, D.form_symm g a, horth]
    intro h0
    exact hcon.1 (by linear_combination h1 + h2 - 2 * h0)
  rcases D.isotropic_odd _ hg (h _ hg) _ hg' h3 with ⟨h4, -⟩ | ⟨h4, -⟩
  · refine hcon.2 ?_
    rw [two_smul]
    convert h4 using 1
    abel
  · refine hsub ?_
    convert h4 using 1
    abel

/-- If all odd roots have length zero, every odd root or its opposite is obtained from a given
odd root by reflections in even roots. -/
theorem mem_orbit_or_neg_mem_orbit (h : ∀ c ∈ D.odd, D.form c c = 0) (ha : a ∈ D.odd)
    (hb : b ∈ D.odd) : b ∈ D.orbit D.even a ∨ -b ∈ D.orbit D.even a := by
  refine (D.odd_subset_and_exists_form_ne_zero h
    (O := {b | b ∈ D.orbit D.even a ∨ -b ∈ D.orbit D.even a}) ha
    (Or.inl (D.self_mem_orbit _ _)) ?_).1 hb
  intro b hbO hb b' hb' hbb'
  -- `b'` or `-b'` is a reflection of `b`
  have key : ∃ g ∈ D.even, b' = D.reflect g b ∨ -b' = D.reflect g b := by
    rcases D.sub_mem_even_or_add_mem_even hb (h b hb) hb' (h b' hb') hbb' with
      ⟨hg, hc⟩ | ⟨hg, hc⟩
    · refine ⟨b' - b, hg, Or.inl ?_⟩
      have h1 : D.cartan b (b' - b) = -1 := by
        rw [cartan, hc, neg_div, div_self (D.form_self_ne_zero _ hg)]
      rw [reflect, h1, neg_one_smul]
      abel
    · refine ⟨b' + b, hg, Or.inr ?_⟩
      have h1 : D.cartan b (b' + b) = 1 := by
        rw [cartan, hc, div_self (D.form_self_ne_zero _ hg)]
      rw [reflect, h1, one_smul]
      abel
  obtain ⟨g, hg, hgb⟩ := key
  rcases hbO with hbO | hbO
  · have h1 := D.reflect_mem_orbit hbO hg
    rcases hgb with h2 | h2
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inr (h2 ▸ h1)
  · have h1 := D.reflect_mem_orbit hbO hg
    rw [D.reflect_neg] at h1
    rcases hgb with h2 | h2
    · exact Or.inr (h2 ▸ h1)
    · rw [← h2, neg_neg] at h1
      exact Or.inl h1

/-- If all odd roots have length zero, an odd root is not orthogonal to any component of the
even roots: every component has a member not orthogonal to it. -/
theorem exists_mem_component_form_ne_zero (h : ∀ c ∈ D.odd, D.form c c = 0) (ha : a ∈ D.odd)
    (hg : g ∈ D.even) : ∃ g' ∈ D.component g, D.form a g' ≠ 0 := by
  -- a member of the orbit of `a` is orthogonal to the components to which `a` is orthogonal
  have key : ∀ y ∈ D.orbit D.even a, ∀ g ∈ D.even, D.form y g ≠ 0 →
      ∃ g' ∈ D.component g, D.form a g' ≠ 0 := by
    intro y hy
    induction hy with
    | refl => exact fun g hg hag => ⟨g, D.self_mem_component hg, hag⟩
    | @tail u y _ huy ih =>
      obtain ⟨e, he, rfl⟩ := huy
      intro g hg hyg
      by_cases hug : D.form u g = 0
      · rw [reflect, map_sub, LinearMap.sub_apply, hug, zero_sub, neg_ne_zero, map_smul,
          LinearMap.smul_apply, smul_eq_mul] at hyg
        have hue : D.form u e ≠ 0 := fun h0 => by
          rw [cartan, h0, mul_zero, zero_div, zero_mul] at hyg
          exact hyg rfl
        have heg : D.form g e ≠ 0 := fun h0 => by
          rw [D.form_symm e g, h0, mul_zero] at hyg
          exact hyg rfl
        obtain ⟨g', hg', hag'⟩ := ih e he hue
        exact ⟨g', ⟨hg'.1, Relation.ReflTransGen.head ⟨hg, he, heg⟩ hg'.2⟩, hag'⟩
      · exact ih g hg hug
  obtain ⟨b, -, hb, hbg⟩ := (D.odd_subset_and_exists_form_ne_zero h (O := Set.univ) ha
    (Set.mem_univ a) (fun _ _ _ _ _ _ => Set.mem_univ _)).2 g hg
  rcases D.mem_orbit_or_neg_mem_orbit h ha hb with hbo | hbo
  · exact key b hbo g hg hbg
  · refine key (-b) hbo g hg ?_
    rw [map_neg, LinearMap.neg_apply]
    exact neg_ne_zero.mpr hbg

end SuperRootDatum

end LieSuperalgebraB
