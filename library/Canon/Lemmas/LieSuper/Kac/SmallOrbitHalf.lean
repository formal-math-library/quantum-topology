/-
Small orbits of a root set that contain the half of a root.
-/
import Canon.Lemmas.LieSuper.Kac.HalfSystem
import Canon.Lemmas.LieSuper.Kac.SmallOrbitRoots

/-!
# Small orbits that contain the half of a root

Let `X` be a small orbit of a reduced irreducible root set `Phi` and suppose that the double
of one member of `X` is a root.  Then the double of every member is a root, `X` is stable
under `x ↦ -x`, two members that are neither equal nor opposite are orthogonal, and the roots
are the sums and differences of two such members and the doubles of the members: `X` is an
orthogonal frame with its opposites and `Phi` is the root set of type `C` on it.

## Main statement

* `SmallOrbit.IsSmallOrbit.isFrameShapeC`: a small orbit with a member whose double is a root
  has the shape `SmallOrbit.IsFrameShapeC`.
-/

namespace SmallOrbit

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

variable {B : LinearMap.BilinForm k V} {Phi X : Finset V}

/-- The reflection in the double of a vector of non-zero square maps the vector to its
opposite. -/
private theorem refl_two_smul_self [NeZero (2 : k)] {x : V} (hx : B x x ≠ 0) :
    refl B ((2 : k) • x) x = -x := by
  have h1 : coef B x ((2 : k) • x) = 1 := by
    have h2 : (2 : k) ≠ 0 := two_ne_zero
    simp only [coef, map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  rw [refl, h1, one_smul, two_smul]
  abel

namespace IsSmallOrbit

variable {x₀ : V}

/-- If the double of one member of an orbit is a root, so is the double of every member. -/
private theorem two_smul_mem (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X) (hx₀ : x₀ ∈ X)
    (h2 : (2 : k) • x₀ ∈ Phi) {x : V} (hx : x ∈ X) : (2 : k) • x ∈ Phi := by
  refine hX.transitive {x | (2 : k) • x ∈ Phi} ⟨x₀, hx₀, h2⟩ (fun y _ hyS g hg => ?_) x hx
  change (2 : k) • refl B g y ∈ Phi
  have h1 := h.refl_mem _ hyS g hg
  rwa [refl, coef_smul, mul_smul, ← smul_sub] at h1

/-- A vector whose double is a root has non-zero square. -/
private theorem form_self_ne_zero_of_two_smul_mem (h : IsRootSet B Phi) {x : V}
    (hx : (2 : k) • x ∈ Phi) : B x x ≠ 0 := by
  intro h0
  refine h.ne_zero _ hx ?_
  simp only [map_smul, LinearMap.smul_apply, h0, smul_zero]

variable [CharZero k]

/-- An orbit with a member whose double is a root contains the opposites of its members. -/
private theorem neg_mem_of_two_smul_mem (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X)
    (hx₀ : x₀ ∈ X) (h2 : (2 : k) • x₀ ∈ Phi) {x : V} (hx : x ∈ X) : -x ∈ X := by
  have h2x := hX.two_smul_mem h hx₀ h2 hx
  have h1 := hX.refl_mem x hx _ h2x
  rwa [refl_two_smul_self (form_self_ne_zero_of_two_smul_mem h h2x)] at h1

/-- In a small orbit with a member whose double is a root, two members that are neither equal
nor opposite are orthogonal. -/
private theorem form_eq_zero_of_two_smul_mem (h : IsRootSet B Phi)
    (hX : IsSmallOrbit B Phi X) (hx₀ : x₀ ∈ X) (h2 : (2 : k) • x₀ ∈ Phi) {x y : V}
    (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (hne' : x ≠ -y) : B x y = 0 := by
  by_contra ht
  have h2y := hX.two_smul_mem h hx₀ h2 hy
  have hyy := form_self_ne_zero_of_two_smul_mem h h2y
  have hny := hX.neg_mem_of_two_smul_mem h hx₀ h2 hy
  have hxx : B x x = B y y := hX.form_self_eq h hx hy
  -- the difference and the sum are roots
  have hsub : x - y ∈ Phi :=
    (hX.small x hx y hy hne).resolve_right fun h0 => hne' (eq_neg_of_add_eq_zero_left h0)
  have hadd : x + y ∈ Phi := by
    have h1 := (hX.small x hx (-y) hny hne').resolve_right fun h0 =>
      hne (by rwa [← sub_eq_add_neg, sub_eq_zero] at h0)
    rwa [sub_neg_eq_add] at h1
  -- the Cartan number of `x` against the root `2 y` is `(x, y) / (y, y)`, and it is `±1`
  have hp : coef B x ((2 : k) • y) = B x y / B y y := by
    simp only [coef, map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  have hp1 : B x y / B y y = 1 ∨ B x y / B y y = -1 := by
    rw [← hp]
    rcases hX.coef_cases h hx h2y with h1 | h1 | h1 | h1
    · rw [hp] at h1
      exact absurd h1 (div_ne_zero ht hyy)
    · exact Or.inl h1
    · exact Or.inr h1
    · exact h.reduced _ h2y _ (h1 ▸ hX.two_smul_mem h hx₀ h2 hx)
  rcases hp1 with h1 | h1
  · have h3 : B x y = B y y := by
      rw [div_eq_iff hyy, one_mul] at h1
      exact h1
    refine h.ne_zero _ hsub ?_
    simp only [map_sub, LinearMap.sub_apply, h.symm y x, h3, hxx]
    ring
  · have h3 : B x y = -B y y := by
      rw [div_eq_iff hyy, neg_one_mul] at h1
      exact h1
    refine h.ne_zero _ hadd ?_
    simp only [map_add, LinearMap.add_apply, h.symm y x, h3, hxx]
    ring

/-- **Small orbits of half-roots.**  A small orbit with a member whose double is a root
consists of the vectors of an orthogonal frame and their opposites, and the roots are the sums
and differences of two vectors of the frame and the doubles of its vectors. -/
theorem isFrameShapeC (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X) (hx₀ : x₀ ∈ X)
    (h2 : (2 : k) • x₀ ∈ Phi) : IsFrameShapeC B Phi X := by
  have hneg : ∀ x ∈ X, -x ∈ X := fun x hx => hX.neg_mem_of_two_smul_mem h hx₀ h2 hx
  have h2X : ∀ x ∈ X, (2 : ℕ) • x ∈ Phi := fun x hx => by
    have h1 := hX.two_smul_mem h hx₀ h2 hx
    rwa [two_smul, ← two_nsmul] at h1
  obtain ⟨n, x, hxX, hxne, hxall⟩ := X.exists_fin_ne_neg
  refine ⟨n, x, B x₀ x₀, ⟨form_self_ne_zero_of_two_smul_mem h h2,
    fun i => hX.form_self_eq h (hxX i) hx₀,
    fun i j hij => hX.form_eq_zero_of_two_smul_mem h hx₀ h2 (hxX i) (hxX j) (hxne i j hij).1
      (hxne i j hij).2, fun v => ⟨hxall v, ?_⟩⟩, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact hxX i
    · exact hneg _ (hxX i)
  · -- a root is a difference of two members of the orbit or a multiple of a member
    rcases hX.root_cases h hv with ⟨y, hy, z, hz, rfl⟩ | ⟨y, hy, c, rfl⟩
    · obtain ⟨i, hi⟩ := hxall y hy
      obtain ⟨j, hj⟩ := hxall z hz
      have hyz : y ≠ z := fun h0 => h.ne_zero _ hv (by rw [h0, sub_self, map_zero])
      by_cases hij : i = j
      · subst hij
        refine Or.inr ⟨i, ?_⟩
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd rfl hyz
        · exact Or.inl (by rw [sub_neg_eq_add, two_nsmul])
        · exact Or.inr (by rw [two_nsmul, neg_add, sub_eq_add_neg])
        · exact absurd rfl hyz
      · refine Or.inl ?_
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact ⟨i, j, hij, Or.inr (Or.inl rfl)⟩
        · exact ⟨i, j, hij, Or.inl (by abel)⟩
        · exact ⟨i, j, hij, Or.inr (Or.inr (by abel))⟩
        · exact ⟨j, i, Ne.symm hij, Or.inr (Or.inl (by abel))⟩
    · obtain ⟨i, hi⟩ := hxall y hy
      have h2y := hX.two_smul_mem h hx₀ h2 hy
      have hc : (c / 2) • (2 : k) • y ∈ Phi := by
        rwa [smul_smul, div_mul_cancel₀ c (two_ne_zero' k)]
      have hcy : ∀ d : k, c / 2 = d → c • y = d • (2 : ℕ) • y := fun d hd => by
        rw [← hd, two_nsmul, ← two_smul k y, smul_smul, div_mul_cancel₀ c (two_ne_zero' k)]
      refine Or.inr ⟨i, ?_⟩
      rcases h.reduced _ h2y _ hc with h1 | h1 <;> rcases hi with rfl | rfl
      · exact Or.inl (by rw [hcy 1 h1, one_smul])
      · exact Or.inr (by rw [hcy 1 h1, one_smul, smul_neg])
      · exact Or.inr (by rw [hcy (-1) h1, neg_one_smul])
      · exact Or.inl (by rw [hcy (-1) h1, neg_one_smul, smul_neg, neg_neg])
  · rintro (⟨i, j, hij, rfl | rfl | rfl⟩ | ⟨i, rfl | rfl⟩)
    · have h1 := (hX.small _ (hxX i) _ (hneg _ (hxX j)) (hxne i j hij).2).resolve_right
        fun h0 => (hxne i j hij).1 (by rwa [← sub_eq_add_neg, sub_eq_zero] at h0)
      rwa [sub_neg_eq_add] at h1
    · exact (hX.small _ (hxX i) _ (hxX j) (hxne i j hij).1).resolve_right
        fun h0 => (hxne i j hij).2 (eq_neg_of_add_eq_zero_left h0)
    · have h1 := (hX.small _ (hneg _ (hxX i)) _ (hxX j)
        (fun h0 => (hxne i j hij).2 (by rw [← h0, neg_neg]))).resolve_right
        fun h0 => (hxne i j hij).1 (by rwa [neg_add_eq_zero] at h0)
      rwa [← neg_add'] at h1
    · exact h2X _ (hxX i)
    · have h1 := h2X _ (hneg _ (hxX i))
      rwa [smul_neg] at h1

end IsSmallOrbit

end SmallOrbit
