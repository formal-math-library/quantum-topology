import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Union

/-!
# Laws of gluing

Gluing is associative, and products of disjoint unions are compatible with it up to the sign rule.

## Main results

* `FurtherNotions.Reduction.mul_assoc`: products are associative.
* `FurtherNotions.Reduction.mul_comm`: products commute up to the sign.
* `FurtherNotions.Reduction.mul_mul_mul_comm`: four factors.
-/

noncomputable section

namespace FurtherNotions

open CliffordAlgebra (involute)

variable {K : Type*} [Field K]

section Exterior

variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem exterior_map_map {N' : Type*} [AddCommGroup N'] [Module K N'] (g : N →ₗ[K] N')
    (f : M →ₗ[K] N) (x : ExteriorAlgebra K M) : ExteriorAlgebra.map g (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map (g ∘ₗ f) x :=
  DFunLike.congr_fun (ExteriorAlgebra.map_comp_map f g) x

/-- The sign rule. -/
theorem mul_eq_neg_one_pow_smul {x y : ExteriorAlgebra K M} {p q : ℕ}
    (hx : involute x = (-1 : ℤ) ^ p • x) (hy : involute y = (-1 : ℤ) ^ q • y) :
    x * y = (-1 : ℤ) ^ (p * q) • (y * x) := by
  rcases Nat.even_or_odd q with h | h
  · rw [h.neg_one_pow, one_smul] at hy
    rw [(h.mul_left p).neg_one_pow, one_smul]
    exact ExteriorAlgebra.commute_of_involute_eq_self x hy
  · rw [h.neg_one_pow, neg_one_smul] at hy
    rw [ExteriorAlgebra.mul_eq_mul_involute_of_involute_eq_neg x hy, hx, mul_smul_comm, mul_comm p,
      pow_mul, h.neg_one_pow]

end Exterior

variable {V₁ P₁ V₂ P₂ V₃ P₃ V₄ P₄ V₁₂ P₁₂ V₂₃ P₂₃ V P : Type*}
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup P₁] [Module K P₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup P₂] [Module K P₂]
  [AddCommGroup V₃] [Module K V₃] [AddCommGroup P₃] [Module K P₃]
  [AddCommGroup V₄] [Module K V₄] [AddCommGroup P₄] [Module K P₄]
  [AddCommGroup V₁₂] [Module K V₁₂] [AddCommGroup P₁₂] [Module K P₁₂]
  [AddCommGroup V₂₃] [Module K V₂₃] [AddCommGroup P₂₃] [Module K P₂₃]
  [AddCommGroup V] [Module K V] [AddCommGroup P] [Module K P]
  {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} {Q₃ : QuadraticForm K V₃}
  {Q₄ : QuadraticForm K V₄} {Q₁₂ : QuadraticForm K V₁₂} {Q₂₃ : QuadraticForm K V₂₃}
  {Q : QuadraticForm K V} {D₁ : Filling Q₁ P₁} {D₂ : Filling Q₂ P₂} {D₃ : Filling Q₃ P₃}
  {D₄ : Filling Q₄ P₄} {D₁₂ : Filling Q₁₂ P₁₂} {D₂₃ : Filling Q₂₃ P₂₃} {D : Filling Q P}

/-- A homogeneous element of the Fock space comes from one of the exterior algebra. -/
theorem Fock.exists_involute_eq [NeZero (2 : K)] {x : Fock D} {p : ℕ}
    (hx : Fock.parity D x = (-1 : ℤ) ^ p • x) :
    ∃ y, Fock.mk D y = x ∧ involute y = (-1 : ℤ) ^ p • y := by
  obtain ⟨a, rfl⟩ := Fock.mk_surjective D x
  have h1 : ∀ {A : Type _} [AddCommGroup A] (y : A), (-1 : ℤ) ^ p • (-1 : ℤ) ^ p • y = y :=
    fun y => by rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  refine ⟨(2 : K)⁻¹ • (a + (-1 : ℤ) ^ p • involute a), ?_, ?_⟩
  · rw [map_smul, map_add, map_zsmul, ← Fock.parity_mk, hx, h1, ← two_smul K, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  · rw [map_smul, map_add, map_zsmul, CliffordAlgebra.involute_involute, smul_comm ((-1 : ℤ) ^ p),
      smul_add ((-1 : ℤ) ^ p), h1, add_comm]

namespace Reduction

variable [FiniteDimensional K P₁] [FiniteDimensional K P₂] [FiniteDimensional K P₃]
  [FiniteDimensional K P₄] [FiniteDimensional K P₁₂] [FiniteDimensional K P₂₃]

variable (D₁ D₂ D₃) in
/-- The disjoint union is associative. -/
def assoc : Reduction ((D₁.prod D₂).prod D₃) (D₁.prod (D₂.prod D₃)) :=
  ofEquiv (.prodAssoc K V₁ V₂ V₃) (.prodAssoc K P₁ P₂ P₃) (fun _ => add_assoc _ _ _) fun _ => rfl

theorem map_assoc (x : Fock D₁) (y : Fock D₂) (z : Fock D₃) :
    (assoc D₁ D₂ D₃).map (Fock.wedge _ _ (Fock.wedge _ _ x y) z) =
      Fock.wedge _ _ x (Fock.wedge _ _ y z) := by
  obtain ⟨x, rfl⟩ := Fock.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Fock.mk_surjective _ y
  obtain ⟨z, rfl⟩ := Fock.mk_surjective _ z
  rw [Fock.wedge_mk, Fock.wedge_mk, Fock.wedge_mk, Fock.wedge_mk]
  refine (map_ofEquiv _ _ _ _ (fun v w => add_assoc _ _ _) _).trans ?_
  simp only [map_mul, exterior_map_map, mul_assoc]
  rfl

variable (D₁ D₂) in
/-- The disjoint union is commutative. -/
def swap : Reduction (D₁.prod D₂) (D₂.prod D₁) :=
  ofEquiv (.prodComm K V₁ V₂) (.prodComm K P₁ P₂) (fun _ => add_comm _ _) fun _ => rfl

theorem map_swap [NeZero (2 : K)] {x : Fock D₁} {y : Fock D₂} {p q : ℕ}
    (hx : Fock.parity _ x = (-1 : ℤ) ^ p • x) (hy : Fock.parity _ y = (-1 : ℤ) ^ q • y) :
    (swap D₁ D₂).map (Fock.wedge _ _ x y) = (-1 : ℤ) ^ (p * q) • Fock.wedge _ _ y x := by
  obtain ⟨x, rfl, hx'⟩ := Fock.exists_involute_eq hx
  obtain ⟨y, rfl, hy'⟩ := Fock.exists_involute_eq hy
  rw [Fock.wedge_mk, Fock.wedge_mk, ← map_zsmul]
  refine (map_ofEquiv _ _ _ _ (fun v w => add_comm _ _) _).trans (congrArg _ ?_)
  rw [map_mul, exterior_map_map, exterior_map_map]
  refine mul_eq_neg_one_pow_smul ?_ ?_
  · rw [involute_map, hx', map_zsmul]
  · rw [involute_map, hy', map_zsmul]

variable (D₁ D₂ D₃ D₄) in
/-- Exchange of the two middle parts of a disjoint union of four. -/
def middle : Reduction ((D₁.prod D₂).prod (D₃.prod D₄)) ((D₁.prod D₃).prod (D₂.prod D₄)) :=
  ofEquiv (.prodProdProdComm K V₁ V₂ V₃ V₄) (.prodProdProdComm K P₁ P₂ P₃ P₄)
    (fun _ => add_add_add_comm _ _ _ _) fun _ => rfl

theorem map_middle [NeZero (2 : K)] (x : Fock D₁) {y : Fock D₂} {z : Fock D₃} (w : Fock D₄)
    {p q : ℕ} (hy : Fock.parity _ y = (-1 : ℤ) ^ p • y) (hz : Fock.parity _ z = (-1 : ℤ) ^ q • z) :
    (middle D₁ D₂ D₃ D₄).map (Fock.wedge _ _ (Fock.wedge _ _ x y) (Fock.wedge _ _ z w)) =
      (-1 : ℤ) ^ (p * q) • Fock.wedge _ _ (Fock.wedge _ _ x z) (Fock.wedge _ _ y w) := by
  obtain ⟨x, rfl⟩ := Fock.mk_surjective _ x
  obtain ⟨y, rfl, hy'⟩ := Fock.exists_involute_eq hy
  obtain ⟨z, rfl, hz'⟩ := Fock.exists_involute_eq hz
  obtain ⟨w, rfl⟩ := Fock.mk_surjective _ w
  simp only [Fock.wedge_mk]
  rw [← map_zsmul]
  refine (map_ofEquiv _ _ _ _ (fun v w => add_add_add_comm _ _ _ _) _).trans (congrArg _ ?_)
  simp only [map_mul, exterior_map_map]
  have h : ExteriorAlgebra.map (.inr K (P₁ × P₃) (P₂ × P₄) ∘ₗ .inl K P₂ P₄) y *
      ExteriorAlgebra.map (.inl K (P₁ × P₃) (P₂ × P₄) ∘ₗ .inr K P₁ P₃) z = (-1 : ℤ) ^ (p * q) •
        (ExteriorAlgebra.map (.inl K (P₁ × P₃) (P₂ × P₄) ∘ₗ .inr K P₁ P₃) z *
          ExteriorAlgebra.map (.inr K (P₁ × P₃) (P₂ × P₄) ∘ₗ .inl K P₂ P₄) y) :=
    mul_eq_neg_one_pow_smul (by rw [involute_map, hy', map_zsmul])
      (by rw [involute_map, hz', map_zsmul])
  rw [mul_assoc (ExteriorAlgebra.map _ x) (ExteriorAlgebra.map _ z),
    ← mul_assoc (ExteriorAlgebra.map _ z), ← mul_smul_comm, ← smul_mul_assoc, ← h, mul_assoc,
    mul_assoc]
  rfl

variable {D₂₁ : Filling Q₁₂ P₁₂} {D₃₂ : Filling Q₂₃ P₂₃}

/-- Products are associative. -/
theorem mul_assoc (f : Reduction (D₂.prod D₁) D₂₁) (f' : Reduction (D₃.prod D₂₁) D)
    (g : Reduction (D₃.prod D₂) D₃₂) (g' : Reduction (D₃₂.prod D₁) D)
    (hr : ∀ a b c, f'.restrict (a, f.restrict (b, c)) = g'.restrict (g.restrict (a, b), c))
    (hx : ∀ a b c v w, ((b, c), w) ∈ f.rel → ((a, w), v) ∈ f'.rel →
      ∃ w', ((a, b), w') ∈ g.rel ∧ ((w', c), v) ∈ g'.rel)
    (z : Fock D₃) (y : Fock D₂) (x : Fock D₁) :
    f'.map (Fock.wedge _ _ z (f.map (Fock.wedge _ _ y x))) =
      g'.map (Fock.wedge _ _ (g.map (Fock.wedge _ _ z y)) x) := by
  have h := map_congr (f := (assoc D₃ D₂ D₁).comp (((refl D₃).prod f).comp f'))
    (f' := (g.prod (refl D₁)).comp g') (LinearMap.ext fun p => hr p.1.1 p.1.2 p.2) ?_
      (Fock.wedge _ _ (Fock.wedge _ _ z y) x)
  · rw [map_comp, map_comp, map_comp, map_assoc, map_prod, map_prod, map_refl, map_refl] at h
    exact h
  · rintro ⟨⟨⟨a, b⟩, c⟩, v⟩ ⟨u, hu, ⟨a', w⟩, ⟨ha, hf⟩, hf'⟩
    obtain rfl : u = (a, b, c) := hu
    obtain rfl : a' = a := ha
    obtain ⟨w', hg, hg'⟩ := hx _ b c v w hf hf'
    exact ⟨(w', c), ⟨hg, (mem_rel_refl (D := D₁)).2 rfl⟩, hg'⟩

/-- Products commute up to the sign. -/
theorem mul_comm [NeZero (2 : K)] (f : Reduction (D₁.prod D₂) D) (f' : Reduction (D₂.prod D₁) D)
    (hr : ∀ a b, f.restrict (a, b) = f'.restrict (b, a))
    (hx : ∀ a b v, ((a, b), v) ∈ f.rel → ((b, a), v) ∈ f'.rel) {x : Fock D₁} {y : Fock D₂} {p q : ℕ}
    (hxp : Fock.parity _ x = (-1 : ℤ) ^ p • x) (hyq : Fock.parity _ y = (-1 : ℤ) ^ q • y) :
    f.map (Fock.wedge _ _ x y) = (-1 : ℤ) ^ (p * q) • f'.map (Fock.wedge _ _ y x) := by
  have h := map_congr (f := f) (f' := (swap D₁ D₂).comp f') (LinearMap.ext fun p => hr p.1 p.2)
    (fun x h => ⟨_, (mem_rel_ofEquiv ..).2 rfl, hx x.1.1 x.1.2 x.2 h⟩) (Fock.wedge _ _ x y)
  rw [h, map_comp, map_swap hxp hyq, map_zsmul]

/-- Gluing and disjoint unions of four factors. -/
theorem mul_mul_mul_comm [NeZero (2 : K)] {V₁₃ P₁₃ V₂₄ P₂₄ V₃₄ P₃₄ : Type*}
    [AddCommGroup V₁₃] [Module K V₁₃] [AddCommGroup P₁₃] [Module K P₁₃] [FiniteDimensional K P₁₃]
    [AddCommGroup V₂₄] [Module K V₂₄] [AddCommGroup P₂₄] [Module K P₂₄] [FiniteDimensional K P₂₄]
    [AddCommGroup V₃₄] [Module K V₃₄] [AddCommGroup P₃₄] [Module K P₃₄] [FiniteDimensional K P₃₄]
    {Q₁₃ : QuadraticForm K V₁₃} {Q₂₄ : QuadraticForm K V₂₄} {Q₃₄ : QuadraticForm K V₃₄}
    {D₁₃ : Filling Q₁₃ P₁₃} {D₂₄ : Filling Q₂₄ P₂₄} {D₃₄ : Filling Q₃₄ P₃₄}
    (f₁₂ : Reduction (D₁.prod D₂) D₁₂) (f₃₄ : Reduction (D₃.prod D₄) D₃₄)
    (f : Reduction (D₁₂.prod D₃₄) D) (f₁₃ : Reduction (D₁.prod D₃) D₁₃)
    (f₂₄ : Reduction (D₂.prod D₄) D₂₄) (f' : Reduction (D₁₃.prod D₂₄) D)
    (hr : ∀ a b c d, f.restrict (f₁₂.restrict (a, b), f₃₄.restrict (c, d)) =
      f'.restrict (f₁₃.restrict (a, c), f₂₄.restrict (b, d)))
    (hx : ∀ a b c d v u w, ((a, b), u) ∈ f₁₂.rel → ((c, d), w) ∈ f₃₄.rel → ((u, w), v) ∈ f.rel →
      ∃ u' w', ((a, c), u') ∈ f₁₃.rel ∧ ((b, d), w') ∈ f₂₄.rel ∧ ((u', w'), v) ∈ f'.rel)
    (x : Fock D₁) {y : Fock D₂} {z : Fock D₃} (w : Fock D₄) {p q : ℕ}
    (hy : Fock.parity _ y = (-1 : ℤ) ^ p • y) (hz : Fock.parity _ z = (-1 : ℤ) ^ q • z) :
    f.map (Fock.wedge _ _ (f₁₂.map (Fock.wedge _ _ x y)) (f₃₄.map (Fock.wedge _ _ z w))) =
      (-1 : ℤ) ^ (p * q) • f'.map (Fock.wedge _ _ (f₁₃.map (Fock.wedge _ _ x z))
        (f₂₄.map (Fock.wedge _ _ y w))) := by
  have h := map_congr (f := (f₁₂.prod f₃₄).comp f)
    (f' := (middle D₁ D₂ D₃ D₄).comp ((f₁₃.prod f₂₄).comp f'))
      (LinearMap.ext fun p => hr p.1.1 p.1.2 p.2.1 p.2.2) ?_
        (Fock.wedge _ _ (Fock.wedge _ _ x y) (Fock.wedge _ _ z w))
  · rw [map_comp, map_comp, map_comp, map_middle x w hy hz, map_prod, map_zsmul, map_zsmul,
      map_prod] at h
    exact h
  · rintro ⟨⟨⟨a, b⟩, c, d⟩, v⟩ ⟨⟨u, w⟩, ⟨h₁, h₂⟩, h₃⟩
    obtain ⟨u', w', h₁', h₂', h₃'⟩ := hx a b c d v u w h₁ h₂ h₃
    exact ⟨_, (mem_rel_ofEquiv ..).2 rfl, (u', w'), ⟨h₁', h₂'⟩, h₃'⟩

end Reduction

end FurtherNotions

end
