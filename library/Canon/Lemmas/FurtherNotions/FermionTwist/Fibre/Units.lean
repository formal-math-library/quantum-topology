import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Composite

/-!
# Units of Fock spaces

## Main definitions

* `FurtherNotions.Fock.one D`: the unit.
-/

noncomputable section

namespace FurtherNotions

open LinearMap (BilinForm)
open Module (Dual)

variable {K : Type*} [Field K] {V V' W P P' R : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] [AddCommGroup W] [Module K W] [AddCommGroup P] [Module K P]
  [AddCommGroup P'] [Module K P'] [AddCommGroup R] [Module K R] {Q : QuadraticForm K V}
  {Q' : QuadraticForm K V'} {q : QuadraticForm K W} {D : Filling Q P} {D' : Filling Q' P'}
  {E : Filling q R}

variable (D) in
/-- The unit. -/
def Fock.one : Fock D :=
  Fock.mk D 1

variable (D) in
theorem Fock.parity_one : Fock.parity D (Fock.one D) = Fock.one D := by
  rw [Fock.one, Fock.parity_mk, map_one]

/-- Boundary values with vanishing functional kill the unit. -/
theorem Fock.act_one {v : V} (h : D.pair v = 0) : Fock.act D v (Fock.one D) = 0 := by
  rw [Fock.one, Fock.act_mk, Fock.preAct_apply, h, map_zero, zero_mul,
    CliffordAlgebra.contractLeft_one, add_zero, map_zero]

variable (D) in
/-- If there are no spinors, the unit is a basis. -/
theorem Fock.existsUnique_smul_one [Subsingleton P] (x : Fock D) :
    ∃! c : K, c • Fock.one D = x := by
  have h (c : K) : c • Fock.one D = Fock.mk D (algebraMap K _ c) := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Fock.one]
  have h0 : contractions (LinearMap.range D.pair) = ⊥ := by
    refine eq_bot_iff.2 (contractions_le fun d _ x => ?_)
    rw [Subsingleton.elim d 0, map_zero, LinearMap.zero_apply]
    exact zero_mem _
  obtain ⟨x, rfl⟩ := Fock.mk_surjective D x
  obtain ⟨c, rfl⟩ : ∃ c, algebraMap K _ c = x := by
    induction x using exterior_induction with
    | algebraMap r => exact ⟨r, rfl⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | ι_mul m x _ => exact ⟨0, by rw [Subsingleton.elim m 0, map_zero, map_zero, zero_mul]⟩
  refine ⟨c, h c, fun c' hc' => ?_⟩
  have h' := Fock.mk_eq_mk.1 ((h c').symm.trans hc')
  rw [h0, Submodule.mem_bot, ← map_sub] at h'
  exact sub_eq_zero.1 ((ExteriorAlgebra.algebraMap_eq_zero_iff _ _).1 h')

namespace Reduction

theorem map_one [FiniteDimensional K P] (f : Reduction D D') :
    f.map (Fock.one D) = Fock.one D' := by
  obtain ⟨B, hB, hB'⟩ := f.exists_isPropagator
  rw [Fock.one, map_mk hB hB', wick_one, _root_.map_one, Fock.one]

variable [FiniteDimensional K P] [FiniteDimensional K R]

/-- The product with the unit is a map of Fock spaces. -/
theorem map_one_wedge (f : Reduction (E.prod D) D') (φ : Reduction D D')
    (hr : ∀ p, f.restrict (0, p) = φ.restrict p)
    (hx : ∀ b c, (b, c) ∈ φ.rel → ∃ a, E.pair a = 0 ∧ ((a, b), c) ∈ f.rel) (x : Fock D) :
    f.map (Fock.wedge E D (Fock.one E) x) = φ.map x := by
  obtain ⟨x, rfl⟩ := Fock.mk_surjective D x
  obtain ⟨B, hB, hB'⟩ := f.exists_isPropagator
  have h : φ.IsPropagator (B.compl₁₂ (.inr K R P) (.inr K R P)) := fun x hx' y hy' => by
    obtain ⟨a, ha, hxa⟩ := hx _ _ hx'
    obtain ⟨b, hb, hyb⟩ := hx _ _ hy'
    have h₁ : (E.prod D).pair (a, x.1) = LinearMap.inr K R P (D.pair x.1) := Prod.ext ha rfl
    have h₂ : (E.prod D).pair (b, y.1) = LinearMap.inr K R P (D.pair y.1) := Prod.ext hb rfl
    have h₃ : (E.prod D).extend (a, x.1) (LinearMap.inr K R P (D.pair y.1)) =
        D.extend x.1 (D.pair y.1) :=
      (congrArg (· + D.extend x.1 (D.pair y.1)) (map_zero (E.extend a))).trans (zero_add _)
    rw [LinearMap.compl₁₂_apply, ← h₁, ← h₂, hB' _ hxa _ hyb, h₂, h₃]
  have h' : f.restrict ∘ₗ .inr K R P = φ.restrict := LinearMap.ext hr
  rw [Fock.one, Fock.wedge_mk, _root_.map_one, one_mul, map_mk hB hB', map_mk (isAlt_comp hB _) h,
    wick_map, exterior_map_map, h']

/-- The product with the unit is a map of Fock spaces. -/
theorem map_wedge_one (f : Reduction (D.prod E) D') (φ : Reduction D D')
    (hr : ∀ p, f.restrict (p, 0) = φ.restrict p)
    (hx : ∀ b c, (b, c) ∈ φ.rel → ∃ a, E.pair a = 0 ∧ ((b, a), c) ∈ f.rel) (x : Fock D) :
    f.map (Fock.wedge D E x (Fock.one E)) = φ.map x := by
  obtain ⟨x, rfl⟩ := Fock.mk_surjective D x
  obtain ⟨B, hB, hB'⟩ := f.exists_isPropagator
  have h : φ.IsPropagator (B.compl₁₂ (.inl K P R) (.inl K P R)) := fun x hx' y hy' => by
    obtain ⟨a, ha, hxa⟩ := hx _ _ hx'
    obtain ⟨b, hb, hyb⟩ := hx _ _ hy'
    have h₁ : (D.prod E).pair (x.1, a) = LinearMap.inl K P R (D.pair x.1) := Prod.ext rfl ha
    have h₂ : (D.prod E).pair (y.1, b) = LinearMap.inl K P R (D.pair y.1) := Prod.ext rfl hb
    have h₃ : (D.prod E).extend (x.1, a) (LinearMap.inl K P R (D.pair y.1)) =
        D.extend x.1 (D.pair y.1) :=
      (congrArg (D.extend x.1 (D.pair y.1) + ·) (map_zero (E.extend a))).trans (add_zero _)
    rw [LinearMap.compl₁₂_apply, ← h₁, ← h₂, hB' _ hxa _ hyb, h₂, h₃]
  have h' : f.restrict ∘ₗ .inl K P R = φ.restrict := LinearMap.ext hr
  rw [Fock.one, Fock.wedge_mk, _root_.map_one, mul_one, map_mk hB hB', map_mk (isAlt_comp hB _) h,
    wick_map, exterior_map_map, h']

end Reduction

namespace Filling.IsComposite

variable {V₁ V₂ H₁ H₂ H : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup H₁] [Module K H₁] [AddCommGroup H₂] [Module K H₂] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H₁] [FiniteDimensional K H₂] [FiniteDimensional K H]
  {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} {D₂ : Filling Q₂ (Dual K H₂)}
  {D₁ : Filling Q₁ (Dual K H₁)} {D : Filling Q (Dual K H)} {r₂ : H →ₗ[K] H₂} {r₁ : H →ₗ[K] H₁}
  {M : Submodule K ((V₂ × V₁) × V)}

theorem move_one_mul (h : IsComposite D₂ D₁ D r₂ r₁ M) {v : V →ₗ[K] V₁} (e : D.IsIso D₁ r₁ v)
    (hM : ∀ c, ∃ a, D₂.pair a = 0 ∧ ((a, v c), c) ∈ M) (x : Fock D₁) :
    Fock.move D D₁ r₁ v (h.mul (Fock.one D₂) x) = x := by
  rw [Fock.move_eq e, mul_apply, ← Reduction.map_comp]
  refine (Reduction.map_one_wedge (h.reduction.comp e.reduction) (.refl D₁) (fun p => ?_) ?_
    x).trans (Reduction.map_refl x)
  · refine LinearMap.ext fun y => ?_
    obtain ⟨y, rfl⟩ := e.bijective.2 y
    exact (e.restrict_apply _ y).trans (zero_add _)
  · rintro b c' hc
    obtain ⟨c, rfl⟩ := e.bijective_value.2 b
    obtain ⟨a, ha, hac⟩ := hM c
    exact ⟨a, ha, c, hac, hc⟩

theorem move_mul_one (h : IsComposite D₂ D₁ D r₂ r₁ M) {v : V →ₗ[K] V₂} (e : D.IsIso D₂ r₂ v)
    (hM : ∀ c, ∃ a, D₁.pair a = 0 ∧ ((v c, a), c) ∈ M) (x : Fock D₂) :
    Fock.move D D₂ r₂ v (h.mul x (Fock.one D₁)) = x := by
  rw [Fock.move_eq e, mul_apply, ← Reduction.map_comp]
  refine (Reduction.map_wedge_one (h.reduction.comp e.reduction) (.refl D₂) (fun p => ?_) ?_
    x).trans (Reduction.map_refl x)
  · refine LinearMap.ext fun y => ?_
    obtain ⟨y, rfl⟩ := e.bijective.2 y
    exact (e.restrict_apply _ y).trans (add_zero _)
  · rintro b c' hc
    obtain ⟨c, rfl⟩ := e.bijective_value.2 b
    obtain ⟨a, ha, hac⟩ := hM c
    exact ⟨a, ha, c, hac, hc⟩

end Filling.IsComposite

end FurtherNotions

end
