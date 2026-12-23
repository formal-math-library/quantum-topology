import Canon.Hecke.Tower

/-!
# Lemmas on the tower of Hecke algebras and its limit

Values of the tower maps on generators, functoriality, compatibility with the canonical maps to
the limit, and the ways to reach every element of the limit from a finite stage.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R)

/-- The tower map sends a generator to the generator with the same index. -/
theorem incl_T {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    incl a b h (T a b i) = T a b (Fin.castLE (Nat.sub_le_sub_right h 1) i) :=
  lift_T a b _ _ _ _ i

/-- The tower map from an algebra to itself is the identity. -/
theorem incl_refl (n : ℕ) : incl a b (le_refl n) = AlgHom.id R (HeckeAlgebraB R a b n) :=
  algHom_ext a b fun i => by simp [incl_T]

/-- The tower map from an algebra to itself fixes every element. -/
theorem incl_refl_apply (n : ℕ) (x : HeckeAlgebraB R a b n) : incl a b (le_refl n) x = x := by
  rw [incl_refl]
  rfl

/-- Tower maps compose. -/
theorem incl_comp {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    (incl a b h').comp (incl a b h) = incl a b (h.trans h') :=
  algHom_ext a b fun i => by simp [incl_T]

/-- Tower maps compose, applied to an element. -/
theorem incl_incl {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) (x : HeckeAlgebraB R a b l) :
    incl a b h' (incl a b h x) = incl a b (h.trans h') x :=
  congrArg (fun f => f x) (incl_comp a b h h')

/-- The canonical maps to the limit are compatible with the tower maps. -/
theorem toLimit_incl {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebraB R a b m) :
    toLimit a b n (incl a b h x) = toLimit a b m x :=
  DirectLimit.Algebra.of_f (f := fun _ _ h => incl a b h) h x

/-- Every element of the limit comes from a finite stage of the tower. -/
theorem exists_toLimit_eq (y : Limit R a b) :
    ∃ (n : ℕ) (x : HeckeAlgebraB R a b n), toLimit a b n x = y := by
  induction y using DirectLimit.induction with
  | ih n x => exact ⟨n, x, rfl⟩

/-- Two elements of the limit come from a common finite stage of the tower. -/
theorem exists_toLimit_eq₂ (y z : Limit R a b) :
    ∃ (n : ℕ) (x x' : HeckeAlgebraB R a b n), toLimit a b n x = y ∧ toLimit a b n x' = z := by
  obtain ⟨m, x, rfl⟩ := exists_toLimit_eq a b y
  obtain ⟨m', x', rfl⟩ := exists_toLimit_eq a b z
  exact ⟨max m m', incl a b (le_max_left m m') x, incl a b (le_max_right m m') x',
    toLimit_incl a b _ x, toLimit_incl a b _ x'⟩

/-- Two elements of finite stages have the same image in the limit exactly when they agree at
some later stage. -/
theorem toLimit_eq_iff {m n : ℕ} (x : HeckeAlgebraB R a b m) (y : HeckeAlgebraB R a b n) :
    toLimit a b m x = toLimit a b n y ↔
      ∃ (l : ℕ) (hm : m ≤ l) (hn : n ≤ l), incl a b hm x = incl a b hn y :=
  Quotient.eq

/-- A family of linear maps on the stages of the tower that is compatible with the successive
tower maps is compatible with all of them. -/
theorem compatible_of_succ {P : Type*} [AddCommGroup P] [Module R P]
    (g : ∀ n, HeckeAlgebraB R a b n →ₗ[R] P)
    (hg : ∀ n x, g (n + 1) (incl a b (Nat.le_succ n) x) = g n x)
    {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebraB R a b m) : g n (incl a b h x) = g m x := by
  induction n, h using Nat.le_induction with
  | base => rw [incl_refl_apply]
  | succ n hmn ih =>
    rw [← incl_incl a b hmn (Nat.le_succ n), hg, ih]

/-- The linear map on the limit induced by a family of linear maps on the stages of the tower
that is compatible with the successive tower maps. -/
noncomputable def Limit.liftLinear {P : Type*} [AddCommGroup P] [Module R P]
    (g : ∀ n, HeckeAlgebraB R a b n →ₗ[R] P)
    (hg : ∀ n x, g (n + 1) (incl a b (Nat.le_succ n) x) = g n x) : Limit R a b →ₗ[R] P :=
  DirectLimit.Module.lift R ℕ (HeckeAlgebraB R a b) (fun _ _ h => incl a b h) g
    (fun _ _ h x => compatible_of_succ a b g hg h x)

/-- The induced linear map on the limit restricts to the given maps on the stages. -/
theorem Limit.liftLinear_toLimit {P : Type*} [AddCommGroup P] [Module R P]
    (g : ∀ n, HeckeAlgebraB R a b n →ₗ[R] P)
    (hg : ∀ n x, g (n + 1) (incl a b (Nat.le_succ n) x) = g n x) (n : ℕ)
    (x : HeckeAlgebraB R a b n) : Limit.liftLinear a b g hg (toLimit a b n x) = g n x :=
  rfl

end HeckeAlgebraB
