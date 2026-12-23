import Canon.Lemmas.Algebra.AlgTowerLimit
import Canon.Lemmas.Links2.TensorPowerTower.Level
import Canon.Lemmas.Links2.TensorPowerTower.Step

/-!
# The limit algebra as a direct limit

The limit algebra of an object `A` is the direct limit of the algebras `End (A^{⊗n})` along the maps
`f ↦ 1_A ⊗ f`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.TensorPowerTower

namespace LimitAlgebra

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerCategory C] {A : C}

/-- The homomorphism from the endomorphisms of `A^{⊗n}` to the limit algebra. -/
def ofLevel (n : ℕ) : End (BraidRep.tensorPow A n) →ₐ[ℂ] LimitAlgebra A :=
  AlgHom.ofLinearMap
    { toFun := fun f => Limit.ofLevel (powers A) (powers A) n f
      map_add' := fun f g =>
        Limit.ofLevel_add (X := powers A) (Y := powers A) n.zero_le n.zero_le f g
      map_smul' := fun r f =>
        Limit.ofLevel_smul (X := powers A) (Y := powers A) n.zero_le n.zero_le r f }
    (Limit.ofLevel_id (X := powers A) n.zero_le) fun f g =>
      Limit.ofLevel_comp (X := powers A) (Y := powers A) (Z := powers A)
        n.zero_le n.zero_le n.zero_le g f

/-- An endomorphism `f` of a power and the endomorphism `1_A ⊗ f` of the next power are the same
element of the limit algebra. -/
theorem ofLevel_step (n : ℕ) (f : End (BraidRep.tensorPow A n)) :
    ofLevel (n + 1) (step A n f) = (ofLevel n f : LimitAlgebra A) := by
  refine Eq.trans (congrArg _ ?_) (Limit.ofLevel_succ (X := powers A) (Y := powers A)
    n.zero_le n.zero_le f)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An endomorphism of a power and its images on the later powers are the same element of the limit
algebra. -/
theorem ofLevel_chainMap {m n : ℕ} (h : m ≤ n) (f : End (BraidRep.tensorPow A m)) :
    ofLevel n (AlgTower.chainMap (step A) h f) = (ofLevel m f : LimitAlgebra A) := by
  induction n, h using Nat.le_induction with
  | base => rw [AlgTower.chainMap_self]
  | succ n h ih => rw [AlgTower.chainMap_succ (step A) h, ofLevel_step, ih]

/-- Every element of the limit algebra comes from all powers from some power on. -/
theorem exists_ofLevel (x : LimitAlgebra A) :
    ∃ m, ∀ n, m ≤ n → ∃ f : End (BraidRep.tensorPow A n), ofLevel n f = x :=
  Limit.exists_ofLevel (X := powers A) (Y := powers A) x

/-- The involution of the limit algebra is the adjoint on every power. -/
theorem star_ofLevel [IsFusion ℂ C] [IsUnitaryFusion C] (n : ℕ) (f : End (BraidRep.tensorPow A n)) :
    star (ofLevel n f : LimitAlgebra A) = ofLevel n (DaggerCategory.dagger (C := C) f) :=
  Limit.dagger_ofLevel (X := powers A) (Y := powers A) n.zero_le n.zero_le f

theorem spread_eq {n k : ℕ} (h : n ≤ k) (f : End (BraidRep.tensorPow A n)) :
    Limit.spread (powers A) (powers A) n f k = AlgTower.chainMap (step A) h f := by
  induction k, h using Nat.le_induction with
  | base =>
    exact (Limit.spread_self (powers A) (powers A) n f).trans
      (AlgTower.chainMap_self (step A) n f).symm
  | succ k h ih =>
    rw [AlgTower.chainMap_succ (step A) h, ← ih]
    refine (Limit.spread_succ (powers A) (powers A) f h k.zero_le k.zero_le).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)

/-- Two endomorphisms of a power are the same element of the limit algebra when they agree on a
later power. -/
theorem ofLevel_eq_iff {n : ℕ} {f g : End (BraidRep.tensorPow A n)} :
    (ofLevel n f : LimitAlgebra A) = ofLevel n g ↔ ∃ (m : ℕ) (h : n ≤ m),
      AlgTower.chainMap (step A) h f = AlgTower.chainMap (step A) h g := by
  refine (Limit.ofLevel_eq_iff (X := powers A) (Y := powers A)).trans ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    refine ⟨max m n, le_max_right _ _, ?_⟩
    rw [← spread_eq, ← spread_eq]
    exact hm _ (le_max_left _ _)
  · rintro ⟨m, h, hm⟩
    refine ⟨m, fun k hk => ?_⟩
    rw [spread_eq (h.trans hk), spread_eq (h.trans hk), ← AlgTower.chainMap_chainMap _ h hk, hm,
      AlgTower.chainMap_chainMap]

/-- If tensoring with `A` is injective on the endomorphisms of the powers, these are subalgebras of
the limit algebra. -/
theorem ofLevel_injective (hA : ∀ n, Function.Injective (step A n)) (n : ℕ) :
    Function.Injective (ofLevel n : End (BraidRep.tensorPow A n) →ₐ[ℂ] LimitAlgebra A) := by
  intro f g hfg
  obtain ⟨m, h, hm⟩ := ofLevel_eq_iff.1 hfg
  induction m, h using Nat.le_induction with
  | base => rwa [AlgTower.chainMap_self, AlgTower.chainMap_self] at hm
  | succ m h ih =>
    rw [AlgTower.chainMap_succ (step A) h, AlgTower.chainMap_succ (step A) h] at hm
    exact ih (hA m hm)

variable (A)

/-- The limit algebra is the direct limit of the endomorphism algebras of the powers. -/
noncomputable def directLimitEquiv :
    DirectLimit (fun n => End (BraidRep.tensorPow A n))
      (fun _ _ h => AlgTower.chainMap (step A) h) ≃ₐ[ℂ] LimitAlgebra A :=
  AlgEquiv.ofBijective (DirectLimit.Algebra.lift _ _ _ ofLevel fun _ _ h f =>
    ofLevel_chainMap h f) <| by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · obtain ⟨n, f, g, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ x y
      obtain ⟨m, h, hm⟩ := ofLevel_eq_iff.1 hxy
      exact Quotient.sound ⟨m, h, h, hm⟩
    · obtain ⟨n, hn⟩ := exists_ofLevel x
      obtain ⟨f, hf⟩ := hn n le_rfl
      exact ⟨DirectLimit.Algebra.of _ _ n f, hf⟩

end LimitAlgebra

end Published2.TensorPowerTower
