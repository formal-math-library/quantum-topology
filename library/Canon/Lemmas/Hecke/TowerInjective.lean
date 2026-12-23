import Canon.Lemmas.Hecke.Tower
import Canon.Lemmas.Hecke.Rank

/-!
# The tower of Hecke algebras is strictly increasing

Every tower map `HeckeAlgebraB.incl` is injective, so are the canonical maps to the inductive
limit, the ground ring embeds in every stage and in the limit, and the last generator of each
stage does not come from the stage before.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R)

/-- The tower map from one stage to the next is injective. -/
theorem incl_succ_injective (n : ℕ) : Function.Injective (incl a b (Nat.le_succ n)) := by
  cases n with
  | zero =>
    intro x y hxy
    obtain ⟨r, rfl⟩ := Induced.eq_algebraMap_of_le_one (Nat.zero_le 1) x
    obtain ⟨s, rfl⟩ := Induced.eq_algebraMap_of_le_one (Nat.zero_le 1) y
    rw [AlgHom.commutes, AlgHom.commutes] at hxy
    have h := congrArg (Induced.aug 1 (le_refl 1)) hxy
    rw [AlgHom.commutes, AlgHom.commutes] at h
    exact congrArg _ h
  | succ m => exact Induced.up_injective m

/-- Every tower map is injective. -/
theorem incl_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (incl a b h) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [incl_refl]
    exact Function.injective_id
  | succ n hmn ih =>
    have h' : incl a b (hmn.trans (Nat.le_succ n)) =
        (incl a b (Nat.le_succ n)).comp (incl a b hmn) := (incl_comp a b hmn (Nat.le_succ n)).symm
    rw [h']
    exact (incl_succ_injective a b n).comp ih

/-- The canonical map from a stage of the tower to the inductive limit is injective. -/
theorem toLimit_injective (n : ℕ) : Function.Injective (toLimit a b n) := by
  intro x y hxy
  obtain ⟨l, hm, hn, h⟩ := (toLimit_eq_iff a b x y).mp hxy
  exact incl_injective a b hm h

/-- The ground ring embeds in every Hecke algebra. -/
theorem algebraMap_injective (n : ℕ) :
    Function.Injective (algebraMap R (HeckeAlgebraB R a b n)) := by
  intro r s hrs
  have h0 : Function.Injective (algebraMap R (HeckeAlgebraB R a b 0)) := by
    intro r s h
    have h' := congrArg (Induced.aug 0 (Nat.zero_le 1)) h
    rwa [AlgHom.commutes, AlgHom.commutes] at h'
  apply h0
  apply incl_injective a b (Nat.zero_le n)
  rw [AlgHom.commutes, AlgHom.commutes]
  exact hrs

/-- The ground ring embeds in the inductive limit of the tower. -/
theorem algebraMap_limit_injective : Function.Injective (algebraMap R (Limit R a b)) := by
  intro r s hrs
  apply algebraMap_injective a b 0
  apply toLimit_injective a b 0
  rw [AlgHom.commutes, AlgHom.commutes]
  exact hrs

/-- Over a nonzero ring, the last generator of a stage of the tower is not in the image of the
stage before. -/
theorem T_last_notMem_range_incl [Nontrivial R] (n : ℕ) :
    T a b (n := n + 2) (Fin.last n) ∉ Set.range (incl a b (Nat.le_succ (n + 1))) := by
  rintro ⟨x, hx⟩
  have h1 := Induced.rho_up_e0 n x
  have h2 := Induced.rho_gen (R := R) (a := a) (b := b) (le_refl n) (Induced.e0 n)
  rw [Induced.gen_of_lt (Nat.lt_succ_self n)] at h2
  have hx' : Induced.up n x = T a b (n := n + 2) (Fin.last n) := hx
  rw [hx'] at h1
  have h3 : (Pi.single (n + 1) x : ℕ → HeckeAlgebraB R a b (n + 1)) = Pi.single n 1 := by
    rw [← h1]
    refine Eq.trans ?_ (Induced.Lraw_single_succ n n (1 : HeckeAlgebraB R a b (n + 1)))
    exact h2
  have h4 := congrFun h3 n
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by omega)] at h4
  have h5 : (algebraMap R (HeckeAlgebraB R a b (n + 1))) 0 = algebraMap R _ 1 := by
    rw [map_zero, map_one]
    exact h4
  exact zero_ne_one (algebraMap_injective a b (n + 1) h5)

end HeckeAlgebraB
