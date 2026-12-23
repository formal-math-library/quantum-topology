/-
Scalars that make maps commute with commuting raising maps.
-/
import Mathlib.GroupTheory.Submonoid.Centralizer
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Order.Pi
import Mathlib.Order.Lattice

/-!
# A potential for scalars

Commuting endomorphisms `B j` raise subspaces `V n` indexed by `Fin m → ℕ`.  A map `f` that is
injective on each `V n` commutes with them up to nonzero scalars.  Where no composite of the
`B j` vanishes on `V n` these scalars are forced, so they multiply along composites and come
from a potential: rescaled by it `f` commutes with the `B j` there.

## Main definitions and results

* `FoamCat.KirbyColour.Periodicity.raisePow`: the composite of `r j` times each `B j`.
* `FoamCat.KirbyColour.Periodicity.Survives`: no composite vanishes on the subspace.
* `FoamCat.KirbyColour.Periodicity.exists_scalar`: the scalar along a composite.
* `FoamCat.KirbyColour.Periodicity.exists_potential`: the potential.
-/

namespace FoamCat.KirbyColour.Periodicity

variable {F : Type*} [Field F] {E E' : Type*} [AddCommGroup E] [Module F E] [AddCommGroup E']
  [Module F E'] {m : ℕ}

section Pow

variable {B : Fin m → Module.End F E} (hB : ∀ i j, Commute (B i) (B j))

open scoped IsMulCommutative in
/-- The composite of `r j` times each of the commuting maps `B j`. -/
def raisePow (r : Fin m → ℕ) : Module.End F E :=
  haveI := Submonoid.isMulCommutative_closure (Module.End F E) (s := Set.range B)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact (hB a b).eq)
  ((∏ j, (⟨B j, Submonoid.subset_closure ⟨j, rfl⟩⟩ : Submonoid.closure (Set.range B)) ^ r j :
    Submonoid.closure (Set.range B)) : Module.End F E)

theorem raisePow_zero : raisePow hB 0 = 1 := by
  simp [raisePow]

open scoped IsMulCommutative in
theorem raisePow_add (r r' : Fin m → ℕ) :
    raisePow hB (r + r') = raisePow hB r * raisePow hB r' := by
  have := Submonoid.isMulCommutative_closure (Module.End F E) (s := Set.range B)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact (hB a b).eq)
  unfold raisePow
  rw [← Submonoid.coe_mul, ← Finset.prod_mul_distrib]
  simp only [Pi.add_apply, pow_add]

open scoped IsMulCommutative in
theorem raisePow_single (j : Fin m) : raisePow hB (Pi.single j 1) = B j := by
  have := Submonoid.isMulCommutative_closure (Module.End F E) (s := Set.range B)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact (hB a b).eq)
  unfold raisePow
  rw [Finset.prod_eq_single j (fun a _ ha => by simp [ha]) (by simp)]
  simp

end Pow

/-- A property of raisings that holds for none and passes to one more of each kind holds always. -/
theorem raise_induction {P : (Fin m → ℕ) → Prop} (h0 : P 0)
    (hstep : ∀ r j, P r → P (r + Pi.single j 1)) (r : Fin m → ℕ) : P r := by
  suffices ∀ n, ∀ r : Fin m → ℕ, ∑ j, r j = n → P r from this _ r rfl
  intro n
  induction n with
  | zero =>
    intro r hr
    rwa [show r = 0 from funext fun j => Finset.sum_eq_zero_iff.1 hr j (Finset.mem_univ j)]
  | succ n ih =>
    intro r hr
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ j, r j ≠ 0 by omega)
    have hle : Pi.single j 1 ≤ r := fun a => by
      rcases eq_or_ne a j with rfl | ha <;> simp [*, Nat.one_le_iff_ne_zero]
    have e : r = r - Pi.single j 1 + Pi.single j 1 := funext fun a => by
      have : (Pi.single j 1 : Fin m → ℕ) a ≤ r a := hle a
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    rw [e]
    refine hstep _ j (ih _ ?_)
    rw [e] at hr
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true] at hr
    omega

variable (B : Fin m → Module.End F E) (hB : ∀ i j, Commute (B i) (B j))
  (V : (Fin m → ℕ) → Submodule F E)

/-- No composite of the raising maps vanishes on `V n`. -/
def Survives (n : Fin m → ℕ) : Prop :=
  ∀ r, ∃ v ∈ V n, raisePow hB r v ≠ 0

variable {B V}

/-- Composites raise. -/
theorem raisePow_mem (hV : ∀ n j, ∀ v ∈ V n, B j v ∈ V (n + Pi.single j 1)) (n r : Fin m → ℕ) :
    ∀ v ∈ V n, raisePow hB r v ∈ V (n + r) := by
  induction r using raise_induction with
  | h0 => simp [raisePow_zero]
  | hstep r j hr =>
    intro v hv
    rw [add_comm r, raisePow_add, raisePow_single, Module.End.mul_apply,
      add_comm (Pi.single j 1) r, ← add_assoc]
    exact hV _ j _ (hr v hv)

/-- Along each composite the map commutes up to a nonzero scalar. -/
theorem exists_scalar (B' : Fin m → Module.End F E') (hB' : ∀ i j, Commute (B' i) (B' j))
    (hV : ∀ n j, ∀ v ∈ V n, B j v ∈ V (n + Pi.single j 1)) (f : E →ₗ[F] E')
    (hf : ∀ n j, ∃ c : F, c ≠ 0 ∧ ∀ v ∈ V n, f (B j v) = c • B' j (f v)) (n r : Fin m → ℕ) :
    ∃ u : F, u ≠ 0 ∧ ∀ v ∈ V n, f (raisePow hB r v) = u • raisePow hB' r (f v) := by
  induction r using raise_induction with
  | h0 => exact ⟨1, one_ne_zero, fun v _ => by simp [raisePow_zero]⟩
  | hstep r j hr =>
    obtain ⟨u, hu0, hu⟩ := hr
    obtain ⟨c, hc0, hc⟩ := hf (n + r) j
    refine ⟨c * u, mul_ne_zero hc0 hu0, fun v hv => ?_⟩
    rw [add_comm r, raisePow_add, raisePow_add, raisePow_single, raisePow_single,
      Module.End.mul_apply, Module.End.mul_apply, hc _ (raisePow_mem hB hV n r v hv), hu v hv,
      map_smul, smul_smul]

/-- **The potential.** -/
theorem exists_potential (B' : Fin m → Module.End F E') (hB' : ∀ i j, Commute (B' i) (B' j))
    (hV : ∀ n j, ∀ v ∈ V n, B j v ∈ V (n + Pi.single j 1)) (f : E →ₗ[F] E')
    (hinj : ∀ n, ∀ v ∈ V n, f v = 0 → v = 0)
    (hf : ∀ n j, ∃ c : F, c ≠ 0 ∧ ∀ v ∈ V n, f (B j v) = c • B' j (f v)) :
    ∃ c : (Fin m → ℕ) → F, (∀ n, c n ≠ 0) ∧ ∀ n, Survives B hB V n → ∀ j, ∀ v ∈ V n,
      c (n + Pi.single j 1) • f (B j v) = c n • B' j (f v) := by
  classical
  have hu := exists_scalar hB B' hB' hV f hf
  choose u hu0 hu using hu
  -- the scalars multiply where nothing vanishes
  have hmul : ∀ n, Survives B hB V n → ∀ r r', u n (r + r') = u n r * u (n + r) r' := by
    intro n hn r r'
    obtain ⟨v, hv, hne⟩ := hn (r + r')
    have h1 := hu n (r + r') v hv
    have h2 : f (raisePow hB (r + r') v) =
        (u n r * u (n + r) r') • raisePow hB' (r + r') (f v) := by
      rw [add_comm r r', raisePow_add, raisePow_add, Module.End.mul_apply, Module.End.mul_apply,
        hu _ r' _ (raisePow_mem hB hV n r v hv), hu n r v hv, map_smul, smul_smul, mul_comm]
    have hne' : raisePow hB' (r + r') (f v) ≠ 0 := fun h0 => hne
      (hinj _ _ (raisePow_mem hB hV n _ v hv) (by rw [h1, h0, smul_zero]))
    exact smul_left_injective F hne' (h1.symm.trans h2)
  have hup : ∀ n, Survives B hB V n → ∀ r, Survives B hB V (n + r) := fun n hn r r' => by
    obtain ⟨v, hv, hne⟩ := hn (r' + r)
    exact ⟨_, raisePow_mem hB hV n r v hv, by
      rwa [← Module.End.mul_apply, ← raisePow_add]⟩
  by_cases hbase : ∃ n, Survives B hB V n
  swap
  · exact ⟨fun _ => 1, fun _ => one_ne_zero, fun n hn => absurd ⟨n, hn⟩ hbase⟩
  obtain ⟨b, hb⟩ := hbase
  refine ⟨fun n => u n (n ⊔ b - n) / u b (n ⊔ b - b), fun n => div_ne_zero (hu0 _ _) (hu0 _ _),
    fun n hn j v hv => ?_⟩
  set n' := n + Pi.single j 1
  set s := n ⊔ b
  set s' := n' ⊔ b
  have hs : n ≤ s := le_sup_left
  have hsb : b ≤ s := le_sup_right
  have hs' : n' ≤ s' := le_sup_left
  have hss : s ≤ s' := sup_le_sup (fun a => Nat.le_add_right _ _) le_rfl
  have e₁ : u n (s' - n) = u n (Pi.single j 1) * u n' (s' - n') := by
    rw [← hmul n hn]
    congr 1
    funext a
    have := hs' a
    simp only [n', Pi.add_apply, Pi.sub_apply] at this ⊢
    omega
  have hcancel : ∀ q ≤ s, q + (s - q) = s ∧ s - q + (s' - s) = s' - q := fun q hq => by
    constructor <;> funext a <;> have h₁ : q a ≤ s a := hq a <;>
      have h₂ : s a ≤ s' a := hss a <;>
      simp only [Pi.add_apply, Pi.sub_apply] <;> omega
  have e₂ : u n (s' - n) = u n (s - n) * u s (s' - s) := by
    have := hmul n hn (s - n) (s' - s)
    rwa [(hcancel n hs).1, (hcancel n hs).2] at this
  have e₃ : u b (s' - b) = u b (s - b) * u s (s' - s) := by
    have := hmul b hb (s - b) (s' - s)
    rwa [(hcancel b hsb).1, (hcancel b hsb).2] at this
  have hone := hu n (Pi.single j 1) v hv
  rw [raisePow_single, raisePow_single] at hone
  rw [hone, smul_smul]
  congr 1
  show u n' (s' - n') / u b (s' - b) * u n (Pi.single j 1) = u n (s - n) / u b (s - b)
  rw [e₃, div_mul_eq_mul_div, mul_comm, ← e₁, e₂]
  exact mul_div_mul_right _ _ (hu0 _ _)

end FoamCat.KirbyColour.Periodicity
