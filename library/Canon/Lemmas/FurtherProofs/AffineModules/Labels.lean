/-
The weights of integrable modules of an affine Lie algebra are labels.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.ExpTriple
import Canon.Lemmas.ConformalBlock.Integrable.Irreducible
import Canon.Lemmas.FurtherProofs.AffineModules.Generation

/-!
# The weights of integrable modules

On an integrable module of an affine Lie algebra the generators act locally nilpotently, since
their adjoint actions are locally nilpotent.  So the highest weights in such a module take values
in the natural numbers at all coroots.

## Main results

* `LieAlgebra.AffineDatum.IsIntegrable.exists_pow_e`, `exists_pow_f`: the generators.
* `LieAlgebra.AffineDatum.IsIntegrable.exists_natCast`: the values of highest weights.
* `LieAlgebra.AffineDatum.IsIntegrable.exists_label`: the highest weight is a label.
-/

noncomputable section

open scoped TensorProduct
open Finset

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

/-- Let a Lie algebra be spanned by a central element `c` and elements `lp a y` with `y` in a Lie
algebra `g`, and let the bracket with `u` take `lp a y` to some `lp b ⁅x, y⁆` up to the centre.  If
the bracket with `x` is nilpotent, that with `u` is locally nilpotent. -/
theorem exists_iterate_lie_eq_zero {k L g A : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing g] [LieAlgebra k g] {lp : A → g → L} (h0 : ∀ a, lp a 0 = 0) {c : L}
    (hc : ∀ u : L, ⁅u, c⁆ = 0)
    (htop : ∀ S : Submodule k L, (∀ a y, lp a y ∈ S) → c ∈ S → S = ⊤) {x : g}
    (hx : IsNilpotent (LieAlgebra.ad k g x)) {u : L}
    (hu : ∀ a y, ∃ b, ∃ r : k, ⁅u, lp a y⁆ = lp b ⁅x, y⁆ + r • c) (z : L) :
    ∃ r, (fun z => ⁅u, z⁆)^[r] z = 0 := by
  obtain ⟨n, hn⟩ := hx
  have key : ∀ (a : A) (y : g) (j : ℕ), ∃ b, ∃ r : k,
      (LieAlgebra.ad k L u ^ j) (lp a y) = lp b ((LieAlgebra.ad k g x ^ j) y) + r • c := by
    intro a y j
    induction j with
    | zero => exact ⟨a, 0, by simp⟩
    | succ j ih =>
      obtain ⟨b, r, h⟩ := ih
      obtain ⟨b', r', h'⟩ := hu b ((LieAlgebra.ad k g x ^ j) y)
      refine ⟨b', r', ?_⟩
      rw [pow_succ', Module.End.mul_apply, h, LieAlgebra.ad_apply, lie_add, lie_smul, hc, smul_zero,
        add_zero, h', pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
  have h : (LieAlgebra.ad k L u).maxGenEigenspace 0 = ⊤ := by
    refine htop _ (fun a y => ?_) ?_
    · obtain ⟨b, r, h⟩ := key a y n
      rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
      refine ⟨n + 1, ?_⟩
      rw [pow_succ', Module.End.mul_apply, h, hn, LinearMap.zero_apply, h0, zero_add,
        LieAlgebra.ad_apply, lie_smul, hc, smul_zero]
    · rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply, hc]⟩
  have hz : z ∈ (LieAlgebra.ad k L u).maxGenEigenspace 0 := h ▸ Submodule.mem_top
  rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] at hz
  exact hz.imp fun r hr => by rwa [Module.End.pow_apply] at hr

/-- A member of an `sl₂`-triple in a finite-dimensional Lie algebra has nilpotent brackets. -/
theorem isNilpotent_ad_of_lie_eq_smul {k g : Type*} [Field k] [CharZero k] [LieRing g]
    [LieAlgebra k g] [FiniteDimensional k g] {h x : g} {c : k} (hc : c ≠ 0) (hx : ⁅h, x⁆ = c • x) :
    IsNilpotent (LieAlgebra.ad k g x) :=
  isNilpotent_of_lie_eq_smul hc (H := LieAlgebra.ad k g h) <| by
    rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, hx, map_smul]

namespace AffineDatum

open AffineLaurent LaurentSeries

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] {D : AffineDatum ι g}

/-- The monomial loops of a nilpotent element act locally nilpotently on the affine algebra. -/
theorem exists_iterate_mono_lie_eq_zero {x : g} (hx : IsNilpotent (LieAlgebra.ad ℂ g x)) (m : ℤ)
    (u : D.Affine) : ∃ r, (fun z => ⁅D.mono m x, z⁆)^[r] u = 0 :=
  exists_iterate_lie_eq_zero
    (lp := fun (c : LaurentSeries ℂ) y => loop D.form_inv D.form_symm (c ⊗ₜ y))
    (fun c => by rw [TensorProduct.tmul_zero, map_zero]) lie_center_eq_zero
    (fun _ h hc => eq_top_of_loop_mem h hc) hx (fun _ _ => ⟨_, _, loop_lie_loop _ _ _ _⟩) u

section FiniteDimensional

variable [FiniteDimensional ℂ g]

/-- The brackets with the raising generators are locally nilpotent. -/
theorem exists_iterate_e_lie_eq_zero (o : Option ι) (u : D.Affine) :
    ∃ r, (fun z => ⁅D.e o, z⁆)^[r] u = 0 := by
  cases o with
  | none =>
    exact exists_iterate_mono_lie_eq_zero (isNilpotent_ad_of_lie_eq_smul (c := (-2 : ℂ))
      (by norm_num) (by rw [theta_lie_F, ← Int.cast_smul_eq_zsmul ℂ, ← neg_smul]; simp)) _ u
  | some i =>
    exact exists_iterate_mono_lie_eq_zero (isNilpotent_ad_of_lie_eq_smul (c := (2 : ℂ)) two_ne_zero
      ((D.gen.sl2 i).lie_h_e_smul ℂ)) _ u

/-- The brackets with the lowering generators are locally nilpotent. -/
theorem exists_iterate_f_lie_eq_zero (o : Option ι) (u : D.Affine) :
    ∃ r, (fun z => ⁅D.f o, z⁆)^[r] u = 0 := by
  cases o with
  | none =>
    exact exists_iterate_mono_lie_eq_zero (isNilpotent_ad_of_lie_eq_smul (c := (2 : ℂ))
      two_ne_zero (by rw [theta_lie_E, ← Int.cast_smul_eq_zsmul ℂ]; simp)) _ u
  | some i =>
    exact exists_iterate_mono_lie_eq_zero (isNilpotent_ad_of_lie_eq_smul (c := (2 : ℂ)) two_ne_zero
      ((D.gen.sl2 i).symm.lie_h_e_smul ℂ)) _ u

end FiniteDimensional

variable {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : D.LevelModule ℓ M} {w : ι → ℂ}
  {v : M}

/-- The raising generators act locally nilpotently on an integrable module. -/
theorem IsIntegrable.exists_pow_e [FiniteDimensional ℂ g] (h : D.IsIntegrable ρ w v)
    (o : Option ι) (u : M) : ∃ n, (ρ.toLieHom (D.e o) ^ n) u = 0 :=
  exists_pow_apply_eq_zero_of_cyclic ρ.toLieHom (exists_iterate_e_lie_eq_zero o) (n := 1)
    (by rw [pow_one, h.e_apply]) h.gen u

/-- The lowering generators act locally nilpotently on an integrable module. -/
theorem IsIntegrable.exists_pow_f [FiniteDimensional ℂ g] (h : D.IsIntegrable ρ w v)
    (o : Option ι) (u : M) : ∃ n, (ρ.toLieHom (D.f o) ^ n) u = 0 := by
  obtain ⟨n, hn⟩ := h.nil o
  exact exists_pow_apply_eq_zero_of_cyclic ρ.toLieHom (exists_iterate_f_lie_eq_zero o) hn h.gen u

/-- The highest weights in a module on which the lowering generators act nilpotently have natural
values. -/
theorem IsHighest.exists_natCast (hu : D.IsHighest ρ w v) (hv : v ≠ 0)
    (hnil : ∀ o, ∃ k, (ρ.toLieHom (D.f o) ^ k) v = 0) (o : Option ι) :
    ∃ a : ℕ, D.value ℓ w o = a :=
  exists_natCast_of_pow_apply_eq_zero ρ.toLieHom
    (by rw [D.isChevalley.lower, D.isChevalley.diag, Int.cast_ofNat]) hv (hu.e_apply o)
    (by rw [e_lie_f, hu.h_apply]) (hnil o)

/-- The weight of an integrable module is a label. -/
theorem IsIntegrable.exists_label {K : ℕ} {ρ : D.LevelModule (K : ℂ) M} (h : D.IsIntegrable ρ w v) :
    ∃ a : D.Label K, w = fun i => (a.1 i : ℂ) := by
  choose a ha using h.toIsHighest.exists_natCast h.ne_zero h.nil
  have hw : ∀ i, w i = a (some i) := fun i => ha (some i)
  have h0 : (K : ℂ) = a none + ∑ i, D.comark i * w i := sub_eq_iff_eq_add.1 (ha none)
  simp only [hw] at h0
  have h1 : K = a none + ∑ i, D.comark i * a (some i) := by exact_mod_cast h0
  exact ⟨⟨fun i => a (some i), h1 ▸ Nat.le_add_left _ _⟩, funext hw⟩

end AffineDatum

end LieAlgebra

end
