import Canon.Lemmas.KashiwaraVergne.Bch
import Canon.Lemmas.KashiwaraVergne.TAutExp

/-!
# The exponential of tangential derivations is a bijection

Every element of the group `KV.TAut K n` acts on Lie series as `exp u` for exactly one tangential
derivation `u`.

* `KV.tder_eq_of_tanExp_eq`: the tangential derivation is unique.
* `KV.exists_tder_eq_tanExp`: it exists.
* `KV.bch_mem_tupleDegGE`: the Campbell–Hausdorff series does not lower degrees.
-/

namespace KV

open Ass

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- A tangential derivation is determined by its exponential on Lie series. -/
theorem tder_eq_of_tanExp_eq {u v : tder K n}
    (h : ∀ f : lie K (Fin n), tanExp (u : Fin n → Ass K (Fin n)) f =
      tanExp (v : Fin n → Ass K (Fin n)) f) : u = v :=
  Subtype.ext (tanExp_injOn_tder u.2 v.2 (IsFilteredAlgHom.ext_gen (isFilteredAlgHom_tanExp _)
    (isFilteredAlgHom_tanExp _) fun x => h ⟨gen x, gen_mem_lie x⟩))

/-- Every tangential automorphism acts on Lie series as `exp u` for a tangential derivation `u`. -/
theorem exists_tder_eq_tanExp (g : TAut K n) : ∃ u : tder K n, ∀ f : lie K (Fin n),
    ((g : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ).unop f : Ass K (Fin n)) =
      tanExp (u : Fin n → Ass K (Fin n)) f := by
  obtain ⟨g, hg⟩ := g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨D, hD, h⟩ := hx
    exact ⟨⟨D, hD⟩, h⟩
  | one => exact ⟨0, fun f => by rw [ZeroMemClass.coe_zero, tanExp_zero]; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨⟨bch v u, bch_mem_tder v.2 u.2⟩, fun f => ?_⟩
    rw [tanExp_bch (tder_le_tupleDegGE_one n v.2) (tder_le_tupleDegGE_one n u.2),
      Module.End.mul_apply, ← hu f]
    exact hv (x.unop f)
  | inv x _ hx =>
    obtain ⟨u, hu⟩ := hx
    refine ⟨-u, fun f => ?_⟩
    have h := LinearMap.congr_fun (tanExp_neg_mul_tanExp (u : Fin n → Ass K (Fin n)))
      (x.unop.symm f : Ass K (Fin n))
    rw [Module.End.mul_apply, ← hu, LinearEquiv.apply_symm_apply, Module.End.one_apply] at h
    exact h.symm

/-- The Campbell–Hausdorff series of two tangential derivations of degree at least `k` has degree at
least `k`. -/
theorem bch_mem_tupleDegGE {u v : Fin n → Ass K (Fin n)} (hu : u ∈ tder K n) (hv : v ∈ tder K n)
    {k : ℕ} (hu' : u ∈ tupleDegGE K n k) (hv' : v ∈ tupleDegGE K n k) :
    bch u v ∈ tupleDegGE K n k := by
  have h0 : (0 : Fin n → Ass K (Fin n)) ∈ tder K n := (tder K n).zero_mem
  have hb : bch (0 : Fin n → Ass K (Fin n)) 0 = 0 := by
    refine tanExp_injOn_tder (bch_mem_tder h0 h0) h0 ?_
    rw [tanExp_bch (Submodule.zero_mem _) (Submodule.zero_mem _), tanExp_zero, mul_one]
  rcases k.eq_zero_or_pos with rfl | hk
  · exact tupleDegGE_antitone n zero_le_one (tder_le_tupleDegGE_one n (bch_mem_tder hu hv))
  · have h := bch_sub_bch_mem_tupleDegGE hu h0 hv h0 hk (by rwa [sub_zero]) (by rwa [sub_zero])
    rw [hb, sub_zero, sub_zero, sub_zero] at h
    exact (Submodule.sub_mem_iff_left _ (Submodule.add_mem _ hu' hv')).1
      (tupleDegGE_antitone n k.le_succ h)

end KV
