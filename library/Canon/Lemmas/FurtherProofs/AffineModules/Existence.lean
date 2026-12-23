/-
Existence of the integrable modules of an affine Lie algebra.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Generation
import Canon.Lemmas.FurtherProofs.AffineModules.Height

/-!
# Existence of the integrable modules

The irreducible highest weight module of a weight with natural values at the coroots of the affine
algebra is integrable: the vector `f o ^ (n + 1) v`, where `n` is the value at the coroot `o`, is
again a highest weight vector, but not of the weight of `v`, so it is zero.

## Main results

* `LieAlgebra.AffineDatum.IsHighest.pow_apply_eq_zero`: the nilpotence.
* `LieAlgebra.AffineDatum.exists_isIntegrable`: the integrable module of a label.
-/

noncomputable section

open scoped TensorProduct
open Module Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

open AffineLaurent LaurentSeries

universe u

variable {ι : Type*} [Fintype ι] {g : Type u} [LieRing g] [LieAlgebra ℂ g] {D : AffineDatum ι g}
  {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The weights of the vectors `f o ^ j v`. -/
theorem IsHighest.h_apply_pow {ρ : D.LevelModule ℓ M} {w : ι → ℂ} {v : M} (h : D.IsHighest ρ w v)
    (o p : Option ι) (j : ℕ) : ρ.toLieHom (D.h p) ((ρ.toLieHom (D.f o) ^ j) v) =
      (D.value ℓ w p - j * D.matrix o p) • (ρ.toLieHom (D.f o) ^ j) v := by
  induction j with
  | zero => simp [h.h_apply]
  | succ j ih =>
    have h1 := rep_lie_apply ρ.toLieHom (D.h p) (D.f o) ((ρ.toLieHom (D.f o) ^ j) v)
    rw [h_lie_f, ih, map_neg, map_zsmul, LinearMap.neg_apply, LinearMap.smul_apply, map_smul,
      ← Int.cast_smul_eq_zsmul ℂ, eq_sub_iff_add_eq] at h1
    rw [pow_succ', Module.End.mul_apply, ← h1]
    push_cast
    module

/-- The vector `f o ^ (n + 1) v`, where `n` is the value of the weight of `v` at the coroot `o`, is
again killed by the raising generators. -/
theorem IsHighest.e_apply_pow {ρ : D.LevelModule ℓ M} {w : ι → ℂ} {v : M} (h : D.IsHighest ρ w v)
    {o : Option ι} {n : ℕ} (hn : D.value ℓ w o = n) (p : Option ι) :
    ρ.toLieHom (D.e p) ((ρ.toLieHom (D.f o) ^ (n + 1)) v) = 0 := by
  rcases eq_or_ne p o with rfl | hp
  · have h1 := lower_apply_pow_succ ρ.toLieHom (e := D.e p) (f := D.f p)
      (by rw [e_lie_f, h_lie_f, D.isChevalley.diag, ← Int.cast_smul_eq_zsmul ℂ]; norm_num)
      (h.e_apply p) (by rw [e_lie_f, h.h_apply, hn]) n
    rwa [sub_self, mul_zero, zero_smul] at h1
  · have h1 : Commute (ρ.toLieHom (D.e p)) (ρ.toLieHom (D.f o)) := by
      rw [commute_iff_lie_eq, ← LieHom.map_lie, e_lie_f_of_ne hp, map_zero]
    rw [← Module.End.mul_apply, (h1.pow_right (n + 1)).eq, Module.End.mul_apply, h.e_apply,
      map_zero]

/-- A subalgebra with the constant loops of the `e i` has those of the upper nilpotent part. -/
theorem mono_zero_mem {P : LieSubalgebra ℂ D.Affine} (h : ∀ i, D.mono 0 (D.gen.e i) ∈ P) {x : g}
    (hx : x ∈ LieSubalgebra.lieSpan ℂ g (range D.gen.e)) : D.mono 0 x ∈ P := by
  let Q : LieSubalgebra ℂ g :=
    { coefficients P 0 with
      lie_mem' := fun {a b} ha hb => mem_coefficients.2 (by
        rw [← mono_zero_lie_mono]
        exact P.lie_mem ha hb) }
  refine (LieSubalgebra.lieSpan_le (K := Q)).2 ?_ hx
  rintro _ ⟨i, rfl⟩
  exact h i

variable [LieAlgebra.IsSimple ℂ g]

/-- **Nilpotence of the lowering generators** at a highest weight vector of natural weight, when
the highest weight vectors are its multiples. -/
theorem IsHighest.pow_apply_eq_zero {ρ : D.LevelModule ℓ M} (hρ : IsSmoothModule ρ) {w : ι → ℂ}
    {v : M} (h : D.IsHighest ρ w v)
    (hsing : ∀ w' u, D.IsHighest ρ w' u → u ∈ Submodule.span ℂ {v}) {o : Option ι} {n : ℕ}
    (hn : D.value ℓ w o = n) : (ρ.toLieHom (D.f o) ^ (n + 1)) v = 0 := by
  set u := (ρ.toLieHom (D.f o) ^ (n + 1)) v
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hsing _ u
    (isHighest_of_e hρ (h.e_apply_pow hn) fun i => h.h_apply_pow o (some i) (n + 1)))
  have h1 := h.h_apply_pow o o (n + 1)
  change ρ.toLieHom (D.h o) u = _ • u at h1
  rw [← ha, map_smul, h.h_apply, smul_comm, ha, hn, D.isChevalley.diag, ← sub_eq_zero,
    ← sub_smul] at h1
  have h2 : (n : ℂ) - (n - (n + 1 : ℕ) * (2 : ℤ)) = (2 * n + 2 : ℕ) := by
    push_cast
    ring
  rw [h2] at h1
  exact (smul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (by omega))

/-- **Existence of the integrable modules.** -/
theorem exists_isIntegrable [FiniteDimensional ℂ g] (K : ℕ) (w : D.Label K) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (ρ : D.LevelModule (K : ℂ) M) (v : M),
      D.IsIntegrable ρ (fun i => w.1 i) v := by
  obtain ⟨c, G, hc, hmono, hbot, htop, hbr, hform, hG0, hH, hG1, hlam⟩ := D.gen.exists_filtration
  obtain ⟨lam, hlamh, hlamm, hlamp⟩ := hlam (fun i => (w.1 i : ℂ))
  have hab := D.gen.isLieAbelian_cartan
  have hcart : ∀ i, D.gen.h i ∈ D.cartan := fun i => (D.gen.h' i).2
  obtain ⟨M, _, _, ρ, v, hv, hraise, hpos, hirr, hsm, hsing, ψ, hψv, -, -⟩ :=
    AffineLaurent.exists_irreducible_highestWeight (hκ := D.form_inv) (hκs := D.form_symm) hc hmono
      hbot htop hbr (fun hx hy => hform _ D.form_inv hx hy)
      (LieSubalgebra.lieSpan ℂ g (range D.gen.f)).toSubmodule D.cartan.toSubmodule hG0 hH
      (eq_top_iff.2 fun x _ => by
        obtain ⟨h, hh, l, hl, u, hu, rfl⟩ := D.gen.exists_add_add x
        rw [add_comm h l]
        exact Submodule.add_mem_sup (Submodule.add_mem_sup hl hh) (hG1 ▸ hu))
      (fun x hx y hy => LieSubalgebra.lie_mem _ hx hy)
      (fun x hx y hy => D.gen.borelLower.lie_mem (x := ⟨x, hx⟩) hy)
      (fun x hx y hy => congrArg Subtype.val (trivial_lie_zero D.cartan D.cartan ⟨x, hx⟩ ⟨y, hy⟩))
      lam hlamm hlamp (K : ℂ)
  have hhigh : D.IsHighest ρ (fun i => (w.1 i : ℂ)) v :=
    ⟨fun c x hc => hpos c x hc, fun i => hraise _ (hG1 ▸ LieSubalgebra.subset_lieSpan ⟨i, rfl⟩),
      fun i => (hv _ (hcart i)).trans (by rw [hlamh])⟩
  have hne : v ≠ 0 := fun h => by simp [h] at hψv
  refine ⟨M, inferInstance, inferInstance, ρ, v, hhigh, hne, fun S hS hst =>
    (hirr S hst).resolve_left fun h => hne ((Submodule.mem_bot ℂ).1 (h ▸ hS)), fun o => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, D.value K (fun i => (w.1 i : ℂ)) o = n := by
    cases o with
    | none =>
      refine ⟨K - ∑ i, D.comark i * w.1 i, ?_⟩
      rw [value, Nat.cast_sub w.2]
      push_cast
      rfl
    | some i => exact ⟨w.1 i, rfl⟩
  refine ⟨n + 1, hhigh.pow_apply_eq_zero hsm (fun w' u hu => ?_) hn⟩
  obtain ⟨a, rfl⟩ := hsing u (fun x hx => mono_zero_mem (P := annihilator ρ.toLieHom u)
    hu.raise (by rwa [hG1] at hx)) hu.pos
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

end LieAlgebra.AffineDatum
