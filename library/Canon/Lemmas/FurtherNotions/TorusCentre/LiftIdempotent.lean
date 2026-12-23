/-
Idempotents with an image of rank one, from a coprime factorisation.
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.LocalRing.Module

/-!
# Idempotents of rank one

Let an element `x` of an algebra act as a projector to a line on the closed fibre of a module over a
local ring.  A factorisation into coprime factors of a polynomial that kills `x` lifts `x` to an
idempotent, a polynomial in `x`, and the image of the idempotent is free of rank one.

## Main results

* `FurtherNotions.TorusCentre.exists_isIdempotentElem_aeval`: the idempotent.
* `FurtherNotions.TorusCentre.existsUnique_apply_eq_smul`: an image of rank one at the closed point.
* `FurtherNotions.TorusCentre.existsUnique_aeval_apply_eq_smul`: the image of the idempotent.
* `FurtherNotions.TorusCentre.existsUnique_aeval_apply_eq_smul_of_leftIdeal`: the same for a module that
  is generated at the closed point by an element with a given annihilator.
-/

open IsLocalRing Polynomial

namespace FurtherNotions.TorusCentre

/-- **Coprime factors of a polynomial that kills `x` give an idempotent**, a polynomial in `x`. -/
theorem exists_isIdempotentElem_aeval {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {x : B}
    {F G : R[X]} (h : IsCoprime F G) (hx : aeval x (F * G) = 0) :
    ∃ p : R[X], F ∣ p ∧ G ∣ 1 - p ∧ IsIdempotentElem (aeval x p) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a * F, dvd_mul_left _ _, ⟨b, by linear_combination -hab⟩, ?_⟩
  have h₁ : a * F * (a * F) = a * F - F * G * (a * b) := by linear_combination a * F * hab
  rw [IsIdempotentElem, ← map_mul, h₁, map_sub, map_mul _ (F * G), hx, zero_mul, sub_zero]

variable {R' M : Type*} [CommRing R'] [IsLocalRing R'] [AddCommGroup M] [Module R' M]
  [Module.Finite R' M] [Module.Projective R' M]

/-- **The image of an idempotent** on a free module over a local ring is free of rank one if it has
rank one at the closed point. -/
theorem existsUnique_apply_eq_smul {e : Module.End R' M} (he : IsIdempotentElem e) {z : M}
    (hz : e z ∉ maximalIdeal R' • (⊤ : Submodule R' M))
    (h : ∀ y, ∃ c : R', e y - c • z ∈ maximalIdeal R' • (⊤ : Submodule R' M)) (y : M) :
    ∃! c : R', e y = c • e z := by
  have hee (y : M) : e (e y) = e y := LinearMap.congr_fun he y
  have hle : LinearMap.range e ≤ Submodule.span R' {e z} := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.iff_fg.1 inferInstance)
      (maximalIdeal_le_jacobson ⊥) ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨c, hc⟩ := h y
    have h₁ := Submodule.mem_map_of_mem (f := e) hc
    rw [Submodule.map_smul'', Submodule.map_top, map_sub, hee, map_smul] at h₁
    rw [← add_sub_cancel (c • e z) (e y)]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) h₁
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle ⟨y, rfl⟩)
  refine ⟨c, hc.symm, fun d hd => ?_⟩
  have hproj : Module.Projective R' (LinearMap.range e) :=
    .of_split (LinearMap.range e).subtype e.rangeRestrict (LinearMap.ext fun ⟨_, y, rfl⟩ =>
      Subtype.ext (hee y))
  have hfree : Module.Free R' (LinearMap.range e) := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis R' (LinearMap.range e)
  have hnt : Nontrivial (LinearMap.range e) := by
    refine ⟨⟨e z, z, rfl⟩, 0, fun h0 => hz ?_⟩
    rw [show e z = 0 from congrArg Subtype.val h0]
    exact zero_mem _
  obtain ⟨i⟩ := b.index_nonempty
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hle (b i).2)
  have h0 : (d - c) • b i = 0 := Subtype.ext <| by
    rw [Submodule.coe_smul, ← hr, smul_comm, sub_smul, ← hd, hc, sub_self, smul_zero]; rfl
  exact sub_eq_zero.1 (by simpa using congrArg (b.repr · i) h0)

/-- **Idempotents of rank one.** Let `x` act at the closed point as a projector to the line of `z`,
and let coprime factors of a polynomial that kills `x` be given, the first one a power of the
variable at the closed point. Then the idempotent of the factorisation has an image of rank one. -/
theorem existsUnique_aeval_apply_eq_smul {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    [Algebra R R'] [Module R M] [IsScalarTower R R' M] (ρ : B →ₐ[R] Module.End R' M) {x : B}
    {F G p : R[X]} (hx : aeval x (F * G) = 0) (hp : F ∣ p) (hp' : G ∣ 1 - p)
    (he : IsIdempotentElem (aeval x p)) {n : ℕ} (hn : n ≠ 0)
    (hF : F.map (algebraMap R (ResidueField R')) = X ^ n)
    {z : M} (hz : z ∉ maximalIdeal R' • (⊤ : Submodule R' M))
    (hxz : ρ x z - z ∈ maximalIdeal R' • (⊤ : Submodule R' M))
    (h : ∀ y, ∃ c : R', ρ x y - c • z ∈ maximalIdeal R' • (⊤ : Submodule R' M)) :
    ρ (aeval x p) z - z ∈ maximalIdeal R' • (⊤ : Submodule R' M) ∧
      ∀ y, ∃! c : R', ρ (aeval x p) y = c • ρ (aeval x p) z := by
  set N := maximalIdeal R' • (⊤ : Submodule R' M)
  have hres {r : R} :
      algebraMap R (ResidueField R') r = 0 ↔ algebraMap R R' r ∈ maximalIdeal R' := by
    rw [IsScalarTower.algebraMap_apply R R' (ResidueField R')]
    exact residue_eq_zero_iff _
  have hsmul {r : R} (hr : algebraMap R (ResidueField R') r = 0) (y : M) : r • y ∈ N := by
    rw [← algebraMap_smul R' r y]
    exact Submodule.smul_mem_smul (hres.1 hr) trivial
  have hN (f : Module.End R' M) {y : M} (hy : y ∈ N) : f y ∈ N := by
    have h₁ := Submodule.mem_map_of_mem (f := f) hy
    rw [Submodule.map_smul''] at h₁
    exact Submodule.smul_mono le_rfl le_top h₁
  have hzero {f : R[X]} (hf : f.map (algebraMap R (ResidueField R')) = 0) (y : M) :
      ρ (aeval x f) y ∈ N := by
    rw [aeval_eq_sum_range, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    refine hsmul ?_ _
    rw [← coeff_map, hf, coeff_zero]
  have heval (f : R[X]) : ρ (aeval x f) z - f.eval 1 • z ∈ N := by
    obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (a := (1 : R)) (p := f)
    have h₁ : aeval x f - algebraMap R B (f.eval 1) = aeval x g * (x - 1) := by
      have h₂ := congrArg (aeval x) (hg.trans (mul_comm _ _))
      simpa using h₂
    have h₂ := hN (ρ (aeval x g)) hxz
    have h₃ : ρ (aeval x g) (ρ x z - z) = ρ (aeval x f) z - f.eval 1 • z := by
      have h₄ := LinearMap.congr_fun (congrArg ρ h₁) z
      simpa [map_sub, sub_mul, mul_sub] using h₄.symm
    exact h₃ ▸ h₂
  have hpow (y : M) : ∃ c : R', ρ (x ^ n) y - c • z ∈ N := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨c, hc⟩ := h (ρ (x ^ m) y)
    exact ⟨c, by rwa [Nat.succ_eq_add_one, pow_succ', map_mul, Module.End.mul_apply]⟩
  have hG : algebraMap R (ResidueField R') (G.eval 1) = 0 := by
    have h₁ : algebraMap R (ResidueField R') (F.eval 1) = 1 := by
      rw [← eval₂_at_one, ← eval_map, hF, eval_pow, eval_X, one_pow]
    have h₂ := heval (F * G)
    rw [hx, map_zero, LinearMap.zero_apply, zero_sub, neg_mem_iff] at h₂
    by_contra h₃
    have h₄ : IsUnit (algebraMap R R' ((F * G).eval 1)) := by
      by_contra h₄
      rw [eval_mul] at h₄
      refine h₃ ?_
      have h₅ := hres.2 ((mem_maximalIdeal _).2 h₄)
      rwa [map_mul, h₁, one_mul] at h₅
    rw [← algebraMap_smul R', Submodule.smul_mem_iff_of_isUnit _ h₄] at h₂
    exact hz h₂
  have hez : ρ (aeval x p) z - z ∈ N := by
    obtain ⟨b, hb⟩ := hp'
    have h₁ : algebraMap R (ResidueField R') ((1 - p).eval 1) = 0 := by
      rw [hb, eval_mul, map_mul, hG, zero_mul]
    have h₂ := sub_mem (heval p) (hsmul h₁ z)
    simpa [sub_smul] using h₂
  refine ⟨hez, existsUnique_apply_eq_smul (he.map ρ) (fun h₀ => hz ?_) fun y => ?_⟩
  · rw [← sub_sub_cancel (ρ (aeval x p) z) z]
    exact sub_mem h₀ hez
  · obtain ⟨a, ha⟩ := hp
    obtain ⟨c, hc⟩ := hpow (ρ (aeval x a) y)
    refine ⟨c, ?_⟩
    have h₁ := hzero (f := F - X ^ n) (by simp [hF]) (ρ (aeval x a) y)
    have h₂ := add_mem h₁ hc
    rw [ha, map_mul, map_mul, Module.End.mul_apply]
    simpa using h₂

/-- **Idempotents of rank one**, for a module that is generated at the closed point by an element
`z` whose annihilator contains a left ideal `J`, such that `u` acts on the quotient by `J` as a
projector to the line of the class of `1`. -/
theorem existsUnique_aeval_apply_eq_smul_of_leftIdeal {k U R B : Type*} [CommRing k] [Ring U]
    [Algebra k U] {J : Ideal U} {u : U} (hu : u - 1 ∈ J)
    (hu' : ∀ x, ∃ c : k, u * x - algebraMap k U c ∈ J) [CommRing R] [Ring B] [Algebra k R]
    [Algebra k B] [Algebra R B] [IsScalarTower k R B] [Algebra R R'] [Module R M]
    [IsScalarTower R R' M] (α : U →ₐ[k] B) (ρ : B →ₐ[R] Module.End R' M) {F G p : R[X]}
    (hx : aeval (α u) (F * G) = 0) (hp : F ∣ p) (hp' : G ∣ 1 - p)
    (he : IsIdempotentElem (aeval (α u) p)) {n : ℕ} (hn : n ≠ 0)
    (hF : F.map (algebraMap R (ResidueField R')) = X ^ n)
    {z : M} (hz : z ∉ maximalIdeal R' • (⊤ : Submodule R' M))
    (hJ : ∀ x ∈ J, ρ (α x) z ∈ maximalIdeal R' • (⊤ : Submodule R' M))
    (hgen : Submodule.span R' (Set.range fun x => ρ (α x) z) = ⊤) :
    ρ (aeval (α u) p) z - z ∈ maximalIdeal R' • (⊤ : Submodule R' M) ∧
      ∀ y, ∃! c : R', ρ (aeval (α u) p) y = c • ρ (aeval (α u) p) z := by
  refine existsUnique_aeval_apply_eq_smul ρ hx hp hp' he hn hF hz (by simpa using hJ _ hu)
    fun y => ?_
  have hy : y ∈ Submodule.span R' (Set.range fun x => ρ (α x) z) := hgen ▸ trivial
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨c, hc⟩ := hu' x
    refine ⟨algebraMap R R' (algebraMap k R c), ?_⟩
    have h₁ := hJ _ hc
    rw [map_sub, AlgHom.commutes, IsScalarTower.algebraMap_apply k R B, map_sub, AlgHom.commutes,
      map_mul, map_mul, LinearMap.sub_apply, Module.algebraMap_end_apply] at h₁
    rwa [algebraMap_smul]
  | zero => exact ⟨0, by simp⟩
  | add y y' _ _ h h' =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := h'
    exact ⟨c + c', by simpa [add_smul, add_sub_add_comm] using add_mem hc hc'⟩
  | smul r y _ h =>
    obtain ⟨c, hc⟩ := h
    exact ⟨r * c, by simpa [mul_smul, smul_sub] using Submodule.smul_mem _ r hc⟩

end FurtherNotions.TorusCentre
