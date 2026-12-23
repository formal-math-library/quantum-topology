/-
The cotangent spaces of the charts of flags of ideals at the fixed points.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartGrading
import Canon.Lemmas.FurtherNotions.HilbertAction.SmoothParameters
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The cotangent spaces of the charts at the fixed points

Some of the coefficients are coordinates of a chart at a fixed point of the torus.  The number of
those of a degree is the dimension of the tangent vectors of the opposite degree.

## Main definitions

* `Supplements.HilbertKTheory.Functions.tangentPart M w`: the tangent vectors of degree `-w`.

## Main results

* `Supplements.HilbertKTheory.exists_coordinates`: coordinates at a fixed point.
* `Supplements.HilbertKTheory.card_degree_eq_finrank`: their degrees.
-/

noncomputable section

namespace Supplements.HilbertKTheory

namespace Functions

variable {M : Finset (Finset (ℕ × ℕ))}

/-- The tangent vectors of degree `-w` of a chart at the fixed point: the first-order changes of the
coefficients that keep their relations. -/
def tangentPart (M : Finset (Finset (ℕ × ℕ))) (w : ℤ × ℤ) :
    Submodule ℂ ((B : M) → ℕ × ℕ → B.1 → ℂ) where
  carrier := {d | (∀ B (b b' : B.1), d B b b' = 0) ∧
    (∀ B B' : M, B'.1.card ≤ B.1.card → ∀ (m e : ℕ × ℕ) (b' : B'.1), d B' (m + e) b' =
      ∑ b : B.1, ((if m = b then 1 else 0) * d B' (b + e) b' +
        d B m b * if (b + e : ℕ × ℕ) = b' then 1 else 0)) ∧
    ∀ (B : M) (m : ℕ × ℕ) (b : B.1), degree m - degree b ≠ w → d B m b = 0}
  add_mem' := by
    rintro d d' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨fun B b b' => by simp [h1, h1'], fun B B' h m e b' => ?_,
      fun B m b h => by simp [h3 B m b h, h3' B m b h]⟩
    simp only [Pi.add_apply, h2 B B' h m e b', h2' B B' h m e b', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => by simp, fun _ _ _ _ => rfl⟩
  smul_mem' c d := by
    rintro ⟨h1, h2, h3⟩
    refine ⟨fun B b b' => by simp [h1], fun B B' h m e b' => ?_,
      fun B m b h => by simp [h3 B m b h]⟩
    simp only [Pi.smul_apply, h2 B B' h m e b', smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

variable {z : Functions M →ₐ[ℂ] ℂ} (hz : ∀ B m b, z (coeff B m b) = if m = b then 1 else 0)
  {w : ℤ × ℤ} {d : (B : M) → ℕ × ℕ → B.1 → ℂ}

include hz

/-- A tangent vector gives functions modulo the square of an infinitesimal. -/
theorem exists_derivation (hd : d ∈ tangentPart M w) : ∃ D : Functions M →ₗ[ℂ] ℂ,
    (∀ B m b, D (coeff B m b) = d B m b) ∧ D 1 = 0 ∧ ∀ f ∈ RingHom.ker z ^ 2, D f = 0 := by
  obtain ⟨h1, h2, -⟩ := hd
  have hz1 : ∀ B B' : M, B'.1.card ≤ B.1.card → ∀ (m e : ℕ × ℕ) (b' : B'.1),
      (if m + e = b' then 1 else 0 : ℂ) = ∑ b : B.1, (if m = b then 1 else 0) *
        if (b + e : ℕ × ℕ) = b' then 1 else 0 := fun B B' h m e b' => by
    have := congrArg z (coeff_add B B' h m e b')
    simpa only [map_sum, map_mul, hz] using this
  let Φ : Functions M →ₐ[ℂ] DualNumber ℂ := lift
    (fun B m b => TrivSqZeroExt.inl (if m = b then 1 else 0) + TrivSqZeroExt.inr (d B m b))
    (fun B b b' => by
      rw [h1, TrivSqZeroExt.inr_zero, add_zero]
      simp only [Subtype.ext_iff]
      split_ifs <;> rfl)
    fun B B' h m e b' => by
      refine TrivSqZeroExt.ext ?_ ?_
      · simpa [TrivSqZeroExt.fst_sum] using hz1 B B' h m e b'
      · simpa [TrivSqZeroExt.snd_sum, mul_comm] using h2 B B' h m e b'
  have hΦ : ∀ f, (Φ f).fst = z f := fun f => by
    have : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp Φ = z := algHom_ext fun B m b => by
      simp [Φ, hz]
    exact DFunLike.congr_fun this f
  refine ⟨TrivSqZeroExt.sndHom ℂ ℂ ∘ₗ Φ.toLinearMap, fun B m b => ?_, ?_, fun f hf => ?_⟩
  · simp [Φ]
  · simp
  · rw [sq] at hf
    refine Submodule.mul_induction_on hf (fun u hu v hv => ?_) fun u v hu hv => ?_
    · show (Φ (u * v)).snd = 0
      rw [map_mul, TrivSqZeroExt.snd_mul, hΦ, hΦ, RingHom.mem_ker.1 hu, RingHom.mem_ker.1 hv]
      simp
    · rw [map_add, hu, hv, add_zero]

end Functions

section Degrees

open Functions

variable {M : Finset (Finset (ℕ × ℕ))}

variable {z : Functions M →ₐ[ℂ] ℂ} (hz : ∀ B m b, z (coeff B m b) = if m = b then 1 else 0)

include hz

theorem map_scale (τ : ℂˣ × ℂˣ) (f : Functions M) : z (scale subset_rfl τ f) = z f := by
  have : z.comp (scale subset_rfl τ) = z := algHom_ext fun B m b => by
    rw [AlgHom.comp_apply, scale_coeff, map_smul, hz]
    split_ifs with h
    · simp [h, character]
    · simp
  exact DFunLike.congr_fun this f

theorem scale_mem (τ : ℂˣ × ℂˣ) {f : Functions M} (hf : f ∈ RingHom.ker z ^ 2) :
    scale subset_rfl τ f ∈ RingHom.ker z ^ 2 := by
  have h : (RingHom.ker z).map (scale (subset_refl M) τ) ≤ RingHom.ker z :=
    Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, RingHom.mem_ker, map_scale hz]
      exact hf
  have := Ideal.mem_map_of_mem (scale (subset_refl M) τ) hf
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono h 2 this

variable {n : ℕ} {y : Fin n → Functions M} (hy : IsCotangentBasis z y) {w : Fin n → ℤ × ℤ}
  (hw : ∀ i, y i ∈ piece M (w i))

include hw

/-- The differential of a function of degree `v` is a sum of those of coordinates of degree `v`. -/
theorem coordinates_eq_zero {f : Functions M} {v : ℤ × ℤ} (hf : f ∈ piece M v) {i : Fin n}
    (hi : w i ≠ v) : hy.coordinates f i = 0 := by
  by_contra h0
  refine hi (character_genericPoint_injective ?_)
  let τ := Functions.genericPoint
  have h0' : (character τ v : ℂ) * z f = z f := by
    rw [← smul_eq_mul, ← map_smul, ← hf τ, map_scale hz]
  have h1 := hy.sub_coordinates_mem f
  have h2 := sub_mem (scale_mem hz τ h1)
    (Submodule.smul_of_tower_mem (RingHom.ker z ^ 2) (character τ v : ℂ) h1)
  have h3 := hy.eq_zero_of_mem
    (fun i => ((character τ v : ℂ) - character τ (w i)) * hy.coordinates f i) (by
      convert h2 using 1
      simp only [map_sub, map_sum, map_smul, hf τ, hw _ τ, AlgHom.commutes, smul_sub,
        Finset.smul_sum, sub_mul, sub_smul, Finset.sum_sub_distrib, mul_smul,
        smul_comm _ (hy.coordinates f _)]
      rw [Algebra.smul_def (character τ v : ℂ) (algebraMap ℂ (Functions M) _), ← map_mul, h0']
      abel)
  have h4 := (mul_eq_zero.1 (congrFun h3 i)).resolve_right h0
  exact (sub_eq_zero.1 h4).symm

end Degrees

section Count

open Functions

variable {M : Finset (Finset (ℕ × ℕ))} {z : Functions M →ₐ[ℂ] ℂ}
  (hz : ∀ B m b, z (coeff B m b) = if m = b then 1 else 0) {n : ℕ} {a : Fin n → Coordinate M}
  (hy : IsCotangentBasis z fun i => coeff (a i).1 (a i).2.1 (a i).2.2)

include hz hy

/-- The number of coordinates of a degree at the fixed point is the dimension of the tangent vectors
of the opposite degree. -/
theorem card_degree_eq_finrank (w : ℤ × ℤ) :
    Fintype.card {i // degree (a i).2.1 - degree ((a i).2.2 : ℕ × ℕ) = w} =
      Module.finrank ℂ (tangentPart M w) := by
  let ρ : tangentPart M w →ₗ[ℂ]
      ({i // degree (a i).2.1 - degree ((a i).2.2 : ℕ × ℕ) = w} → ℂ) :=
    { toFun d i := d.1 (a i).1 (a i).2.1 (a i).2.2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hρ : Function.Bijective ρ := by
    refine ⟨(injective_iff_map_eq_zero ρ).2 fun d hd => ?_, fun v => ?_⟩
    · obtain ⟨D, hD, hD1, hD2⟩ := exists_derivation hz d.2
      have h0 : ∀ i, D (coeff (a i).1 (a i).2.1 (a i).2.2) = 0 := fun i => by
        rw [hD]
        by_cases h : degree (a i).2.1 - degree ((a i).2.2 : ℕ × ℕ) = w
        · exact congrFun hd ⟨i, h⟩
        · exact d.2.2.2 _ _ _ h
      refine Subtype.ext (funext fun B => funext fun m => funext fun b => ?_)
      rw [← hD, ← sub_add_cancel (coeff B m b) (algebraMap ℂ _ (z (coeff B m b))),
        ← sub_add_cancel (coeff B m b - _) (∑ i, hy.coordinates (coeff B m b) i •
          coeff (a i).1 (a i).2.1 (a i).2.2), map_add, map_add, hD2 _ (hy.sub_coordinates_mem _),
        map_sum, Algebra.algebraMap_eq_smul_one, map_smul, hD1]
      simp [h0]
    · let E : Functions M →+ ℂ :=
        { toFun f := ∑ i : {i // degree (a i).2.1 - degree ((a i).2.2 : ℕ × ℕ) = w},
            v i * hy.coordinates f i
          map_zero' := by
            have := hy.coordinates_algebraMap 0
            rw [map_zero] at this
            simp [this]
          map_add' f g := by simp [hy.coordinates_add, mul_add, Finset.sum_add_distrib] }
      have hE : ∀ f g, E (f * g) = z f * E g + z g * E f := fun f g => by
        simp only [E, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hy.coordinates_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hE1 : ∀ c, E (algebraMap ℂ _ c) = 0 := fun c => by
        simp [E, hy.coordinates_algebraMap]
      refine ⟨⟨fun B m b => E (coeff B m b), fun B b b' => ?_, fun B B' h m e b' => ?_,
        fun B m b h => ?_⟩, funext fun i => ?_⟩
      · beta_reduce
        rw [coeff_basis]
        split_ifs
        · simpa using hE1 1
        · exact map_zero E
      · beta_reduce
        rw [coeff_add B B' h, map_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [hE, hz, hz, mul_comm (E _)]
      · show ∑ i : {i // degree (a i).2.1 - degree ((a i).2.2 : ℕ × ℕ) = w},
          v i * hy.coordinates (coeff B m b) i = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coordinates_eq_zero hz hy (fun i => coeff_mem_piece _ _ _) (coeff_mem_piece B m b)
          (i := i) (by rw [i.2]; exact Ne.symm h), mul_zero]
      · show ∑ j : {i // degree (a i).2.1 - degree ((a i).2.2 : ℕ × ℕ) = w},
          v j * hy.coordinates (coeff (a i).1 (a i).2.1 (a i).2.2) j = v i
        rw [hy.coordinates_self, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          rw [Pi.single_eq_of_ne fun h => hj (Subtype.ext h), mul_zero]
        · simp
  rw [(LinearEquiv.ofBijective ρ hρ).finrank_eq, Module.finrank_fintype_fun_eq_card]

omit hy in
/-- Some of the coefficients are coordinates at the fixed point. -/
theorem exists_coordinates : ∃ (n : ℕ) (a : Fin n → Coordinate M),
    IsCotangentBasis z fun i => coeff (a i).1 (a i).2.1 (a i).2.2 := by
  let S := {f : Functions M | ∃ (B : M) (m : ℕ × ℕ) (b : B.1),
    m ∈ neighbours B.1 ∧ m ≠ b ∧ f = coeff B m b}
  have : Finite S := finite_generators
  obtain ⟨n, a, h⟩ := exists_isCotangentBasis (z := z) (c := fun f : S => f.1)
    (by rw [Subtype.range_coe, adjoin_coeff]) <| by
      rintro ⟨_, B, m, b, -, hmb, rfl⟩
      exact (hz B m b).trans (if_neg hmb)
  choose B m b _ _ h' using fun i => (a i).2
  refine ⟨n, fun i => ⟨B i, m i, b i⟩, ?_⟩
  convert h using 2 with i
  exact (h' i).symm

end Count

end Supplements.HilbertKTheory

end
