/-
Two solid tori glued along their boundaries so that the meridians agree: the dimension of the
balanced tensor product.
-/
import Canon.Lemmas.Skein.LensSpace
import Canon.Lemmas.Skein.SolidTorusJonesWenzl

/-!
# The skein module of two solid tori with the same meridian: algebra

For the gluing matrix `(-1 0; 0 1)` the meridians of the two solid tori agree.  The meridian acts on
the Chebyshev polynomial `S_c(α)` of the core by `-(A ^ (2 c + 2) + A ^ (-(2 c + 2)))`, and pushed
into the other solid torus it acts by the value for `c = 0`.  So only the empty link survives when
these scalars are different, and it does not vanish: the form with `⟨lʲ, lᵏ⟩ = δ_jk` on the Laurent
models of the solid tori is balanced.

## Main results

* `FurtherTheory.SkeinFloer.rank_lensSkein_sameMeridian`
* `FurtherTheory.SkeinFloer.aleph0_le_rank_lensSkein_sameMeridian_one`
-/

open Polynomial Skein Skein.LaurentModel Skein.QuantumTorus TensorProduct

namespace FurtherTheory.SkeinFloer

/-- Over a field in which `2 ≠ 0` and the meridian has different eigenvalues on the empty link and
on the other Chebyshev polynomials of the core, the skein module of two solid tori with the same
meridian has dimension one. -/
theorem rank_lensSkein_sameMeridian {F : Type*} [Field F] (A : Fˣ) (h2 : (2 : F) ≠ 0)
    (hA : ∀ c : ℕ, (A : F) ^ (2 * c + 2) + ((A⁻¹ : Fˣ) : F) ^ (2 * c + 2) =
      (A : F) ^ 2 + ((A⁻¹ : Fˣ) : F) ^ 2 → c = 0) :
    Module.rank F (LensSkein F A (-1) 0 0 1) = 1 := by
  let Ψ : SolidTorusSkein F A →ₗ[F] LensSkein F A (-1) 0 0 1 :=
    LensSkein.mk F A (-1) 0 0 1 ∘ₗ TensorProduct.mk F _ _ (solidTorusClass F A 1)
  have hΨ : ∀ k, Ψ (solidTorusClass F A k) = lensClass F A (-1) 0 0 1 k := fun k => rfl
  let s : ℕ → SolidTorusSkein F A := fun c =>
    solidTorusClass F A (aeval (threaded A detForm (1, 0)) (Chebyshev.S F c))
  have hs : ∀ c : ℕ, c ≠ 0 → Ψ (s c) = 0 := fun c hc => by
    have h := lensClass_meridian_mul F A (-1) 0 0 1
      (aeval (threaded A detForm (1, 0)) (Chebyshev.S F c))
    rw [← hΨ, ← hΨ, solidTorusClass_mul, meridian_smul_solidTorusClass_aeval_chebyshevS, map_smul,
      ← sub_eq_zero, ← sub_smul, smul_eq_zero, neg_sub_neg, sub_eq_zero] at h
    exact h.resolve_left fun h => hc (hA c h.symm)
  -- the form on the Laurent models
  let K : ℤ → ℤ → F := fun j k => if j = k then 1 else 0
  have hK : ∀ (x : ℤ × ℤ) (j k : ℤ), K (j + x.1) k * ((weight A x j : Fˣ) : F) =
      K j (k + (-1 * x.1 + 0 * x.2)) *
        ((weight A (-1 * x.1 + 0 * x.2, 0 * x.1 + 1 * x.2) k : Fˣ) : F) := fun x j k => by
    by_cases h : j + x.1 = k
    · subst h
      simp only [K, weight]
      rw [if_pos trivial, if_pos (by ring)]
      ring_nf
    · simp only [K]
      rw [if_neg h, if_neg fun h' => h (by linarith), zero_mul, zero_mul]
  obtain ⟨f, hf, -⟩ := existsUnique_lens_lift F A (-1) 0 0 1
    ((kernelPairing K).compl₁₂ (solidTorusToLaurent F A) (solidTorusToLaurent F A))
    fun m n x y => by
      have h := kernelFunctional_threaded F A K
        (fun x => (-1 * x.1 + 0 * x.2, 0 * x.1 + 1 * x.2)) (fun x => by ext <;> simp) hK (m, n) x y
      rwa [map_sub, sub_eq_zero] at h
  have h0 : s 0 = solidTorusClass F A 1 := by simp [s]
  have hne : Ψ (s 0) ≠ 0 := fun hz => by
    have h := hf (solidTorusClass F A 1) (s 0)
    rw [show LensSkein.mk F A (-1) 0 0 1 (solidTorusClass F A 1 ⊗ₜ[F] s 0) = Ψ (s 0) from rfl, hz,
      map_zero, h0, LinearMap.compl₁₂_apply, solidTorusToLaurent_class, LaurentModel.toLaurent_one,
      kernelPairing_anti] at h
    norm_num [K] at h
    exact h2 h.symm
  refine rank_eq_one (Ψ (s 0)) hne fun w => ?_
  obtain ⟨k, rfl⟩ := lensClass_surjective F A (-1) 0 0 1 w
  have hk : solidTorusClass F A k ∈ Submodule.span F (Set.range s) :=
    span_solidTorusClass_aeval_chebyshevS F A ▸ Submodule.mem_top
  rw [← hΨ, ← Submodule.mem_span_singleton]
  refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span F {Ψ (s 0)}).comap Ψ) hk
  rintro _ ⟨c, rfl⟩
  rcases eq_or_ne c 0 with rfl | hc
  · exact Submodule.mem_span_singleton_self _
  · exact Submodule.mem_comap.2 ((hs c hc).symm ▸ Submodule.zero_mem _)

/-- At `A = 1` the skein module of two solid tori with the same meridian has infinite dimension. -/
theorem aleph0_le_rank_lensSkein_sameMeridian_one (F : Type*) [Field F] :
    Cardinal.aleph0 ≤ Module.rank F (LensSkein F 1 (-1) 0 0 1) := by
  let s : ℕ → SolidTorusSkein F 1 := fun c =>
    solidTorusClass F 1 (aeval (threaded 1 detForm (1, 0)) (Chebyshev.S F c))
  let K : ℕ → ℤ → ℤ → F := fun c j k => if c < k - j ∧ Even (k - j - c) then -1 else 0
  have hK : ∀ (c : ℕ) (x : ℤ × ℤ) (j k : ℤ), K c (j + x.1) k * ((weight (1 : Fˣ) x j : Fˣ) : F) =
      K c j (k + (-1 * x.1 + 0 * x.2)) *
        ((weight (1 : Fˣ) (-1 * x.1 + 0 * x.2, 0 * x.1 + 1 * x.2) k : Fˣ) : F) := fun c x j k => by
    have : k - (j + x.1) = k + (-1 * x.1 + 0 * x.2) - j := by ring
    simp [K, weight, this]
  choose f hf _ using fun c => existsUnique_lens_lift F 1 (-1) 0 0 1
    ((kernelPairing (K c)).compl₁₂ (solidTorusToLaurent F 1) (solidTorusToLaurent F 1))
    fun m n x y => by
      have h := kernelFunctional_threaded F 1 (K c)
        (fun x => (-1 * x.1 + 0 * x.2, 0 * x.1 + 1 * x.2)) (fun x => by ext <;> simp) (hK c)
        (m, n) x y
      rwa [map_sub, sub_eq_zero] at h
  have hfs : ∀ c d : ℕ, f c (LensSkein.mk F 1 (-1) 0 0 1 (s 0 ⊗ₜ[F] s d)) =
      if c = d then 1 else 0 := fun c d => by
    rw [hf, LinearMap.compl₁₂_apply]
    simp only [s, solidTorusToLaurent_class, toLaurent_aeval_chebyshevS, kernelPairing_anti, K,
      Int.even_iff]
    split_ifs <;> first | omega | norm_num
  refine LinearIndependent.aleph0_le_rank (ι := ℕ)
    (v := fun d => LensSkein.mk F 1 (-1) 0 0 1 (s 0 ⊗ₜ[F] s d))
    (linearIndependent_iff'.2 fun S g hg c hc => ?_)
  simpa [map_sum, hfs, hc] using congrArg (f c) hg

end FurtherTheory.SkeinFloer
