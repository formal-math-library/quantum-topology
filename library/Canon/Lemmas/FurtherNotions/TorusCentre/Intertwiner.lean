/-
Representations of an order over a larger field.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Representations of an order over a larger field

Let the order `E` over `R` span the endomorphisms of a vector space `V` over `K`, and let it contain
the scalars that are integral over `R`.  If these act as scalars in a representation of `E` by
matrices over a field `L` that contains `K`, of the same dimension as `V`, then this representation
is `V` over `L`.

## Main results

* `FurtherNotions.TorusCentre.exists_intertwiner`: the representation of a matrix algebra is unique.
* `FurtherNotions.TorusCentre.exists_algHom_of_order`: representations of an order extend.
-/

open Matrix Module

namespace FurtherNotions.TorusCentre

/-- **The representation of a matrix algebra is unique**, also over a larger field. -/
theorem exists_intertwiner {K V L κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Field L] [Algebra K L] [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ = finrank K V) (T : End K V →ₐ[K] Matrix κ κ L) :
    ∃ J : V →ₗ[K] κ → L, Submodule.span L (Set.range J) = ⊤ ∧ ∀ g v, J (g v) = T g *ᵥ J v := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (by rw [hκ, finrank_zero_of_subsingleton])
    exact ⟨0, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have : Nonempty κ := Fintype.card_pos_iff.1 (hκ ▸ finrank_pos)
  let b := finBasis K V
  obtain ⟨i₀⟩ : Nonempty (Fin (finrank K V)) := b.index_nonempty
  -- a vector in the image of a projector of rank one
  obtain ⟨w, hw, hw'⟩ : ∃ w : κ → L, w ≠ 0 ∧ T ((b.coord i₀).smulRight (b i₀)) *ᵥ w = w := by
    set p := (b.coord i₀).smulRight (b i₀) with hp
    have hpp : p * p = p := by ext; simp [hp]
    by_contra! h
    have h0 : T p = 0 := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [zero_mulVec]
      by_contra h1
      exact h _ h1 (by rw [mulVec_mulVec, ← map_mul, hpp])
    have h1 : (1 : End K V) =
        ∑ i, (b.coord i₀).smulRight (b i) * p * (b.coord i).smulRight (b i₀) := by
      ext v
      nth_rw 1 [Module.End.one_apply, ← b.sum_repr v]
      simp [hp]
    have h2 := congrArg T h1
    rw [map_one, map_sum, Finset.sum_eq_zero fun i _ => by rw [map_mul, map_mul, h0, mul_zero,
      zero_mul]] at h2
    exact one_ne_zero h2
  let J : V →ₗ[K] κ → L :=
    { toFun v := T ((b.coord i₀).smulRight v) *ᵥ w
      map_add' v v' := by
        rw [← add_mulVec, ← map_add]
        congr 2
        ext; simp
      map_smul' a v := by
        rw [RingHom.id_apply, ← smul_mulVec, ← map_smul]
        congr 2
        ext; simp [smul_smul, mul_comm] }
  have hJ (g : End K V) (v : V) : J (g v) = T g *ᵥ J v := by
    change T _ *ᵥ w = T g *ᵥ T _ *ᵥ w
    rw [mulVec_mulVec, ← map_mul]
    congr 2
    ext; simp
  refine ⟨J, ?_, hJ⟩
  have hli : LinearIndependent L (J ∘ b) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (T ((b.coord i).smulRight (b i₀)) *ᵥ ·) hg
    have h2 (k) : T ((b.coord i).smulRight (b i₀)) *ᵥ J (b k) = if k = i then w else 0 := by
      rw [← hJ, LinearMap.smulRight_apply, b.coord_apply, b.repr_self, Finsupp.single_apply]
      split_ifs with h
      · rw [one_smul]
        exact hw'
      · rw [zero_smul, map_zero]
    simp only [Function.comp_apply, mulVec_sum, mulVec_smul, h2, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mulVec_zero] at h1
    exact (smul_eq_zero.1 h1).resolve_right hw
  refine top_unique ((hli.span_eq_top_of_card_eq_finrank' (by simp [hκ])).ge.trans
    (Submodule.span_mono ?_))
  rintro _ ⟨k, rfl⟩
  exact ⟨b k, rfl⟩

/-- A representation of an order extends to the algebra of endomorphisms, if the integral scalars in
the order act as scalars. -/
theorem exists_algHom_of_order {R K V L E κ : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [FaithfulSMul R K] [Algebra.IsAlgebraic R K] [AddCommGroup V] [Module K V]
    [Field L] [Algebra K L] [Fintype κ] [DecidableEq κ] [Ring E] [Algebra R E] {ρ : E →+* End K V}
    (hρ : Function.Injective ρ) (hsmul : ∀ (r : R) (e : E), ρ (r • e) = algebraMap R K r • ρ e)
    (hspan : ∀ g : End K V, ∃ r : R, r ≠ 0 ∧ ∃ e, ρ e = algebraMap R K r • g)
    (hint : ∀ u : K, IsIntegral R u → ∃ e, ρ e = u • 1) (T : E →+* Matrix κ κ L)
    (hT : ∀ (u : K) e, IsIntegral R u → ρ e = u • 1 → T e = algebraMap K L u • 1) :
    ∃ T' : End K V →ₐ[K] Matrix κ κ L, ∀ e, T' (ρ e) = T e := by
  have hK {r : R} (hr : r ≠ 0) : algebraMap R K r ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).2 hr
  have hL {r : R} (hr : r ≠ 0) : algebraMap K L (algebraMap R K r) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).2 (hK hr)
  have hTsmul (r : R) (e : E) : T (r • e) = algebraMap K L (algebraMap R K r) • T e := by
    rw [← one_mul e, ← smul_mul_assoc, map_mul, hT _ _ (isIntegral_algebraMap (x := r))
      (by rw [hsmul, map_one]), smul_mul_assoc, one_mul, one_mul]
  choose r hr e he using hspan
  let T' (g : End K V) : Matrix κ κ L := (algebraMap K L (algebraMap R K (r g)))⁻¹ • T (e g)
  have key {g : End K V} {s : R} (hs : s ≠ 0) {c : E} (hc : ρ c = algebraMap R K s • g) :
      algebraMap K L (algebraMap R K s) • T' g = T c := by
    have h1 : s • e g = r g • c := hρ (by rw [hsmul, hsmul, he, hc, smul_comm])
    have h2 := congrArg T h1
    rw [hTsmul, hTsmul] at h2
    rw [smul_comm, h2, inv_smul_smul₀ (hL (hr g))]
  have h1 (c : E) : T' (ρ c) = T c := by
    have h2 := key one_ne_zero (g := ρ c) (c := c) (by rw [map_one, one_smul])
    rwa [map_one, map_one, one_smul] at h2
  have hadd (g h : End K V) : T' (g + h) = T' g + T' h := by
    refine smul_right_injective _ (hL (mul_ne_zero (hr g) (hr h))) ?_
    change algebraMap K L _ • _ = algebraMap K L _ • _
    rw [key (mul_ne_zero (hr g) (hr h)) (c := r h • e g + r g • e h), map_add, hTsmul, hTsmul,
      ← key (hr g) (he g), ← key (hr h) (he h), smul_add, map_mul, map_mul, mul_smul, mul_smul,
      smul_comm (algebraMap K L (algebraMap R K (r h)))]
    rw [map_add, hsmul, hsmul, he, he, smul_add, map_mul, mul_smul, mul_smul,
      smul_comm (algebraMap R K (r h))]
  refine ⟨{ toFun := T', map_one' := ?_, map_mul' := fun g h => ?_, map_zero' := ?_,
            map_add' := hadd, commutes' := fun a => ?_ }, h1⟩
  · rw [← map_one ρ, h1, map_one]
  · refine smul_right_injective _ (hL (mul_ne_zero (hr g) (hr h))) ?_
    change algebraMap K L _ • _ = algebraMap K L _ • _
    rw [key (mul_ne_zero (hr g) (hr h)) (c := e g * e h), map_mul, ← key (hr g) (he g),
      ← key (hr h) (he h), smul_mul_smul_comm, map_mul, map_mul]
    rw [map_mul, he, he, smul_mul_smul_comm, map_mul]
  · rw [← map_zero ρ, h1, map_zero]
  · obtain ⟨s, hs, hsa⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) a).exists_integral_multiple
    obtain ⟨c, hc⟩ := hint _ hsa
    refine smul_right_injective _ (hL hs) ?_
    change algebraMap K L _ • _ = algebraMap K L _ • _
    rw [key hs (c := c), hT _ _ hsa hc, Algebra.algebraMap_eq_smul_one a,
      ← algebraMap_smul L a (1 : Matrix κ κ L), smul_smul, ← map_mul, ← Algebra.smul_def]
    rw [hc, Algebra.algebraMap_eq_smul_one a, smul_smul, Algebra.smul_def s a]

end FurtherNotions.TorusCentre
