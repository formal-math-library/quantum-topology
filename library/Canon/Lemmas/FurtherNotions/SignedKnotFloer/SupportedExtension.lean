/-
Lemmas only: homology of supported vectors with coefficients in an algebra.
-/
import Canon.Lemmas.Grid.TileSurface.SupportedHomology
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.FreeComplexExtension

/-!
# Supported homology over another ring

Let a differential on a free module over a principal ideal domain keep finite sets `T m` of basis
elements, lowering the degree `m` by `e`.  Its entries, read in an algebra, give a differential over
the algebra.  Two such complexes with isomorphic homology in every degree have isomorphic homology
in every degree over the algebra.

## Main results

* `FurtherNotions.SignedKnotFloer.nonempty_supportedHomology_linearEquiv`: over an algebra.
-/

open Function Grid Finsupp

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {ι k α β : Type*} [AddCommGroup ι] [CommRing k] {e : ι}

/-- The vectors supported in a finite set are a free module of finite rank. -/
theorem free_and_finite_supported {s : Set α} (hs : s.Finite) :
    Module.Free k ↥(supported k k s) ∧ Module.Finite k ↥(supported k k s) := by
  have := hs.to_subtype
  exact ⟨Module.Free.of_equiv (supportedEquivFinsupp s).symm,
    Module.Finite.equiv (supportedEquivFinsupp s).symm⟩

variable (R : Type*) [CommRing R] [Algebra k R]

/-- The coefficients of the vectors supported in a set, read in an algebra. -/
def supportedMap (s : Set α) : ↥(supported k k s) →ₗ[k] ↥(supported R R s) :=
  LinearMap.codRestrict ((supported R R s).restrictScalars k)
    (mapRange.linearMap (Algebra.linearMap k R) ∘ₗ (supported k k s).subtype) fun v x hx =>
      v.2 (mem_support_iff.2 fun h => mem_support_iff.1 hx (by
        change Algebra.linearMap k R ((v : α →₀ k) x) = 0
        rw [h, map_zero]))

theorem supportedMap_apply (s : Set α) (v : ↥(supported k k s)) (x : α) :
    (supportedMap R s v : α →₀ R) x = algebraMap k R ((v : α →₀ k) x) := rfl

/-- The supported vectors over the algebra are those below with extended coefficients. -/
theorem isBaseChange_supportedMap (s : Set α) : IsBaseChange R (supportedMap (k := k) R s) := by
  refine (IsBaseChange.iff_of_equiv_comm (supportedEquivFinsupp s) (supportedEquivFinsupp s)
    (f' := mapRange.linearMap (Algebra.linearMap k R)) ?_).2
    ((IsBaseChange.linearMap k R).finsuppPow ↥s)
  ext v x
  rfl

variable {R} {d : (α →₀ k) →ₗ[k] (α →₀ k)} {δ : (α →₀ R) →ₗ[R] (α →₀ R)} {T : ι → Set α}

/-- The differential over the algebra of a vector from below. -/
theorem apply_mapRange (hδ : ∀ x y, δ (single x 1) y = algebraMap k R (d (single x 1) y))
    (v : α →₀ k) : δ (mapRange.linearMap (Algebra.linearMap k R) v) =
      mapRange.linearMap (Algebra.linearMap k R) (d v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single x a =>
    have h₁ : mapRange.linearMap (Algebra.linearMap k R) (single x a) =
        algebraMap k R a • single x (1 : R) := by
      rw [smul_single, smul_eq_mul, mul_one]
      exact mapRange_single (hf := map_zero _)
    have h₂ : single x a = a • single x (1 : k) := by simp
    rw [h₁, map_smul, h₂, map_smul, map_smul]
    ext y
    simp [hδ, Algebra.smul_def]

/-- A submodule over the algebra with the basis elements of a set has the vectors on it. -/
theorem mem_of_mem_supported {s : Set α} {p : Submodule R (α →₀ R)} (hp : ∀ x ∈ s, single x 1 ∈ p)
    {v : α →₀ R} (hv : v ∈ supported R R s) : v ∈ p := by
  rw [supported_eq_span_single] at hv
  refine Submodule.span_le.2 ?_ hv
  rintro _ ⟨x, hx, rfl⟩
  exact hp x hx

/-- A complex on sets of basis elements, read in an algebra. -/
def supportedExtension (hd : IsComplex d (fun m => supported k k (T m)) e)
    (hδ : ∀ x y, δ (single x 1) y = algebraMap k R (d (single x 1) y)) :
    Extension d (fun m => supported k k (T m)) δ (fun m => supported R R (T m)) e where
  isComplex := {
    map_mem m m' hm v hv := mem_of_mem_supported (p := (supported R R (T m')).comap δ)
      (fun x hx y hy => by
        refine hd.map_mem m m' hm _ (single_mem_supported k 1 hx) (mem_support_iff.2 fun h => ?_)
        exact mem_support_iff.1 hy (by rw [hδ, h, map_zero])) hv
    sq m v hv := mem_of_mem_supported (p := LinearMap.ker (δ ∘ₗ δ)) (fun x hx => by
      have h := apply_mapRange hδ (single x 1)
      have h₁ : mapRange.linearMap (Algebra.linearMap k R) (single x (1 : k)) = single x 1 := by
        simp
      rw [h₁] at h
      rw [LinearMap.mem_ker, LinearMap.comp_apply, h, apply_mapRange hδ,
        hd.sq m _ (single_mem_supported k 1 hx), map_zero]) hv }
  toMap m := supportedMap R (T m)
  isBaseChange m := isBaseChange_supportedMap R (T m)
  comm m m' hm v u hu := by
    have h := apply_mapRange hδ (v : α →₀ k)
    rw [← hu] at h
    exact h.symm

/-- **Isomorphic homology over a principal ideal domain is isomorphic over every algebra**, for
differentials with the same entries on finite sets of basis elements. -/
theorem nonempty_supportedHomology_linearEquiv [IsDomain k] [IsPrincipalIdealRing k]
    {d' : (β →₀ k) →ₗ[k] (β →₀ k)} {δ' : (β →₀ R) →ₗ[R] (β →₀ R)} {T' : ι → Set β}
    (hT : ∀ m, (T m).Finite) (hT' : ∀ m, (T' m).Finite)
    (hd : IsComplex d (fun m => supported k k (T m)) e)
    (hd' : IsComplex d' (fun m => supported k k (T' m)) e)
    (hδ : ∀ x y, δ (single x 1) y = algebraMap k R (d (single x 1) y))
    (hδ' : ∀ x y, δ' (single x 1) y = algebraMap k R (d' (single x 1) y))
    (h : ∀ m, Nonempty (supportedHomology d (T m) (T (m + e)) ≃ₗ[k]
      supportedHomology d' (T' m) (T' (m + e)))) (m : ι) :
    Nonempty (supportedHomology δ (T m) (T (m + e)) ≃ₗ[R]
      supportedHomology δ' (T' m) (T' (m + e))) :=
  (((nonempty_equivalence hd hd' (fun m => free_and_finite_supported (hT m))
    (fun m => free_and_finite_supported (hT' m)) h).some.extend hd hd' (supportedExtension hd hδ)
      (supportedExtension hd' hδ')).nonempty_linearEquiv m)

end FurtherNotions.SignedKnotFloer

end
