/-
Classes of homogeneous cycles of a matrix and of its transpose.
-/
import Canon.Lemmas.Homology.HomogeneousClasses
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Homogeneous classes under transposition

The vectors orthogonal to the kernel of a square matrix are the range of its transpose, so the
classes of cycles of a matrix in one degree pair without kernel with those of its transpose in
the same degree, and both have one dimension.  For a degree that is defined on some of the
generators only, the classes of the cycles in the defined degrees decompose the homology as soon
as there are none among the other generators.

## Main results

* `Cancellation.mem_range_transpose_of_forall_dotProduct_eq_zero`: the orthogonal of the kernel.
* `Cancellation.finrank_classesIn_transpose`: one dimension.
* `Cancellation.finrank_classesIn_zero`: the classes of a zero differential.
* `Cancellation.isInternal_classesIn_some`: the decomposition by the defined degrees.
-/

open LinearMap Module

namespace Cancellation

variable {K : Type*} [Field K] {G ι : Type*} [Fintype G]

/-- A vector orthogonal to the kernel of a matrix is in the range of the transpose. -/
theorem mem_range_transpose_of_forall_dotProduct_eq_zero (N : Matrix G G K) {c : G → K}
    (h : ∀ u, N.mulVec u = 0 → dotProduct c u = 0) : c ∈ range N.transpose.mulVecLin := by
  classical
  by_contra hmem
  obtain ⟨f, hf, hbot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
  have hker : ∀ v, f (N.transpose.mulVec v) = 0 := fun v => by
    have := Submodule.mem_map_of_mem (f := f)
      (LinearMap.mem_range_self N.transpose.mulVecLin v)
    rwa [hbot, Submodule.mem_bot] at this
  let u : G → K := fun i => f (Pi.single i 1)
  have hfu : ∀ v, f v = dotProduct v u := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, u]
  refine hf ((hfu c).trans (h u (funext fun i => ?_)))
  have := hker (Pi.single i 1)
  rw [hfu, Matrix.mulVec_single_one] at this
  simpa [Matrix.mulVec, dotProduct] using this

variable [DecidableEq ι] {deg : G → ι} {σ τ : ι → ι}

/-- The classes of a matrix in one degree are at most as many as those of the transpose. -/
theorem finrank_classesIn_le_transpose (N : Matrix G G K) (hσ : Function.Injective σ)
    (hN : ∀ γ x, SupportedIn deg γ x → SupportedIn deg (σ γ) (N.mulVecLin x)) (γ : ι) :
    finrank K (classesIn N.transpose.mulVecLin deg γ) ≤
      finrank K (classesIn N.mulVecLin deg γ) := by
  classical
  -- the pairing of cycles of the transpose with classes
  let P : ker N.transpose.mulVecLin →ₗ[K]
      Module.Dual K (ker N.mulVecLin ⧸ (range N.mulVecLin).submoduleOf (ker N.mulVecLin)) :=
    { toFun := fun c => Submodule.liftQ _
        { toFun := fun u : ker N.mulVecLin => dotProduct (c : G → K) u
          map_add' := fun u v => dotProduct_add _ _ _
          map_smul' := fun a u => dotProduct_smul _ _ _ } (by
        rintro u ⟨b, hb⟩
        show dotProduct (c : G → K) (u : G → K) = 0
        rw [show (u : G → K) = N.mulVec b from hb.symm, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose,
          show N.transpose.mulVec (c : G → K) = 0 from c.2, zero_dotProduct])
      map_add' := fun c c' => Submodule.linearMap_qext _ (LinearMap.ext fun u => by
        simp [add_dotProduct])
      map_smul' := fun a c => Submodule.linearMap_qext _ (LinearMap.ext fun u => by
        simp [smul_dotProduct]) }
  have hP : (range N.transpose.mulVecLin).submoduleOf (ker N.transpose.mulVecLin) ≤ ker P := by
    rintro c ⟨b, hb⟩
    refine Submodule.linearMap_qext _ (LinearMap.ext fun u => ?_)
    show dotProduct (c : G → K) (u : G → K) = 0
    rw [show (c : G → K) = N.transpose.mulVec b from hb.symm, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, show N.mulVec (u : G → K) = 0 from u.2, dotProduct_zero]
  let Ψ : classesIn N.transpose.mulVecLin deg γ →ₗ[K]
      Module.Dual K (classesIn N.mulVecLin deg γ) :=
    ((classesIn N.mulVecLin deg γ).subtype.dualMap ∘ₗ Submodule.liftQ _ P hP) ∘ₗ
      (classesIn N.transpose.mulVecLin deg γ).subtype
  have hΨ : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ h0
    obtain ⟨c, hc, rfl⟩ := mem_classesIn_iff.1 hx
    refine Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    refine mem_range_transpose_of_forall_dotProduct_eq_zero N fun u hu => ?_
    -- only the part of the cycle in the degree of the vector counts
    have hcut : N.mulVecLin (restrictTo deg γ u) = 0 := by
      rw [← restrictTo_comp_of_mapsTo hσ hN, show N.mulVecLin u = 0 from hu, map_zero]
    have h1 : dotProduct (c : G → K) (restrictTo deg γ u) = 0 :=
      LinearMap.congr_fun h0 ⟨Submodule.Quotient.mk ⟨_, hcut⟩,
        mem_classesIn_iff.2 ⟨_, supportedIn_restrictTo deg γ u, rfl⟩⟩
    rw [← h1]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : (c : G → K) g = 0
    · simp [hg]
    · simp [restrictTo_apply, hc g hg]
  have h1 := LinearMap.finrank_le_finrank_of_injective hΨ
  rwa [Subspace.dual_finrank_eq] at h1

/-- **The classes of a matrix and of its transpose in one degree have one dimension.** -/
theorem finrank_classesIn_transpose (N : Matrix G G K) (hσ : Function.Injective σ)
    (hN : ∀ γ x, SupportedIn deg γ x → SupportedIn deg (σ γ) (N.mulVecLin x))
    (hτ : Function.Injective τ)
    (hN' : ∀ γ x, SupportedIn deg γ x → SupportedIn deg (τ γ) (N.transpose.mulVecLin x)) (γ : ι) :
    finrank K (classesIn N.transpose.mulVecLin deg γ) =
      finrank K (classesIn N.mulVecLin deg γ) := by
  refine le_antisymm (finrank_classesIn_le_transpose N hσ hN γ) ?_
  have := finrank_classesIn_le_transpose N.transpose hτ hN' γ
  rwa [Matrix.transpose_transpose] at this

/-- Without differential the classes in one degree are the functions on its generators. -/
theorem finrank_classesIn_zero (deg : G → ι) (γ : ι) :
    finrank K (classesIn (0 : (G → K) →ₗ[K] (G → K)) deg γ) =
      (Finset.univ.filter fun g => deg g = γ).card := by
  classical
  have hbot : (range (0 : (G → K) →ₗ[K] (G → K))).submoduleOf
      (ker (0 : (G → K) →ₗ[K] (G → K))) = ⊥ := by
    simp [Submodule.submoduleOf]
  let I : ({g // deg g = γ} → K) →ₗ[K] (G → K) := Function.ExtendByZero.linearMap K Subtype.val
  have hI : ∀ v g, I v g = if h : deg g = γ then v ⟨g, h⟩ else 0 := fun v g => by
    show Function.extend Subtype.val v 0 g = _
    split_ifs with h
    · exact Subtype.val_injective.extend_apply v 0 ⟨g, h⟩
    · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => h (ha ▸ a.2)
  let J : ({g // deg g = γ} → K) →ₗ[K]
      classesIn (0 : (G → K) →ₗ[K] (G → K)) deg γ :=
    LinearMap.codRestrict _ (Submodule.mkQ _ ∘ₗ I.codRestrict _ fun v => by simp) fun v =>
      mem_classesIn_iff.2 ⟨⟨I v, by simp⟩, fun g hg => by
        by_contra hne
        exact hg ((hI v g).trans (dif_neg hne)), rfl⟩
  have hJ : Function.Bijective J := by
    refine ⟨(injective_iff_map_eq_zero J).2 fun v hv => ?_, fun x => ?_⟩
    · have h0 := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val hv)
      rw [hbot, Submodule.mem_bot] at h0
      funext g
      have := congrFun (congrArg Subtype.val h0) g.1
      rw [show ((I.codRestrict (ker (0 : (G → K) →ₗ[K] (G → K))) _ v : _) : G → K) = I v from rfl,
        hI, dif_pos g.2] at this
      simpa using this
    · obtain ⟨z, hz, hzx⟩ := mem_classesIn_iff.1 x.2
      refine ⟨fun g => (z : G → K) g.1, Subtype.ext (Eq.trans ?_ hzx)⟩
      refine congrArg _ (Subtype.ext (funext fun g => ?_))
      show I _ g = _
      rw [hI]
      split_ifs with h
      · rfl
      · by_contra hne
        exact h (hz g (Ne.symm hne))
  rw [← (LinearEquiv.ofBijective J hJ).finrank_eq, Module.finrank_pi, Fintype.card_subtype]

/-- The decomposition of the homology by the defined degrees. -/
theorem isInternal_classesIn_some {G κ : Type*} [Fintype G] [DecidableEq κ]
    {d : (G → K) →ₗ[K] (G → K)} {deg : G → Option κ} {σ : Option κ → Option κ}
    (hσ : Function.Injective σ)
    (hd : ∀ γ x, SupportedIn deg γ x → SupportedIn deg (σ γ) (d x))
    (hnone : classesIn d deg none = ⊥) :
    DirectSum.IsInternal fun j => classesIn d deg (some j) := by
  have h := isInternal_classesIn hσ hd
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (h.submodule_iSupIndep.comp (Option.some_injective κ)) ?_
  have htop := h.submodule_iSup_eq_top
  rwa [iSup_option, hnone, bot_sup_eq] at htop

end Cancellation
