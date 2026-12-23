/-
Sums of complexes of vector spaces as combinations with disjoint supports.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Sums of complexes as combinations with disjoint supports

Let complexes of vector spaces be embedded in a complex of combinations of elements of `D`, each of
them as the combinations of elements of a subset of `D`.  If the subsets are disjoint, then the sum
of the complexes is embedded as the combinations of elements of their union.

## Main results

* `FurtherProofs.BlobGluing.exists_sum_of_disjoint`
* `FurtherProofs.BlobGluing.sigmaDesc_range`
-/

open CategoryTheory Limits DirectSum

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {K : Type w} [Field K] {ι D : Type} {A : ι → ChainComplex (ModuleCat.{w} K) ℕ}
  [HasCoproduct A]

variable (A) in
/-- The elements of a sum of complexes as sums of elements. -/
def toSigma (q : ℕ) : (⨁ i, (A i).X q) →ₗ[K] (∐ A).X q :=
  open Classical in DirectSum.toModule K ι _ fun i => ((Sigma.ι A i).f q).hom

theorem toSigma_surjective (q : ℕ) : Function.Surjective (toSigma A q) := by
  classical
  have h : ModuleCat.ofHom (LinearMap.range (toSigma A q)).mkQ = 0 := by
    refine (isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{w} K) _ q)
      (coproductIsCoproduct A)).hom_ext fun ⟨i⟩ => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨DirectSum.lof K ι (fun i => (A i).X q) i x,
      DirectSum.toModule_lof ..⟩
  exact fun y => (Submodule.Quotient.mk_eq_zero _).1 congr($h y)

variable {T : ChainComplex (ModuleCat.{w} K) ℕ} (f : ∀ i, A i ⟶ T)
  {φ : ∀ q, T.X q →ₗ[K] (D →₀ K)} {P : ι → Set D}

open Classical in
theorem sigmaDesc_toSigma_lof {q : ℕ} (i : ι) (x : (A i).X q) :
    (Sigma.desc f).f q (toSigma A q (DirectSum.lof K ι (fun i => (A i).X q) i x)) =
      (f i).f q x := by
  rw [toSigma, DirectSum.toModule_lof]
  exact congr($(congrArg (HomologicalComplex.Hom.f · q) (Sigma.ι_desc f i)) x)

/-- The terms in `P i` come from the summand `i`. -/
theorem sigmaDesc_toSigma_apply (hP : ∀ i j d, d ∈ P i → d ∈ P j → i = j)
    (hrange : ∀ i q x d, φ q ((f i).f q x) d ≠ 0 → d ∈ P i) {q : ℕ} (x : ⨁ i, (A i).X q) {i : ι}
    {d : D} (hd : d ∈ P i) :
    φ q ((Sigma.desc f).f q (toSigma A q x)) d = φ q ((f i).f q (x i)) d := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, DirectSum.add_apply]
  | of j x =>
    refine congr(φ q $(sigmaDesc_toSigma_lof f j x) d).trans ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hj.symm, map_zero, map_zero, Finsupp.zero_apply]
      exact of_not_not fun h => hj (hP j i d (hrange j q x d h) hd)

/-- Each term comes from a summand. -/
theorem exists_mem_of_sigmaDesc_toSigma (hrange : ∀ i q x d, φ q ((f i).f q x) d ≠ 0 → d ∈ P i)
    {q : ℕ} (x : ⨁ i, (A i).X q) {d : D} (hd : φ q ((Sigma.desc f).f q (toSigma A q x)) d ≠ 0) :
    ∃ i, d ∈ P i := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp at hd
  | add x y hx hy =>
    by_contra! h
    refine hd ?_
    rw [map_add, map_add, map_add, Finsupp.add_apply, of_not_not fun h' => (hx h').elim h,
      of_not_not fun h' => (hy h').elim h, add_zero]
  | of j x =>
    exact ⟨j, hrange j q x d fun h => hd (congr(φ q $(sigmaDesc_toSigma_lof f j x) d).trans h)⟩

/-- A combination of elements of disjoint sets is a sum of combinations of elements of each set. -/
theorem exists_sum_of_disjoint (hφ : ∀ q, Function.Injective (φ q))
    (hP : ∀ i j d, d ∈ P i → d ∈ P j → i = j)
    (hfilter : ∀ q z i, (∀ d, φ q z d ≠ 0 → ∃ j, d ∈ P j) →
      ∃ z', ∀ d, (d ∈ P i → φ q z' d = φ q z d) ∧ (d ∉ P i → φ q z' d = 0)) {q : ℕ} {z : T.X q}
    (hz : ∀ d, φ q z d ≠ 0 → ∃ i, d ∈ P i) :
    ∃ (I : Finset ι) (y : ι → T.X q), (∀ i d, φ q (y i) d ≠ 0 → d ∈ P i) ∧ ∑ i ∈ I, y i = z := by
  classical
  choose y hy using fun i => hfilter q z i hz
  choose c hc using hz
  refine ⟨(φ q z).support.attach.image fun d : (φ q z).support =>
    c d (Finsupp.mem_support_iff.1 d.2), y, fun i d hd => not_imp_comm.1 (hy i d).2 hd,
      hφ q <| Finsupp.ext fun d => ?_⟩
  rw [map_sum, Finsupp.finsetSum_apply]
  by_cases hd : φ q z d = 0
  · rw [hd, Finset.sum_eq_zero fun i _ => ?_]
    by_cases hi : d ∈ P i
    · rw [(hy i d).1 hi, hd]
    · exact (hy i d).2 hi
  · rw [Finset.sum_eq_single (c d hd), (hy _ d).1 (hc d hd)]
    · exact fun i _ hi => (hy i d).2 fun h => hi (hP _ _ d h (hc d hd))
    · exact fun h => absurd (Finset.mem_image_of_mem (fun d : (φ q z).support =>
        c d (Finsupp.mem_support_iff.1 d.2))
          (Finset.mem_attach _ ⟨d, Finsupp.mem_support_iff.2 hd⟩)) h

/-- A sum of complexes of combinations of elements of disjoint sets is the complex of combinations
of elements of the union. -/
theorem sigmaDesc_range (hφ : ∀ q, Function.Injective (φ q))
    (hP : ∀ i j d, d ∈ P i → d ∈ P j → i = j) (hinj : ∀ i q, Function.Injective ((f i).f q))
    (hrange : ∀ i q z, z ∈ LinearMap.range ((f i).f q).hom ↔ ∀ d, φ q z d ≠ 0 → d ∈ P i)
    (hfilter : ∀ q z i, (∀ d, φ q z d ≠ 0 → ∃ j, d ∈ P j) →
      ∃ z', ∀ d, (d ∈ P i → φ q z' d = φ q z d) ∧ (d ∉ P i → φ q z' d = 0)) :
    (∀ q, Function.Injective ((Sigma.desc f).f q)) ∧
      ∀ q z, z ∈ LinearMap.range ((Sigma.desc f).f q).hom ↔ ∀ d, φ q z d ≠ 0 → ∃ i, d ∈ P i := by
  classical
  have hr (i q x d) (h : φ q ((f i).f q x) d ≠ 0) : d ∈ P i := (hrange i q _).1 ⟨x, rfl⟩ d h
  refine ⟨fun q => (injective_iff_map_eq_zero ((Sigma.desc f).f q).hom).2 fun y hy => ?_,
    fun q z => ⟨?_, fun hz => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := toSigma_surjective q y
    have hx (i) : (f i).f q (x i) = 0 := hφ q <| Finsupp.ext fun d => by
      rw [map_zero, Finsupp.zero_apply]
      by_cases hd : d ∈ P i
      · rw [← sigmaDesc_toSigma_apply f hP hr x hd]
        exact congr(φ q $hy d).trans (by simp)
      · exact of_not_not fun h => hd (hr i q _ d h)
    rw [show x = 0 from DFinsupp.ext fun i => hinj i q ((hx i).trans (map_zero _).symm), map_zero]
  · rintro ⟨y, rfl⟩ d hd
    obtain ⟨x, rfl⟩ := toSigma_surjective q y
    exact exists_mem_of_sigmaDesc_toSigma f hr x hd
  · obtain ⟨I, y, hy, rfl⟩ := exists_sum_of_disjoint hφ hP hfilter hz
    refine sum_mem fun i _ => ?_
    obtain ⟨x, hx⟩ := (hrange i q (y i)).2 (hy i)
    exact ⟨_, (sigmaDesc_toSigma_lof f i x).trans hx⟩

end FurtherProofs.BlobGluing
