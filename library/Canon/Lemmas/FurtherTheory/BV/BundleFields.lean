/-
Graded vector bundles as bundles of fields.
-/
import Canon.FieldTheory.BV.Fields
import Canon.Lemmas.FurtherTheory.BV.BundleTransfer
import Mathlib.Data.Matrix.Block

/-!
# Graded bundles as bundles of fields

Every graded smooth vector bundle with finitely many degrees on a σ-compact manifold is a bundle of
fields, and two bundles of fields that realise the same graded bundle differ by a smooth matrix
field that keeps the degree, with an inverse of the same kind on the fibres.

## Main results

* `FurtherTheory.exists_fieldBundle`: the realisation.
* `FurtherTheory.IsRealisation.exists_comparison`: two realisations are compared.
-/

open Set Bundle Module
open scoped Manifold ContDiff Topology Matrix
open BVTheory

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {ι : Type*} (δ : ι → ℤ) {F : ι → Type*} [∀ d, NormedAddCommGroup (F d)]
  [∀ d, NormedSpace ℝ (F d)] {V : ι → M → Type*} [∀ d, TopologicalSpace (TotalSpace (F d) (V d))]
  [∀ d x, AddCommGroup (V d x)] [∀ d x, Module ℝ (V d x)] [∀ d x, TopologicalSpace (V d x)]
  [∀ d, FiberBundle (F d) (V d)]

variable (F) in
/-- `Φ` realises the graded bundle with parts `V d` in degrees `δ d` as the bundle of fields `E`:
it maps each part smoothly and isomorphically onto the part of that degree of the fibres, and
there are no other degrees. -/
structure IsRealisation (E : FieldBundle n M) (Φ : ∀ d x, V d x →ₗ[ℝ] Fin E.size → ℝ) : Prop where
  /-- It is smooth. -/
  smooth : ∀ d, IsSmoothFibreMap (F := F d) n (Φ d)
  /-- It is injective. -/
  injective : ∀ d x, Function.Injective (Φ d x)
  /-- Its image is the part of degree `δ d` of the fibre. -/
  mem_range_iff : ∀ d x w, w ∈ Set.range (Φ d x) ↔
    E.proj x *ᵥ w = w ∧ ∀ a, E.degree a ≠ δ d → w a = 0
  /-- Every degree of the ambient bundle is one of the given ones. -/
  exists_degree : ∀ a, ∃ d, E.degree a = δ d

variable [Fintype ι] [∀ d, VectorBundle ℝ (F d) (V d)] [∀ d, FiniteDimensional ℝ (F d)]
  [∀ d, ContMDiffVectorBundle ∞ (F d) (V d) (𝓡 n)] [IsManifold (𝓡 n) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {δ}

variable (F V) in
/-- **Every graded bundle is a bundle of fields.** -/
theorem exists_fieldBundle (hδ : Function.Injective δ) :
    ∃ (E : FieldBundle n M) (Φ : ∀ d x, V d x →ₗ[ℝ] Fin E.size → ℝ),
      IsRealisation δ F E Φ := by
  classical
  choose N Ψ hΨ hinj using fun d => exists_fibrewiseInjective n (F d) (V d)
  choose T hT h₁ h₂ h₃ using fun d => exists_transfer (hΨ d) (hinj d) (hΨ d)
  have hsymm : ∀ d x, (T d x)ᵀ = T d x := fun d x =>
    transpose_eq_self_of_transfer (mem_baseSet_trivializationAt (F d) (V d) x) (hinj d x)
      (h₁ d x) (h₂ d x)
  have hidem : ∀ d x, T d x * T d x = T d x := fun d x => Matrix.ext_of_mulVec_single fun i => by
    obtain ⟨v, hv⟩ := h₃ d x (Pi.single i 1)
    rw [← Matrix.mulVec_mulVec, hv, h₁]
  let e := Fintype.equivFin (Σ d, Fin (N d))
  let E : FieldBundle n M :=
    { size := Fintype.card (Σ d, Fin (N d))
      degree := fun a => δ (e.symm a).1
      proj := fun x => (Matrix.blockDiagonal' fun d => T d x).submatrix e.symm e.symm
      contMDiff_proj := fun a b => by
        simp only [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
        generalize e.symm a = p
        generalize e.symm b = q
        obtain ⟨d, i⟩ := p
        obtain ⟨d', j⟩ := q
        by_cases h : d = d'
        · subst h
          simpa using hT d i j
        · simpa [h] using contMDiff_const
      proj_mul_proj := fun x => by
        rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal'_mul]
        simp only [hidem]
      proj_transpose := fun x => by
        rw [Matrix.transpose_submatrix, Matrix.blockDiagonal'_transpose]
        simp only [hsymm]
      proj_eq_zero := fun x a b h => by
        simp only [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
        exact dif_neg fun h' => h (congrArg δ h') }
  have hproj : ∀ x (w : Fin E.size → ℝ) d i,
      (E.proj x *ᵥ w) (e ⟨d, i⟩) = (T d x *ᵥ fun j => w (e ⟨d, j⟩)) i := fun x w d i => by
    simp only [Matrix.mulVec, dotProduct]
    rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single d]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [E, Matrix.blockDiagonal'_apply]
    · intro d' _ hd
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [E, Matrix.blockDiagonal'_apply, Ne.symm hd]
    · simp
  let Φ : ∀ d x, V d x →ₗ[ℝ] Fin E.size → ℝ := fun d x => LinearMap.pi fun a =>
    if h : (e.symm a).1 = d then LinearMap.proj (h ▸ (e.symm a).2) ∘ₗ Ψ d x else 0
  have hΦ : ∀ d x v d' i, Φ d x v (e ⟨d', i⟩) =
      if h : d' = d then Ψ d x v (h ▸ i) else 0 := fun d x v d' i => by
    simp only [Φ, LinearMap.pi_apply]
    rw [Equiv.symm_apply_apply]
    split_ifs <;> rfl
  refine ⟨E, Φ, fun d => contMDiff_pi_space.2 fun a => ?_, fun d x v v' h => hinj d x ?_,
    fun d x w => ⟨?_, ?_⟩, fun a => ⟨_, rfl⟩⟩
  · obtain ⟨⟨d', i⟩, rfl⟩ := e.surjective a
    simp only [hΦ]
    by_cases h : d' = d
    · subst h
      simpa using contMDiff_pi_space.1 (hΨ d') i
    · simpa [h] using contMDiff_const
  · funext i
    simpa [hΦ] using congrFun h (e ⟨d, i⟩)
  · rintro ⟨v, rfl⟩
    refine ⟨funext fun a => ?_, fun a ha => ?_⟩
    · obtain ⟨⟨d', i⟩, rfl⟩ := e.surjective a
      rw [hproj, hΦ]
      by_cases h : d' = d
      · subst h
        simpa [hΦ] using congrFun (h₁ d' x v) i
      · simp [hΦ, h, Matrix.mulVec, dotProduct]
    · obtain ⟨⟨d', i⟩, rfl⟩ := e.surjective a
      rw [hΦ, dif_neg fun h : d' = d => ha (by simp [E, h])]
  · rintro ⟨hw, hs⟩
    obtain ⟨v, hv⟩ := h₃ d x fun j => w (e ⟨d, j⟩)
    refine ⟨v, funext fun a => ?_⟩
    obtain ⟨⟨d', i⟩, rfl⟩ := e.surjective a
    by_cases h : d' = d
    · subst h
      rw [hΦ, dif_pos rfl, ← hv, ← hproj, hw]
    · rw [hΦ, dif_neg h, hs _ fun h' => h (hδ (by simpa [E] using h'))]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- **The choice of the embedding is harmless.**  Two realisations of one graded bundle differ by
smooth matrix fields of degree zero, inverse to each other on the fibres and zero on their
orthogonal complements. -/
theorem IsRealisation.exists_comparison {E E' : FieldBundle n M}
    {Φ : ∀ d x, V d x →ₗ[ℝ] Fin E.size → ℝ} {Φ' : ∀ d x, V d x →ₗ[ℝ] Fin E'.size → ℝ}
    (h : IsRealisation δ F E Φ) (h' : IsRealisation δ F E' Φ')
    (hδ : Function.Injective δ) :
    ∃ T : M → Matrix (Fin E'.size) (Fin E.size) ℝ,
      (∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => T x a b) ∧
      (∀ d x v, T x *ᵥ Φ d x v = Φ' d x v) ∧ (∀ x, T x * E.proj x = T x) ∧
      (∀ x, E'.proj x * T x = T x) ∧ ∀ x a b, E'.degree a ≠ E.degree b → T x a b = 0 := by
  classical
  choose T hT h₁ h₂ h₃ using fun d => exists_transfer (h.smooth d) (h.injective d) (h'.smooth d)
  have hfib : ∀ d x v, E.proj x *ᵥ Φ d x v = Φ d x v := fun d x v =>
    ((h.mem_range_iff d x _).1 ⟨v, rfl⟩).1
  have hsupp : ∀ d x v a, E.degree a ≠ δ d → Φ d x v a = 0 := fun d x v =>
    ((h.mem_range_iff d x _).1 ⟨v, rfl⟩).2
  refine ⟨fun x => ∑ d, T d x, fun a b => ?_, fun d x v => ?_, fun x => ?_, fun x => ?_,
    fun x a b hab => ?_⟩
  · simp only [Matrix.sum_apply]
    exact contMDiff_finsetSum fun d _ => hT d a b
  · rw [Matrix.sum_mulVec, Finset.sum_eq_single d (fun d' _ hd => h₂ d' x _ fun v' =>
      Finset.sum_eq_zero fun a _ => ?_) (by simp), h₁]
    by_cases ha : E.degree a = δ d
    · rw [hsupp d' x v' a (ha ▸ fun e => hd (hδ e.symm)), zero_mul]
    · rw [hsupp d x v a ha, mul_zero]
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← sub_eq_zero, ← Matrix.mulVec_sub]
    refine h₂ d x _ fun v => ?_
    rw [dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, E.proj_transpose,
      hfib, sub_self]
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.sum_mulVec, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    obtain ⟨v, hv⟩ := h₃ d x (Pi.single i 1)
    rw [hv, ((h'.mem_range_iff d x _).1 ⟨v, rfl⟩).1]
  · show (∑ d, T d x) a b = 0
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : T d x a b = (T d x *ᵥ Pi.single b 1) a := by simp
    by_cases hb : E.degree b = δ d
    · obtain ⟨v, hv⟩ := h₃ d x (Pi.single b 1)
      rw [e, hv, ((h'.mem_range_iff d x _).1 ⟨v, rfl⟩).2 a (hb ▸ hab)]
    · rw [e, h₂ d x _ fun v => by simp [hsupp d x v b hb]]
      rfl

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [∀ d, VectorBundle ℝ (F d) (V d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, ContMDiffVectorBundle ∞ (F d) (V d) (𝓡 n)] in
/-- Comparisons there and back compose to the projector. -/
theorem IsRealisation.mul_eq_proj {E E' : FieldBundle n M}
    {Φ : ∀ d x, V d x →ₗ[ℝ] Fin E.size → ℝ} {Φ' : ∀ d x, V d x →ₗ[ℝ] Fin E'.size → ℝ}
    (h : IsRealisation δ F E Φ) (hδ : Function.Injective δ) {x : M}
    {T : Matrix (Fin E'.size) (Fin E.size) ℝ} {S : Matrix (Fin E.size) (Fin E'.size) ℝ}
    (hT : ∀ d v, T *ᵥ Φ d x v = Φ' d x v) (hS : ∀ d v, S *ᵥ Φ' d x v = Φ d x v)
    (hTP : T * E.proj x = T) : S * T = E.proj x := by
  classical
  refine Matrix.ext_of_mulVec_single fun i => ?_
  set w := E.proj x *ᵥ Pi.single i 1
  have hw : E.proj x *ᵥ w = w := by rw [Matrix.mulVec_mulVec, E.proj_mul_proj]
  set part : ι → Fin E.size → ℝ := fun d a => if E.degree a = δ d then w a else 0
  have hpart : ∀ d, ∃ v, Φ d x v = part d := fun d => (h.mem_range_iff d x _).2
    ⟨funext fun a => by
      simp only [Matrix.mulVec, dotProduct, part]
      by_cases ha : E.degree a = δ d
      · rw [if_pos ha]
        conv_rhs => rw [← hw]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : E.degree b = δ d
        · simp [hb]
        · simp [E.proj_eq_zero x a b (ha ▸ Ne.symm hb)]
      · rw [if_neg ha]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : E.degree b = δ d
        · simp [E.proj_eq_zero x a b (hb ▸ ha)]
        · simp [hb],
      fun a ha => if_neg ha⟩
  have hsum : ∑ d, part d = w := funext fun a => by
    obtain ⟨d, hd⟩ := h.exists_degree a
    rw [Finset.sum_apply, Finset.sum_eq_single d (fun d' _ hd' =>
      if_neg fun e => hd' (hδ (e.symm.trans hd))) (by simp)]
    exact if_pos hd
  calc (S * T) *ᵥ Pi.single i 1 = (S * T) *ᵥ w := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hTP]
    _ = w := by
      rw [← hsum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      obtain ⟨v, hv⟩ := hpart d
      rw [← hv, ← Matrix.mulVec_mulVec, hT, hS]

end FurtherTheory
