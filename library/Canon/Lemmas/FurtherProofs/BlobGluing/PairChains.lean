/-
Tensor products of complexes of vector spaces as combinations of pairs.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Pairing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Tensor products of complexes as combinations of pairs

Let two complexes of vector spaces be embedded in free modules on sets `D₁` and `D₂`.  Then their
tensor product embeds in the free module on the pairs, and its image consists of the combinations
whose slices in both directions lie in the given complexes.

## Main definitions

* `FurtherProofs.BlobGluing.pairsMap`: the embedding.

## Main results

* `FurtherProofs.BlobGluing.pairsMap_injective`
* `FurtherProofs.BlobGluing.exists_pairsMap_eq`
-/

open CategoryTheory MonoidalCategory FieldTheoryResults.BlobAction
open scoped TensorProduct

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

open Finsupp

variable {K : Type w} [Field K] {A Y : ChainComplex (ModuleCat.{w} K) ℕ} {D₁ D₂ : Type}

section

variable (φ : ∀ p, A.X p →ₗ[K] (D₁ →₀ K)) (ψ : ∀ q, Y.X q →ₗ[K] (D₂ →₀ K))

/-- The elements of a tensor product of complexes as combinations of pairs. -/
def pairsMap (n : ℕ) : (A ⊗ Y).X n →ₗ[K] (D₁ × D₂ →₀ K) :=
  (HomologicalComplex.mapBifunctorDesc (A := ModuleCat.of K (D₁ × D₂ →₀ K)) fun p q _ =>
    ModuleCat.ofHom ((finsuppTensorFinsupp' K D₁ D₂).toLinearMap ∘ₗ
      TensorProduct.map (φ p) (ψ q))).hom

theorem pairsMap_pairing {p q n : ℕ} (h : p + q = n) (x : A.X p) (y : Y.X q) :
    pairsMap φ ψ n (pairing (𝟙 (A ⊗ Y)) h x y) =
      finsuppTensorFinsupp' K D₁ D₂ (φ p x ⊗ₜ ψ q y) :=
  congr(ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorDesc (K₁ := A) (K₂ := Y)
    (F := curriedTensor (ModuleCat.{w} K)) (c := ComplexShape.down ℕ)
    (A := ModuleCat.of K (D₁ × D₂ →₀ K)) (fun p q _ =>
      ModuleCat.ofHom ((finsuppTensorFinsupp' K D₁ D₂).toLinearMap ∘ₗ
        TensorProduct.map (φ p) (ψ q))) _ _ h) (x ⊗ₜ[K] y))

end

section

variable {φ : ∀ p, A.X p →ₗ[K] (D₁ →₀ K)} {ψ : ∀ q, Y.X q →ₗ[K] (D₂ →₀ K)} {deg₁ : D₁ → ℕ}
  {deg₂ : D₂ → ℕ} (hφ : ∀ p, Function.Injective (φ p)) (hψ : ∀ q, Function.Injective (ψ q))
  (hdeg₁ : ∀ p x a, φ p x a ≠ 0 → deg₁ a = p) (hdeg₂ : ∀ q y b, ψ q y b ≠ 0 → deg₂ b = q)

include hφ in
theorem exists_retractions : ∃ ρ : ∀ p, (D₁ →₀ K) →ₗ[K] A.X p, ∀ p x, ρ p (φ p x) = x := by
  choose ρ hρ using fun p =>
    LinearMap.exists_leftInverse_of_injective (φ p) (LinearMap.ker_eq_bot.2 (hφ p))
  exact ⟨ρ, fun p x => congr($(hρ p) x)⟩

/-- A linear map of combinations of pairs, given by linear maps in both entries. -/
theorem linearCombination_pairing {p q n : ℕ} (h : p + q = n) (ρ : (D₁ →₀ K) →ₗ[K] A.X p)
    (σ : (D₂ →₀ K) →ₗ[K] Y.X q) (v : D₁ →₀ K) (w : D₂ →₀ K) :
    linearCombination K (fun e : D₁ × D₂ => pairing (𝟙 (A ⊗ Y)) h (ρ (single e.1 1))
      (σ (single e.2 1))) (finsuppTensorFinsupp' K D₁ D₂ (v ⊗ₜ w)) =
        pairing (𝟙 (A ⊗ Y)) h (ρ v) (σ w) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hv, hv']
  | single a r =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
    | single b s =>
      rw [finsuppTensorFinsupp'_single_tmul_single, linearCombination_single, mul_smul,
        ← smul_single_one a r, ← smul_single_one b s]
      simp only [map_smul, LinearMap.smul_apply]
      exact smul_comm r s _

variable (deg₁ deg₂) in
/-- The map back from combinations of pairs, for given retractions. -/
def ofPairs (ρ : ∀ p, (D₁ →₀ K) →ₗ[K] A.X p) (σ : ∀ q, (D₂ →₀ K) →ₗ[K] Y.X q) (n : ℕ) :
    (D₁ × D₂ →₀ K) →ₗ[K] (A ⊗ Y).X n :=
  linearCombination K fun e => if h : deg₁ e.1 + deg₂ e.2 = n then
    pairing (𝟙 (A ⊗ Y)) h (ρ _ (single e.1 1)) (σ _ (single e.2 1)) else 0

theorem ofPairs_apply {ρ : ∀ p, (D₁ →₀ K) →ₗ[K] A.X p} {σ : ∀ q, (D₂ →₀ K) →ₗ[K] Y.X q}
    {p q n : ℕ} (h : p + q = n) {u : D₁ × D₂ →₀ K}
    (hu : ∀ e, u e ≠ 0 → deg₁ e.1 = p ∧ deg₂ e.2 = q) :
    ofPairs deg₁ deg₂ ρ σ n u = linearCombination K (fun e : D₁ × D₂ => pairing (𝟙 (A ⊗ Y)) h
      (ρ p (single e.1 1)) (σ q (single e.2 1))) u := by
  rw [ofPairs, linearCombination_apply, linearCombination_apply]
  refine Finsupp.sum_congr fun e he => ?_
  obtain ⟨rfl, rfl⟩ := hu e (Finsupp.mem_support_iff.1 he)
  rw [dif_pos h]

include hdeg₁ hdeg₂ in
theorem ofPairs_pairsMap {ρ : ∀ p, (D₁ →₀ K) →ₗ[K] A.X p} {σ : ∀ q, (D₂ →₀ K) →ₗ[K] Y.X q}
    (hρ : ∀ p x, ρ p (φ p x) = x) (hσ : ∀ q y, σ q (ψ q y) = y) (n : ℕ) (ζ : (A ⊗ Y).X n) :
    ofPairs deg₁ deg₂ ρ σ n (pairsMap φ ψ n ζ) = ζ := by
  have key : ModuleCat.ofHom (ofPairs deg₁ deg₂ ρ σ n ∘ₗ pairsMap φ ψ n) = 𝟙 ((A ⊗ Y).X n) := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    change ofPairs deg₁ deg₂ ρ σ n (pairsMap φ ψ n (pairing (𝟙 (A ⊗ Y)) h x y)) =
      pairing (𝟙 (A ⊗ Y)) h x y
    rw [pairsMap_pairing, ofPairs_apply h fun e he => ?_, linearCombination_pairing, hρ, hσ]
    obtain ⟨a, b⟩ := e
    rw [finsuppTensorFinsupp'_apply_apply] at he
    exact ⟨hdeg₁ p x a (left_ne_zero_of_mul he), hdeg₂ q y b (right_ne_zero_of_mul he)⟩
  exact congr($key ζ)

include hφ hψ hdeg₁ hdeg₂ in
theorem pairsMap_injective (n : ℕ) : Function.Injective (pairsMap φ ψ n) := by
  obtain ⟨ρ, hρ⟩ := exists_retractions hφ
  obtain ⟨σ, hσ⟩ := exists_retractions hψ
  exact Function.LeftInverse.injective (ofPairs_pairsMap hdeg₁ hdeg₂ hρ hσ n)

include hdeg₁ in
theorem sum_retraction {ρ : ∀ p, (D₁ →₀ K) →ₗ[K] A.X p} (hρ : ∀ p x, ρ p (φ p x) = x) {p : ℕ}
    (x : A.X p) {E : Finset D₁} (hE : (φ p x).support ⊆ E) (a₀ : D₁) :
    ∑ a ∈ E, φ p x a * φ _ (ρ (deg₁ a) (single a 1)) a₀ = φ p x a₀ := by
  have h : ∀ a ∈ E, φ p x a * φ _ (ρ (deg₁ a) (single a 1)) a₀ =
      φ p (ρ p (single a (φ p x a))) a₀ := fun a _ => by
    by_cases ha : φ p x a = 0
    · simp [ha]
    · obtain rfl := hdeg₁ p x a ha
      rw [← smul_single_one a (φ _ x a), map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl h, ← Finsupp.finsetSum_apply, ← map_sum, ← map_sum,
    ← Finset.sum_subset hE fun a _ ha => by rw [Finsupp.notMem_support_iff.1 ha, single_zero],
    ← Finsupp.sum, Finsupp.sum_single, hρ]

include hφ hψ hdeg₁ hdeg₂ in
/-- **Slices.** A combination of pairs comes from the tensor product if its slices in both
directions come from the two complexes. -/
theorem exists_pairsMap_eq {n : ℕ} {u : D₁ × D₂ →₀ K} (hn : ∀ e, u e ≠ 0 → deg₁ e.1 + deg₂ e.2 = n)
    (h₁ : ∀ b p, p + deg₂ b = n → ∃ x : A.X p, ∀ a, φ p x a = u (a, b))
    (h₂ : ∀ a q, deg₁ a + q = n → ∃ y : Y.X q, ∀ b, ψ q y b = u (a, b)) :
    ∃ ζ, pairsMap φ ψ n ζ = u := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_retractions hφ
  obtain ⟨σ, hσ⟩ := exists_retractions hψ
  let M : D₁ → D₁ → K := fun a => φ _ (ρ (deg₁ a) (single a 1))
  let N : D₂ → D₂ → K := fun b => ψ _ (σ (deg₂ b) (single b 1))
  set E₁ := u.support.image Prod.fst
  set E₂ := u.support.image Prod.snd
  have hE : u.support ⊆ E₁ ×ˢ E₂ := fun e he => Finset.mem_product.2
    ⟨Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem _ he⟩
  have hM : ∀ a₀ b, ∑ a ∈ E₁, u (a, b) * M a a₀ = u (a₀, b) := fun a₀ b => by
    by_cases hb : deg₂ b ≤ n
    · obtain ⟨x, hx⟩ := h₁ b (n - deg₂ b) (by omega)
      simp only [← hx]
      exact sum_retraction hdeg₁ hρ x (fun a ha => Finset.mem_image.2 ⟨(a, b),
        Finsupp.mem_support_iff.2 (hx a ▸ Finsupp.mem_support_iff.1 ha), rfl⟩) a₀
    · have h0 : ∀ a, u (a, b) = 0 := fun a => by_contra fun h =>
        hb (hn _ h ▸ Nat.le_add_left _ _)
      simp [h0]
  have hN : ∀ a b₀, ∑ b ∈ E₂, u (a, b) * N b b₀ = u (a, b₀) := fun a b₀ => by
    by_cases ha : deg₁ a ≤ n
    · obtain ⟨y, hy⟩ := h₂ a (n - deg₁ a) (by omega)
      simp only [← hy]
      exact sum_retraction hdeg₂ hσ y (fun b hb => Finset.mem_image.2 ⟨(a, b),
        Finsupp.mem_support_iff.2 (hy b ▸ Finsupp.mem_support_iff.1 hb), rfl⟩) b₀
    · have h0 : ∀ b, u (a, b) = 0 := fun b => by_contra fun h =>
        ha (hn _ h ▸ Nat.le_add_right _ _)
      simp [h0]
  refine ⟨ofPairs deg₁ deg₂ ρ σ n u, Finsupp.ext fun e => ?_⟩
  obtain ⟨a₀, b₀⟩ := e
  have key : pairsMap φ ψ n (ofPairs deg₁ deg₂ ρ σ n u) (a₀, b₀) =
      u.sum fun e r => r * (M e.1 a₀ * N e.2 b₀) := by
    rw [ofPairs, linearCombination_apply, map_finsuppSum, Finsupp.sum_apply]
    refine Finsupp.sum_congr fun e he => ?_
    rw [dif_pos (hn e (Finsupp.mem_support_iff.1 he)), map_smul, pairsMap_pairing,
      Finsupp.smul_apply, finsuppTensorFinsupp'_apply_apply, smul_eq_mul]
  rw [key, Finsupp.sum, Finset.sum_subset hE fun e _ he => by
    rw [Finsupp.notMem_support_iff.1 he, zero_mul], Finset.sum_product, ← hM a₀ b₀]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hN a b₀, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

end

/-- The elements of a tensor product of complexes are sums of products. -/
theorem tensor_induction {n : ℕ} {motive : (A ⊗ Y).X n → Prop} (zero : motive 0)
    (add : ∀ ζ ζ', motive ζ → motive ζ' → motive (ζ + ζ'))
    (mk : ∀ p q (h : p + q = n) x y, motive (pairing (𝟙 (A ⊗ Y)) h x y)) (ζ) : motive ζ := by
  let s : Set ((A ⊗ Y).X n) := {z | ∃ p q h x y, pairing (𝟙 (A ⊗ Y)) (p := p) (q := q) h x y = z}
  have hs : ModuleCat.ofHom (Submodule.span K s).mkQ = 0 := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    exact ModuleCat.hom_ext (TensorProduct.ext' fun x y => (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span ⟨p, q, h, x, y, rfl⟩))
  have key : ∀ r : K, motive (r • ζ) := by
    refine Submodule.span_induction (p := fun ζ _ => ∀ r : K, motive (r • ζ)) ?_ ?_ ?_ ?_
      ((Submodule.Quotient.mk_eq_zero _).1 congr($hs ζ))
    · rintro _ ⟨p, q, h, x, y, rfl⟩ r
      rw [← LinearMap.smul_apply, ← map_smul]
      exact mk p q h _ y
    · intro r
      rwa [smul_zero]
    · intro ζ ζ' _ _ h h' r
      rw [smul_add]
      exact add _ _ (h r) (h' r)
    · intro r ζ _ h r'
      rw [smul_smul]
      exact h _
  exact one_smul K ζ ▸ key 1

end FurtherProofs.BlobGluing

end
