/-
Relative cycles in tensor products of complexes of vector spaces.
-/
import Canon.Lemmas.Homology.HomotopyOverField
import Canon.Lemmas.FurtherProofs.BlobGluing.PairChains

/-!
# Relative cycles in tensor products

Let two complexes of vector spaces be embedded in free modules on sets `D₁` and `D₂`, and let all
relative cycles of the first one be boundaries up to terms in a subset `Q₁` of `D₁`.  Then all
relative cycles of the tensor product are boundaries up to pairs with an entry in `Q₁` or in a given
subset `Q₂` of `D₂`.

## Main results

* `FurtherProofs.BlobGluing.exists_pairsMap_sub`
-/

open CategoryTheory MonoidalCategory FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {K : Type w} [Field K] {A Y : ChainComplex (ModuleCat.{w} K) ℕ}

/-- Complexes of vector spaces whose relative cycles are boundaries have a relative contraction. -/
theorem exists_contraction {E : Type w} [AddCommGroup E] [Module K E]
    {θ : ∀ p, A.X p →ₗ[K] E} (hsub : ∀ p x, θ (p + 1) x = 0 → θ p (A.d (p + 1) p x) = 0)
    (h : ∀ p x, θ (p - 1) (A.d p (p - 1) x) = 0 → ∃ w, θ p (x - A.d (p + 1) p w) = 0) :
    ∃ τ : ∀ p, E →ₗ[K] A.X (p + 1), (∀ x, θ 0 (x - A.d 1 0 (τ 0 (θ 0 x))) = 0) ∧
      ∀ p x, θ (p + 1) (x - A.d (p + 2) (p + 1) (τ (p + 1) (θ (p + 1) x)) -
        τ p (θ p (A.d (p + 1) p x))) = 0 := by
  have hinv : ∀ {V W : Type w} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (f : V →ₗ[K] W), ∃ s : W →ₗ[K] V, ∀ x, f (s (f x)) = f x := fun f =>
    let ⟨s, hs⟩ := HomologicalComplex.exists_partialInverse (ModuleCat.ofHom f)
    ⟨s.hom, fun x => congr($hs x)⟩
  choose σ hσ using fun p => hinv (θ p ∘ₗ (A.d (p + 1) p).hom)
  choose r hr using fun p => hinv (θ p)
  simp only [LinearMap.comp_apply] at hσ
  -- the differential on the image of `θ`
  have hδ : ∀ p x, θ p (A.d (p + 1) p (r (p + 1) (θ (p + 1) x))) = θ p (A.d (p + 1) p x) :=
    fun p x => by
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      exact hsub p _ (by rw [map_sub, hr, sub_self])
  let τ : ∀ p, E →ₗ[K] A.X (p + 1) := fun
    | 0 => σ 0
    | p + 1 => σ (p + 1) ∘ₗ (.id - θ (p + 1) ∘ₗ σ p ∘ₗ θ p ∘ₗ (A.d (p + 1) p).hom ∘ₗ r (p + 1))
  have hdd : ∀ p (x : A.X (p + 2)), A.d (p + 1) p (A.d (p + 2) (p + 1) x) = 0 := fun p x =>
    congr($(A.d_comp_d (p + 2) (p + 1) p) x)
  have hτ : ∀ p (x : A.X (p + 1)), τ p (θ p (A.d (p + 1) p x)) = σ p (θ p (A.d (p + 1) p x)) := by
    rintro (_ | p) x
    · rfl
    · change σ (p + 1) (_ - θ (p + 1) (σ p (θ p (A.d (p + 1) p (r (p + 1) (θ (p + 1) _)))))) = _
      rw [hδ, hdd, map_zero, map_zero, map_zero, sub_zero]
      rfl
  refine ⟨τ, fun x => ?_, fun p x => ?_⟩
  · obtain ⟨w, hw⟩ := h 0 x (by simp)
    rw [map_sub, sub_eq_zero] at hw ⊢
    rw [hw]
    exact (hσ 0 w).symm
  · rw [hτ]
    set x' := x - σ p (θ p (A.d (p + 1) p x)) with hx'
    have hx : θ (p + 1) (A.d (p + 2) (p + 1) (τ (p + 1) (θ (p + 1) x))) = θ (p + 1) x' := by
      have h1 : τ (p + 1) (θ (p + 1) x) = σ (p + 1) (θ (p + 1) x') := by
        change σ (p + 1) (_ - θ (p + 1) (σ p (θ p (A.d (p + 1) p (r (p + 1) (θ (p + 1) _)))))) = _
        rw [hδ, hx', map_sub (θ (p + 1))]
        rfl
      obtain ⟨w, hw⟩ := h (p + 1) x' (by
        change θ p (A.d (p + 1) p x') = 0
        rw [hx', map_sub, map_sub, hσ, sub_self])
      rw [map_sub, sub_eq_zero] at hw
      rw [h1, hw]
      exact hσ (p + 1) w
    rw [map_sub, map_sub, hx, hx', map_sub]
    abel

open Finsupp

variable {D₁ D₂ : Type} {φ : ∀ p, A.X p →ₗ[K] (D₁ →₀ K)} {ψ : ∀ q, Y.X q →ₗ[K] (D₂ →₀ K)}
  {deg₁ : D₁ → ℕ}

/-- **Relative cycles in tensor products.** -/
theorem exists_pairsMap_sub (hdeg₁ : ∀ p x a, φ p x a ≠ 0 → deg₁ a = p) {Q₁ : Set D₁} (Q₂ : Set D₂)
    (hsub : ∀ p x, (∀ a ∉ Q₁, φ (p + 1) x a = 0) → ∀ a ∉ Q₁, φ p (A.d (p + 1) p x) a = 0)
    (hrel : ∀ p x, (∀ a ∉ Q₁, φ (p - 1) (A.d p (p - 1) x) a = 0) →
      ∃ w, ∀ a ∉ Q₁, φ p (x - A.d (p + 1) p w) a = 0) {n : ℕ} {ζ : (A ⊗ Y).X n}
    (hζ : ∀ a ∉ Q₁, ∀ b ∉ Q₂, pairsMap φ ψ (n - 1) ((A ⊗ Y).d n (n - 1) ζ) (a, b) = 0) :
    ∃ ω, ∀ a ∉ Q₁, ∀ b ∉ Q₂, pairsMap φ ψ n (ζ - (A ⊗ Y).d (n + 1) n ω) (a, b) = 0 := by
  -- the terms outside `Q₁`
  let r : (D₁ →₀ K) →ₗ[K] ((Q₁ᶜ : Set D₁) →₀ K) := lsubtypeDomain Q₁ᶜ
  have hr : ∀ u, r u = 0 ↔ ∀ a ∉ Q₁, u a = 0 := fun u =>
    ⟨fun h a ha => congr($h ⟨a, ha⟩), fun h => Finsupp.ext fun a => h a.1 a.2⟩
  obtain ⟨τ, hτ₀, hτ⟩ := exists_contraction (θ := fun p => r ∘ₗ φ p)
    (fun p x hx => (hr _).2 (hsub p x ((hr _).1 hx)))
    (fun p x hx => (hrel p x ((hr _).1 hx)).imp fun w hw => (hr _).2 hw)
  let t : (D₁ →₀ K) →ₗ[K] (D₁ →₀ K) :=
    linearCombination K fun a => φ (deg₁ a + 1) (τ (deg₁ a) (r (single a 1)))
  have ht₀ : ∀ u, (∀ a ∉ Q₁, u a = 0) → t u = 0 := fun u hu => by
    refine (linearCombination_apply ..).trans (Finset.sum_eq_zero fun a ha => ?_)
    have ha' : a ∈ Q₁ := by_contra fun h => Finsupp.mem_support_iff.1 ha (hu a h)
    have h0 : r (single a 1) = 0 := (hr _).2 fun b hb => single_eq_of_ne fun h => hb (h ▸ ha')
    change u a • φ _ (τ _ (r (single a 1))) = 0
    rw [h0, map_zero, map_zero, smul_zero]
  have ht : ∀ p x, t (φ p x) = φ (p + 1) (τ p (r (φ p x))) := fun p x => by
    have h : t (φ p x) = (φ p x).sum fun a c => φ (p + 1) (τ p (r (single a c))) := by
      refine (linearCombination_apply ..).trans (Finsupp.sum_congr fun a ha => ?_)
      obtain rfl := hdeg₁ p x a (Finsupp.mem_support_iff.1 ha)
      rw [← smul_single_one a (φ _ x a), map_smul, map_smul, map_smul]
    rw [h, Finsupp.sum, ← map_sum, ← map_sum, ← map_sum, ← Finsupp.sum, Finsupp.sum_single]
  let slice : D₂ → (D₁ × D₂ →₀ K) →ₗ[K] (D₁ →₀ K) := fun b =>
    lcomapDomain (fun a => (a, b)) fun a a' h => (Prod.ext_iff.1 h).1
  have hslice : ∀ {p q m : ℕ} (h : p + q = m) (x : A.X p) (y : Y.X q) b,
      slice b (pairsMap φ ψ m (pairing (𝟙 (A ⊗ Y)) h x y)) = ψ q y b • φ p x := fun h x y b => by
    ext a
    rw [pairsMap_pairing]
    exact (finsuppTensorFinsupp'_apply_apply ..).trans (mul_comm _ _)
  have hd : ∀ {p q m : ℕ} (h : p + q = m) (x : A.X p) (y : Y.X q) b,
      slice b (pairsMap φ ψ (m - 1) ((A ⊗ Y).d m (m - 1) (pairing (𝟙 (A ⊗ Y)) h x y))) =
        ψ q y b • φ (p - 1) (A.d p (p - 1) x) +
          ((-1) ^ p * ψ (q - 1) (Y.d q (q - 1) y) b) • φ p x := fun {p q m} h x y b => by
    rcases m with _ | m
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      simp
    have h1 := pairing_leibniz (𝟙 (A ⊗ Y)) h rfl x y
    refine (congrArg (fun z => slice b (pairsMap φ ψ m z)) h1).trans ?_
    rw [map_add, map_add, map_smul, map_smul, mul_smul]
    congr 2
    · split_ifs with hp
      · exact hslice hp _ _ _
      · obtain rfl : p = 0 := by omega
        simp
    · split_ifs with hq
      · exact hslice hq _ _ _
      · obtain rfl : q = 0 := by omega
        simp
  suffices key : ∀ ζ : (A ⊗ Y).X n, ∃ ω, ∀ a ∉ Q₁, ∀ b, slice b (pairsMap φ ψ n
      (ζ - (A ⊗ Y).d (n + 1) n ω)) a =
        t (slice b (pairsMap φ ψ (n - 1) ((A ⊗ Y).d n (n - 1) ζ))) a by
    obtain ⟨ω, hω⟩ := key ζ
    refine ⟨ω, fun a ha b hb => (hω a ha b).trans ?_⟩
    rw [ht₀ _ fun a ha => hζ a ha b hb]
    rfl
  intro ζ
  induction ζ using tensor_induction with
  | zero => exact ⟨0, fun a _ b => by simp⟩
  | add ζ ζ' h h' =>
    obtain ⟨ω, hω⟩ := h
    obtain ⟨ω', hω'⟩ := h'
    refine ⟨ω + ω', fun a ha b => ?_⟩
    rw [map_add, map_add, map_add, map_add, map_add, Finsupp.add_apply, ← hω a ha b, ← hω' a ha b,
      add_sub_add_comm, map_add, map_add, Finsupp.add_apply]
  | mk p q h x y =>
    refine ⟨pairing (𝟙 (A ⊗ Y)) (by omega) (τ p (r (φ p x))) y, fun a ha b => ?_⟩
    have hx : φ p x a - φ p (A.d (p + 1) p (τ p (r (φ p x)))) a =
        φ (p - 1 + 1) (τ (p - 1) (r (φ (p - 1) (A.d p (p - 1) x)))) a := by
      rcases p with _ | p
      · have h1 := (hr _).1 (hτ₀ x) a ha
        rw [map_sub, Finsupp.sub_apply] at h1
        refine h1.trans ?_
        simp
      · have h1 := (hr _).1 (hτ p x) a ha
        rw [map_sub, map_sub, Finsupp.sub_apply, Finsupp.sub_apply] at h1
        exact sub_eq_zero.1 h1
    have h1 : slice b (pairsMap φ ψ n ((A ⊗ Y).d (n + 1) n (pairing (𝟙 (A ⊗ Y)) (by omega)
        (τ p (r (φ p x))) y))) = ψ q y b • φ p (A.d (p + 1) p (τ p (r (φ p x)))) +
          ((-1) ^ (p + 1) * ψ (q - 1) (Y.d q (q - 1) y) b) • φ (p + 1) (τ p (r (φ p x))) :=
      hd (show p + 1 + q = n + 1 by omega) (τ p (r (φ p x))) y b
    rw [map_sub, map_sub, hslice, hd, h1, map_add, map_smul, map_smul, ht, ht]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, ← hx,
      pow_succ]
    ring

end FurtherProofs.BlobGluing

end
