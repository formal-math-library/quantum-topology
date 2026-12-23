/-
Chains of a space cut along the core of a collar.
-/
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.EulerStructure.DifferenceClass.CapResidue
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique

/-!
# Chains of a space cut along the core of a collar

Let `Z × ℝ` be an open subset of a space `S`, with core `A = Z × {0}`, let `T` be an integral
one-cocycle of `S` and `n` an integral function whose coboundary is `T` off `A`.  For a fine
two-cycle `ζ` the cap product `n ∩ ζ` has as its boundary `T ∩ ζ` and a one-cycle near `A`.  The
latter is pushed into `A` along the collar.

## Main results

* `HeegaardFloer.exists_cutChain`: the chain obtained, and its class at the points off `A`.
-/

open AlgebraicTopology Set Topology SingularSimplex CategoryTheory Simplicial Opposite
open scoped unitInterval

noncomputable section

namespace HeegaardFloer

variable {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]

/-- The homotopy that pushes a collar into its core. -/
def collarPush (κ : C(Z × ℝ, S)) : C(I × (Z × ℝ), S) :=
  ⟨fun p => κ (p.2.1, (1 - p.1) * p.2.2), by fun_prop⟩

theorem homotopySlice_collarPush_zero (κ : C(Z × ℝ, S)) :
    homotopySlice (collarPush κ) 0 = κ :=
  ContinuousMap.ext fun p => by
    show κ (p.1, (1 - ((0 : I) : ℝ)) * p.2) = κ p
    simp

/-- The chains pushed to the end lie in the core. -/
theorem push_collarPush_one_mem (κ : C(Z × ℝ, S)) {n : ℕ} (c : singularChain (Z × ℝ) n) :
    singularChainPush n (homotopySlice (collarPush κ) 1) c ∈
      singularChainsIn S (κ '' (univ ×ˢ {0})) n := by
  refine singularChainPush_mem_singularChainsIn_of_forall n _ (fun p => ?_) c
  refine ⟨(p.1, 0), ⟨mem_univ _, rfl⟩, ?_⟩
  show κ (p.1, 0) = κ (p.1, (1 - ((1 : I) : ℝ)) * p.2)
  simp

/-- A chain that is small for the collar and the complement of its core has a cap product with a
cochain that vanishes off the core, and this comes from the collar. -/
theorem exists_push_eq_capChain {κ : C(Z × ℝ, S)} (hκ : IsEmbedding κ) {A : Set S} {p q n : ℕ}
    {α : singularCochain S ℤ q} (hα : ∀ τ, (∀ t, toMap τ t ∈ Aᶜ) → α τ = 0)
    {c : singularChain S n} (hc : IsSmallFor (range κ) Aᶜ c) :
    ∃ x : singularChain (Z × ℝ) p, singularChainPush p κ x = capChain p q n α c :=
  exists_singularChainPush_eq_of_isEmbedding hκ (capChain_mem_singularChainsIn hα hc)

/-- **The chain cut along the core of a collar.** -/
theorem exists_cutChain {κ : C(Z × ℝ, S)} (hκ : IsOpenEmbedding κ) {n : singularCochain S ℤ 0}
    {T : singularCochain S ℤ 1} (hT : singularCoboundary ℤ S ℤ 1 T = 0) {A : Set S}
    (hA : A = κ '' (univ ×ˢ {0}))
    (hn : ∀ τ, (∀ t, toMap τ t ∈ Aᶜ) → singularCoboundary ℤ S ℤ 0 n τ = T τ)
    {ζ : singularChain S 2} (hζ : singularChainBoundary S 2 ζ = 0)
    (hs : IsSmallFor (range κ) Aᶜ ζ) :
    ∃ e : singularChain S 2,
      singularChainBoundary S 2 e - capChain 1 1 2 T ζ ∈ singularChainsIn S A 1 ∧
      ∀ p ∉ A, ∃ N : Set S, IsOpen N ∧ A ⊆ N ∧ p ∉ N ∧
        ∀ (ζ' : singularChain S 2) (w : singularChain S 3),
          singularChainBoundary S 3 w = ζ - ζ' → IsSmallFor (range κ) Aᶜ w → IsSmallFor N Aᶜ ζ' →
          HomologousRel {p}ᶜ e (capChain 2 0 2 n ζ' + capChain 2 1 3 T w) := by
  set β : singularCochain S ℤ 1 := singularCoboundary ℤ S ℤ 0 n - T with hβ
  have hβ0 : ∀ τ, (∀ t, toMap τ t ∈ Aᶜ) → β τ = 0 := fun τ hτ => sub_eq_zero.2 (hn τ hτ)
  have hβc : singularCoboundary ℤ S ℤ 1 β = 0 := by
    rw [hβ, map_sub, hT, sub_zero]
    exact singularCoboundary_singularCoboundary 0 n
  have hδ : singularCoboundary ℤ S ℤ 0 n = β + T := (sub_add_cancel _ _).symm
  have hinj : ∀ k, Function.Injective (singularChainPush k κ) := fun k =>
    singularChainPush_injective k hκ.injective
  let P := prismOperator (collarPush κ)
  have hP : ∀ (k : ℕ) (c : singularChain (Z × ℝ) (k + 1)),
      singularChainBoundary S (k + 2) (P (k + 1) c) =
        singularChainPush (k + 1) (homotopySlice (collarPush κ) 1) c - singularChainPush (k + 1) κ c
          - P k (singularChainBoundary (Z × ℝ) (k + 1) c) := fun k c => by
    rw [singularChainBoundary_prismOperator_succ, homotopySlice_collarPush_zero]
  obtain ⟨x, hx⟩ := exists_push_eq_capChain (p := 1) (q := 1) hκ.isEmbedding hβ0 hs
  have hx0 : singularChainBoundary (Z × ℝ) 1 x = 0 := hinj 0 (by
    have h := singularChainBoundary_singularChainPush 1 κ x
    rw [hx, singularChainBoundary_capChain_eq_zero 1 1 2 rfl β hβc ζ hζ] at h
    rw [map_zero]
    exact h.symm)
  have hnζ := singularChainBoundary_capChain 1 0 2 rfl n ζ
  rw [hζ, map_zero, hδ, capChain_add_left, zero_add, ← hx] at hnζ
  have hnζ' : singularChainBoundary S 2 (capChain 2 0 2 n ζ) =
      singularChainPush 1 κ x + capChain 1 1 2 T ζ := hnζ.trans (by norm_num)
  refine ⟨capChain 2 0 2 n ζ + P 1 x, ?_, fun p hp => ?_⟩
  · have h := hP 0 x
    rw [hx0, map_zero, sub_zero] at h
    have h' : singularChainBoundary S 2 (capChain 2 0 2 n ζ + P 1 x) - capChain 1 1 2 T ζ =
        singularChainPush 1 (homotopySlice (collarPush κ) 1) x := by
      rw [map_add, hnζ', h]
      abel
    rw [h', hA]
    exact push_collarPush_one_mem κ x
  -- a thin collar that misses the point
  obtain ⟨ε, hε, hpε⟩ : ∃ ε > (0 : ℝ), ∀ (z : Z) (r : ℝ), |r| < ε → κ (z, r) ≠ p := by
    by_cases h : p ∈ range κ
    · obtain ⟨⟨z, r⟩, rfl⟩ := h
      have hr : r ≠ 0 := by
        rintro rfl
        exact hp (hA ▸ ⟨(z, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
      refine ⟨|r|, abs_pos.2 hr, fun z' r' h h' => ?_⟩
      obtain rfl : r' = r := congrArg Prod.snd (hκ.injective h')
      exact lt_irrefl _ h
    · exact ⟨1, one_pos, fun z r _ h' => h ⟨_, h'⟩⟩
  let C : Set (Z × ℝ) := {q | |q.2| < ε}
  have hC : IsOpen C := isOpen_lt (by fun_prop) continuous_const
  refine ⟨κ '' C, hκ.isOpenMap _ hC, ?_, ?_, fun ζ' w hw hws hζ's => ?_⟩
  · rw [hA]
    rintro _ ⟨⟨z, r⟩, ⟨-, hr⟩, rfl⟩
    refine ⟨(z, r), ?_, rfl⟩
    rw [show r = 0 from hr]
    simpa [C] using hε
  · rintro ⟨⟨z, r⟩, hr, h⟩
    exact hpε z r hr h
  have hζ'0 : singularChainBoundary S 2 ζ' = 0 := by
    have h := congrArg (singularChainBoundary S 2) hw
    rw [map_sub, hζ, zero_sub] at h
    exact neg_eq_zero.1 (h.symm.trans (singularChainBoundary_singularChainBoundary 1 w))
  obtain ⟨x', hx'⟩ := exists_push_eq_capChain (p := 1) (q := 1) hκ.isEmbedding hβ0
    (hζ's.mono (image_subset_range _ _) subset_rfl)
  have hx'C : x' ∈ singularChainsIn (Z × ℝ) C 1 :=
    mem_singularChainsIn_of_singularChainPush_mem hκ.injective
      (hx' ▸ capChain_mem_singularChainsIn hβ0 hζ's)
  obtain ⟨y, hy⟩ := exists_push_eq_capChain (p := 2) (q := 1) hκ.isEmbedding hβ0 hws
  have hyx : singularChainBoundary (Z × ℝ) 2 y = x - x' := hinj 1 (by
    have h := singularChainBoundary_singularChainPush 2 κ y
    have h1 := capChain_singularChainBoundary 1 1 3 rfl β hβc w
    rw [hy] at h
    rw [map_sub, hx, hx', ← map_sub]
    refine h.symm.trans (h1.symm.trans ?_)
    exact congrArg _ hw)
  have hnw := singularChainBoundary_capChain 2 0 3 rfl n w
  have hPy := hP 1 y
  rw [hyx, map_sub] at hPy
  refine ⟨P 2 y - capChain 3 0 3 n w,
    -(singularChainPush 2 (homotopySlice (collarPush κ) 1) y + P 1 x'), ?_, ?_⟩
  · refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_)
    · refine singularChainsIn_mono ?_ 2 (push_collarPush_one_mem κ y)
      rw [← hA]
      rintro q hq rfl
      exact hp hq
    · refine prismOperator_mem_singularChainsIn (collarPush κ) 1 (S := C) (fun q hq t => ?_) hx'C
      refine hpε q.1 _ ?_
      rw [abs_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ?_) hq
      exact abs_le.2 ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  · have h1 : singularChainBoundary S 3 (capChain 3 0 3 n w) =
        capChain 2 0 2 n (ζ - ζ') - (capChain 2 1 3 β w + capChain 2 1 3 T w) := by
      rw [← hw, ← capChain_add_left, ← hδ]
      refine hnw.trans ?_
      rw [sub_eq_add_neg, ← neg_one_smul ℤ (capChain 2 1 3 _ w)]
      norm_num
    have h2 : P 1 x = P 1 x' + (singularChainPush 2 (homotopySlice (collarPush κ) 1) y -
        capChain 2 1 3 β w - singularChainBoundary S 3 (P 2 y)) := by
      rw [hPy, ← hy]
      abel
    rw [map_sub, h1, h2, map_sub]
    abel

end HeegaardFloer
