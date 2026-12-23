/-
Sums over the diagrams and circles of a lollipop tree with one loop more.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkVectors

/-!
# Expansions of a tree with one loop more

The expansion of a graph-like vector is a sum over the diagrams on the edges and over the sets of
circles that are kept.  If a tree has one loop more than another and the vectors of its expansion
are images of those of the other tree, under linear maps that depend on the new loop alone, then the
whole expansion is the image of the other one.

## Main results

* `FurtherTheorems.GraphLikeBasis.sum_smul_last_eq`
-/

open Function

namespace FurtherTheorems.GraphLikeBasis

variable {g : ℕ} {n : Fin (g + 1) → ℕ}

/-- Sets of pairs are pairs of such sets, cut at the last index. -/
theorem sum_finset_sigma_last {M : Type*} [AddCommMonoid M]
    (u : Finset (Σ i : Fin g, Fin (n i.castSucc)) → Finset (Fin (n (Fin.last g))) → M) :
    ∑ s : Finset (Σ i, Fin (n i)), u {q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s}
      {k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s} = ∑ s, ∑ s', u s s' := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun s => (({q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s} :
    Finset _), ({k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s} : Finset _))) ⟨fun s s' h => ?_,
    fun s => ?_⟩ _ _ fun _ => rfl
  · ext ⟨i, k⟩
    have h₁ := fun q => Finset.ext_iff.1 (congrArg Prod.fst h) q
    have h₂ := fun q => Finset.ext_iff.1 (congrArg Prod.snd h) q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    induction i using Fin.lastCases with
    | last => exact h₂ k
    | cast i => exact h₁ ⟨i, k⟩
  · refine ⟨s.1.image (fun q => ⟨q.1.castSucc, q.2⟩) ∪ s.2.image fun k => ⟨Fin.last g, k⟩, ?_⟩
    ext ⟨i, k⟩
    · have h : Fin.last g ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        Sigma.exists, Sigma.mk.injEq, Fin.castSucc_inj, h, false_and, and_false, exists_false,
        or_false]
      exact ⟨by rintro ⟨_, _, hs, rfl, h'⟩; exact eq_of_heq h' ▸ hs, fun h => ⟨i, k, h, rfl, .rfl⟩⟩
    · simp

/-- The number of pairs is that of the pairs before the last index and of those there. -/
theorem card_sigma_last (s : Finset (Σ i, Fin (n i))) :
    s.card = Finset.card {q : Σ i : Fin g, Fin (n i.castSucc) |
      (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s} +
        Finset.card {k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s} := by
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sigma,
    ← Fin.sum_univ_castSucc fun i => ∑ k, if (⟨i, k⟩ : Σ i, Fin (n i)) ∈ s then 1 else 0,
    ← Fintype.sum_sigma', ← Finset.card_filter]
  simp

/-- **Expansions with one loop more.**  Let the vectors of a family with one index more, weighted by
`r` at the index `e₀`, be the images of those of a family under linear maps which depend on the last
index alone.  Then the weighted sum of all of them is the image of the other weighted sum under the
weighted sum of these maps. -/
theorem sum_smul_last_eq {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] {l : ℕ} {X : Fin (l + 1) → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (r : ∀ i, X i → ℂ) {e₀ : Fin l} {x₀ : X e₀.castSucc} (hr : r _ x₀ = 1) (z : ℂ)
    {w' : (∀ i, X i) → Finset (Σ i, Fin (n i)) → V'}
    {w : (∀ i : Fin l, X i.castSucc) → Finset (Σ i : Fin g, Fin (n i.castSucc)) → V}
    (t : X (Fin.last l) → ℕ → V →ₗ[ℂ] V')
    (h : ∀ D s, D e₀.castSucc = x₀ → ∑ x, r _ x • w' (update D e₀.castSucc x) s =
      t (D (Fin.last l)) (Finset.card {k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s})
        (w (fun i => D i.castSucc) {q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s}))
    (h0 : ∀ D s, D e₀ ≠ x₀ → w D s = 0) :
    ∑ D, ∑ s, (z ^ (∑ i, n i) * 2 ^ sᶜ.card * ∏ i, r i (D i)) • w' D s =
      (z ^ n (Fin.last g) • ∑ x, ∑ s : Finset (Fin (n (Fin.last g))),
        (2 ^ sᶜ.card * r _ x) • t x s.card)
      (∑ D, ∑ s, (z ^ (∑ i : Fin g, n i.castSucc) * 2 ^ sᶜ.card * ∏ i, r _ (D i)) • w D s) := by
  have h1 : ∀ D s, (if D e₀.castSucc = x₀ then
      ∑ x, (∏ i, r i (update D e₀.castSucc x i)) • w' (update D e₀.castSucc x) s else 0) =
      (∏ i, r i (D i)) • t (D (Fin.last l))
        (Finset.card {k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s})
        (w (fun i => D i.castSucc) {q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s}) := by
    intro D s
    split_ifs with hD
    · rw [← h D s hD, Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [prod_update_eq r D x (hD ▸ hr), mul_smul]
    · rw [h0 _ _ hD, map_zero, smul_zero]
  have h2 : ∀ s : Finset (Σ i, Fin (n i)), sᶜ.card =
      Finset.card ({q : Σ i : Fin g, Fin (n i.castSucc) |
        (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s} : Finset _)ᶜ +
      Finset.card ({k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s} : Finset _)ᶜ := fun s => by
    rw [card_sigma_last]
    congr 2 <;> ext <;> simp
  have h3 : ∀ s, ∑ D : ∀ i, X i, (∏ i, r i (D i)) • w' D s =
      ∑ D : ∀ i, X i, (∏ i, r i (D i)) • t (D (Fin.last l))
        (Finset.card {k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s})
          (w (fun i => D i.castSucc) {q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s}) := fun s =>
    (sum_eq_sum_update e₀.castSucc x₀ _).trans (Finset.sum_congr rfl fun D _ => h1 D s)
  rw [Finset.sum_comm]
  simp only [mul_smul, ← Finset.smul_sum, h3, h2]
  simp only [← (Fin.snocEquiv X).sum_comp, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
  rw [sum_finset_sigma_last fun s s' => (2 ^ (sᶜ.card + s'ᶜ.card) : ℂ) • ∑ D : X (Fin.last l) ×
    (∀ i : Fin l, X i.castSucc), ((∏ i, r _ (D.2 i)) * r _ D.1) • t D.1 s'.card (w D.2 s)]
  simp only [Fintype.sum_prod_type, LinearMap.smul_apply, LinearMap.sum_apply, map_sum, map_smul]
  simp only [Finset.smul_sum, smul_smul]
  refine (Finset.sum_congr rfl fun s _ => ((Finset.sum_congr rfl fun s' _ =>
    Finset.sum_comm).trans Finset.sum_comm).trans (Finset.sum_congr rfl fun D _ =>
      Finset.sum_comm)).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s' _ => congrArg (· • _) ?_
  ring

end FurtherTheorems.GraphLikeBasis
