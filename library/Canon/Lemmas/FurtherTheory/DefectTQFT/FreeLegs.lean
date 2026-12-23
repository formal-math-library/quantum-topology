import Canon.Lemmas.TensorNetwork.OpenNetwork

/-!
# Networks of tetrahedra with free legs

In a network of tetrahedra some triangles may be used once only, and carry a given vector or
covector at their free side.  Its contraction does not depend on the dual pairs at the triangles.

* `FurtherTheory.legWeight`: the weight of a free leg.
* `FurtherTheory.sum_prod_weight_mul_legWeight_eq`: the independence of the dual pairs.
-/

namespace FurtherTheory

open TensorNetwork

variable {k : Type*} [CommRing k] {T Θ E : Type*} {X Y : T → Type*}
  [∀ t, AddCommGroup (X t)] [∀ t, Module k (X t)] [∀ t, AddCommGroup (Y t)] [∀ t, Module k (Y t)]
  [Fintype T] [DecidableEq T] [Fintype Θ] [Fintype E]
  (pos : Θ → Prop) [DecidablePred pos] (f0 f1 f2 f3 : Θ → T)
  (wp : ∀ σ, X (f1 σ) →ₗ[k] X (f3 σ) →ₗ[k] Y (f0 σ) →ₗ[k] Y (f2 σ) →ₗ[k] k)
  (wn : ∀ σ, X (f0 σ) →ₗ[k] X (f2 σ) →ₗ[k] Y (f1 σ) →ₗ[k] Y (f3 σ) →ₗ[k] k)
  (f : E ↪ T) (Q : E → Prop) [DecidablePred Q] (p : ∀ t, X t →ₗ[k] Y t →ₗ[k] k)
  (v : ∀ e, X (f e)) (φ : ∀ e, Y (f e))

/-- The weight of a free leg: the pairing with the vector or the covector given there. -/
def legWeight (e : E) (x : ∀ t, X t) (y : ∀ t, Y t) : k :=
  if Q e then p (f e) (v e) (y (f e)) else p (f e) (x (f e)) (φ e)

/-- **Independence of the dual pairs with free legs.**  Every triangle is used once as a vector
and once as a covector, except those that `f` lists: these are used once only, as a vector if `Q`
holds and as a covector otherwise, and carry a given vector or covector.  The sum over the states
of the products of the weights is the same in all dual pairs. -/
theorem sum_prod_weight_mul_legWeight_eq (hd : ∀ σ, f0 σ ≠ f2 σ ∧ f1 σ ≠ f3 σ)
    (hv : ∀ t, (∃! σ, IsVectorSlot pos f0 f1 f2 f3 σ t) ∧ (∀ e, f e = t → Q e) ∨
      (∀ σ, ¬ IsVectorSlot pos f0 f1 f2 f3 σ t) ∧ ∃ e, f e = t ∧ ¬ Q e)
    (hc : ∀ t, (∃! σ, IsCovectorSlot pos f0 f1 f2 f3 σ t) ∧ (∀ e, f e = t → ¬ Q e) ∨
      (∀ σ, ¬ IsCovectorSlot pos f0 f1 f2 f3 σ t) ∧ ∃ e, f e = t ∧ Q e)
    {ι ι' : T → Type*} [∀ t, Fintype (ι t)] [∀ t, Fintype (ι' t)]
    (b : ∀ t, ι t → X t) (b' : ∀ t, ι t → Y t) (c : ∀ t, ι' t → X t) (c' : ∀ t, ι' t → Y t)
    (hb : ∀ t, IsDualPair (p t) (b t) (b' t)) (hc' : ∀ t, IsDualPair (p t) (c t) (c' t)) :
    ∑ s : ∀ t, ι t, (∏ σ, weight pos f0 f1 f2 f3 wp wn σ (fun t => b t (s t))
        (fun t => b' t (s t))) *
          ∏ e, legWeight f Q p v φ e (fun t => b t (s t)) (fun t => b' t (s t)) =
      ∑ s : ∀ t, ι' t, (∏ σ, weight pos f0 f1 f2 f3 wp wn σ (fun t => c t (s t))
        (fun t => c' t (s t))) *
          ∏ e, legWeight f Q p v φ e (fun t => c t (s t)) (fun t => c' t (s t)) := by
  let g (n : Θ ⊕ E) (x : ∀ t, X t) (y : ∀ t, Y t) : k :=
    Sum.elim (fun σ => weight pos f0 f1 f2 f3 wp wn σ x y)
      (fun e => legWeight f Q p v φ e x y) n
  have key := sum_prod_factors_eq g (fun t => ?_) (fun t => ?_) p b b' c c' hb hc'
  · simp only [Fintype.prod_sum_type] at key
    exact key
  · rcases hv t with ⟨⟨σ, hσ, hu⟩, hQ⟩ | ⟨hno, e, rfl, hQ⟩
    · refine ⟨Sum.inl σ, isLinearMap_weight_update_vector wp wn hd σ t hσ, ?_⟩
      rintro (σ' | e) hσ' x y w
      · exact weight_update_vector_of_not wp wn σ' t (fun h => hσ' (congrArg _ (hu σ' h))) x y w
      · by_cases he : f e = t
        · exact (if_pos (hQ e he)).trans (if_pos (hQ e he)).symm
        · simp only [g, Sum.elim_inr, legWeight, Function.update_of_ne he]
    · refine ⟨Sum.inr e, fun x y => ?_, ?_⟩
      · simp only [g, Sum.elim_inr, legWeight, if_neg hQ, Function.update_self]
        exact ⟨fun a b => by simp, fun c a => by simp⟩
      · rintro (σ' | e') he' x y w
        · exact weight_update_vector_of_not wp wn σ' _ (hno σ') x y w
        · have : f e' ≠ f e := fun h => he' (congrArg _ (f.injective h))
          simp only [g, Sum.elim_inr, legWeight, Function.update_of_ne this]
  · rcases hc t with ⟨⟨σ, hσ, hu⟩, hQ⟩ | ⟨hno, e, rfl, hQ⟩
    · refine ⟨Sum.inl σ, isLinearMap_weight_update_covector wp wn hd σ t hσ, ?_⟩
      rintro (σ' | e) hσ' x y w
      · exact weight_update_covector_of_not wp wn σ' t (fun h => hσ' (congrArg _ (hu σ' h))) x y w
      · by_cases he : f e = t
        · exact (if_neg (hQ e he)).trans (if_neg (hQ e he)).symm
        · simp only [g, Sum.elim_inr, legWeight, Function.update_of_ne he]
    · refine ⟨Sum.inr e, fun x y => ?_, ?_⟩
      · simp only [g, Sum.elim_inr, legWeight, if_pos hQ, Function.update_self]
        exact ⟨fun a b => by simp, fun c a => by simp⟩
      · rintro (σ' | e') he' x y w
        · exact weight_update_covector_of_not wp wn σ' _ (hno σ') x y w
        · have : f e' ≠ f e := fun h => he' (congrArg _ (f.injective h))
          simp only [g, Sum.elim_inr, legWeight, Function.update_of_ne this]

end FurtherTheory
