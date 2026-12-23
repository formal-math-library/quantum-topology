/-
The models of the tower of Birman–Murakami–Wenzl algebras and the quotients by the Markov trace.
-/
import Canon.Lemmas.BMW.MarkovModel.Level
import Canon.Lemmas.BMW.MarkovModel.Quotient
import Canon.Published2.BMW.MarkovQuotient
import Canon.Published2.BMW.Unitary

/-!
# Models of the tower of Birman–Murakami–Wenzl algebras

A model `BMW.MarkovModel r q B` has generators for all numbers of strands and a nondegenerate Markov
trace in one algebra `B`.  The official notions are the Markov trace `BWMAlgebra.IsMarkovTrace` and
the quotients `Published2.BMW.MarkovQuotient` by its annihilator ideals.  The algebra of `n` strands
of a model is such a quotient, and every Markov trace comes from a model.

## Main statements

* `Published2.Links.BMW.isMarkovTrace_iff_exists_model`: the traces of models are the Markov traces.
* `Published2.Links.BMW.levelEquiv`: the levels of a model are the quotients.
* `Published2.Links.BMW.exists_starMarkovModel_iff`: the models with an adjoint are those with
  unitary representations.
-/

noncomputable section

open BWMAlgebra

namespace Published2.Links.BMW

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B] (M : BMW.MarkovModel r q B) {n : ℕ}

/-- The map from the presented algebra to a model keeps the crossings. -/
@[simp]
theorem ofPresented_g (i : Fin (n - 1)) :
    M.ofPresented n (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i :
      BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) = M.G i :=
  lift_g (M.relations n) i

/-- The map from the presented algebra to a model keeps the cups over caps. -/
@[simp]
theorem ofPresented_e (i : Fin (n - 1)) :
    M.ofPresented n (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) = M.E i :=
  lift_e (M.relations n) i

/-- The maps from the presented algebras to a model are compatible with the tower. -/
theorem ofPresented_incl {k : ℕ} (h : n ≤ k)
    (x : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) :
    M.ofPresented k (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) h x) = M.ofPresented n x := by
  have h1 : (M.ofPresented k).comp (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) h) =
      M.ofPresented n :=
    algHom_ext (fun i => by simp) fun i => by simp
  exact DFunLike.congr_fun h1 x

/-- The trace of a model is the Markov trace of the presented algebras. -/
theorem isMarkovTrace_model :
    IsMarkovTrace r q fun n => M.tr ∘ₗ (M.ofPresented n).toLinearMap := by
  have hG : ∀ i, M.tr (M.G i) = (r : ℂ) / loopValue (r : ℂ) q := fun i => by
    have h := M.tr_mul_G i 1 (one_mem _)
    rwa [one_mul, M.tr_one, mul_one] at h
  have hE : ∀ i, M.tr (M.E i) = 1 / loopValue (r : ℂ) q := fun i => by
    have h := M.tr_mul_E i 1 (one_mem _)
    rwa [one_mul, M.tr_one, mul_one, ← one_div] at h
  refine ⟨fun n a b => by simp [M.tr_mul_comm], fun n => by simp [M.tr_one],
    fun n i => by simp [hG], fun n i => by simp [hE], fun n a b χ hχ => ?_⟩
  have hab : M.ofPresented (n + 1) b * M.ofPresented (n + 1) a ∈ M.level (n + 1) := by
    rw [← map_mul, ← M.range_ofPresented]
    exact ⟨_, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, ofPresented_incl]
  rw [M.tr_mul_comm, ← mul_assoc, M.tr_mul_comm (M.ofPresented (n + 1) a)]
  rcases hχ with rfl | rfl | rfl
  · rw [ofPresented_g, Fin.val_last, M.tr_mul_G n _ hab, hG, mul_comm]
  · rw [ofPresented_e, Fin.val_last, M.tr_mul_E n _ hab, hE, mul_comm, one_div]
  · rw [map_one, mul_one, M.tr_one, mul_one]

/-- **The traces of models are the Markov traces.** -/
theorem isMarkovTrace_iff_exists_model
    {tr : ∀ n, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₗ[ℂ] ℂ} :
    IsMarkovTrace r q tr ↔ ∃ (B : Type) (_ : Ring B) (_ : Algebra ℂ B)
      (M : BMW.MarkovModel r q B), ∀ n, tr n = M.tr ∘ₗ (M.ofPresented n).toLinearMap := by
  constructor
  · intro h
    obtain ⟨B, _, _, M, π, -, hg, he, htr, -⟩ := h.exists_markovModel
    refine ⟨B, _, _, M, fun n => LinearMap.ext fun x => ?_⟩
    have hπ : π n = M.ofPresented n :=
      algHom_ext (fun i => by rw [hg, ofPresented_g]) fun i => by rw [he, ofPresented_e]
    rw [← htr, hπ]
    rfl
  · rintro ⟨B, _, _, M, h⟩
    rw [funext h]
    exact isMarkovTrace_model M

/-- The annihilator ideal of the trace consists of the elements that a model does not see. -/
theorem ringCon_annihilator_eq_ker (n : ℕ) :
    (TraceFunctional.annihilator (M.tr ∘ₗ (M.ofPresented n).toLinearMap)
      ((isMarkovTrace_model M).map_mul_comm n)).ringCon =
        RingCon.ker (M.ofPresented n : _ →+* B) := by
  refine RingCon.ext fun a b => ((TwoSidedIdeal.rel_iff _ a b).trans
    (TwoSidedIdeal.mem_mk' ..)).trans ?_
  rw [RingCon.ker_apply]
  constructor
  · intro h
    have hab : M.ofPresented n (a - b) ∈ M.level n := M.range_ofPresented n ▸ ⟨_, rfl⟩
    have h0 := M.nondegenerate n _ hab fun c hc => by
      obtain ⟨c, rfl⟩ : c ∈ (M.ofPresented n).range := (M.range_ofPresented n).symm ▸ hc
      refine (M.tr_mul_comm _ _).trans ?_
      simpa using h c
    rwa [map_sub, sub_eq_zero] at h0
  · intro h c
    have h' : M.ofPresented n a = M.ofPresented n b := h
    simp [h']

/-- **The algebra of `n` strands of a model** is the quotient of the presented algebra by the
annihilator ideal of its Markov trace. -/
def levelEquiv (n : ℕ) : BMW.MarkovQuotient (isMarkovTrace_model M) n ≃ₐ[ℂ] M.level n :=
  (RingCon.congrₐ ℂ .refl (ringCon_annihilator_eq_ker M n)).trans
    ((RingCon.quotientKerEquivRangeₐ (M.ofPresented n)).trans
      (Subalgebra.equivOfEq _ _ (M.range_ofPresented n)))

/-- The equivalence is that of the map from the presented algebra to the model: it keeps the
generators. -/
theorem levelEquiv_coe (x : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) :
    (levelEquiv M n (x : BMW.MarkovQuotient (isMarkovTrace_model M) n) : B) = M.ofPresented n x :=
  rfl

/-- **Models with an adjoint.** A model on a `*`-algebra is one with an adjoint exactly if the
representations of the presented algebras are unitary and the trace of an adjoint is the
conjugate. -/
theorem exists_starMarkovModel_iff [StarRing B] [StarModule ℂ B] :
    (∃ S : BMW.StarMarkovModel r q B, S.toMarkovModel = M) ↔
      (∀ n, BMW.IsUnitary (M.ofPresented n)) ∧ ∀ a, M.tr (star a) = star (M.tr a) := by
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨fun n i => ⟨?_, ?_⟩, S.tr_star⟩
    · rw [ofPresented_g, Unitary.mem_iff, S.star_G]
      exact ⟨Units.inv_mul _, Units.mul_inv _⟩
    · rw [ofPresented_e]
      exact S.star_E i
  · rintro ⟨h, htr⟩
    refine ⟨{ M with star_G := fun i => ?_, star_E := fun i => ?_, tr_star := htr }, rfl⟩
    · have h1 := (h (i + 2) (Fin.last i)).1
      rw [ofPresented_g, Unitary.mem_iff] at h1
      exact Units.eq_inv_of_mul_eq_one_left h1.2
    · have h1 := (h (i + 2) (Fin.last i)).2
      rw [ofPresented_e] at h1
      exact h1

end Published2.Links.BMW
