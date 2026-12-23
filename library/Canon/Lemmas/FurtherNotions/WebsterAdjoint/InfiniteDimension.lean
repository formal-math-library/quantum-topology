import Canon.Lemmas.FurtherNotions.WebsterAdjoint.Independence
import Canon.Lemmas.FurtherNotions.WebsterAdjoint.PeriodicComplex
import Canon.Lemmas.FoamCategories.Webster.MiddleRep
import Canon.Lemmas.FloerLinks.Webster.PairClass

/-!
# A pair of ends of infinite projective dimension

For `𝔰𝔩₂` the module of a pair of ends of weight `2` has no finite projective resolution: a periodic
exact complex of diagrams would stay exact on it.

## Main results

* `FurtherNotions.WebsterTwoTwo.not_hasProjectiveDimensionLT`: no finite projective resolution.
-/

universe v

open CategoryTheory

noncomputable section

namespace FurtherNotions.WebsterTwoTwo

open KLR KLR.CupCap QuantumGroup FoamCat.Webster FloerLinks.Webster

variable {C : CartanDatum (Fin 1)} {k : Type v} [Field k]
  {Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]

/-- A left ideal kills a vector when its generators do. -/
theorem mulVec_eq_zero_of_mem_span {A : Type*} [Ring A] [Algebra k A]
    (ρ : A →ₐ[k] Matrix (Fin 2) (Fin 2) k) (v : Fin 2 → k) {S : Set A}
    (h : ∀ z ∈ S, (ρ z).mulVec v = 0) {z : A} (hz : z ∈ Submodule.span A S) :
    (ρ z).mulVec v = 0 := by
  refine Submodule.span_induction h ?_ (fun z z' _ _ hz hz' => ?_) (fun a z _ hz => ?_) hz
  · rw [map_zero, Matrix.zero_mulVec]
  · rw [map_add, Matrix.add_mulVec, hz, hz', add_zero]
  · rw [smul_eq_mul, map_mul, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

/-- If a left ideal contains `1 - E` and the homogeneous elements `e y E`, it contains all `e y`. -/
theorem mul_mem_span_of_homogeneous {A : Type*} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    (h𝒜 : ⨆ n, 𝒜 n = ⊤) {S : Set A} {e E : A} (h1 : 1 - E ∈ S)
    (h2 : ∀ n, ∀ y ∈ 𝒜 n, e * y * E ∈ S) (y : A) : e * y ∈ Submodule.span A S := by
  have h3 : e * y * E ∈ Submodule.span A S :=
    Submodule.iSup_induction (motive := fun y => e * y * E ∈ Submodule.span A S) 𝒜
      (h𝒜 ▸ Submodule.mem_top) (fun n y hy => Submodule.subset_span (h2 n y hy))
      (by rw [mul_zero, zero_mul]; exact zero_mem _)
      fun y y' hy hy' => by rw [mul_add, add_mul]; exact add_mem hy hy'
  have h4 := add_mem (Submodule.smul_mem _ (e * y) (Submodule.subset_span h1)) h3
  rwa [smul_eq_mul, mul_sub, mul_one, sub_add_cancel] at h4

/-- A diagram with a black strand behind both red ones at the top acts as zero on the module of a
pair. -/
theorem idem_smul_eq_zero {w : List (Fin 1)} {lam mu : Fin 1 → ℕ}
    {s : StendhalTriple ![lam, mu] (content C w lam)}
    (hs : (s.kappa 1 : ℕ) < Multiset.card (content C w lam)) (x : (pairObj C D Q w lam mu).obj) :
    TensorProductAlgebra.idem Q ![lam, mu] s • x = 0 := by
  obtain ⟨z, rfl⟩ := pairClass_surjective C D Q w lam mu x
  refine (smul_pairClass C D Q w lam mu _ z).trans ((pairClass_eq_zero C D Q w lam mu).2 ?_)
  exact mul_mem_span_of_homogeneous (S := killed C Q D w lam mu) (E := boxIdem C Q w lam mu)
    (TensorProductAlgebra.iSup_grading Q _ (form C D) (symmetrizer C D)) (Or.inl rfl)
    (fun n y hy => Or.inr ⟨s, hs, n, y, hy, rfl⟩) z

/-- The class of the straight diagram in the module of two ends of weight `2` is not zero. -/
theorem pairClass_one_ne_zero (hν : Multiset.card (content C [0] fun _ => 2) = 2) :
    pairClass C D Q [0] (fun _ => 2) (fun _ => 2) 1 ≠ 0 := fun h => by
  let ρ := MiddleRep.rep Q (lam := ![fun _ => 2, fun _ => 2]) hν (fun _ => le_rfl) fun _ => le_rfl
  let v : Fin 2 → k := ![1, 0]
  have hbox : ρ (boxIdem C Q [0] (fun _ => 2) fun _ => 2) = MiddleRep.P k * MiddleRep.X k :=
    MiddleRep.rep_boxIdem C Q 0 (fun _ => 2) hν fun _ => le_rfl
  have hv : (MiddleRep.P k * MiddleRep.X k).mulVec v = v := by
    ext a
    fin_cases a <;> simp [MiddleRep.P, MiddleRep.X, Matrix.mulVec, dotProduct, v]
  have key : ∀ z ∈ killed C Q D [0] (fun _ => 2) fun _ => 2, (ρ z).mulVec v = 0 := by
    rintro z (rfl | ⟨s, hs, n, y, -, rfl⟩)
    · rw [map_sub, map_one, hbox, Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_self]
    · have h0 : ρ (TensorProductAlgebra.idem Q ![fun _ => 2, fun _ => 2] s) = 0 :=
        (MiddleRep.rep_mk Q hν _ _ _).trans ((MiddleRep.stendhalRep_gen Q hν _ _ _).trans
          (if_neg fun h => hs.ne h.2))
      rw [map_mul, map_mul, h0, zero_mul, zero_mul, Matrix.zero_mulVec]
  have h1 := mulVec_eq_zero_of_mem_span ρ v key
    ((pairClass_eq_zero C D Q [0] (fun _ => 2) fun _ => 2).1 h)
  rw [map_one, Matrix.one_mulVec] at h1
  exact one_ne_zero (congrFun h1 0)

/-- If the periodic complex is exact on a module on which the diagrams other than those that end in
`a 2` act as zero, the module is zero. -/
theorem Diagrams.eq_zero_of_liftsKernel {A : Type*} [Ring A] [Algebra k A] {E : Diagrams k A}
    {M : Type*} [AddCommGroup M] [Module A M] (h0 : ∀ z : M, E.a 0 • z = 0)
    (h1 : ∀ z : M, E.a 1 • z = 0) (h : LiftsKernel (E.a 1 + E.a 2) E.q E.p M) (z : M) : z = 0 := by
  have hf : ∀ z : M, E.f • z = 0 := fun z => by rw [← E.a_f, mul_smul, h1]
  have hv : ∀ z : M, E.v • z = 0 := fun z => by rw [← E.v_a, mul_smul, h1, smul_zero]
  have hq : ∀ z : M, E.q • z = 0 := fun z => by
    simp only [Diagrams.q, add_smul, sub_smul, mul_smul, h1, hf, hv, smul_zero, sub_zero, add_zero]
  have hp : ∀ z : M, E.p • z = -(E.x • E.a 2 • z + E.x • E.a 2 • z) := fun z => by
    simp only [Diagrams.p, add_smul, sub_smul, mul_smul, h1, hf, hv, smul_zero, zero_sub, add_zero]
  have h2 : ∀ z : M, ∃ z' : M, E.a 2 • z = -(E.x • E.a 2 • z' + E.x • E.a 2 • z') := fun z => by
    obtain ⟨z', hz'⟩ := h z (hq z)
    rw [add_smul, h1, zero_add, hp] at hz'
    exact ⟨z', hz'⟩
  have hx : ∀ z : M, E.x • E.x • E.a 2 • z = 0 := fun z => by
    rw [← mul_smul, ← mul_smul, mul_assoc, E.x_x_two, zero_smul]
  have h3 : ∀ z : M, E.x • E.a 2 • z = 0 := fun z => by
    obtain ⟨z', hz'⟩ := h2 z
    rw [hz', smul_neg, smul_add, hx, add_zero, neg_zero]
  have h4 : ∀ z : M, E.a 2 • z = 0 := fun z => by
    obtain ⟨z', hz'⟩ := h2 z
    rw [hz', h3, add_zero, neg_zero]
  rw [← one_smul A z, ← E.idem.complete, Fin.sum_univ_three, add_smul, add_smul, h0, h1, h4,
    add_zero, add_zero]

/-- **The module of two ends of weight `2` has no finite projective resolution.** -/
theorem not_hasProjectiveDimensionLT (hν : Multiset.card (content C [0] fun _ => 2) = 2) (n : ℕ) :
    ¬HasProjectiveDimensionLT (pairObj C D Q [0] (fun _ => 2) fun _ => 2) n := fun h => by
  have hind := isIndependent_blockDiagrams Q hν
  have h2 := (liftsKernel_of_hasProjectiveDimensionLT (C := C) (D := D) Diagrams.p_mul_q
    Diagrams.q_mul_p Diagrams.a_mul_p Diagrams.a_mul_q hind.exists_eq_q_mul hind.exists_eq_p_mul n
    (pairObj C D Q [0] (fun _ => 2) fun _ => 2)).2
  refine pairClass_one_ne_zero (C := C) (D := D) (Q := Q) hν
    (Diagrams.eq_zero_of_liftsKernel (fun z => ?_) (fun z => ?_) h2 _)
  · exact idem_smul_eq_zero (by rw [place_kappa_one]; omega) z
  · exact idem_smul_eq_zero (by rw [place_kappa_one]; omega) z

end FurtherNotions.WebsterTwoTwo
