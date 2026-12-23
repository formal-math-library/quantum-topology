import Canon.Lemmas.Links2.PlumbingLMO.Pairing

/-!
# The Gaussian integral of a plumbing tree under a blow-up

A new leaf of framing `±1` is integrated out with `Published2.PlumbingLMO.pairingSeries_leaf`.

## Main result

* `Published2.PlumbingLMO.gaussianIntegral_blowUp`: the integral gains a power of `exp θ`.
-/

noncomputable section

namespace Published2.PlumbingLMO

open Jacobi Jacobi.GaussianParts GradedCompletion Matrix FurtherTheory.UnitaryPlumbing

variable {s : ℕ}

/-- The inverse of a linking matrix with a new leaf of framing `ε = ±1`. -/
theorem inv_eq_leafInverse {M : Matrix (Colour s) (Colour s) ℂ}
    {M' : Matrix (Colour (s + 1)) (Colour (s + 1)) ℂ} (hM : IsUnit M.det) {v : Colour s} {ε : ℂ}
    (hε : ε * ε = 1)
    (h₁ : ∀ i j : Fin s, M' i.castSucc j.castSucc = M i j + if i = v ∧ j = v then ε else 0)
    (h₂ : ∀ i : Fin s, M' i.castSucc (Fin.last s) = if i = v then 1 else 0)
    (h₃ : ∀ j : Fin s, M' (Fin.last s) j.castSucc = if j = v then 1 else 0)
    (h₄ : M' (Fin.last s) (Fin.last s) = ε) :
    M'⁻¹ = leafInverse M⁻¹ v ε (ε + M⁻¹ v v) := by
  have hA : ∀ i j, ∑ k, M i k * M⁻¹ k j = (1 : Matrix (Fin s) (Fin s) ℂ) i j := fun i j => by
    rw [← Matrix.mul_nonsing_inv M hM, Matrix.mul_apply]
  have hv : ∀ (i : Fin s) (g : Fin s → ℂ),
      ∑ k, (if i = v ∧ k = v then ε else 0) * g k = if i = v then ε * g v else 0 := fun i g => by
    by_cases h : i = v <;> simp [h]
  refine Matrix.inv_eq_right_inv (Matrix.ext fun a b => ?_)
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last =>
      simp only [leafInverse, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, h₃, h₄, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply_eq]
      linear_combination hε
    | cast j =>
      simp only [leafInverse, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, h₃, h₄, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
      linear_combination (-M⁻¹ v j) * hε
  | cast i =>
    induction b using Fin.lastCases with
    | last =>
      simp only [leafInverse, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, h₁, h₂, add_mul,
        Finset.sum_add_distrib, hv, Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
      have h := hA i v
      have h' : ∑ k, M i k * (-ε * M⁻¹ k v) = -ε * (1 : Matrix (Fin s) (Fin s) ℂ) i v := by
        rw [← h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h', Matrix.one_apply]
      split_ifs
      · linear_combination (-M⁻¹ v v) * hε
      · ring
    | cast j =>
      simp only [leafInverse, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, h₁, h₂, add_mul,
        Finset.sum_add_distrib, hv, hA]
      rw [Matrix.one_apply, Matrix.one_apply]
      simp only [Fin.castSucc_inj]
      split_ifs <;> ring

/-- The inverse of the linking matrix of a blow-up. -/
theorem inv_linkingMatrix_blowUp {Γ : Plumbing.Graph s} {Γ' : Plumbing.Graph (s + 1)} {v : Fin s} {ε : ℤ}
    (h : IsBlowUpAt Γ Γ' v ε) (hε : ε * ε = 1) (hΓ : Γ.linkingMatrix.det ≠ 0) :
    (Γ'.linkingMatrix.map (Int.cast : ℤ → ℂ))⁻¹ =
      leafInverse (Γ.linkingMatrix.map (Int.cast : ℤ → ℂ))⁻¹ v ε
        (ε + (Γ.linkingMatrix.map (Int.cast : ℤ → ℂ))⁻¹ v v) := by
  refine inv_eq_leafInverse ?_ (by exact_mod_cast hε) (fun i j => ?_) (fun i => ?_) (fun j => ?_) ?_
  · rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast hΓ
  · simp only [Plumbing.Graph.linkingMatrix, Matrix.map_apply, Matrix.of_apply, Fin.castSucc_inj, h.adj_old,
      h.weight_old]
    by_cases e : i = j
    · subst e
      by_cases hi : i = v <;> simp [hi]
    · have : ¬ (i = v ∧ j = v) := fun h => e (h.1.trans h.2.symm)
      by_cases ha : Γ.graph.Adj i j
      · simp [e, this, ha, (h.adj_old i j).2 ha]
      · simp [e, this, ha, mt (h.adj_old i j).1 ha]
  · simp [Plumbing.Graph.linkingMatrix, h.adj_new, Fin.castSucc_ne_last, apply_ite (Int.cast : ℤ → ℂ)]
  · simp [Plumbing.Graph.linkingMatrix, h.adj_new, (Fin.castSucc_ne_last _).symm,
      Γ'.graph.adj_comm (Fin.last s), apply_ite (Int.cast : ℤ → ℂ)]
  · simp [Plumbing.Graph.linkingMatrix, h.weight_new]

/-- A product of series without struts has no struts. -/
theorem component_list_prod_mem {S : Set (Colour s)}
    {l : List (GradedCompletion (TangleSpace.degreePart ℂ (colourKinds s)))}
    (h : ∀ X ∈ l, ∀ d, component _ d X ∈ strutlessPart ℂ S d) (d : ℕ) :
    component _ d l.prod ∈ strutlessPart ℂ S d := by
  induction l generalizing d with
  | nil =>
    rw [List.prod_nil, component_one]
    split_ifs with h
    · exact h ▸ one_mem_strutlessPart _
    · exact Submodule.zero_mem _
  | cons X l ih =>
    rw [List.prod_cons]
    exact Aarhus.component_mul_mem_strutlessPart (h X List.mem_cons_self)
      (ih fun Y hY => h Y (List.mem_cons_of_mem X hY)) d

/-- A power of a series without struts has no struts. -/
theorem component_pow_mem {S : Set (Colour s)}
    {X : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds s))}
    (h : ∀ d, component _ d X ∈ strutlessPart ℂ S d) (n d : ℕ) :
    component _ d (X ^ n) ∈ strutlessPart ℂ S d := by
  rw [← List.prod_replicate]
  exact component_list_prod_mem (fun Y hY => List.eq_of_mem_replicate hY ▸ h) d

/-- The Gaussian integral of a product of wheels elements after a blow-up. -/
theorem gaussianIntegral_blowUp {Γ : Plumbing.Graph s} {Γ' : Plumbing.Graph (s + 1)} {v : Fin s} {ε : ℤ}
    (h : IsBlowUpAt Γ Γ' v ε) (hε : ε = 1 ∨ ε = -1) (hΓ : Γ.linkingMatrix.det ≠ 0) :
    gaussianIntegral (Γ'.linkingMatrix.map (Int.cast : ℤ → ℂ))
        (quadraticExp (Γ'.linkingMatrix.map (Int.cast : ℤ → ℂ)) * wheelPowers Γ'.degree) =
      Aarhus.thetaExp (-ε / 48) * gaussianIntegral (Γ.linkingMatrix.map (Int.cast : ℤ → ℂ))
        (quadraticExp (Γ.linkingMatrix.map (Int.cast : ℤ → ℂ)) * wheelPowers Γ.degree) := by
  have hsymm : (Γ.linkingMatrix.map (Int.cast : ℤ → ℂ)).IsSymm := Γ.linkingMatrix_isSymm.map _
  have hε' : (ε : ℂ) = 1 ∨ (ε : ℂ) = -1 := hε.imp (fun h => by simp [h]) fun h => by simp [h]
  have hdeg := h.degree_eq
  rw [gaussianIntegral_eq_pairingSeries, gaussianIntegral_eq_pairingSeries,
    gaussianPerturbation_quadraticExp_mul, gaussianPerturbation_quadraticExp_mul,
    inv_linkingMatrix_blowUp h (by rcases hε with rfl | rfl <;> rfl) hΓ,
    wheelPowers_leaf (v := v) (f := Γ.degree) (fun i => by exact_mod_cast hdeg.1 i) (by exact_mod_cast hdeg.2)]
  refine pairingSeries_leaf hsymm.inv v hε' (fun d => ?_) ?_
  · refine Aarhus.component_mul_mem_strutlessPart (fun d => strutlessPart_mono ?_ d
      (component_invWheelsColour_mem _ d)) (fun d => ?_) d
    · simp
    · rw [wheelPowers, map_list_prod, List.map_ofFn]
      refine component_list_prod_mem (fun X hX => ?_) d
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hX
      rw [Function.comp_apply, map_mul, map_pow, map_pow, inverse_wheelsColour,
        map_recolourHom_wheelsColour, map_recolourHom_invWheelsColour]
      exact Aarhus.component_mul_mem_strutlessPart
        (component_pow_mem (fun d => strutlessPart_mono (by simp) d (component_wheelsColour_mem _ d)) 2)
        (component_pow_mem (fun d => strutlessPart_mono (by simp) d
          (component_invWheelsColour_mem _ d)) _)
  · rw [← mul_assoc, wheelsColour_mul_invWheelsColour, one_mul]

end Published2.PlumbingLMO

end
