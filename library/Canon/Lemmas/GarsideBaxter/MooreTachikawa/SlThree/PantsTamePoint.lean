/-
The symmetries of the SL₃ pants carry points with tame fibres to such points.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Bracket
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.LegAction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Pants
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsSymmetries

/-!
# Moving points of the trinion

An automorphism of the functions on the trinion that preserves the span of the moments carries
tangent vectors killing the moments and fibres of the moments to such vectors and fibres.  This
applies to permutations of the legs, to the duality and to matrices on a leg.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.IsTamePoint χ`: a tangent vector at `χ` killing the
  moments kills the functions that vanish on their fibre.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.IsTamePoint.of_subst`: automorphisms carry such points.
* `GarsideBaxter.MooreTachikawa.SlThree.IsTamePoint.of_legPerm`,
  `GarsideBaxter.MooreTachikawa.SlThree.IsTamePoint.of_legAct`,
  `GarsideBaxter.MooreTachikawa.SlThree.IsTamePoint.of_dualVar`: the three kinds of moves.
-/

noncomputable section

open MvPolynomial Matrix Function

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- A tangent vector at the point that kills the moments kills every function vanishing on their
fibre. -/
def IsTamePoint (χ : PantsFunctions →ₐ[ℂ] ℂ) : Prop :=
  ∀ v : PantsFunctions →ₗ[ℂ] ℂ, IsTangentAt χ v → (∀ l i j, v (coord (.moment l i j)) = 0) →
    ∀ f, (∀ χ' : PantsFunctions →ₐ[ℂ] ℂ,
      (∀ l i j, χ' (coord (.moment l i j)) = χ (coord (.moment l i j))) → χ' f = 0) → v f = 0

/-- The span of the coordinates of the moments. -/
def momentSpan : Submodule ℂ VarPolynomial :=
  Submodule.span ℂ (Set.range fun p : Fin 3 × Fin 3 × Fin 3 ↦ X (.moment p.1 p.2.1 p.2.2))

/-- A coordinate of a moment lies in their span. -/
theorem X_moment_mem_momentSpan (l i j : Fin 3) :
    (X (.moment l i j) : VarPolynomial) ∈ momentSpan :=
  Submodule.subset_span ⟨(l, i, j), rfl⟩

/-- Two linear maps that agree on the moments agree on their span. -/
theorem eq_of_mem_momentSpan {M : Type} [AddCommGroup M] [Module ℂ M]
    {F F' : VarPolynomial →ₗ[ℂ] M} (h : ∀ l i j, F (X (.moment l i j)) = F' (X (.moment l i j)))
    {p : VarPolynomial} (hp : p ∈ momentSpan) : F p = F' p :=
  LinearMap.eqOn_span (f := F) (g := F') (s := Set.range fun p : Fin 3 × Fin 3 × Fin 3 ↦
    (X (.moment p.1 p.2.1 p.2.2) : VarPolynomial))
    (fun _ hy ↦ by obtain ⟨a, rfl⟩ := hy; exact h a.1 a.2.1 a.2.2) hp

/-- An automorphism preserving the ideal and the span of the moments carries tame points to tame
points. -/
theorem IsTamePoint.of_subst {χ : PantsFunctions →ₐ[ℂ] ℂ}
    (φ φ' : VarPolynomial →ₐ[ℂ] VarPolynomial)
    (hφ : ∀ p ∈ pantsIdeal, φ p ∈ pantsIdeal) (hφ' : ∀ p ∈ pantsIdeal, φ' p ∈ pantsIdeal)
    (hinv : ∀ x, φ (φ' (X x)) = X x) (hm : ∀ l i j, φ (X (.moment l i j)) ∈ momentSpan)
    (hm' : ∀ l i j, φ' (X (.moment l i j)) ∈ momentSpan)
    (h : ∀ χ' : PantsFunctions →ₐ[ℂ] ℂ,
      (∀ x, χ' (coord x) = aeval (χ ∘ coord) (φ (X x))) → IsTamePoint χ') :
    IsTamePoint χ := by
  intro v hv hμ f hf
  let mk := Ideal.Quotient.mkₐ ℂ pantsIdeal
  let ψ : PantsFunctions →ₐ[ℂ] PantsFunctions := Ideal.quotientMapₐ pantsIdeal φ hφ
  let ψ' : PantsFunctions →ₐ[ℂ] PantsFunctions := Ideal.quotientMapₐ pantsIdeal φ' hφ'
  have hψ : ∀ p, ψ (mk p) = mk (φ p) := fun p ↦ rfl
  have hψ' : ∀ p, ψ' (mk p) = mk (φ' p) := fun p ↦ rfl
  have hval : ∀ (χ₁ : PantsFunctions →ₐ[ℂ] ℂ) p, χ₁ (mk p) = aeval (χ₁ ∘ coord) p := fun χ₁ p ↦
    DFunLike.congr_fun (aeval_unique (χ₁.comp mk)) p
  obtain ⟨p, rfl⟩ : ∃ p, mk p = f := Ideal.Quotient.mk_surjective f
  have hid : φ.comp φ' = AlgHom.id ℂ _ := MvPolynomial.algHom_ext hinv
  have e : mk p = ψ (ψ' (mk p)) := by
    rw [hψ', hψ, ← AlgHom.comp_apply φ φ', hid, AlgHom.id_apply]
  rw [e]
  refine h (χ.comp ψ) (fun x ↦ (congrArg χ (hψ (X x))).trans (hval χ _)) (v ∘ₗ ψ.toLinearMap)
    (fun a b ↦ by simp [hv _ _]) (fun l i j ↦ ?_) (ψ' (mk p)) fun χ₁ hχ₁ ↦ ?_
  · exact (eq_of_mem_momentSpan (F := v ∘ₗ mk.toLinearMap) (F' := 0) (fun l i j ↦ hμ l i j)
      (hm l i j))
  · refine hf (χ₁.comp ψ') fun l i j ↦ ?_
    refine (eq_of_mem_momentSpan (F := χ₁.toLinearMap ∘ₗ mk.toLinearMap)
      (F' := (χ.comp ψ).toLinearMap ∘ₗ mk.toLinearMap) hχ₁ (hm' l i j)).trans ?_
    show χ (ψ (mk (φ' (X (.moment l i j))))) = _
    rw [hψ, hinv]
    rfl

/-- A permutation of the legs carries tame points to tame points. -/
theorem IsTamePoint.of_legPerm {χ : PantsFunctions →ₐ[ℂ] ℂ} (σ : Equiv.Perm (Fin 3))
    (h : ∀ χ' : PantsFunctions →ₐ[ℂ] ℂ,
      (∀ x, χ' (coord x) = χ (coord (legPerm σ x))) → IsTamePoint χ') :
    IsTamePoint χ := by
  refine .of_subst (rename (legPerm σ)) (rename (legPerm σ.symm))
    (fun p ↦ rename_legPerm_mem σ) (fun p ↦ rename_legPerm_mem σ.symm)
    (fun x ↦ ?_) (fun l i j ↦ ?_) (fun l i j ↦ ?_) fun χ' hχ' ↦ h χ' fun x ↦ ?_
  · cases x <;> simp [legPerm, Function.comp_def]
  · simpa [legPerm] using X_moment_mem_momentSpan (σ l) i j
  · simpa [legPerm] using X_moment_mem_momentSpan (σ.symm l) i j
  · simpa using hχ' x

/-- The duality carries tame points to tame points. -/
theorem IsTamePoint.of_dualVar {χ : PantsFunctions →ₐ[ℂ] ℂ}
    (h : ∀ χ' : PantsFunctions →ₐ[ℂ] ℂ,
      (∀ x, χ' (coord x) = -χ (coord (dualVar x))) → IsTamePoint χ') :
    IsTamePoint χ := by
  refine .of_subst dualHom dualHom
    (fun p ↦ dualHom_mem_pantsIdeal) (fun p ↦ dualHom_mem_pantsIdeal) (fun x ↦ ?_)
    (fun l i j ↦ ?_) (fun l i j ↦ ?_) fun χ' hχ' ↦ h χ' fun x ↦ ?_
  · cases x <;> simp [dualVar]
  · simpa [dualVar] using X_moment_mem_momentSpan l j i
  · simpa [dualVar] using X_moment_mem_momentSpan l j i
  · simpa using hχ' x

/-- A matrix on a leg moves a moment within their span. -/
theorem legAct_X_moment_mem_momentSpan (r : Fin 3) (g : SpecialLinearGroup (Fin 3) ℂ)
    (l i j : Fin 3) : legAct r g (X (.moment l i j)) ∈ momentSpan := by
  rw [legAct_X]
  simp only [legVar]
  split_ifs with hl
  · rw [show (g.1.map (algebraMap ℂ VarPolynomial)).adjugate =
      g.1.adjugate.map (algebraMap ℂ VarPolynomial) from
      ((algebraMap ℂ VarPolynomial).map_adjugate g.1).symm]
    simp only [Matrix.mul_apply, Matrix.map_apply, momentMatrix, of_apply, Finset.sum_mul,
      MvPolynomial.algebraMap_eq]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
    rw [show C (g.1.adjugate i b) * X (.moment l b a) * C (g.1 a j) =
      (g.1.adjugate i b * g.1 a j) • (X (.moment l b a) : VarPolynomial) by
        rw [MvPolynomial.smul_eq_C_mul, map_mul]; ring]
    exact Submodule.smul_mem _ _ (X_moment_mem_momentSpan l b a)
  · exact X_moment_mem_momentSpan l i j

/-- A matrix of determinant one on a leg carries tame points to tame points. -/
theorem IsTamePoint.of_legAct {χ : PantsFunctions →ₐ[ℂ] ℂ} (r : Fin 3)
    (g : SpecialLinearGroup (Fin 3) ℂ)
    (h : ∀ χ' : PantsFunctions →ₐ[ℂ] ℂ,
      (∀ x, χ' (coord x) = legVar r g.1 (χ ∘ coord) x) → IsTamePoint χ') :
    IsTamePoint χ := by
  refine .of_subst (legAct r g) (legAct r g⁻¹) (fun p ↦ legAct_mem_pantsIdeal r g)
    (fun p ↦ legAct_mem_pantsIdeal r g⁻¹) (fun x ↦ ?_)
    (legAct_X_moment_mem_momentSpan r g) (legAct_X_moment_mem_momentSpan r g⁻¹)
    fun χ' hχ' ↦ h χ' fun x ↦ ?_
  · rw [← legAct_mul, mul_inv_cancel, legAct_X, SpecialLinearGroup.coe_one,
      Matrix.map_one _ (map_zero _) (map_one _), legVar_one]
  · rw [hχ', algHom_legAct_X, show aeval (χ ∘ coord) ∘ X = χ ∘ coord from funext (aeval_X _),
      Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id]

end GarsideBaxter.MooreTachikawa.SlThree
