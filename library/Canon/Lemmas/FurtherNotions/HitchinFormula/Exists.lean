/-
Operators with Hitchin's explicit formula exist.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Reduction
import Canon.Lemmas.FurtherNotions.HitchinFormula.Operator
import Canon.Lemmas.FurtherNotions.HitchinFormula.Tensor

/-!
# Operators with Hitchin's formula

Hitchin's formula for the operators of the tangent vectors of Teichmüller space asks for a function
on the moduli space for every point of Teichmüller space, and for a tangent vector turned by `√-1`.
When the functions are differentiable along paths and the turned vectors exist, so do the operators.

## Main definition and results

* `FurtherNotions.HitchinFormula.IsFormulaFamily`: operators given by the formula with given functions.
* `FurtherNotions.HitchinFormula.exists_isFormulaFamily`: they exist.
* `FurtherNotions.HitchinFormula.IsFormulaFamily.isHitchinFormula`: for the Ricci potentials.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {g n N : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The operators `u` are given by Hitchin's formula of level `k`, with the functions `F` in place
of the Ricci potentials. -/
def IsFormulaFamily (k : ℕ+)
    (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ)
    (u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)) : Prop :=
  ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ (G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ))
    (f : irreducibleModuli g n d → ℂ) (c' : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc' : IsSmoothMarkingCurve c'),
    Q.IsHitchinTensor c hc t G ∧ c' t = c t ∧
    (∀ m, IsRotatedVariation (Q.complexStructure (c t) (hc.1 t) m)
      (Q.complexStructureVariation c hc t m) (Q.complexStructureVariation c' hc' t m)) ∧
    (∀ m, IsHolomorphicDerivative (fun τ => F (c τ) m) (fun τ => F (c' τ) m) (f m) t) ∧
    ∀ s ∈ Q.smoothSections k, ∀ (p : IrrTotal Q) (N : ℕ)
      (a : Fin N → Fin N → irreducibleModuli g n d → ℂ) (H : Fin N → irreducibleModuli g n d → ℝ)
      (W : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
      IsHamiltonianDecomposition Q G p a H W →
        u (c t) (markingVelocity c t) s p = hitchinFormulaValue (Q.cov k) k (ricciConstant n d)
          (fun i j q => a i j (Q.projIrr q)) W
          (fun j => (Q.dFunction (F (c t)) (Q.projIrr p) (Q.dproj p (W j p)) : ℂ))
          (f (Q.projIrr p)) s p

variable {Q}

/-- Operators given by the formula with the Ricci potentials are those of Hitchin's formula. -/
theorem IsFormulaFamily.isHitchinFormula {k : ℕ+}
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} (hu : IsFormulaFamily Q k F u)
    (hF : Q.AreRicciPotentials F) : Q.IsHitchinFormula k u := by
  refine ⟨F, hF, fun c hc t => ?_⟩
  obtain ⟨G, f, c', hc', hG, hct, hrot, hf, h⟩ := hu c hc t
  exact ⟨G, f, c', hc', hG, hct, hrot, hf, fun s hs p N a H W ha hH hW hGW =>
    h s hs p N a H W ⟨ha, hH, hW, hGW⟩⟩

/-- The formula uses the functions at the points of Teichmüller space only. -/
theorem IsFormulaFamily.congr {k : ℕ+}
    {F F' : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} (hu : IsFormulaFamily Q k F u)
    (hF : ∀ h, IsTeichmullerPoint h → F h = F' h) : IsFormulaFamily Q k F' u := fun c hc t => by
  obtain ⟨G, f, c', hc', hG, hct, hrot, hf, h⟩ := hu c hc t
  simp only [hF _ (hc.1 _), hF _ (hc'.1 _)] at hf h
  exact ⟨G, f, c', hc', hG, hct, hrot, hf, h⟩

/-- The variation of the complex structure depends only on the tangent vector of the path. -/
theorem complexStructureVariation_congr (C : TeichmullerCoordinates g N)
    {c c' : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    (hc' : IsSmoothMarkingCurve c') {t t' : ℝ} (h : c t = c' t')
    (hv : markingVelocity c t = markingVelocity c' t') (m : irreducibleModuli g n d) :
    Q.complexStructureVariation c hc t m = Q.complexStructureVariation c' hc' t' m := by
  have hD := fun m X => (contDiff_complexStructure
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli) C.isTeichmullerPoint_lift
      C.contDiff_lift m X).differentiable (by simp)
  have hC := fun h h' (e : SameMarkedStructure h h') (m : irreducibleModuli g n d) =>
    complexStructure_congr Q e m
  funext X
  rw [complexStructureVariation_eq_sum hC hD hc, complexStructureVariation_eq_sum hC hD hc', h, hv]

/-- **Operators with Hitchin's formula exist** for functions that are differentiable along paths,
when every tangent vector of Teichmüller space may be turned by `√-1`. -/
theorem exists_isFormulaFamily (C : TeichmullerCoordinates g N) (k : ℕ+)
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    {D : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      irreducibleModuli g n d → ℝ}
    (hF : ∀ c, IsSmoothMarkingCurve c → ∀ t m,
      HasDerivAt (fun τ => F (c τ) m) (D (c t) (markingVelocity c t) m) t)
    (hrot : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ c', ∃ hc' : IsSmoothMarkingCurve c',
      c' t = c t ∧ ∀ m, IsRotatedVariation (Q.complexStructure (c t) (hc.1 t) m)
        (Q.complexStructureVariation c hc t m) (Q.complexStructureVariation c' hc' t m)) :
    ∃ u, IsFormulaFamily Q k F u := by
  have hu : ∀ h V, ∃ T : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ),
      ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, c t = h → markingVelocity c t = V →
        ∃ (G : irreducibleModuli g n d →
          LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ))
        (f : irreducibleModuli g n d → ℂ) (c' : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
        (hc' : IsSmoothMarkingCurve c'),
        Q.IsHitchinTensor c hc t G ∧ c' t = c t ∧
        (∀ m, IsRotatedVariation (Q.complexStructure (c t) (hc.1 t) m)
          (Q.complexStructureVariation c hc t m) (Q.complexStructureVariation c' hc' t m)) ∧
        (∀ m, IsHolomorphicDerivative (fun τ => F (c τ) m) (fun τ => F (c' τ) m) (f m) t) ∧
        ∀ s ∈ Q.smoothSections k, ∀ (p : IrrTotal Q) (N : ℕ)
          (a : Fin N → Fin N → irreducibleModuli g n d → ℂ)
          (H : Fin N → irreducibleModuli g n d → ℝ)
          (W : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
          IsHamiltonianDecomposition Q G p a H W →
            T s p = hitchinFormulaValue (Q.cov k) k (ricciConstant n d)
              (fun i j q => a i j (Q.projIrr q)) W
              (fun j => (Q.dFunction (F h) (Q.projIrr p) (Q.dproj p (W j p)) : ℂ))
              (f (Q.projIrr p)) s p := fun h V => by
    by_cases hV : ∃ c, IsSmoothMarkingCurve c ∧ ∃ t : ℝ, c t = h ∧ markingVelocity c t = V
    · obtain ⟨c₀, hc₀, t₀, rfl, rfl⟩ := hV
      obtain ⟨G, hG⟩ := exists_isHitchinTensor Q hc₀ t₀
      obtain ⟨c₁, hc₁, hct, hJ⟩ := hrot c₀ hc₀ t₀
      obtain ⟨T, hT⟩ := exists_formulaOperator Q G k (ricciConstant n d) (F (c₀ t₀)) fun m =>
        ((D (c₀ t₀) (markingVelocity c₀ t₀) m : ℂ) -
          Complex.I * D (c₀ t₀) (markingVelocity c₁ t₀) m) / 2
      refine ⟨T, fun c hc t hh hv => ?_⟩
      -- the turned path, moved to the time of the path
      have ht : t + (t₀ - t) = t₀ := add_sub_cancel t t₀
      have hc' : IsSmoothMarkingCurve fun τ => c₁ (τ + (t₀ - t)) := ⟨fun τ => hc₁.1 _, fun x i j =>
        (hc₁.2 x i j).comp (contDiff_id.add contDiff_const)⟩
      have h1 : c₁ (t + (t₀ - t)) = c₁ t₀ := congrArg c₁ ht
      have h2 : markingVelocity (fun τ => c₁ (τ + (t₀ - t))) t = markingVelocity c₁ t₀ := by
        funext x
        ext i j
        exact (deriv_comp_add_const (fun τ => (markedGenerator (c₁ τ) x).1 i j) (t₀ - t) t).trans
          (by rw [ht]; rfl)
      have h3 : Q.complexStructure (c t) (hc.1 t) = Q.complexStructure (c₀ t₀) (hc₀.1 t₀) := by
        congr 1
      have h4 := complexStructureVariation_congr (Q := Q) C hc hc₀ hh hv
      have h5 := complexStructureVariation_congr (Q := Q) C hc' hc₁ h1 h2
      refine ⟨G, _, _, hc', fun m => ?_, (h1.trans hct).trans hh.symm, fun m => ?_, fun m =>
        ⟨D (c₀ t₀) (markingVelocity c₀ t₀) m, D (c₀ t₀) (markingVelocity c₁ t₀) m, ?_, ?_, rfl⟩, hT⟩
      · rw [h3, h4]
        exact hG m
      · rw [h3, h4, h5]
        exact hJ m
      · rw [← hh, ← hv]
        exact hF c hc t m
      · rw [← hct, ← h1, ← h2]
        exact hF _ hc' t m
    · exact ⟨0, fun c hc t hh hv => absurd ⟨c, hc, t, hh, hv⟩ hV⟩
  choose u hu using hu
  exact ⟨u, fun c hc t => hu _ _ c hc t rfl rfl⟩

end FurtherNotions.HitchinFormula

end
