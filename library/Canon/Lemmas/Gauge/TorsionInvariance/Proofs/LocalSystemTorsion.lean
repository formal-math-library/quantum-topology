/-
The torsion of the comparison of two triangulations with coefficients in a unimodular local system.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.FirstClasses
import Canon.Lemmas.Checks.SimplicialTorsion.Proofs.Comparison

/-!
# Comparisons with coefficients in a local system

On a closed connected 3-manifold the torsion of the comparison of two triangulations with
coefficients in a real local system whose transports have determinant `± 1` is `± 1`.  The local
system is that of its monodromy, up to a change of the coefficients at each point.

## Main results

* `Gauge.TorsionInvariance.eq_conj_ofRepresentation`: local systems come from representations.
* `Gauge.TorsionInvariance.abs_coneTorsion_eq_one`: the torsion of a comparison.
-/

noncomputable section

open Matrix

namespace Gauge.TorsionInvariance

open SpineCalculus SpineCalculus.Torsion SpineCalculus.Singular SingularSubdivision

variable {X : Type*} [TopologicalSpace X] {r : ℕ}

section Monodromy

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  (ℒ : LocalSystem R V X)

/-- Transports along classes of paths compose. -/
theorem pathVal_trans {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) :
    ℒ.pathVal (p.trans q) = (ℒ.pathVal p).trans (ℒ.pathVal q) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  exact ℒ.val_pathEdge_trans p q

/-- Transports along classes of paths are inverted by reversing the class. -/
theorem pathVal_symm {a b : X} (p : Path.Homotopic.Quotient a b) :
    ℒ.pathVal p.symm = (ℒ.pathVal p).symm := by
  have h := pathVal_trans ℒ p p.symm
  rw [Path.Homotopic.Quotient.trans_symm,
    show ℒ.pathVal (Path.Homotopic.Quotient.refl a) = LinearEquiv.refl R V from
      ℒ.val_pathEdge_refl a] at h
  ext u
  refine ((LinearEquiv.symm_apply_eq _).2 ?_).symm
  have := LinearEquiv.congr_fun h ((ℒ.pathVal p).symm u)
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.refl_apply] at this
  rw [← this]
  simp

end Monodromy

section Conj

variable {F : Type} [Field F]

/-- The monodromy of a local system of coordinate spaces as a representation. -/
def monodromyHom (ℒ : LocalSystem F (Fin r → F) X) (x₀ : X) :
    FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F :=
  Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp
    { toFun := fun g => LinearMap.GeneralLinearGroup.ofLinearEquiv (ℒ.monodromy g)
      map_one' := by
        refine Units.ext (LinearMap.ext fun u => ?_)
        exact LinearEquiv.congr_fun (ℒ.val_pathEdge_refl x₀) u
      map_mul' := fun g h => by
        refine Units.ext (LinearMap.ext fun u => ?_)
        exact LinearEquiv.congr_fun (pathVal_trans ℒ _ _) u }

/-- The monodromy representation acts by the monodromy. -/
theorem monodromyHom_mulVec (ℒ : LocalSystem F (Fin r → F) X) {x₀ : X}
    (g : FundamentalGroup X x₀) (u : Fin r → F) :
    (monodromyHom ℒ x₀ g : Matrix (Fin r) (Fin r) F) *ᵥ u = ℒ.monodromy g u := by
  have h : Matrix.GeneralLinearGroup.toLin (monodromyHom ℒ x₀ g) =
      LinearMap.GeneralLinearGroup.ofLinearEquiv (ℒ.monodromy g) :=
    Matrix.GeneralLinearGroup.toLin.apply_symm_apply _
  exact LinearMap.congr_fun (congrArg Units.val h) u

/-- **Local systems come from representations.**  A local system of coordinate spaces is that of its
monodromy representation, up to a change of the coefficients at each point. -/
theorem eq_conj_ofRepresentation (ℒ : LocalSystem F (Fin r → F) X) {x₀ : X}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ℒ = (LocalSystem.ofRepresentation γ (monodromyHom ℒ x₀)).conj fun x => ℒ.pathVal (γ x) := by
  refine LocalSystem.ext_val fun σ => LinearEquiv.ext fun u => ?_
  have hp : ℒ.pathVal (.mk (edgeAsPath σ)) = ℒ.val σ := by
    rw [LocalSystem.pathVal_mk, pathEdge_edgeAsPath]
  show ℒ.val σ u = ℒ.pathVal (γ (σ (vertices 1 1)))
    ((monodromyHom ℒ x₀ (loopOf γ (σ.comp edgePoint)) : Matrix (Fin r) (Fin r) F) *ᵥ
      (ℒ.pathVal (γ (σ (vertices 1 0)))).symm u)
  rw [monodromyHom_mulVec, loopOf_eq γ (σ.comp edgePoint) (edgeAsPath σ) fun _ => rfl]
  show _ = ℒ.pathVal (γ (σ (vertices 1 1))) (ℒ.pathVal
    (((γ (σ (vertices 1 0))).trans (.mk (edgeAsPath σ))).trans (γ (σ (vertices 1 1))).symm)
      ((ℒ.pathVal (γ (σ (vertices 1 0)))).symm u))
  rw [pathVal_trans, pathVal_trans, pathVal_symm, hp]
  simp

end Conj

section Torsion

/-- Changes of the coefficients by automorphisms of determinant `± 1` keep the torsion of a
comparison, up to sign. -/
theorem abs_coneTorsion_conj (ℒ : LocalSystem ℝ (Fin r → ℝ) X)
    (g : X → ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ)))
    (hg : ∀ x, |LinearMap.det (g x).toLinearMap| = 1) (T T' : TriangulationB X) :
    |(ℒ.conj g).coneTorsion T T'| = |ℒ.coneTorsion T T'| := by
  classical
  obtain ⟨N, hN, hN'⟩ := ((ℒ.eventually_isFineFor T T').and
    ((ℒ.conj g).eventually_isFineFor T T')).exists
  let D : ∀ (U : TriangulationB X) n, Matrix (U.Simplex n × Fin r) (U.Simplex n × Fin r) ℝ :=
    fun U n => chainMatrix (gauge U U (fun _ s => s)
      (fun k s => g (s.toSingular (vertices k 0))) n)
  have hD : ∀ U n, |(D U n).det| = 1 := fun U n => by
    have h := det_chainMatrix_gauge (k := n)
      (fun k (T : TriangulationB X) (s : T.Simplex k) => g (s.toSingular (vertices k 0))) U
    rw [show D U n = _ from rfl, h, Finset.abs_prod]
    exact Finset.prod_eq_one fun s _ => hg _
  have hDu : ∀ U n, IsUnit (D U n).det := fun U n => isUnit_iff_ne_zero.2 fun h0 => by
    have := hD U n
    rw [h0, abs_zero] at this
    exact zero_ne_one this
  have hb : ∀ (U : TriangulationB X) n,
      D U n * ℒ.boundaryMatrix U n = (ℒ.conj g).boundaryMatrix U n * D U (n + 1) := fun U n => by
    simp only [D, LocalSystem.boundaryMatrix, ← chainMatrix_comp]
    refine congrArg _ (LinearMap.ext fun w => ?_)
    simp only [LinearMap.comp_apply, ← coeffMap_eq_gauge]
    exact LocalSystem.simplexBdry_coeffMap _ _ (ℒ.conj_intertwine g) U w
  have h := matTorsion_coneMat_conj (M := (ℒ.conj g).boundaryMatrix T')
    (M₂ := ℒ.boundaryMatrix T') (M' := (ℒ.conj g).boundaryMatrix T) (M'₂ := ℒ.boundaryMatrix T)
    (f := (ℒ.conj g).comparisonMatrix T T' N) (f₂ := ℒ.comparisonMatrix T T' N)
    (D := D T') (D' := D T) (hDu T') (hDu T) (hb T') (hb T)
    (fun n => by
      simp only [D, LocalSystem.comparisonMatrix, ← chainMatrix_comp]
      refine congrArg _ (LinearMap.ext fun w => ?_)
      simp only [LinearMap.comp_apply, ← coeffMap_eq_gauge]
      exact LocalSystem.comparison_coeffMap _ _ (ℒ.conj_intertwine g) hN hN' w)
    (m := T.numVertices + T'.numVertices)
    (fun i hi => isEmpty_simplex_prod T' r (by omega))
    (fun i hi => isEmpty_simplex_prod T r (by omega))
  rw [ℒ.coneTorsion_eq T T' hN, (ℒ.conj g).coneTorsion_eq T T' hN'] at h
  rw [h, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod,
    Finset.prod_eq_one fun i _ => by rw [abs_zpow, hD, _root_.one_zpow],
    Finset.prod_eq_one fun i _ => by rw [abs_zpow, hD, _root_.one_zpow], one_mul, one_mul]

/-- **Closed connected 3-manifolds.**  The torsion of the comparison of two triangulations with
coefficients in a local system with transports of determinant `± 1` is `± 1`. -/
theorem abs_coneTorsion_eq_one [T2Space X] [CompactSpace X] [PathConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (ℒ : LocalSystem ℝ (Fin r → ℝ) X)
    (hdet : ∀ σ, |LinearMap.det (ℒ.val σ).toLinearMap| = 1) (T T' : TriangulationB X) :
    |ℒ.coneTorsion T T'| = 1 := by
  obtain ⟨x₀⟩ := ‹PathConnectedSpace X›.nonempty
  let γ : ∀ x, Path.Homotopic.Quotient x₀ x := fun x => .mk (PathConnectedSpace.somePath x₀ x)
  have hp : ∀ {a b : X} (q : Path.Homotopic.Quotient a b),
      |LinearMap.det (ℒ.pathVal q).toLinearMap| = 1 := fun q => by
    induction q using Path.Homotopic.Quotient.ind with | mk p => exact hdet _
  rw [eq_conj_ofRepresentation ℒ γ, abs_coneTorsion_conj _ _ fun x => hp (γ x)]
  obtain ⟨g, h | h⟩ := Checks.SimplicialTorsion.mem_ambiguity.1
    (Checks.SimplicialTorsion.comparison_mem γ (monodromyHom ℒ x₀) T T')
  all_goals
    have hdg : |(monodromyHom ℒ x₀ g : Matrix (Fin r) (Fin r) ℝ).det| = 1 := by
      rw [← LinearMap.det_toLin', show Matrix.toLin' (monodromyHom ℒ x₀ g).1 =
        (ℒ.monodromy g).toLinearMap from LinearMap.ext (monodromyHom_mulVec ℒ g)]
      exact hp _
    refine (congrArg abs h).trans ?_
    simp only [abs_neg, hdg]

end Torsion

end Gauge.TorsionInvariance

end
