/-
A saddle onto a knot, followed by its reverse, acts on integral chains by the dots.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.NoLocalMax
import Canon.Knot.BallSurface.Proofs.Khovanov.FormalSteps
import Canon.Lemmas.Combinatorics.SaddleGraphSquares
import Canon.Lemmas.Knot.Cobordism.TimeCritical
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.IntegralCycles
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.RecordValues

/-!
# Loops of saddles on integral chains

A cobordism to a knot with one saddle and no births and deaths, followed by its reverse, acts on
integral cycles by a multiple, which is not zero, of the sum of the signed dots on the components.

## Main results

* `FurtherProofs.ExoticSurfaces.exists_pullback_one_eq_smul_sum`;
* `FurtherProofs.ExoticSurfaces.exists_isValueAt_stack_reverse`.
-/

noncomputable section

open CategoryTheory Lasagna MvPolynomial
open scoped Manifold
open BarNatan (OrientedTangleDiagram)
open Canon.LinkHomology
open TopologicalFour.BallSurfaces

attribute [local instance] Mat_.linear

namespace FurtherProofs.ExoticSurfaces

/-- A graph with one saddle more than births, all in the component of one upper circle, pulls `1`
back to a multiple, which is not zero, of the sum of the lower circles. -/
theorem exists_pullback_one_eq_smul_sum {ι κ : Type*} [Fintype ι] [Nonempty ι] [Subsingleton κ]
    {g : SaddleGraph ι κ} (hg : IsTopRooted g) (he : g.euler = -1) :
    ∃ c : ℤ, c ≠ 0 ∧ g.pullback 1 = c • ∑ i, X i := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j, -⟩ := hg (.inl i₀)
  have hj : ∀ v, g.component v = g.component (g.root j) := fun v => by
    obtain ⟨j', h⟩ := hg v
    rw [← h, Subsingleton.elim j' j]
  obtain ⟨c, hc, h1⟩ := g.exists_pullback_one_eq_sum (fun b => ⟨i₀, (hj _).trans (hj _).symm⟩) he
  -- the coefficient of a product of two lower circles sees that both have one coefficient
  have hcc : ∀ i i', i ≠ i' → c i = c i' := fun i i' hne => by
    let s : ι →₀ ℕ := Finsupp.single i 1 + Finsupp.single i' 1
    have hle : ∀ k, s k ≤ 1 := fun k => by
      by_cases h : i = k
      · subst h; simp [s, Finsupp.single_eq_of_ne hne]
      · simp only [s, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h), zero_add]
        by_cases h' : i' = k
        · subst h'; simp
        · simp [Finsupp.single_eq_of_ne (Ne.symm h')]
    have hψ : ∀ k q, coeffAddMonoidHom s (X (R := ℤ) k * (X k * q)) = 0 := fun k q => by
      rw [coeffAddMonoidHom_apply, coeff_X_mul', coeff_X_mul']
      split_ifs with h h'
      · refine absurd h' ?_
        have := hle k
        simp [Finsupp.mem_support_iff]
        omega
      all_goals rfl
    have hsum : ∀ k, coeff (Finsupp.single k 1) (∑ l, c l • X (R := ℤ) l) = c k := fun k => by
      simp only [coeff_sum, coeff_smul, coeff_X, smul_eq_mul, Finsupp.single_left_inj one_ne_zero,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e := (g.map_pullback_X_of_component_eq hψ (hj (.inl i))).symm.trans
      (g.map_pullback_X_of_component_eq hψ (hj (.inl i')))
    rw [h1, coeffAddMonoidHom_apply, coeffAddMonoidHom_apply, coeff_X_mul, hsum,
      show s = Finsupp.single i' 1 + Finsupp.single i 1 from add_comm _ _, coeff_X_mul, hsum] at e
    exact e.symm
  refine ⟨c i₀, fun h => hc (funext fun i => ?_), ?_⟩
  · by_cases hi : i = i₀
    · rw [hi, h, Pi.zero_apply]
    · rw [hcc i i₀ hi, h, Pi.zero_apply]
  · rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = i₀
    · rw [hi]
    · rw [hcc i i₀ hi]

/-- The signed dots on a link have integral coefficients. -/
theorem signedDot_toGaussian (Z : Canon.DrawnDiagram)
    (p : MarkedPoint Z.diagram.toUnorientedDiagram) (v : Chains ℤ Z.diagram) :
    signedDot GaussianInt Z p (toGaussian v) = toGaussian (signedDot ℤ Z p v) := by
  rw [signedDot, signedDot, LinearMap.smul_apply, LinearMap.smul_apply, pointDot_toGaussian,
    map_zsmul]

/-- The components act on an integral chain by integral dots. -/
theorem componentAction_toGaussian (Z : Canon.DrawnDiagram) (c : ℤ) (v : Chains ℤ Z.diagram) :
    componentAction GaussianInt Z (c • ∑ i, MvPolynomial.X i) (toGaussian v) =
      toGaussian (c • ∑ i, signedDot ℤ Z (componentPoint Z i) v) := by
  rw [map_zsmul, map_sum, map_zsmul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  refine congrArg (c • ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [componentAction_X, signedDot_toGaussian]

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}
  {X Z : DrawnRecord}

/-- **A saddle onto a knot, followed by its reverse**, acts on integral cycles by a multiple, which
is not zero, of the sum of the signed dots on the components. -/
theorem exists_isValueAt_stack_reverse (hX : X.frame.n ≠ 0) (hZ : Z.frame.n = 1)
    {S : Knot.LinkCobordism X.link Z.link} (hS : S.HasPosHessian)
    (hχ : AlgebraicTopology.eulerCharacteristic S.surface = -1) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ {r : ℤ} {a a' : (X.diagram.chainsOver ℤ (so X.diagram)).X r},
      (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a = 0 →
        AgreeUpToSign (D := X.frame.drawnDiagram.diagram) (recordChains so X r a')
          (c • ∑ i, signedDot ℤ X.frame.drawnDiagram (componentPoint X.frame.drawnDiagram i)
            (recordChains so X r a)) →
        IsValueAt so (S.stack S.reverse) a a' := by
  obtain ⟨g, -, hg, he, φ, φ', σ, hv, hv', hq⟩ : IsPulledBack X.frame Z.frame S :=
    isMovieClosed_isPulledBack.of_isotopicB_of_forall_hessian_pos
      (Knot.LinkCobordism.IsotopicB.refl S) hS
  have : Nonempty (Fin X.frame.n) := ⟨⟨0, Nat.pos_of_ne_zero hX⟩⟩
  have : Subsingleton (Fin Z.frame.n) := hZ ▸ inferInstance
  obtain ⟨c, hc, h1⟩ := exists_pullback_one_eq_smul_sum (ι := Fin X.frame.n) (κ := Fin Z.frame.n)
    (g := g) hg (he.symm.trans hχ)
  refine ⟨c, hc, fun {r a a'} ha haa => ⟨φ ≫ φ', isFormalValue_stack_map hv hv', haa.trans ?_⟩⟩
  set v := recordChains so X r a
  have hP := isPlanar_diagram X.frame.drawnDiagram
  have hd : khovanovDifferential GaussianInt X.frame.drawnDiagram.diagram (toGaussian v) = 0 :=
    (khovanovDifferential_toGaussian hP X.frame.toDrawing.isPlanar_ofLinkDiagram v).trans
      ((congrArg toGaussian (khovanovDifferential_recordChains_eq_zero ha)).trans (map_zero _))
  have h := hq 1 (toGaussian v) hd
  have h2 : componentAction GaussianInt X.frame.drawnDiagram (g.pullback 1) (toGaussian v) =
      toGaussian (c • ∑ i, signedDot ℤ X.frame.drawnDiagram
        (componentPoint X.frame.drawnDiagram i) v) :=
    (congrArg (fun q => componentAction GaussianInt X.frame.drawnDiagram q (toGaussian v))
      h1).trans (componentAction_toGaussian X.frame.drawnDiagram c v)
  erw [map_one, h2] at h
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    formalChains_toGaussian, Module.End.one_apply, formalChains_toGaussian, ← map_zsmul,
    ← map_sub] at h
  refine AgreeUpToSign.symm ⟨σ, ?_⟩
  convert Submodule.smul_mem _ (σ : ℤ) (mem_range_of_toGaussian_mem_range hP
    X.frame.toDrawing.isPlanar_ofLinkDiagram h) using 1
  rw [smul_sub, smul_smul (σ : ℤ) (σ : ℤ), ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul, formalChains_comp]
  rfl

end FurtherProofs.ExoticSurfaces

end
