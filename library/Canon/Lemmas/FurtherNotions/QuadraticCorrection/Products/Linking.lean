/-
The values on the closed cores through the linking matrix.
-/
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.CupProduct

/-!
# The linking matrix

A relative two-cocycle of a 2-handlebody takes on the closed cores of the handles the values which
the linking matrix makes of those on the discs across the tubes: in the complement of the link a
parallel is homologous to the sum of the meridians weighted by the linking numbers.

## Main results

* `FurtherNotions.QuadraticCorrection.evalLoop_parallel`: parallels in the complement of a link.
* `FurtherNotions.QuadraticCorrection.capValue_eq_sum`: the values on the closed cores.
-/

open Set Metric AlgebraicTopology FundamentalGroup
open FloerTheory.NegativeDefinite FloerTheory.NegativeDefinite.SpinC
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The value of a class of degree one on a loop. -/
theorem evalLoop_circleLoop_mk {X G : Type} [TopologicalSpace X] [AddCommGroup G]
    (κ : singularCocyclesB ℤ X G 1) (γ : C(Circle, X)) :
    singularCohomologyB.evalLoop ℤ G (circleLoop γ) (Submodule.Quotient.mk κ) =
      loopValue κ.1 γ := by
  refine congrArg κ.1 (SingularSimplex.ext_toMap fun s => ?_)
  rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
  show γ (Circle.exp _) = γ (Circle.exp _)
  congr 2
  ring

/-- **The parallels of a link.**  A class of the complement takes on a parallel the sum of its
values on the meridians, weighted by the linking matrix. -/
theorem evalLoop_parallel {T : Knot.Tube L}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {G : Type} [AddCommGroup G]
    (c : singularCohomologyB ℤ L.complement G 1) {μ : Fin m → C(Circle, L.complement)}
    (hμ : ∀ i (z : Circle), (μ i z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (0, (z : ℂ)))
    (j : Fin m) {γ : C(Circle, L.complement)}
    (hγ : ∀ z : Circle, (γ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T j (Complex.arg (z : ℂ), 1)) :
    singularCohomologyB.evalLoop ℤ G (circleLoop γ) c =
      ∑ i, L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i •
        singularCohomologyB.evalLoop ℤ G (circleLoop (μ i)) c := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  let P : ∀ i, Path (T.basePoint i) (T.basePoint j) := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨ξ, hξm, hξp⟩ := T.exists_monoidHom_linkingMatrix hT P
    fun i => singularCohomologyB.evalLoop ℤ G (circleLoop (μ i)) c
  let ζ : FundamentalGroup L.complement (T.basePoint j) →* Multiplicative G :=
    AddMonoidHom.toMultiplicativeRight (singularCohomologyOneEquivHom ℤ L.complement G
      (T.basePoint j) c)
  have heq : ζ = ξ := by
    refine MonoidHom.ext fun g => ?_
    have h1 := T.eq_one_of_forall_torusLoop (ζ / ξ) P (fun i => ?_) g
    · rwa [MonoidHom.div_apply, div_eq_one] at h1
    · obtain ⟨ℓ, hℓ, hℓ'⟩ := T.exists_meridianCurve i
      obtain rfl : μ i = ℓ := ContinuousMap.ext fun z => Subtype.ext ((hμ i z).trans (hℓ z).symm)
      rw [MonoidHom.div_apply, div_eq_one, hξm]
      exact congrArg Multiplicative.ofAdd (Manifold3.evalLoop_circleLoop_eq_of_representsLoop c
        ((representsLoop_mulEquivOfPath_iff (P i)).2 (representsLoop_fromPath _ _ hℓ'))).symm
  have hg := (representsLoop_mulEquivOfPath_iff (P j)).2
    (representsLoop_fromPath (T.torusLoop j 0 1) γ fun t => Subtype.ext (by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * (t : ℝ))))
      rw [hγ, hk, T.periodic_int, T.coe_torusLoop]
      simp))
  rw [Manifold3.evalLoop_circleLoop_eq_of_representsLoop c hg]
  have h2 := hξp j
  rw [← heq] at h2
  exact congrArg Multiplicative.toAdd h2

variable {T : Knot.Tube L} {W : Type} [TopologicalSpace W]
  {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {b : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {R G : Type} [CommRing R] [AddCommGroup G] [Module R G]

variable (R) in
/-- The core of a handle and the cone may be moved to a parallel. -/
theorem capValue_eq_sub (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {y : singularCochain W G 2}
    (hy : singularCoboundary R W G 2 y = 0) (i : Fin m) (w : closedBall (0 : ℂ) 1) :
    capValue φ y i =
      discValue y ((ballMap φ).comp (coneDisc T i w)) - discValue y (coreDisc φ i w) := by
  obtain ⟨K, hK⟩ := exists_coboundary_eq R (y := singularCochainMap R G 2 (handleMap φ i) y)
    (by rw [← singularCochainMap_singularCoboundary, hy, map_zero])
  let v : C(unitInterval, closedBall (0 : ℂ) 1) := ⟨fun s => ⟨((s : ℝ) : ℂ) * w, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg s.2.1]
    exact mul_le_one₀ s.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 w.2)⟩, by fun_prop⟩
  let l : C(unitInterval × Circle, closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :=
    ⟨fun p => (discRim p.2, v p.1), by fun_prop⟩
  have hrim : ∀ s, loopValue K (l.comp (annulusRim s)) = discValue y (coreDisc φ i (v s)) :=
    fun s => by
      rw [coreDisc, ← discValue_map R, ← hK, discValue_coboundary R]
      rfl
  have h : discValue y ((ballMap φ).comp (coneDisc T i (v 0))) -
        loopValue K (l.comp (annulusRim 0)) =
      discValue y ((ballMap φ).comp (coneDisc T i (v 1))) - loopValue K (l.comp (annulusRim 1)) :=
    discValue_sub_eq_of_homotopy R hy hK
      ((ballMap φ).comp ((coneFamily T i).comp ⟨fun p => (v p.1, p.2), by fun_prop⟩)) l
      fun s z => by
        show ballMap φ (coneFamily T i (v s, discRim z)) = handleMap φ i (discRim z, v s)
        rw [ballMap_apply hW, handleMap_apply hW]
        show b (‖(z : ℂ)‖ • (T i (Complex.arg (z : ℂ), v s) : EuclideanSpace ℝ (Fin 4))) =
          η i (z, v s)
        rw [z.norm_coe, one_smul, (SpinSurface.isHandleMaps hW).ball_tube i _
          (mem_closedBall_zero_iff.1 (v s).2), Circle.exp_arg]
  rwa [hrim, hrim, show v 0 = ⟨0, mem_closedBall_self zero_le_one⟩ from Subtype.ext (by simp [v]),
    show v 1 = w from Subtype.ext (by simp [v])] at h

/-- **The values on the closed cores.**  A relative two-cocycle takes on the closed core of a handle
the sum of its values on the discs across the tubes, weighted by the linking matrix. -/
theorem capValue_eq_sum (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (x : relativeCocycles R W G ((𝓡∂ 4).boundary W) 2)
    (j : Fin m) :
    capValue φ x.1 j = ∑ i, L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i •
      crossValue φ x.1 i := by
  have h := SpinSurface.isHandleMaps hW
  have hx : IsVanishingOn x.1 ((𝓡∂ 4).boundary W) := mem_relativeCochains_iff_isVanishingOn.1
    (mem_relativeCocycles_iff.1 x.2).1
  have hx' : singularCoboundary R W G 2 x.1 = 0 := (mem_relativeCocycles_iff.1 x.2).2
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨K, hK⟩ := exists_coboundary_eq R (y := singularCochainMap R G 2 (ballMap φ) x.1)
    (by rw [← singularCochainMap_singularCoboundary, hx', map_zero])
  -- the primitive on the complement of the link
  let ρ : C(L.complement, closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun p => ⟨(T.exteriorRetraction p).1, sphere_subset_closedBall (T.exteriorRetraction p).1.2⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        T.exteriorRetraction.continuous)).subtype_mk _⟩
  have hκ : singularCoboundary ℤ L.complement G 1 (singularCochainMap R G 1 ρ K) = 0 := by
    show singularCoboundary R L.complement G 1 (singularCochainMap R G 1 ρ K) = 0
    rw [← singularCochainMap_singularCoboundary, hK, ← LinearMap.comp_apply,
      ← singularCochainMap_comp]
    refine funext fun σ => ?_
    rw [singularCochainMap_apply]
    refine hx _ fun s => ?_
    show ballMap φ (ρ (SingularSimplex.toMap σ s)) ∈ _
    rw [ballMap_apply hW]
    exact ball_mem_boundary h (T.exteriorRetraction (SingularSimplex.toMap σ s)).2
  have hloop : ∀ γ : C(Circle, L.complement), singularCohomologyB.evalLoop ℤ G (circleLoop γ)
      (Submodule.Quotient.mk ⟨_, mem_singularCocycles_iff.2 hκ⟩) = loopValue K (ρ.comp γ) :=
    fun γ => (evalLoop_circleLoop_mk _ γ).trans (loopValue_map K ρ γ)
  -- the curves
  have hρ : ∀ p : L.complement, (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.exterior →
      (ρ p : EuclideanSpace ℝ (Fin 4)) = p := fun p hp =>
    congrArg Subtype.val (T.shrink_of_mem_exterior le_rfl hp)
  choose μ hμ using fun i => T.exists_meridianCurve i
  have hcross : ∀ i, singularCohomologyB.evalLoop ℤ G (circleLoop (μ i))
      (Submodule.Quotient.mk ⟨_, mem_singularCocycles_iff.2 hκ⟩) = crossValue φ x.1 i := fun i => by
    rw [hloop, ← discValue_crossDisc R hW hx' hx i le_rfl, ← discValue_map R, ← hK,
      discValue_coboundary R]
    refine congrArg (loopValue K) (ContinuousMap.ext fun z => Subtype.ext ?_)
    refine (hρ _ ?_).trans ?_
    · rw [(hμ i).1]
      exact T.apply_mem_exterior_iff.2 z.norm_coe.ge
    · show ((μ i z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        T i (0, ((1 : ℝ) : ℂ) * z)
      rw [(hμ i).1, Complex.ofReal_one, one_mul]
  let γ : C(Circle, L.complement) :=
    ⟨fun z => ⟨T j (Complex.arg (z : ℂ), 1), T.mem_complement j _ one_ne_zero⟩,
      ((SpinSurface.continuousOn_apply_arg T j).comp_continuous
        (f := fun z : Circle => ((z : ℂ), 1)) (by fun_prop) fun z => z.coe_ne_zero).subtype_mk _⟩
  have hγ := evalLoop_parallel hT (Submodule.Quotient.mk ⟨_, mem_singularCocycles_iff.2 hκ⟩)
    (fun i => (hμ i).1) j (γ := γ) fun z => rfl
  have hcore : discValue x.1 (coreDisc φ j ⟨1, by simp⟩) = 0 := discValue_eq_zero hx fun c => by
    rw [coreDisc, ContinuousMap.comp_apply, handleMap_apply hW]
    exact handle_mem_boundary h j (mem_closedBall_zero_iff.1 c.2) norm_one
  simp only [hcross] at hγ
  rw [capValue_eq_sub R hW hx' j ⟨1, by simp⟩, hcore, sub_zero, ← discValue_map R, ← hK,
    discValue_coboundary R, ← hγ, hloop]
  refine congrArg (loopValue K) (ContinuousMap.ext fun z => Subtype.ext ?_)
  refine Eq.trans ?_ (hρ _ (T.apply_mem_exterior_iff.2 norm_one.ge)).symm
  show ‖(z : ℂ)‖ • (T j (Complex.arg (z : ℂ), 1) : EuclideanSpace ℝ (Fin 4)) = _
  rw [z.norm_coe, one_smul]
  rfl

end FurtherNotions.QuadraticCorrection

end
