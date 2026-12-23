/-
Forms on the base of a principal bundle with values in the adjoint bundle.
-/
import Canon.Gauge.FlatConnectionSpace
import Canon.Geometry.Manifold.FlatConnection.DeRham
import Canon.Lemmas.ChernSimons.Universal.FormDescent
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Gauge.CurvatureEquivariant
import Canon.Lemmas.Manifold.SubmersionDescent

/-!
# Forms with values in the adjoint bundle

Let `P → M` be a smooth principal `G`-bundle.  A form on `M` with values in the adjoint bundle
`ad P` has a pullback to the total space, a form with values in the Lie algebra `𝔤`.  The forms
that arise are exactly those that are equivariant and vanish when one vector is vertical, and each
is the pullback of one form on `M` only.  In particular the curvature of a connection is a
two-form `F` on `M` with values in `ad P`, and the connection is flat exactly when `F = 0`.

## Main results

* `PrincipalBundle.IsSmooth.existsUnique_adjointForm_iff`: the forms on the total space that come
  from a form on the base with values in `ad P`.
* `PrincipalBundle.existsUnique_baseCurvature`: the curvature as a form on the base.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{u} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]

/-- The projection maps the velocity of an orbit to zero. -/
theorem IsSmooth.mfderiv_proj_orbit (hP : P.IsSmooth IM I IP) (p : P.E) (ξ : GroupLieAlgebra I G) :
    mfderiv IP IM P.proj p (mfderiv I IP (fun a : G ↦ op a • p) 1 ξ) = 0 := by
  have h1 := mfderiv_comp_apply_of_eq (g := P.proj) (f := fun a : G ↦ op a • p) 1
    (hP.contMDiff_proj.mdifferentiableAt (by simp))
    ((hP.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
    (one_smul _ p) ξ
  rw [show P.proj ∘ (fun a : G ↦ op a • p) = fun _ ↦ P.proj p from
    funext fun a ↦ P.proj_smul _ p, mfderiv_const] at h1
  exact h1.symm

/-- A form on the base with values in `ad P` is determined by its pullback to the total space. -/
theorem IsSmooth.adjointForm_ext (hP : P.IsSmooth IM I IP) {k : ℕ}
    {F F' : ∀ b : M, TangentSpace IM b [⋀^Fin k]→ₗ[ℝ] P.adjointFiber I b}
    (h : ∀ (p : P.E) (v : Fin k → TangentSpace IP p),
      (F (P.proj p) fun i ↦ mfderiv IP IM P.proj p (v i)).1 ⟨p, rfl⟩ =
        (F' (P.proj p) fun i ↦ mfderiv IP IM P.proj p (v i)).1 ⟨p, rfl⟩) : F = F' := by
  funext b
  refine AlternatingMap.ext fun v ↦ Subtype.ext (funext ?_)
  rintro ⟨p, rfl⟩
  choose w hw using fun i ↦ hP.surjective_mfderiv_proj p (v i)
  obtain rfl : (fun i ↦ mfderiv IP IM P.proj p (w i)) = v := funext hw
  exact h p w

/-- A two-form on the base with values in `ad P` is determined by its pullback to the total
space. -/
theorem IsSmooth.adjointTwoForm_ext (hP : P.IsSmooth IM I IP)
    {F F' : ∀ b : M, TangentSpace IM b [⋀^Fin 2]→ₗ[ℝ] P.adjointFiber I b}
    (h : ∀ (p : P.E) (v w : TangentSpace IP p),
      (F (P.proj p) ![mfderiv IP IM P.proj p v, mfderiv IP IM P.proj p w]).1 ⟨p, rfl⟩ =
        (F' (P.proj p) ![mfderiv IP IM P.proj p v, mfderiv IP IM P.proj p w]).1 ⟨p, rfl⟩) :
    F = F' := by
  refine hP.adjointForm_ext fun p v ↦ ?_
  have e : (fun i ↦ mfderiv IP IM P.proj p (v i)) =
      ![mfderiv IP IM P.proj p (v 0), mfderiv IP IM P.proj p (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact h p (v 0) (v 1)

/-- **Forms with values in `ad P`.**  A form with values in `𝔤` on the total space of a smooth
principal bundle `P` is the pullback of a form on the base with values in the adjoint bundle, and
then of exactly one, when it vanishes if one of the vectors is tangent to an orbit and the
translation by `g` acts on it as `Ad g⁻¹`; no other form is such a pullback. -/
theorem IsSmooth.existsUnique_adjointForm_iff (hP : P.IsSmooth IM I IP) {k : ℕ}
    (η : ∀ p : P.E, TangentSpace IP p [⋀^Fin k]→L[ℝ] GroupLieAlgebra I G) :
    (∃! F : ∀ b : M, TangentSpace IM b [⋀^Fin k]→ₗ[ℝ] P.adjointFiber I b,
      ∀ (p : P.E) (v : Fin k → TangentSpace IP p),
        (F (P.proj p) fun i ↦ mfderiv IP IM P.proj p (v i)).1 ⟨p, rfl⟩ = η p v) ↔
      (∀ (p : P.E) (v : Fin k → TangentSpace IP p) (i : Fin k) (ξ : GroupLieAlgebra I G),
        v i = mfderiv I IP (fun a : G ↦ op a • p) 1 ξ → η p v = 0) ∧
      ∀ (g : G) (p : P.E) (v : Fin k → TangentSpace IP p),
        η (op g • p) (fun i ↦ mfderiv IP IP (fun q : P.E ↦ op g • q) p (v i)) =
          LieGroup.adjoint I G g⁻¹ (η p v) := by
  have hπ : MDifferentiable IP IM P.proj := hP.contMDiff_proj.mdifferentiable (by simp)
  have hg (g : G) (p : P.E) (u : TangentSpace IP p) :
      mfderiv IP IM P.proj (op g • p) (mfderiv IP IP (fun q : P.E ↦ op g • q) p u) =
        @id EM (mfderiv IP IM P.proj p u) := by
    have hgd : MDifferentiableAt IP IP (fun q : P.E => op g • q) p :=
      (hP.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp_apply_of_eq (g := P.proj) (f := fun q : P.E => op g • q) p (hπ _) hgd
      rfl u
    rw [show P.proj ∘ (fun q : P.E => op g • q) = P.proj from funext fun q => P.proj_smul _ q] at h2
    exact h2.symm
  constructor
  · rintro ⟨F, hF, -⟩
    have key : ∀ (b b' : M) (h : b = b') (w w' : Fin k → EM) (_ : w = w') (q : P.E)
        (hq : P.proj q = b), (F b w).1 ⟨q, hq⟩ = (F b' w').1 ⟨q, hq.trans h⟩ := by
      rintro b _ rfl w _ rfl q hq
      rfl
    refine ⟨fun p v i ξ hi ↦ ?_, fun g p v ↦ ?_⟩
    · have h0 : mfderiv IP IM P.proj p (v i) = 0 := by
        rw [hi]
        exact hP.mfderiv_proj_orbit p ξ
      rw [← hF, (F (P.proj p)).map_coord_zero i h0]
      rfl
    · rw [← hF, ← hF]
      exact (key _ _ (P.proj_smul _ p) _ _ (funext fun i ↦ hg g p (v i)) _ _).trans
        ((F (P.proj p) fun i ↦ mfderiv IP IM P.proj p (v i)).2 g ⟨p, rfl⟩)
  · rintro ⟨hv, he⟩
    have hor (p : P.E) (v : Fin k → TangentSpace IP p)
        (h : ∃ i, mfderiv IP IM P.proj p (v i) = 0) : η p v = 0 := by
      obtain ⟨i, hi⟩ := h
      obtain ⟨ξ, hξ⟩ := hP.exists_orbitVector_eq (I := I) p (v i) hi
      exact hv p v i ξ hξ.symm
    choose L hL using fun p : P.E ↦
      (show EP →ₗ[ℝ] EM from (mfderiv IP IM P.proj p).toLinearMap).exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.2 (hP.surjective_mfderiv_proj p))
    have hmem (b : M) (w : Fin k → EM) : (AlternatingMap.pi fun p : P.proj ⁻¹' {b} ↦
        (show EP [⋀^Fin k]→ₗ[ℝ] GroupLieAlgebra I G from
          (η p.1).toAlternatingMap).compLinearMap (L p.1)) w ∈ P.adjointFiber I b := by
      rintro g ⟨p, rfl⟩
      refine Eq.trans ?_ (he g p fun i ↦ L p (w i))
      refine Manifold.apply_eq_of_horizontal (show EP [⋀^Fin k]→L[ℝ] E from η (op g • p))
        (show EP →ₗ[ℝ] EM from (mfderiv IP IM P.proj (op g • p)).toLinearMap)
        (hor (op g • p)) fun i ↦ ?_
      exact (DFunLike.congr_fun (hL (op g • p)) (w i)).trans
        ((hg g p (L p (w i))).trans (DFunLike.congr_fun (hL p) (w i))).symm
    have hval (p : P.E) (v : Fin k → TangentSpace IP p) :
        (show EP [⋀^Fin k]→L[ℝ] E from η p) (fun i ↦ L p (mfderiv IP IM P.proj p (v i))) =
          (show EP [⋀^Fin k]→L[ℝ] E from η p) v :=
      Manifold.apply_eq_of_horizontal (show EP [⋀^Fin k]→L[ℝ] E from η p)
        (show EP →ₗ[ℝ] EM from (mfderiv IP IM P.proj p).toLinearMap) (hor p) fun i ↦
          DFunLike.congr_fun (hL p) (mfderiv IP IM P.proj p (v i))
    exact ⟨fun b ↦ (AlternatingMap.pi fun p : P.proj ⁻¹' {b} ↦
        (show EP [⋀^Fin k]→ₗ[ℝ] GroupLieAlgebra I G from
          (η p.1).toAlternatingMap).compLinearMap (L p.1)).codRestrict (P.adjointFiber I b)
            (hmem b), hval, fun F hF ↦ hP.adjointForm_ext fun p v ↦ (hF p v).trans (hval p v).symm⟩

variable [FiniteDimensional ℝ E] {hP : P.IsSmooth IM I IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

/-- The curvature at a point is an alternating map. -/
theorem exists_curvatureForm_eq (Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)
    (p : P.E) : ∃ η : TangentSpace IP p [⋀^Fin 2]→L[ℝ] GroupLieAlgebra I G,
      ∀ v : Fin 2 → TangentSpace IP p, η v = LieGroup.curvatureForm I IP Θ p (v 0) (v 1) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B : E →ₗ[ℝ] E →ₗ[ℝ] E := show GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ]
      GroupLieAlgebra I G from LinearMap.mk₂ ℝ (fun a b => ⁅a, b⁆) add_lie smul_lie lie_add lie_smul
  have hB : Continuous fun x : E × E ↦ B x.1 x.2 := B.toContinuousBilinearMap.continuous₂
  let θ : EP →L[ℝ] E := Θ p
  let β : EP [⋀^Fin 2]→L[ℝ] E :=
    { toFun := fun v ↦ B (θ (v 0)) (θ (v 1))
      map_update_add' := fun v i x y ↦ by
        fin_cases i <;> simp
      map_update_smul' := fun v i c x ↦ by
        fin_cases i <;> simp
      map_eq_zero_of_eq' := fun v i j h hij ↦ by
        have h01 : v 0 = v 1 := by
          fin_cases i <;> fin_cases j <;> simp_all
        rw [h01]
        exact lie_self (L := GroupLieAlgebra I G) (Θ p (v 1))
      cont := hB.comp ((θ.continuous.comp (continuous_apply 0)).prodMk
        (θ.continuous.comp (continuous_apply 1))) }
  refine ⟨show EP [⋀^Fin 2]→L[ℝ] E from extDerivWithin (LieGroup.formInChart I IP Θ p) (range IP)
    (extChartAt IP p p) + β, fun v ↦ ?_⟩
  refine congrArg₂ (fun a b : E ↦ a + b) (congrArg (extDerivWithin (LieGroup.formInChart I IP Θ p)
    (range IP) (extChartAt IP p p)) (funext fun i ↦ ?_)) rfl
  fin_cases i <;> rfl

/-- **The curvature as a form on the base.**  For a connection `Θ` on a smooth principal bundle
there is exactly one two-form `F` on the base with values in the adjoint bundle whose pullback to
the total space is the curvature `dΘ + ½[Θ ∧ Θ]`; the connection is flat exactly when `F = 0`. -/
theorem existsUnique_baseCurvature (hΘ : Θ ∈ P.connections I IP hP) :
    ∃ F : ∀ b : M, TangentSpace IM b [⋀^Fin 2]→ₗ[ℝ] P.adjointFiber I b,
      (∀ F' : ∀ b : M, TangentSpace IM b [⋀^Fin 2]→ₗ[ℝ] P.adjointFiber I b,
        (∀ (p : P.E) (v w : TangentSpace IP p),
          (F' (P.proj p) ![mfderiv IP IM P.proj p v, mfderiv IP IM P.proj p w]).1 ⟨p, rfl⟩ =
            LieGroup.curvatureForm I IP Θ p v w) ↔ F' = F) ∧
      (Θ ∈ P.flatConnections I IP hP ↔ F = 0) := by
  choose η hη using exists_curvatureForm_eq Θ
  have hΘ' : P.IsConnection I IP hP Θ := hΘ
  have hlaw : (∀ (p : P.E) (v : Fin 2 → TangentSpace IP p) (i : Fin 2) (ξ : GroupLieAlgebra I G),
        v i = mfderiv I IP (fun a : G ↦ op a • p) 1 ξ → η p v = 0) ∧
      ∀ (g : G) (p : P.E) (v : Fin 2 → TangentSpace IP p),
        η (op g • p) (fun i ↦ mfderiv IP IP (fun q : P.E ↦ op g • q) p (v i)) =
          LieGroup.adjoint I G g⁻¹ (η p v) := by
    refine ⟨fun p v i ξ hi ↦ ?_, fun g p v ↦ ?_⟩
    · fin_cases i
      · exact (hη p v).trans ((congrArg (LieGroup.curvatureForm I IP Θ p · (v 1)) hi).trans
          (hΘ'.curvatureForm_vertical p ξ (v 1)))
      · refine neg_eq_zero.1 (((η p).map_swap v (show (0 : Fin 2) ≠ 1 by decide)).symm.trans ?_)
        exact (hη p _).trans ((congrArg (LieGroup.curvatureForm I IP Θ p · (v 0)) hi).trans
          (hΘ'.curvatureForm_vertical p ξ (v 0)))
    · rw [hη, hη]
      exact hΘ'.curvatureForm_smul g p (v 0) (v 1)
  obtain ⟨F, hF, -⟩ := (hP.existsUnique_adjointForm_iff η).2 hlaw
  have hF' (p : P.E) (v w : TangentSpace IP p) :
      (F (P.proj p) ![mfderiv IP IM P.proj p v, mfderiv IP IM P.proj p w]).1 ⟨p, rfl⟩ =
        LieGroup.curvatureForm I IP Θ p v w := by
    have e : (fun i ↦ mfderiv IP IM P.proj p (![v, w] i)) =
        ![mfderiv IP IM P.proj p v, mfderiv IP IM P.proj p w] := by
      funext i
      fin_cases i <;> rfl
    rw [← e]
    exact (hF p ![v, w]).trans (hη p ![v, w])
  refine ⟨F, fun F' ↦ ⟨fun h ↦ hP.adjointTwoForm_ext fun p v w ↦ (h p v w).trans (hF' p v w).symm,
    ?_⟩, fun h ↦ hP.adjointTwoForm_ext fun p v w ↦ (hF' p v w).trans (h.2 p v w), ?_⟩
  · rintro rfl
    exact hF'
  · rintro rfl
    exact ⟨hΘ, fun p v w ↦ (hF' p v w).symm⟩

end PrincipalBundle
