/-
The curvature of a connection is equivariant and horizontal.
-/
import Canon.Lemmas.Gauge.AdjointDeriv
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.FormInChart
import Canon.Lemmas.Gauge.HyperplaneFlat

/-!
# The curvature of a connection on a principal bundle

For a connection `Θ` on a smooth principal bundle the curvature `Ω` satisfies the two linear
equations of a form with values in the adjoint bundle: `R_g^* Ω = Ad g⁻¹ Ω`, and `Ω` vanishes
when one of its arguments is vertical.

## Main results

* `LieGroup.adjoint_lie`: `Ad g` preserves the bracket.
* `PrincipalBundle.IsConnection.curvatureForm_smul`: equivariance.
* `PrincipalBundle.IsConnection.curvatureForm_vertical`: horizontality.
-/

open Bundle MulOpposite Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- `Ad (g * h) = Ad g ∘ Ad h`. -/
theorem adjoint_mul_apply (g h : G) (v : GroupLieAlgebra I G) :
    adjoint I G (g * h) v = adjoint I G g (adjoint I G h v) := by
  have hd : ∀ a : G, MDifferentiableAt I I (fun x : G => a * x * a⁻¹) 1 := fun a =>
    (((contMDiff_const (c := a)).mul contMDiff_id).mul contMDiff_const).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have e : (fun x : G => g * h * x * (g * h)⁻¹) =
      (fun x : G => g * x * g⁻¹) ∘ fun x : G => h * x * h⁻¹ := by
    funext x
    simp [mul_inv_rev, mul_assoc]
  have h1 := mfderiv_comp_apply_of_eq (g := fun x : G => g * x * g⁻¹)
    (f := fun x : G => h * x * h⁻¹) 1 (hd g) (hd h) (by simp) v
  rw [← e] at h1
  exact h1

/-- `Ad g` is a homomorphism of Lie algebras. -/
theorem adjoint_lie [CompleteSpace E] (g : G) (η v : GroupLieAlgebra I G) :
    adjoint I G g ⁅η, v⁆ = ⁅adjoint I G g η, adjoint I G g v⁆ := by
  let L : E →L[ℝ] E := adjoint I G g
  let f : G → E := fun x => @id E (adjoint I G x⁻¹ (adjoint I G g v))
  let f₀ : G → E := fun x => @id E (adjoint I G x⁻¹ v)
  let c : G → G := fun x => g * x * g⁻¹
  have hc : MDifferentiableAt I I c 1 :=
    (((contMDiff_const (c := g)).mul contMDiff_id).mul contMDiff_const).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hs : ∀ w : GroupLieAlgebra I G,
      MDifferentiableAt I 𝓘(ℝ, E) (fun x : G => @id E (adjoint I G x⁻¹ w)) 1 := fun w =>
    ((contMDiff_adjoint_apply I).comp
      (contMDiff_id.inv.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have e : f ∘ c = L ∘ f₀ := by
    funext x
    show @id E (adjoint I G (g * x * g⁻¹)⁻¹ (adjoint I G g v)) =
      @id E (adjoint I G g (adjoint I G x⁻¹ v))
    rw [← adjoint_mul_apply, ← adjoint_mul_apply]
    simp [mul_assoc]
  have h1 := mfderiv_comp_apply_of_eq (g := f) (f := c) 1 (hs _) hc (by simp [c]) η
  have h2 := mfderiv_comp_apply_of_eq (g := L) (f := f₀) 1
    L.differentiableAt.mdifferentiableAt (hs v) rfl η
  rw [e, h2, mfderiv_eq_fderiv, L.fderiv] at h1
  have h3 : adjoint I G g (-⁅η, v⁆) = -⁅adjoint I G g η, adjoint I G g v⁆ :=
    ((congrArg (fun b : E => L b) (mfderiv_adjoint_inv_apply I η v)).symm.trans h1).trans
      (mfderiv_adjoint_inv_apply I (adjoint I G g η) (adjoint I G g v))
  rw [map_neg] at h3
  exact neg_injective h3

variable {I} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type*}
  [TopologicalSpace HX] {J : ModelWithCorners ℝ F HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] [IsManifold J ∞ X]

/-- The curvature of `Ad g ∘ Θ` is `Ad g` of that of `Θ`. -/
theorem curvatureForm_adjoint_comp [CompleteSpace E] (g : G)
    {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G} {x : X}
    (hΘ : DifferentiableWithinAt ℝ (formInChart I J Θ x) (range J) (extChartAt J x x))
    (v w : TangentSpace J x) :
    curvatureForm I J (fun y => adjoint I G g ∘L Θ y) x v w =
      adjoint I G g (curvatureForm I J Θ x v w) := by
  let L : E →L[ℝ] E := adjoint I G g
  have hu := J.uniqueDiffOn _ (mem_range_self (f := ⇑J) (chartAt HX x x))
  have hf : formInChart I J (fun y => adjoint I G g ∘L Θ y) x =
      fun z => L.compContinuousAlternatingMap (formInChart I J Θ x z) := by
    funext z
    ext u
    rfl
  have hd : extDerivWithin (formInChart I J (fun y => adjoint I G g ∘L Θ y) x) (range J)
      (extChartAt J x x) = L.compContinuousAlternatingMap
        (extDerivWithin (formInChart I J Θ x) (range J) (extChartAt J x x)) := by
    rw [hf]
    ext u
    have hL : DifferentiableWithinAt ℝ
        (fun z => L.compContinuousAlternatingMap (formInChart I J Θ x z)) (range J)
        (extChartAt J x x) :=
      ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ F E E (Fin 1)
        L).differentiableAt).comp_differentiableWithinAt _ hΘ
    rw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      extDerivWithin_apply hΘ hu, extDerivWithin_apply hL hu, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    refine congrArg _ ?_
    have h := (L.hasFDerivAt.comp_hasFDerivWithinAt (extChartAt J x x)
      (hΘ.continuousAlternatingMap_apply_const (i.removeNth u)).hasFDerivWithinAt).fderivWithin hu
    exact congrArg (fun T : F →L[ℝ] E => T (u i)) h
  show @id (GroupLieAlgebra I G) (extDerivWithin
      (formInChart I J (fun y => adjoint I G g ∘L Θ y) x) (range J) (extChartAt J x x) ![v, w]) +
    ⁅adjoint I G g (Θ x v), adjoint I G g (Θ x w)⁆ = _
  rw [hd, ← adjoint_lie]
  exact (L.map_add _ _).symm

end LieGroup

namespace PrincipalBundle

open LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace HQ P.E] [IsManifold IQ ∞ P.E]
  {hP : P.IsSmooth IM I IQ} {Θ : ∀ p : P.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G}

/-- The curvature of a connection is equivariant: `R_g^* Ω = Ad g⁻¹ Ω`. -/
theorem IsConnection.curvatureForm_smul (hΘ : P.IsConnection I IQ hP Θ) (g : G) (p : P.E)
    (v w : TangentSpace IQ p) :
    curvatureForm I IQ Θ (op g • p) (mfderiv IQ IQ (fun q : P.E => op g • q) p v)
        (mfderiv IQ IQ (fun q : P.E => op g • q) p w) =
      adjoint I G g⁻¹ (curvatureForm I IQ Θ p v w) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd := differentiableWithinAt_formInChart hΘ.contMDiff
  have hR : ContMDiff IQ IQ ∞ fun q : P.E => op g • q :=
    hP.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)
  have e : (fun q : P.E => Θ (op g • q) ∘L mfderiv IQ IQ (fun q : P.E => op g • q) q) =
      fun q => adjoint I G g⁻¹ ∘L Θ q := by
    funext q
    exact ContinuousLinearMap.ext fun u => hΘ.equivariant g q u
  rw [← curvatureForm_comp_mfderiv hR hd p v w, e, curvatureForm_adjoint_comp g⁻¹ (hd p)]

/-- The curvature of a connection is horizontal: it vanishes on a vertical vector. -/
theorem IsConnection.curvatureForm_vertical (hΘ : P.IsConnection I IQ hP Θ) (p : P.E)
    (ξ : GroupLieAlgebra I G) (w : TangentSpace IQ p) :
    curvatureForm I IQ Θ p (mfderiv I IQ (fun a : G => op a • p) 1 ξ) w = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd := differentiableWithinAt_formInChart hΘ.contMDiff
  set act : P.E × G → P.E := fun z => op z.2 • z.1 with hact
  have ha : ContMDiff (IQ.prod I) IQ ∞ act := hP.contMDiff_smul
  set C : ∀ z : P.E × G, TangentSpace (IQ.prod I) z →L[ℝ] GroupLieAlgebra I G :=
    fun z => Θ (act z) ∘L mfderiv (IQ.prod I) IQ act z with hC
  have hCd : ∀ z, DifferentiableWithinAt ℝ (formInChart I (IQ.prod I) C z) (range (IQ.prod I))
      (extChartAt (IQ.prod I) z z) :=
    differentiableWithinAt_formInChart (hΘ.contMDiff.comp (ha.contMDiff_tangentMap le_rfl))
  have hval : ∀ (q : P.E) (a : G) (u : EQ × E), @id E (C (q, a) u) =
      @id E (adjoint I G a⁻¹ (Θ q u.1)) +
        @id E (mfderiv I I (fun b : G => a⁻¹ * b) a u.2) := by
    intro q a u
    have h := hΘ.apply_mfderiv_smul (J := IQ.prod I) (r := Prod.fst) (h := Prod.snd)
      (y := (q, a)) mdifferentiableAt_fst mdifferentiableAt_snd u
    rw [mfderiv_fst, mfderiv_snd] at h
    exact h
  -- the chart expression of `C` at `(p, 1)`
  set z₀ : EQ × E := (extChartAt IQ p p, extChartAt I (1 : G) 1) with hz₀
  have hbase : extChartAt (IQ.prod I) (p, (1 : G)) (p, (1 : G)) = z₀ := by
    rw [extChartAt_prod]
    rfl
  have hchart : ∀ z : EQ × E, z.1 ∈ (extChartAt IQ p).target →
      z.2 ∈ (extChartAt I (1 : G)).target → ∀ u : EQ × E,
      formInChart I (IQ.prod I) C (p, (1 : G)) z ![u] =
        @id E (C ((extChartAt IQ p).symm z.1, (extChartAt I (1 : G)).symm z.2)
          (mfderivWithin 𝓘(ℝ, EQ) IQ (extChartAt IQ p).symm (range IQ) z.1 u.1,
            mfderivWithin 𝓘(ℝ, E) I (extChartAt I (1 : G)).symm (range I) z.2 u.2)) := by
    intro z hz1 hz2 u
    set σ := extChartAt (IQ.prod I) (p, (1 : G)) with hσ
    have hzt : z ∈ σ.target := by
      rw [hσ, extChartAt_prod]
      exact ⟨hz1, hz2⟩
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, EQ × E) (range (IQ.prod I)) z :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        ((IQ.prod I).uniqueDiffOn _ (extChartAt_target_subset_range _ hzt))
    have hpt : σ.symm z =
        ((extChartAt IQ p).symm z.1, (extChartAt I (1 : G)).symm z.2) := by
      rw [hσ, extChartAt_prod]
      rfl
    have hfst : (Prod.fst : P.E × G → P.E) ∘ σ.symm = (extChartAt IQ p).symm ∘ Prod.fst := by
      rw [hσ, extChartAt_prod]
      rfl
    have hsnd : (Prod.snd : P.E × G → G) ∘ σ.symm =
        (extChartAt I (1 : G)).symm ∘ Prod.snd := by
      rw [hσ, extChartAt_prod]
      rfl
    have a1 := mfderiv_comp_mfderivWithin z (g := Prod.fst) mdifferentiableAt_fst
      (mdifferentiableWithinAt_extChartAt_symm hzt) hu
    have a2 := mfderivWithin_comp z (g := (extChartAt IQ p).symm) (u := range IQ)
      (f := (Prod.fst : EQ × E → EQ))
      (mdifferentiableWithinAt_extChartAt_symm hz1)
      differentiableWithinAt_fst.mdifferentiableWithinAt
      (fun y hy => by rw [ModelWithCorners.range_prod] at hy; exact hy.1) hu
    have b1 := mfderiv_comp_mfderivWithin z (g := Prod.snd) mdifferentiableAt_snd
      (mdifferentiableWithinAt_extChartAt_symm hzt) hu
    have b2 := mfderivWithin_comp z (g := (extChartAt I (1 : G)).symm) (u := range I)
      (f := (Prod.snd : EQ × E → E))
      (mdifferentiableWithinAt_extChartAt_symm hz2)
      differentiableWithinAt_snd.mdifferentiableWithinAt
      (fun y hy => by rw [ModelWithCorners.range_prod] at hy; exact hy.2) hu
    rw [hfst, a2, mfderiv_fst, mfderivWithin_eq_fderivWithin,
      fderivWithin_fst (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 hu)] at a1
    rw [hsnd, b2, mfderiv_snd, mfderivWithin_eq_fderivWithin,
      fderivWithin_snd (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 hu)] at b1
    show @id E (C (σ.symm z)
      (mfderivWithin 𝓘(ℝ, EQ × E) (IQ.prod I) σ.symm (range (IQ.prod I)) z u)) = _
    exact congrArg₂ (fun (q : P.E × G) (b : EQ × E) => @id E (C q b)) hpt
      (Prod.ext (DFunLike.congr_fun a1 u).symm (DFunLike.congr_fun b1 u).symm)
  set R := range (IQ.prod I)
  have hR : R = range IQ ×ˢ range I := ModelWithCorners.range_prod
  have hu0 : UniqueDiffWithinAt ℝ R z₀ :=
    (IQ.prod I).uniqueDiffOn _ (by rw [← hbase]; exact mem_range_self _)
  have hCd0 : DifferentiableWithinAt ℝ (formInChart I (IQ.prod I) C (p, (1 : G))) R z₀ := by
    rw [← hbase]
    exact hCd (p, 1)
  -- the derivative of the horizontal component along the fibre
  have h1 : fderivWithin ℝ (fun z => formInChart I (IQ.prod I) C (p, (1 : G)) z ![((w, 0) : EQ × E)])
      R z₀ ((0, ξ) : EQ × E) = @id E (-⁅ξ, Θ p w⁆) := by
    have hincl : HasFDerivWithinAt (fun b : E => ((z₀.1, b) : EQ × E))
        (ContinuousLinearMap.inr ℝ EQ E) (range I) z₀.2 :=
      (hasFDerivAt_prodMk_right z₀.1 z₀.2).hasFDerivWithinAt
    have hf := (hCd0.continuousAlternatingMap_apply_const ![((w, 0) : EQ × E)]).hasFDerivWithinAt
    have hcomp := hf.comp z₀.2 hincl (fun b hb => by
      rw [hR]; exact ⟨mem_range_self _, hb⟩)
    set f₀ : G → E := fun a => @id E (adjoint I G a⁻¹ (Θ p w))
    have hev : (fun z => formInChart I (IQ.prod I) C (p, (1 : G)) z ![((w, 0) : EQ × E)]) ∘
        (fun b : E => ((z₀.1, b) : EQ × E)) =ᶠ[𝓝[range I] z₀.2]
          writtenInExtChartAt I 𝓘(ℝ, E) 1 f₀ := by
      filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) (1 : G)] with b hb
      rw [Function.comp_apply, hchart _ (mem_extChartAt_target p) hb, hval]
      have k1 : (mfderivWithin 𝓘(ℝ, EQ) IQ (extChartAt IQ p).symm (range IQ) z₀.1 w : EQ) = w :=
        DFunLike.congr_fun (mfderivWithin_range_extChartAt_symm (I := IQ) (x := p)) w
      have k2 : (extChartAt IQ p).symm z₀.1 = p := extChartAt_to_inv p
      refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
      · exact congrArg₂ (fun (q : P.E) (c : EQ) => @id E (adjoint I G
          ((extChartAt I (1 : G)).symm b)⁻¹ (Θ q c))) k2 k1
      · exact (congrArg (mfderiv I I (fun c : G => ((extChartAt I (1 : G)).symm b)⁻¹ * c)
          ((extChartAt I (1 : G)).symm b)) (map_zero _)).trans (map_zero _)
    have h0 := hcomp.congr_of_eventuallyEq hev.symm
      (hev.self_of_nhdsWithin (extChartAt_target_subset_range _ (mem_extChartAt_target _))).symm
    have hf₀ : MDifferentiableAt I 𝓘(ℝ, E) f₀ 1 :=
      ((contMDiff_adjoint_apply I).comp
        (contMDiff_id.inv.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have h3 := congrArg (fun T : E →L[ℝ] E => T ξ)
      ((I.uniqueDiffOn _ (mem_range_self _)).eq h0 hf₀.hasMFDerivAt.2)
    refine Eq.trans ?_ (mfderiv_adjoint_inv_apply I ξ (Θ p w))
    exact h3
  -- the derivative of the vertical component along the base
  have h2 : fderivWithin ℝ (fun z => formInChart I (IQ.prod I) C (p, (1 : G)) z ![((0, ξ) : EQ × E)])
      R z₀ ((w, 0) : EQ × E) = 0 := by
    have hincl : HasFDerivWithinAt (fun a : EQ => ((a, z₀.2) : EQ × E))
        (ContinuousLinearMap.inl ℝ EQ E) (range IQ) z₀.1 :=
      (hasFDerivAt_prodMk_left z₀.1 z₀.2).hasFDerivWithinAt
    have hf := (hCd0.continuousAlternatingMap_apply_const ![((0, ξ) : EQ × E)]).hasFDerivWithinAt
    have hcomp := hf.comp z₀.1 hincl (fun a ha => by
      rw [hR]; exact ⟨ha, mem_range_self _⟩)
    have hev : (fun z => formInChart I (IQ.prod I) C (p, (1 : G)) z ![((0, ξ) : EQ × E)]) ∘
        (fun a : EQ => ((a, z₀.2) : EQ × E)) =ᶠ[𝓝[range IQ] z₀.1] fun _ => @id E ξ := by
      filter_upwards [extChartAt_target_mem_nhdsWithin (I := IQ) p] with a ha
      rw [Function.comp_apply, hchart _ ha (mem_extChartAt_target _), hval]
      have k1 : (mfderivWithin 𝓘(ℝ, E) I (extChartAt I (1 : G)).symm (range I) z₀.2 ξ : E) = ξ :=
        DFunLike.congr_fun (mfderivWithin_range_extChartAt_symm (I := I) (x := (1 : G))) ξ
      have k2 : (extChartAt I (1 : G)).symm z₀.2 = 1 := extChartAt_to_inv 1
      refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
      · exact (congrArg (fun c => adjoint I G ((extChartAt I (1 : G)).symm z₀.2)⁻¹ c)
          ((congrArg _ (map_zero _)).trans (map_zero (Θ _)))).trans (map_zero _)
      · refine (congrArg₂ (fun (c : G) (b : E) => @id E (mfderiv I I (fun x : G => c⁻¹ * x) c b))
          k2 k1).trans ?_
        rw [show (fun x : G => (1 : G)⁻¹ * x) = id from funext fun x => by simp, mfderiv_id]
        rfl
    have h0 := hcomp.congr_of_eventuallyEq hev.symm
      (hev.self_of_nhdsWithin (extChartAt_target_subset_range _ (mem_extChartAt_target _))).symm
    exact congrArg (fun T : EQ →L[ℝ] E => T w) ((IQ.uniqueDiffOn _ (mem_range_self _)).eq h0
      (hasFDerivWithinAt_const (@id E ξ) z₀.1 (range IQ)))
  -- the curvature of `C` on the vertical vector and a horizontal one
  have hC0 : curvatureForm I (IQ.prod I) C (p, (1 : G)) ((0, ξ) : EQ × E) ((w, 0) : EQ × E) =
      0 := by
    have r0 : Fin.removeNth 0 ![((0, ξ) : EQ × E), ((w, 0) : EQ × E)] = ![((w, 0) : EQ × E)] := by
      funext i; fin_cases i; rfl
    have r1 : Fin.removeNth 1 ![((0, ξ) : EQ × E), ((w, 0) : EQ × E)] = ![((0, ξ) : EQ × E)] := by
      funext i; fin_cases i; rfl
    have hdC : extDerivWithin (formInChart I (IQ.prod I) C (p, (1 : G))) R z₀
        ![((0, ξ) : EQ × E), ((w, 0) : EQ × E)] = @id E (-⁅ξ, Θ p w⁆) := by
      rw [extDerivWithin_apply hCd0 hu0, Fin.sum_univ_two, r0, r1]
      simp only [Matrix.cons_val, h1, h2, smul_zero, add_zero]
      simp
    have hmc : (mfderiv I I (fun x : G => (1 : G)⁻¹ * x) 1 : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := by
      rw [show (fun x : G => (1 : G)⁻¹ * x) = id from funext fun x => by simp, mfderiv_id]
      rfl
    have had : (adjoint I G (1 : G)⁻¹ : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      rw [inv_one]
      unfold adjoint
      rw [show (fun h : G => 1 * h * (1 : G)⁻¹) = id from funext fun h => by simp, mfderiv_id]
      rfl
    have c1 : C (p, (1 : G)) ((0, ξ) : EQ × E) = ξ := by
      let A : E →L[ℝ] E := adjoint I G (1 : G)⁻¹
      let T : EQ →L[ℝ] E := Θ p
      refine (hval p 1 ((0, ξ) : EQ × E)).trans ((congrArg₂ (· + ·) ?_
        (congrArg (fun S : E →L[ℝ] E => S ξ) hmc)).trans (zero_add _))
      exact (congrArg A (map_zero T)).trans (map_zero A)
    have c2 : C (p, (1 : G)) ((w, 0) : EQ × E) = Θ p w := by
      refine (hval p 1 ((w, 0) : EQ × E)).trans ((congrArg₂ (· + ·)
        (congrArg (fun S : E →L[ℝ] E => S (@id E (Θ p w))) had) ?_).trans (add_zero _))
      exact (congrArg (fun S : E →L[ℝ] E => S 0) hmc)
    show @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I (IQ.prod I) C (p, (1 : G))) R
        (extChartAt (IQ.prod I) (p, (1 : G)) (p, (1 : G)))
        ![((0, ξ) : EQ × E), ((w, 0) : EQ × E)]) +
      ⁅C (p, (1 : G)) ((0, ξ) : EQ × E), C (p, (1 : G)) ((w, 0) : EQ × E)⁆ = 0
    rw [hbase, hdC, c1, c2]
    exact neg_add_cancel _
  have hn := curvatureForm_comp_mfderiv ha hd (p, (1 : G)) ((0, ξ) : EQ × E) ((w, 0) : EQ × E)
  rw [hC0] at hn
  have hsplit : ∀ u : EQ × E, (mfderiv (IQ.prod I) IQ act (p, (1 : G)) u : EQ) =
      (mfderiv IQ IQ (fun q : P.E => act (q, (1 : G))) p u.1 : EQ) +
        (mfderiv I IQ (fun a : G => act (p, a)) 1 u.2 : EQ) := fun u =>
    mfderiv_prod_eq_add_apply (I := IQ) (I' := I) (I'' := IQ) (f := act) (p := (p, (1 : G)))
      (v := u) (ha.mdifferentiableAt (by simp))
  have e1 : (mfderiv (IQ.prod I) IQ act (p, (1 : G)) ((0, ξ) : EQ × E) : EQ) =
      mfderiv I IQ (fun a : G => op a • p) 1 ξ :=
    (hsplit _).trans ((congrArg (· + _) (map_zero _)).trans (zero_add _))
  have e2 : (mfderiv (IQ.prod I) IQ act (p, (1 : G)) ((w, 0) : EQ × E) : EQ) = w := by
    refine (hsplit _).trans ((congrArg₂ (· + ·) ?_ (map_zero _)).trans (add_zero _))
    rw [show (fun q : P.E => act (q, (1 : G))) = id from funext fun q => one_smul _ q, mfderiv_id]
    rfl
  have e3 : act (p, (1 : G)) = p := one_smul _ p
  have h4 := congrArg₂ (fun (q : P.E) (b : EQ × EQ) => curvatureForm I IQ Θ q b.1 b.2) e3
    (congrArg₂ Prod.mk e1 e2)
  exact h4.symm.trans hn.symm

end PrincipalBundle
