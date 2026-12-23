/-
The two-form of a surface on a family of irreducible connections.
-/
import Canon.Lemmas.InstantonFloer.Admissible.ConnectionFamily
import Canon.Lemmas.InstantonFloer.Admissible.SurfaceParametrisation
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.FibreDuality
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.UniversalClass

/-!
# The two-form of a surface on a family of connections

A closed four-form on `N × M` leaves a closed two-form on `N` for every surface in `M`.  It is made
with the closed one-form dual to the surface or, up to an exact form, by integration over the
surface.  For the four-form of the universal connection it has the values of `IsSurfaceClassValue`.

## Main results

* `InstantonFloer.Admissible.ConnectionFamily.exists_surfaceForm`: the two-form of the values.
* `InstantonFloer.Admissible.FibreSurface.IsParametrisation.exists_slant`: the integrals over the
  surface.
-/

open scoped Manifold ContDiff
open Set Module InstantonWeb Manifold
open FurtherProofs.InstantonKnot.Official

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Admissible

section Coefficient

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}

/-- A top form is determined by its coefficients in the charts. -/
theorem HasCoefficient.unique {Ω Ω' : (p : M) → TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ}
    {ρ : A.Index → Coord 3 → ℝ} (h : HasCoefficient Ω ρ) (h' : HasCoefficient Ω' ρ) : Ω = Ω' := by
  funext p
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  have hf : IsFree (A.axes i) x := by
    by_contra hn
    exact (A.chart_mem_iff i x hx).2 hn
  set e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (LinearEquiv.ofBijective
    (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x).toLinearMap (A.bijective_mfderiv i x hx hf))
  have he : ⇑e = fun k => mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single k 1) := by
    funext k
    have hk : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis k = EuclideanSpace.single k 1 := by simp
    exact (Basis.map_apply _ _ _).trans (congrArg (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x) hk)
  refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
  rw [(Ω _).toAlternatingMap.eq_smul_basis_det e, (Ω' _).toAlternatingMap.eq_smul_basis_det e]
  congr 1
  exact (congrArg (Ω _) he).trans
    ((h i x hx).trans ((h' i x hx).symm.trans (congrArg (Ω' _) he.symm)))

/-- The coefficient of the product of a one-form and a two-form. -/
theorem hasCoefficient_wedgeOne (η : (p : M) → TangentSpace I p [⋀^Fin 1]→L[ℝ] ℝ)
    (W : (p : M) → TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    HasCoefficient (A := A) (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η W) fun i x =>
      ∑ k, chartComponent η i x k * W (A.chart i x)
        ![mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single (k + 1) 1),
          mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single (k + 2) 1)] := by
  intro i x hx
  set e : Fin 3 → TangentSpace I (A.chart i x) := fun k =>
    mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single k 1)
  have h1 : e = ![e 0, e 1, e 2] := by
    funext k
    fin_cases k <;> rfl
  have h2 (k : Fin 3) : chartComponent η i x k = η (A.chart i x) ![e k] :=
    congrArg (η (A.chart i x)) (funext fun j => by rw [Subsingleton.elim j 0]; rfl)
  have h3 : W (A.chart i x) ![e 2, e 0] = -W (A.chart i x) ![e 0, e 2] := by
    have h := (W (A.chart i x)).toAlternatingMap.map_swap ![e 0, e 2] (i := 0) (j := 1) (by simp)
    refine (congrArg (W (A.chart i x)) (funext fun k => ?_)).trans h
    fin_cases k <;> rfl
  refine ((congrArg (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η W (A.chart i x)) h1).trans
    (wedgeOne_apply_two _ _ _ _ _ _ _)).trans (Eq.trans ?_ (Fin.sum_univ_three _).symm)
  rw [h2, h2, h2]
  show η _ ![e 0] * W _ ![e 1, e 2] - η _ ![e 1] * W _ ![e 0, e 2] + η _ ![e 2] * W _ ![e 0, e 1] =
    η _ ![e 0] * W _ ![e 1, e 2] + η _ ![e 1] * W _ ![e 2, e 0] + η _ ![e 2] * W _ ![e 0, e 1]
  rw [h3]
  ring

end Coefficient

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) {P : BifoldBundle A}
  {o : Manifold.Orientation I M}

/-- **The two-form of a surface.**  If a closed four-form `K` on `N × M` is that of the universal
connection, then the values of `IsSurfaceClassValue` are those of a closed two-form on `N`, which is
made from `K` and the one-form dual to the surface. -/
theorem ConnectionFamily.exists_surfaceForm (ho : A.IsOriented) (hpos : IsPositiveAtlas o A)
    (F : ConnectionFamily J N P) (R : FibreSurface I M)
    (hone : ∀ a, ∀ t ∈ F.baseSet a, ∀ v, P.IsOneForm (F.velocity a t v))
    {K : (x : N × M) → TangentSpace (J.prod I) x [⋀^Fin 4]→L[ℝ] ℝ}
    (hK : IsSmoothForm (J.prod I) K) (hd : extDeriv (J.prod I) K = 0)
    (hU : ∀ a, ∀ t ∈ F.baseSet a, ∀ (v : Fin 2 → TangentSpace J t) (bh : Fin 2 → FrameOneForm A)
      (γ : FrameZeroForm A),
      (∀ l, IsHorizontalPart g P (F.connection a t) (F.velocity a t (v l)) (bh l)) →
      IsVerticalCurvature g P (F.connection a t) (bh 0) (bh 1) γ →
      ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, K (t, A.chart i x)
        ![(v 0, 0), (v 1, 0),
          (0, mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single μ 1)),
          (0, mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single ν 1))] =
        slantTwoForm (F.connection a t) (bh 0) (bh 1) γ i x μ ν) :
    ∃ α : (t : N) → TangentSpace J t [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ a, ∀ t ∈ F.baseSet a, ∀ (v : Fin 2 → TangentSpace J t) (r : ℝ),
        IsSurfaceClassValue g P o R (F.connection a t) (fun l => F.velocity a t (v l)) r ↔
          r = α t v) ∧
      Manifold.IsSmoothForm J α ∧ Manifold.extDeriv J α = 0 ∧
      ∀ t v, α t v = integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) R.dualForm
        (sliceRight K (show 2 + 2 = 4 from rfl) t v)) := by
  have hδ : IsSmoothForm I R.dualForm ∧ Manifold.extDeriv I R.dualForm = 0 :=
    CircleLattice.smooth_closed_angularForm R.2.2.1 R.2.2.2.1
  have hδ' : IsSmoothForm (J.prod I) (pullback (J.prod I) I (Prod.snd : N × M → M) R.dualForm) :=
    hδ.1.pullback contMDiff_snd
  have hδd : Manifold.extDeriv (J.prod I)
      (pullback (J.prod I) I (Prod.snd : N × M → M) R.dualForm) = 0 := by
    rw [extDeriv_pullback hδ.1 contMDiff_snd, hδ.2, pullback_zero]
  set Θ := wedgeOne (J.prod I) (ContinuousLinearMap.mul ℝ ℝ)
    (pullback (J.prod I) I (Prod.snd : N × M → M) R.dualForm) K
  have hΘ : IsSmoothForm (J.prod I) Θ := hδ'.wedgeOne _ hK
  have hd' : Manifold.extDeriv (J.prod I) Θ = 0 := by
    rw [extDeriv_wedgeOne_of_closed hδ' hδd hK, hd]
    refine funext fun x => ContinuousAlternatingMap.ext fun v => ?_
    refine (congrArg Neg.neg (wedgeOne_apply _ _ _ _ _)).trans ?_
    simp
  have h5 : 2 + finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 5 := by simp
  have hα (t : N) (v : Fin 2 → TangentSpace J t) : fibreIntegral o Θ h5 t v =
      integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) R.dualForm
        (sliceRight K (show 2 + 2 = 4 from rfl) t v)) := by
    have h1 : ∀ {r : ℕ} (_ : r = finrank ℝ (EuclideanSpace ℝ (Fin 3))) (hr : 2 + r = 5),
        integral I o (sliceRight Θ hr t v) = fibreIntegral o Θ h5 t v := by
      rintro r rfl hr
      exact (fibreIntegral_apply hΘ o h5 t v).symm
    rw [← h1 (r := 3) (by simp) rfl]
    refine congrArg (integral I o) ((sliceRight_wedgeOne_snd R.dualForm K
      (show 2 + 2 = 4 from rfl) (show 2 + (2 + 1) = 4 + 1 from rfl) t v).trans ?_)
    rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul]
  refine ⟨fibreIntegral o Θ h5, fun a t ht v r => ?_, isSmoothForm_fibreIntegral hΘ o h5, ?_, hα⟩
  · have hA i := (hpos i).1
    have hirr := F.isIrreducible a t ht
    have h0 := (isIrreducible_toForm_iff (I := I) g ho hA hirr.1 hirr.1).2 hirr
    set W := wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) R.dualForm
      (sliceRight K (show 2 + 2 = 4 from rfl) t v)
    have key (bh : Fin 2 → FrameOneForm A) (γ : FrameZeroForm A)
        (hbh : ∀ l, IsHorizontalPart g P (F.connection a t) (F.velocity a t (v l)) (bh l))
        (hγ : IsVerticalCurvature g P (F.connection a t) (bh 0) (bh 1) γ) :
        HasCoefficient W fun i x => ∑ k, chartComponent R.dualForm i x k *
          slantTwoForm (F.connection a t) (bh 0) (bh 1) γ i x (k + 1) (k + 2) := by
      intro i x hx
      refine (hasCoefficient_wedgeOne R.dualForm _ i x hx).trans
        (Finset.sum_congr rfl fun k _ => congrArg (chartComponent R.dualForm i x k * ·) ?_)
      rw [← hU a t ht v bh γ hbh hγ i x hx, sliceRight_apply]
      refine congrArg (K (t, A.chart i x)) (funext fun l => ?_)
      fin_cases l <;> rfl
    rw [hα]
    constructor
    · rintro ⟨-, -, -, bh, γ, Ω, hbh, hγ, hΩ, rfl⟩
      rw [hΩ.unique (key bh γ hbh hγ)]
    · rintro rfl
      obtain ⟨bh, hbh⟩ : ∃ bh : Fin 2 → FrameOneForm A, ∀ l,
          IsHorizontalPart g P (F.connection a t) (F.velocity a t (v l)) (bh l) :=
        ⟨_, fun l => isHorizontalPart_ofForm (I := I) g ho hA hirr.1 hirr.1 h0 (hone a t ht (v l))⟩
      obtain ⟨γ, hγ⟩ : ∃ γ, IsVerticalCurvature g P (F.connection a t) (bh 0) (bh 1) γ :=
        ⟨_, isVerticalCurvature_ofSection (I := I) g ho hA hirr.1 hirr.1 h0 (hbh 0).1 (hbh 1).1⟩
      exact ⟨hδ, hirr, fun l => hone a t ht (v l), bh, γ, W, hbh, hγ, key bh γ hbh hγ, rfl⟩
  · rw [extDeriv_fibreIntegral (by simp) hΘ o h5 (by simp), hd']
    refine funext fun t => ContinuousAlternatingMap.ext fun v => ?_
    rw [fibreIntegral_apply isSmoothForm_zero]
    have h0 := integral_smul_top o (k := finrank ℝ (EuclideanSpace ℝ (Fin 3))) rfl (0 : ℝ)
      (0 : (p : M) → TangentSpace I p [⋀^Fin _]→L[ℝ] ℝ)
    rw [zero_smul, zero_smul] at h0
    exact (congrArg (integral I o) (funext fun x => ContinuousAlternatingMap.ext fun u =>
      sliceRight_apply _ _ _ _ _)).trans h0

/-- The integrals of the dual one-form against the slices of a closed four-form `K` on `N × M` are,
up to an exact form, the integrals over the surface of the slices of every form cohomologous
to `K`. -/
theorem FibreSurface.IsParametrisation.exists_slant {R : FibreSurface I M} {S : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [CompactSpace S] {oS : Manifold.Orientation (𝓡 2) S} {f : S → M}
    (hf : R.IsParametrisation o oS f)
    {K K' : (x : N × M) → TangentSpace (J.prod I) x [⋀^Fin 4]→L[ℝ] ℝ}
    (hK : IsSmoothForm (J.prod I) K') (hd : extDeriv (J.prod I) K' = 0)
    (h : K - K' ∈ exactForms (J.prod I) (N × M) 4) :
    ∃ β ∈ exactForms J N 2, ∀ t v,
      integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) R.dualForm
        (sliceRight K (show 2 + 2 = 4 from rfl) t v)) =
      integral (𝓡 2) oS (pullback (𝓡 2) I f (sliceRight K' (show 2 + 2 = 4 from rfl) t v)) +
        β t v := by
  have hδ : IsSmoothForm I R.dualForm ∧ Manifold.extDeriv I R.dualForm = 0 :=
    CircleLattice.smooth_closed_angularForm R.2.2.1 R.2.2.2.1
  obtain ⟨L, hL⟩ := h
  obtain ⟨β₁, hβ₁, h₁⟩ := exists_integral_angularForm_wedge_slice_eq (o := o) (oF := oS)
    finrank_euclideanSpace_fin hf.1.contMDiff hf.1.isEmbedding.injective
    (fun q => (hf.1.isImmersion.isImmersionAt q).mfderiv_injective (by simp))
    (hf.range_eq.trans R.2.1) R.2.2.1 R.2.2.2.1
    (fun q => R.2.2.2.2 _ ((hf.range_eq.trans R.2.1).le (mem_range_self q))) hf.frameSign_eq hK hd
    (show 1 + 1 + 2 = 3 + 1 from rfl)
  obtain ⟨β₂, hβ₂, h₂⟩ := exists_integral_wedgeOne_slice_extDeriv_eq o (k := 2) (by simp) hδ.1 hδ.2
    L.2 (show 1 + 1 + 2 = 3 + 1 from rfl)
  refine ⟨β₁ + β₂, add_mem hβ₁ hβ₂, fun t v => ?_⟩
  have h0 : sliceRight K (show 2 + 2 = 4 from rfl) t v =
      sliceRight K' (show 2 + 2 = 4 from rfl) t v +
        sliceRight (extDeriv (J.prod I) L.1) (show 2 + 2 = 4 from rfl) t v := by
    funext q
    refine ContinuousAlternatingMap.ext fun u => ?_
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, sliceRight_apply, sliceRight_apply,
      sliceRight_apply]
    exact sub_eq_iff_eq_add'.1 (DFunLike.congr_fun (congrFun hL (t, q)) (elimVectors _ v u)).symm
  rw [h0, wedgeOne_add_right]
  refine (integral_add_of_continuousInCharts I o
    (hδ.1.wedgeOne _ (isSmoothForm_sliceRight hK _ t v)).continuousInCharts
    (hδ.1.wedgeOne _ (isSmoothForm_sliceRight L.2.extDeriv _ t v)).continuousInCharts
    (by simp)).trans ((congrArg₂ (· + ·) (h₁ t v) (h₂ t v)).trans (add_assoc _ _ _))

end InstantonFloer.Admissible
