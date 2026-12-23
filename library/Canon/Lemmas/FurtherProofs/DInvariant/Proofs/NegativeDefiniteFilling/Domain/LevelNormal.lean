import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Pullback
import Canon.Lemmas.Skein.SurfaceChart
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

/-!
# The positive normal along a bicollar

Let `β` be a bicollar of a three-manifold `L` in a four-manifold, preserving orientation, and `J`
a complex structure near it.  The component along `L` of `J ∂ₛ` is a nowhere zero field, and it is
a positive normal of the complex tangencies: so every cut of a four-manifold along a bicollar
gives both sides one class of vector fields.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.exists_isPositiveNormal_of_bicollar`: the field.
* `FurtherProofs.DInvariant.FloerAnalysis.IsPositiveNormal.pullback`: positive normals seen in a
  domain. -/

open scoped Manifold ContDiff Topology

open Set Filter Function Module

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

/-- Three-dimensional Euclidean space. -/
@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

/-- Four-dimensional Euclidean space. -/
@[reducible] private def E4 := EuclideanSpace ℝ (Fin 4)

/-- A vector `v` of the hyperplane whose image by the structure `J` points to the negative side
makes `(v, e, J e)` positive for `e` in the complex line of the hyperplane. -/
private theorem orientation_eq_of_flux (A : (ℝ × E3) ≃ₗ[ℝ] E4) (J : E4 →L[ℝ] E4)
    (o₄ : Orientation ℝ E4 (Fin (finrank ℝ E4))) (o₃ : Orientation ℝ E3 (Fin (finrank ℝ E3)))
    (hn : finrank ℝ (ℝ × E3) = finrank ℝ E4)
    (hJo : ∀ B : Basis (Fin 4) ℝ E4, B 1 = J (B 0) → B 3 = J (B 2) →
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o₄)
    (hA : Orientation.reindex ℝ E4 (finCongr hn) (Orientation.map _ A (Orientation.prod
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation o₃)) = o₄)
    {v : E3} (hv : (A.symm (J (A (0, v)))).1 < 0) (b : Basis (Fin 3) ℝ E3) (h0 : b 0 = v)
    (h12 : J (A (0, b 1)) = A (0, b 2)) :
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o₃ := by
  let B : Basis (Fin 4) ℝ (ℝ × E3) :=
    ((Basis.singleton (Fin 1) ℝ).prod b).reindex finSumFinEquiv
  let p := A.symm (J (A (0, v)))
  let τ : Fin 4 → ℝ × E3 := ![(0, v), p, (0, b 1), (0, b 2)]
  have hdet : B.det τ = -p.1 := by
    have hrepr : ∀ (q : ℝ × E3) (i : Fin 4),
        B.repr q i = ![q.1, b.repr q.2 0, b.repr q.2 1, b.repr q.2 2] i := fun q i => by
      obtain ⟨k, rfl⟩ := (finSumFinEquiv (m := 1) (n := 3)).surjective i
      rw [show B.repr q (finSumFinEquiv k) = ((Basis.singleton (Fin 1) ℝ).prod b).repr q k by
        rw [Basis.repr_reindex_apply, Equiv.symm_apply_apply]]
      rcases k with k | k <;> fin_cases k <;> simp <;> rfl
    rw [Basis.det_apply, Matrix.det_succ_row_zero]
    simp [τ, Fin.sum_univ_succ, Matrix.det_fin_three, Basis.toMatrix_apply, hrepr, ← h0,
      Fin.succAbove]
  have hpos : 0 < B.det τ := by rw [hdet]; linarith [show p.1 < 0 from hv]
  obtain ⟨hli, hsp⟩ := (B.is_basis_iff_det (v := τ)).2 hpos.ne'.isUnit
  let T : Basis (Fin 4) ℝ (ℝ × E3) := Basis.mk hli hsp.ge
  have hT : ∀ i, T i = τ i := fun i => Basis.mk_apply hli hsp.ge i
  have hn4 : finrank ℝ (ℝ × E3) = 4 := hn.trans finrank_euclideanSpace_fin
  have h4 := hJo (T.map A) (by simp [hT, τ, p]) (by simp [hT, τ, h12])
  have hsame : (T.reindex (finCongr hn4.symm)).orientation =
      (B.reindex (finCongr hn4.symm)).orientation := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos]
    have : (T.reindex (finCongr hn4.symm) : _ → _) = τ ∘ finCongr hn4 := by
      funext i
      simp [Basis.reindex_apply, hT]
    rw [this]
    simpa [Basis.det_reindex, Function.comp_def] using hpos
  have hmap : Orientation.reindex ℝ E4 (finCongr hn)
      (Orientation.map _ A (T.reindex (finCongr hn4.symm)).orientation) = o₄ := by
    rw [← h4]
    refine (Manifold.reindex_map_orientation_eq_iff hn4 finrank_euclideanSpace_fin hn T
      (T.map A) A).2 ?_
    rw [show (fun i => A (T i)) = T.map A from funext fun i => (T.map_apply A i).symm,
      Basis.det_self]
    exact one_pos
  rw [hsame, ← hA] at hmap
  have hprod := (Orientation.map _ A).injective ((Orientation.reindex ℝ E4 _).injective hmap)
  rw [← Orientation.prod_orientation_reindex_finSumFinEquiv (finrank_self ℝ)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) hn4 (Basis.singleton (Fin 1) ℝ) b] at hprod
  refine (Orientation.eq_or_eq_neg _ o₃ (Fintype.card_fin _)).resolve_right fun e => ?_
  rw [e, Orientation.prod_neg_right] at hprod
  exact Module.Ray.ne_neg_self _ hprod.symm

/-- The component along the hyperplane of the image of the normal by a complex structure is
sent to the negative side. -/
private theorem flux_neg (A : (ℝ × E3) ≃ₗ[ℝ] E4) (J : E4 →L[ℝ] E4) (hJ : ∀ w, J (J w) = -w) :
    (A.symm (J (A (0, (A.symm (J (A (1, 0)))).2)))).1 < 0 := by
  set p := A.symm (J (A (1, 0)))
  have hp : J (A (1, 0)) = A p := (A.apply_symm_apply _).symm
  have e1 : ((0 : ℝ), p.2) = p - p.1 • ((1 : ℝ), (0 : E3)) := by ext <;> simp
  have e2 : J (A (0, p.2)) = A (-((1 : ℝ), (0 : E3)) - p.1 • p) := by
    rw [e1, map_sub, map_smul, map_sub, map_smul, hp, map_sub, map_neg, map_smul, ← hp, hJ]
  rw [e2, LinearEquiv.symm_apply_apply]
  simp only [Prod.fst_sub, Prod.fst_neg, Prod.smul_fst, smul_eq_mul]
  nlinarith [mul_self_nonneg p.1]

/-- A vector sent to the negative side is not zero. -/
private theorem ne_zero_of_flux (A : (ℝ × E3) ≃ₗ[ℝ] E4) (J : E4 →L[ℝ] E4) {v : E3}
    (h : (A.symm (J (A (0, v)))).1 < 0) : v ≠ 0 := by
  rintro rfl
  simp [show ((0 : ℝ), (0 : E3)) = 0 from rfl] at h

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oX : Manifold.Orientation (𝓡∂ 4) X} {oY : Manifold.Orientation (𝓡 3) Y}

/-- The tangent map of a map smooth on an open set is continuous over it. -/
private theorem continuousAt_tangentMap_of_contMDiffOn {E E' H H' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] {f : M → M'} {U : Set M}
    (hf : ContMDiffOn I I' ∞ f U) (hU : IsOpen U) {p : TangentBundle I M} (hp : p.1 ∈ U) :
    ContinuousAt (tangentMap I I' f) p := by
  have hO : IsOpen (Bundle.TotalSpace.proj ⁻¹' U : Set (TangentBundle I M)) :=
    hU.preimage (FiberBundle.continuous_proj _ _)
  refine ((hf.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).continuousAt
    (hO.mem_nhds hp)).congr (eventually_of_mem (hO.mem_nhds hp) fun q hq => ?_)
  exact congrArg (fun L => (⟨f q.1, L q.2⟩ : TangentBundle I' M'))
    (mfderivWithin_of_mem_nhds (hU.mem_nhds hq))

/-- **The positive normal along a bicollar.** -/
theorem exists_isPositiveNormal_of_bicollar (S : AlmostComplexPair oX) {β : ℝ × Y → X}
    (hloc : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ β (0, y))
    (hor : ∀ y, (Manifold.lineOrientation.prod oY).PreservesAt oX β (0, y))
    (hP : ∀ y, β (0, y) ∉ S.punctures) :
    ∃ v : ∀ y : Y, TangentSpace (𝓡 3) y,
      SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v ∧
        IsPositiveNormal oY (fun y => β (0, y)) S.J v := by
  let d := fun y : Y => mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) β (0, y)
  have hA : ∀ y, ∃ A : (ℝ × E3) ≃ₗ[ℝ] E4, (∀ w, A w = d y w) ∧ ∃ hn,
      Orientation.reindex ℝ E4 (finCongr hn) (Orientation.map _ A (Orientation.prod
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
        (oY.toFun y))) = oX.toFun (β (0, y)) := fun y => by
    obtain ⟨A, hA, ho⟩ := hor y
    exact ⟨A, hA, _, ho⟩
  choose A hAd hn hAo using hA
  let J := fun y : Y => (S.J (β (0, y)) : E4 →L[ℝ] E4)
  let v : ∀ y : Y, TangentSpace (𝓡 3) y := fun y => ((A y).symm (J y (A y (1, 0)))).2
  have hJJ : ∀ y w, J y (J y w) = -w := fun y w => S.J_J (hP y) w
  have hflux : ∀ y, ((A y).symm (J y (A y (0, v y)))).1 < 0 := fun y =>
    flux_neg (A y) (J y) (hJJ y)
  have hdj : ∀ y w, mfderiv (𝓡 3) (𝓡∂ 4) (fun z => β (0, z)) y w = A y (0, w) := fun y w => by
    have h1 : HasMFDerivAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z : Y => ((0 : ℝ), z)) y
        ((0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3)) :=
      (hasMFDerivAt_const (0 : ℝ) y).prodMk (hasMFDerivAt_id y)
    rw [show (fun z => β (0, z)) = β ∘ fun z : Y => ((0 : ℝ), z) from rfl,
      (((hloc y).mdifferentiableAt (by simp)).hasMFDerivAt.comp y h1).mfderiv, hAd]
    rfl
  refine ⟨v, ⟨?_, fun y h0 => ?_, fun y hy => ?_⟩, fun y => ⟨fun w hw => ?_, fun b h0 h12 => ?_⟩⟩
  · refine continuous_iff_continuousAt.2 fun y₀ => ?_
    obtain ⟨Φ, hΦ₀, hΦ⟩ := hloc y₀
    have hσ : ContMDiffOn (𝓡∂ 4) (𝓡 3) ∞ (Prod.snd ∘ Φ.symm) Φ.target :=
      contMDiff_snd.comp_contMDiffOn Φ.contMDiffOn_invFun
    have hβ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ β Φ.source :=
      Φ.contMDiffOn_toFun.congr hΦ
    let u : Y → TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) := fun y => ⟨(0, y), ((1 : ℝ), (0 : E3))⟩
    have hu : Continuous u := by
      have h1 : Continuous fun y : Y => ((⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ),
          (⟨y, (0 : E3)⟩ : TangentBundle (𝓡 3) Y)) :=
        continuous_const.prodMk (Bundle.Trivialization.continuous_zeroSection ℝ)
      exact (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp h1
    have hmid : ContinuousAt (fun y => (⟨β (0, y), S.J (β (0, y)) (d y (1, 0))⟩ :
        TangentBundle (𝓡∂ 4) X)) y₀ :=
      S.continuousAt_J hP ((continuousAt_tangentMap_of_contMDiffOn hβ Φ.open_source
        (p := u y₀) hΦ₀).comp hu.continuousAt)
    have hy₀ : β (0, y₀) ∈ Φ.target := (hΦ hΦ₀).symm ▸ Φ.map_source hΦ₀
    refine (ContinuousAt.comp (x := y₀) (continuousAt_tangentMap_of_contMDiffOn hσ Φ.open_target
      (p := ⟨β (0, y₀), S.J (β (0, y₀)) (d y₀ (1, 0))⟩) hy₀) hmid).congr ?_
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (Φ.open_source.mem_nhds hΦ₀)] with y hy
    replace hy : ((0 : ℝ), y) ∈ Φ.source := hy
    have hy' : β (0, y) ∈ Φ.target := (hΦ hy).symm ▸ Φ.map_source hy
    have hback : Φ.symm (β (0, y)) = (0, y) := by rw [hΦ hy]; exact Φ.left_inv hy
    have hev : (Prod.snd ∘ Φ.symm) ∘ β =ᶠ[𝓝 ((0 : ℝ), y)] Prod.snd :=
      eventually_of_mem (Φ.open_source.mem_nhds hy) fun z hz =>
        congrArg Prod.snd ((congrArg Φ.symm (hΦ hz)).trans (Φ.left_inv hz))
    have hcomp := (hev.mfderiv_eq (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (I' := 𝓡 3)).symm.trans
      (mfderiv_comp ((0 : ℝ), y)
        ((hσ.contMDiffAt (Φ.open_target.mem_nhds hy')).mdifferentiableAt (by simp))
        ((hβ.contMDiffAt (Φ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)))
    have hw := congrArg (fun L => L ((A y).symm (J y (A y (1, 0))))) hcomp
    simp only [mfderiv_snd] at hw
    refine Bundle.TotalSpace.ext (congrArg Prod.snd hback) (heq_of_eq ?_)
    refine Eq.trans ?_ hw.symm
    show mfderiv (𝓡∂ 4) (𝓡 3) (Prod.snd ∘ Φ.symm) (β (0, y)) (S.J (β (0, y)) (d y (1, 0))) =
      mfderiv (𝓡∂ 4) (𝓡 3) (Prod.snd ∘ Φ.symm) (β (0, y))
        (d y ((A y).symm (J y (A y (1, 0)))))
    rw [← hAd, ← hAd]
    exact congrArg _ ((A y).apply_symm_apply _).symm
  · exact ne_zero_of_flux (A y) (J y) (hflux y) h0
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact hy.elim
  · have h := hflux y
    rw [hdj, hdj] at hw
    rw [show J y (A y (0, v y)) = A y (0, w) from hw, LinearEquiv.symm_apply_apply] at h
    exact lt_irrefl _ h
  · rw [hdj, hdj] at h12
    exact orientation_eq_of_flux (A y) (J y) (oX.toFun (β (0, y))) (oY.toFun y) (hn y)
      (fun B h1 h3 => (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _ (hP y)).2 B h1 h3)
      (hAo y) (hflux y) b h0 h12

/-- A positive normal of the pair of a manifold is one of the pair read on a domain. -/
theorem IsPositiveNormal.pullback {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 4) Z] [IsManifold (𝓡∂ 4) ∞ Z]
    {oZ : Manifold.Orientation (𝓡∂ 4) Z} {j : Z → X} (ho : oZ.Preserves oX j)
    (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j) {e : Y → Z} (he : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ e)
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {v : ∀ y : Y, TangentSpace (𝓡 3) y} (hv : IsPositiveNormal oY (j ∘ e) J v) :
    IsPositiveNormal oY e (pullbackJ j J) v := fun y => by
  have hd : ∀ w, mfderiv (𝓡 3) (𝓡∂ 4) (j ∘ e) y w =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j (e y) (mfderiv (𝓡 3) (𝓡∂ 4) e y w) := fun w => by
    rw [mfderiv_comp y (hj.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))]
    rfl
  obtain ⟨h1, h2⟩ := hv y
  refine ⟨fun w hw => h1 w ?_, fun b h0 h12 => h2 b h0 ?_⟩
  · rw [hd, hd, ← hw, mfderiv_pullbackJ ho]
    rfl
  · rw [hd, hd, ← h12, mfderiv_pullbackJ ho]
    rfl

end FurtherProofs.DInvariant.FloerAnalysis

end
