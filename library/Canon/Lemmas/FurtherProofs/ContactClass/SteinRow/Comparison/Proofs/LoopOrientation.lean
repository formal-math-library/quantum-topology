/-
The orientation of the surface of a book where an isotopy puts it into a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.PositiveTriple
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.BookFrame
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# The surface of a book in a page

An isotopy that carries the exterior of the tube with tunnels to the lower half of an open book, off
some columns, puts a part of their surface into a page.  There the two orientations agree.

## Main results

* `FurtherProofs.ContactClass.isPositiveTriple_of_collar`: the sides of a function orient its zero
  set.
* `FurtherProofs.ContactClass.BookFrame.isPositiveTriple_inclusion`: the surface in the page.
-/

open Set Function Filter Topology Module Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery HeegaardFloer FarFloer.Contact FarFloer.LensSpace
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- A function that is negative exactly below a plane falls only in directions that go down. -/
theorem snd_neg_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : E × ℝ → ℝ}
    {x : E × ℝ} {L : E × ℝ →L[ℝ] ℝ} (hk : HasFDerivAt k L x) (hx : x.2 = 0)
    (h : ∀ᶠ y in 𝓝 x, (k y < 0 ↔ y.2 < 0)) {w : E × ℝ} (hw : L w < 0) : w.2 < 0 := by
  by_contra! h0
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > (0 : ℝ), 0 < L (-(w + ε • (0, 1))) := by
    have h1 : Tendsto (fun ε : ℝ => L (-(w + ε • (0, 1)))) (𝓝[>] 0) (𝓝 (L (-w))) :=
      ((L.continuous.comp ((continuous_const.add
        (continuous_id.smul continuous_const)).neg)).tendsto' 0 _ (by simp)).mono_left
          nhdsWithin_le_nhds
    obtain ⟨ε, h2, h3⟩ := ((h1.eventually_const_lt (by rw [map_neg]; exact neg_pos.2 hw : 0 < L
        (-w))).and
      self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  set u := -(w + ε • ((0 : E), (1 : ℝ))) with hu
  have hu2 : u.2 < 0 := by
    simp [hu]
    exact neg_lt_iff_pos_add.2 (add_pos_of_nonneg_of_pos h0 hε)
  have h2 : HasDerivAt (fun t : ℝ => k (x + t • u)) (L u) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => x + t • u) (0 : ℝ) (by simpa using hk) h3
  refine hε'.not_ge (le_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.1 h2).mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)) ?_)
  have h3 : Tendsto (fun t : ℝ => x + t • u) (𝓝[>] 0) (𝓝 x) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
      (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [h3.eventually h, self_mem_nhdsWithin] with t ht ht0
  have ht0' : 0 < t := ht0
  have h4 : k (x + t • u) < 0 := ht.2 (by
    simpa [hx] using mul_neg_of_pos_of_neg ht0' hu2)
  have h5 : 0 ≤ k x := not_lt.1 fun h6 => (h.self_of_nhds.1 h6).ne hx
  rw [zero_add, zero_smul, add_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht0'.le) (sub_nonpos.2 (h4.le.trans h5))

/-- **The sides of a function orient its zero set.**  A collar of a complex curve reverses
orientation, and a function is negative exactly below the curve.  Then a positive basis of the curve
and a vector along which the function falls form a positive triple. -/
theorem isPositiveTriple_of_collar {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {D : S × ℝ → M} {p : S}
    (hD : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ D (p, 0))
    (hDo : (oS.prod Diag.lineOrientation).PreservesAt (-o) D (p, 0)) {f : M → ℝ}
    (hf : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), (f (D z) < 0 ↔ z.2 < 0)) {a b : ℂ} (hab : 0 < (conj a * b).im)
    {v : TangentSpace (𝓡 3) (D (p, 0))}
    (hv : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (D (p, 0)) v) < 0) :
    IsPositiveTriple o (D (p, 0)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => D (q, 0)) p a)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => D (q, 0)) p b) v := by
  have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (D (p, 0)) := by
    by_contra h
    rw [mfderiv_zero_of_not_mdifferentiableAt h] at hv
    exact lt_irrefl (0 : ℝ) hv
  have hDd : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) D (p, 0) :=
    hD.mdifferentiableAt (by simp)
  obtain ⟨A, hA, hAo⟩ := hDo
  obtain ⟨w, hw⟩ := A.surjective v
  -- the third vector goes down
  have hw2 : (show ℂ × ℝ from w).2 < 0 := by
    let L : ℂ × ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (D (p, 0))).comp
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) D (p, (0 : ℝ)))
    have h1 : HasFDerivWithinAt
        (writtenInExtChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) (p, (0 : ℝ)) (f ∘ D)) L univ
        (extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (p, (0 : ℝ)) (p, 0)) := by
      have := (hfd.hasMFDerivAt.comp (p, (0 : ℝ)) hDd.hasMFDerivAt).2
      rwa [ModelWithCorners.range_eq_univ] at this
    have h2 : ∀ y : ℂ × ℝ, ((extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (p, (0 : ℝ))).symm y).2 = y.2 :=
      fun _ => rfl
    refine snd_neg_of_hasFDerivAt (h1.hasFDerivAt univ_mem) rfl ?_ (lt_of_eq_of_lt ?_ hv)
    · have h3 := continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (p, (0 : ℝ))
      rw [ContinuousAt, extChartAt_to_inv] at h3
      filter_upwards [h3.eventually hf] with y hy
      rw [h2] at hy
      exact hy
    · exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (D (p, 0))) ((hA w).symm.trans hw)
  -- the first two lie in the surface
  have h2 : ∀ z : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => D (q, 0)) p z :
      TangentSpace (𝓡 3) (D (p, 0))) = A ((z, 0) : ℂ × ℝ) := fun z => by
    have h3 := hDd.hasMFDerivAt.comp p (f := fun q => (q, (0 : ℝ)))
      ((hasMFDerivAt_id p).prodMk (hasMFDerivAt_const (0 : ℝ) p))
    exact (congrArg (fun B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => B z) h3.mfderiv).trans
      (hA ((z, 0) : ℂ × ℝ)).symm
  -- signs
  have hn : finrank ℝ (ℂ × ℝ) = 3 := by simp
  let e : Basis (Fin 3) ℝ (ℂ × ℝ) :=
    (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv
  let A' : (ℂ × ℝ) ≃ₗ[ℝ] TangentSpace (𝓡 3) (D (p, 0)) := A
  obtain ⟨b', hb'⟩ := exists_positiveBasis o (D (p, 0))
  have hdet : ∀ u : Fin 3 → ℂ × ℝ, (b'.det fun i => A' (u i)) =
      (b'.det fun i => A' (e i)) * e.det u := fun u =>
    DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det e (b'.det.compLinearMap A'.toLinearMap)) u
  have hneg : (b'.det fun i => A' (e i)) < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h3 => ?_) (b'.isUnit_det (e.map A')).ne_zero
    have h4 := (Manifold.reindex_map_orientation_eq_iff hn finrank_euclideanSpace_fin
      A.finrank_eq e b' A').2 h3
    have h5 := Diag.prod_orientation_eq (oR := Diag.lineOrientation) hoS (fun _ => rfl) hn (p, 0)
    rw [hb', ← h5] at h4
    exact Module.Ray.ne_neg_self _ (h4.symm.trans hAo)
  have he : e.det ![(a, 0), (b, 0), (show ℂ × ℝ from w)] =
      (conj a * b).im * (show ℂ × ℝ from w).2 := by
    have e0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := rfl
    have e1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := rfl
    have e2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := rfl
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp only [e, Basis.toMatrix_apply, Basis.repr_reindex, Finsupp.mapDomain_equiv_apply, e0, e1,
      e2, Basis.prod_repr_inl, Basis.prod_repr_inr]
    simp
    ring
  refine ⟨b', hb', ?_⟩
  have h3 := hdet ![(a, 0), (b, 0), (show ℂ × ℝ from w)]
  rw [he] at h3
  refine lt_of_lt_of_eq (mul_pos_of_neg_of_neg hneg (mul_neg_of_pos_of_neg hab hw2))
    (h3.symm.trans (congrArg b'.det (funext fun i => ?_)))
  fin_cases i
  exacts [(h2 a).symm, (h2 b).symm, hw]

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ}

/-- **The surface of a book in a page** is oriented as the page: an isotopy carries the side of the
exterior to the lower half of the book, except for columns of height `c`. -/
theorem BookFrame.isPositiveTriple_inclusion (B : BookFrame S)
    {ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ)
    {c : X.carrier → ℝ} (hE : ψ 1 '' (tunnelBody (backTube B.tube) B.tunnel)ᶜ =
      {x | x ∉ (⋃ i, range (K i)) ∧ (ρ x).im < c x}) {p : B.Surface}
    (hp : ψ 1 (B.inclusion p) ∉ ⋃ i, range (K i)) (hc : c =ᶠ[𝓝 (ψ 1 (B.inclusion p))] 0) {a b : ℂ}
    (hab : 0 < (conj a * b).im) {v : TangentSpace (𝓡 3) (ψ 1 (B.inclusion p))}
    (hv : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (ψ 1 (B.inclusion p)) v) = -Complex.I) :
    IsPositiveTriple X.orientation (ψ 1 (B.inclusion p))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => ψ 1 (B.inclusion q)) p a)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => ψ 1 (B.inclusion q)) p b) v := by
  have hρ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ρ (ψ 1 (B.inclusion p)) := by
    by_contra h
    rw [mfderiv_zero_of_not_mdifferentiableAt h] at hv
    exact Complex.I_ne_zero (neg_eq_zero.1 hv.symm)
  let D : B.Surface × ℝ → X.carrier := fun z => ψ 1 (B.collar (B.toLevel z.1, z.2))
  have hΦ : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (fun z : B.Surface × ℝ => (B.toLevel z.1, z.2)) (p, 0) :=
    (B.toLevel.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph _
  have hC := hΦ.comp _ _ (B.isCollar.isLocalDiffeomorph (B.toLevel p, 0))
  have hD : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ D (p, 0) :=
    hC.comp _ _ ((ψ 1).isLocalDiffeomorph _)
  have hDo : (B.complexOrientation.prod Diag.lineOrientation).PreservesAt (-X.orientation) D
      (p, 0) := by
    have h1 : (-X.orientation).PreservesAt (-X.orientation) (ψ 1) (B.collar (B.toLevel p, 0)) :=
      (-X.orientation).preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1 _
    have h2 : (B.complexOrientation.prod Diag.lineOrientation).PreservesAt (-X.orientation)
        (B.collar ∘ fun z : B.Surface × ℝ => (B.toLevel z.1, z.2)) (p, 0) :=
      Manifold.Orientation.PreservesAt.comp (B.isCollar.preserves (B.toLevel p, 0))
        ((B.preserves p).prodMap (Manifold.Orientation.preservesAt_id Diag.lineOrientation (0 : ℝ))
          (B.toLevel.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id)
        (B.isCollar.isLocalDiffeomorph.mdifferentiable (by simp) _) (hΦ.mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp h1 h2
      ((ψ 1).contMDiff.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))
  refine isPositiveTriple_of_collar (f := fun x => (ρ x).im) B.complexOrientation_eq hD hDo ?_ hab
    ?_
  · have hB : IsClosed (⋃ i, range (K i)) := K.isClosed_carrier
    have hDc : ContinuousAt D (p, 0) := (hD.mdifferentiableAt (by simp)).continuousAt
    filter_upwards [hDc.eventually hc, hDc.eventually (hB.isOpen_compl.mem_nhds hp)] with z hz hz'
    have h1 : D z ∈ ψ 1 '' (tunnelBody (backTube B.tube) B.tunnel)ᶜ ↔ z.2 < 0 :=
      (Injective.mem_set_image (f := (ψ 1 : X.carrier → X.carrier)) (ψ 1).injective).trans
        ((not_congr (B.isCollar.mem_body_iff _ _)).trans not_le)
    rw [← h1, hE, mem_ofPred_eq, hz]
    exact ⟨fun h => ⟨hz', h⟩, fun h => h.2⟩
  · have h1 := (Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp _ hρ.hasMFDerivAt).mfderiv
    refine lt_of_eq_of_lt ((congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h1).trans
      (congrArg Complex.im hv)) ?_
    simp

end FurtherProofs.ContactClass
