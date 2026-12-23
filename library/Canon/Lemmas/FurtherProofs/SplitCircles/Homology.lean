/-
The instanton homology of a link with an arc in split coordinates.
-/
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelIndependence
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Slight
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarryForm
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Presents
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Split
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalPoints
import Canon.Lemmas.FurtherProofs.SingularForms.Isomorphism
import Canon.Lemmas.FurtherProofs.SplitCircles.Floer

/-!
# The homology of a link with an arc in split coordinates

A slice whose bundle is modelled by a link with an arc, which is a row of unknotted circles outside
the arc, has the functions on the sets of these circles as homology.

## Main result

* `FurtherProofs.Orbifold.FloerSlice.nonempty_equiv_of_isSplitMap`
-/

open scoped Manifold Quaternion ContDiff
open Set Metric SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SplitCircles

/-- **The homology of a link with an arc in split coordinates.** -/
theorem FloerSlice.nonempty_equiv_of_isSplitMap {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ × ℂ} (hψ : Γ.toTwistedLink.IsHopfMap ψ)
    {K : Set ℝ} {r R : ℝ} (hK : IsRow K r R)
    {q : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : IsSplitMap (Manifold.sphereOrientation 3) ψ (discs K r) q) {N : FloerSlice}
    (hN : N.bundle.IsModelled Γ) :
    Nonempty (N.homology ≃+ (Set ↥(K ∩ Ico 0 (2 * Real.pi)) → ℤ)) := by
  have hψ' : IsHopfMap (𝓡 3) ψ :=
    ⟨hψ.contMDiff, hψ.ne_zero, hψ.surjective_fst _, hψ.surjective_snd _⟩
  obtain ⟨ζ, T₀, F₀, j, U₀, hF₀, hjs, hjt, hj, hU₀, hjU⟩ := hN
  obtain ⟨M, _, _, _, _, Φ, o, T₁, F₁, U₁, hΦ, hT₁, hs₁, hU₁, hF₁⟩ := exists_isHopfBy hψ
  obtain ⟨i, V, his, hit, hi, hV, hiV⟩ := hF₀.exists_isCovered hF₁
  obtain ⟨_, hs, -, hc, T, F, U, hT, hU, hF⟩ :=
    hψ'.exists_isFlatBy (Manifold.sphereOrientation 3) finrank_euclideanSpace_fin three_pos
  obtain ⟨_, _⟩ := hc inferInstance
  -- the map from the orbifold of the slice to the sphere with the flat bundle
  let k := Φ.toHomeomorph.toOpenPartialHomeomorph
  have hk1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ k k.source := Φ.contMDiff.contMDiffOn
  have hk2 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ k.symm k.target := Φ.symm.contMDiff.contMDiffOn
  have hk3 := hT₁.isPositive hψ' hs hs₁ hT hk1 hk2 (fun _ _ => rfl) fun x _ => hΦ x
  have hk4 := hU₁.isCovered hψ' hs hs₁ hU hk1 hk2 fun _ _ => rfl
  have hi3 := hi.trans hk3
  have hg := hj.trans hi3
  have hgF := hjU.trans (hiV.trans hk4)
  set g := j.trans (i.trans k)
  set W := fun x => (U₀ x).trans ((V (j x)).trans ((U₁ (i (j x))).symm.trans (U (k (i (j x))))))
  have hgs : g.source = univ := by simp [g, k, hjs, his]
  have hgt : g.target = univ := by simp [g, k, hjt, hit]
  have hW (x p q) : W x (p * q) = W x p * W x q := by
    have h1 (x p q) : (U₁ x).symm (p * q) = (U₁ x).symm p * (U₁ x).symm q :=
      (U₁ x).injective (by simp [hU₁.map_mul])
    simp [W, hU₀, hV, h1, hU.map_mul]
  have hW' (y p q) : (W (g.symm y)).symm (p * q) = (W (g.symm y)).symm p * (W (g.symm y)).symm q :=
    (W (g.symm y)).injective (by simp [hW])
  -- a one-form without zeros
  obtain ⟨B, b, hB, -⟩ := QuaternionBundle.exists_isBundleMap hg.symm hW' hgF.symm
  have hw := hB.isSmooth_mulVec hgt N.isSmooth_unitForm
  have hw0 (y) : WithLp.toLp 2 (Matrix.mulVec (B y) (N.unitForm.toFun (g.symm y))) ≠ 0 := by
    refine fun h => ?_
    have h1 : N.unitForm.toFun (g.symm y) = 0 := WithLp.ofLp_injective 2
      (Matrix.eq_zero_of_mulVec_eq_zero (hB.det_pos hg.symm (hgt.ge (mem_univ y))).ne'
        (congrArg WithLp.ofLp h))
    have h2 := N.unitForm.norm_eq_one (g.symm y)
    simp [h1] at h2
  -- the slice with the flat bundle
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  obtain ⟨q', U', hq', -⟩ := hq.exists_isSplit hψ' hs (isOpen_discs K r) hT hU hF
  have hik (y) : y ∈ (i.trans k).target := by simp [k, hit]
  obtain ⟨P, S, s, hP, hPs⟩ := hq'.exists_floerSlice hK
    (IsSlight.compl_regular (fun y => ⟨_, hik y, hi3⟩) (by simp) rfl
      DoubleCover.isSlight_compl_regular) hw hw0
  have key (D : SliceDatum (𝓡 3))
      (hD : D = ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, T, F, S⟩) :
      ∃ (φ : OpenPartialHomeomorph N.Space D.Slice) (W : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
        φ.source = univ ∧ φ.target = univ ∧ N.frame.IsPositive D.frame φ ∧
          (∀ x p q, W x (p * q) = W x p * W x q) ∧
            N.bundle.IsCovered D.bundle.toMetricBundle φ W := by
    subst hD
    exact ⟨g, W, hgs, hgt, hg, hW, hgF⟩
  obtain ⟨φ, W₁, h1, h2, h3, h4, h5⟩ := key P.datum hP
  obtain ⟨f, hf⟩ := exists_surjective h1 h2 h3 h4 h5
  obtain ⟨f', hf'⟩ := exists_surjective (φ := φ.symm) h2 h1 h3.symm
    (fun y p q => (W₁ (φ.symm y)).injective (by simp [h4])) h5.symm
  obtain ⟨e⟩ := nonempty_equiv_of_surjective hf hf'
  obtain ⟨δ, hδ⟩ :=
    P.datum.exists_isIndexDegree P.isRegular P.isLocallyDouble.hasIndexStep dvd_rfl
  obtain ⟨e'⟩ := P.nonempty_homology_equiv <| by
    ext x y
    by_contra h0
    have h6 := hPs δ hδ x y
    rw [P.indexDegree_eq_of_differential_ne_zero hδ h0, add_sub_cancel_left] at h6
    exact (by decide : ∀ c : ZMod 4, 1 ≠ 2 * c) _ h6
  exact ⟨e.trans (e'.trans (AddEquiv.arrowCongr s (.refl ℤ)))⟩

end FurtherProofs.Orbifold
