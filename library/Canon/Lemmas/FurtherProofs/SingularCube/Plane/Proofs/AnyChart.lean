/-
The instanton homology of circles in a plane off a Hopf link.
-/
import Canon.Lemmas.Manifold.ComplementCurves
import Canon.Lemmas.Manifold.DiscTheoremLarge
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SphereInversion
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.PlaneLinks
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Proofs.Homology

/-!
# The homology of circles in a plane in any chart

Two charts off a link and an arc agree on large discs in the plane, up to a diffeomorphism which
keeps the link and the arc.  So the homology of circles in the plane of any chart is that of circles
on a graph below the link.

## Main results

* `FurtherProofs.SingularCube.IsChartOff.exists_diffeomorph`
* `FurtherProofs.Orbifold.Ground.LinkSlice.nonempty_equiv_planeLink_of_isChartOff`
-/

open scoped Manifold ContDiff
open Set Filter SingularInstanton Diagram

noncomputable section

namespace FurtherProofs

namespace SingularCube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {S : Set Y} {κ κ' : ℂ × ℝ → Y}

/-- A chart can be turned over, so that it is positive. -/
private theorem IsChartOff.exists_preserves (o : Manifold.Orientation (𝓡 3) Y)
    (e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ) (hκ : IsChartOff S κ) :
    ∃ κ₁, IsChartOff S κ₁ ∧ (∀ z, κ₁ (z, 0) = κ (z, 0)) ∧
      (Manifold.Orientation.euclidean 3).Preserves o (κ₁ ∘ e) := by
  have h1 (x : EuclideanSpace ℝ (Fin 3)) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (κ ∘ e) x :=
    (e.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hκ.isLocalDiffeomorph _)
  rcases (Manifold.Orientation.euclidean 3).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
    isPreconnected_univ fun x _ => h1 x with h | h
  · exact ⟨κ, hκ, fun _ => rfl, fun x => h x (mem_univ x)⟩
  · let R : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ :=
      (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (ContinuousLinearEquiv.neg ℝ)
    let A := e.trans (R.trans e.symm)
    have hA : (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) A := by
      have h1 : (A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
          (e.symm.toLinearEquiv : (ℂ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
            LinearMap.prodMap .id (-.id) ∘ₗ (e.symm.toLinearEquiv.symm : _ →ₗ[ℝ] ℂ × ℝ) := rfl
      rw [Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff, h1, LinearMap.det_conj,
        LinearMap.det_prodMap]
      simp
    refine ⟨κ ∘ R, hκ.comp R.toDiffeomorph.isLocalDiffeomorph R.injective, fun z => by simp [R],
      fun x => ?_⟩
    have h2 := (h (A x) (mem_univ _)).neg_neg.comp (hA x) ((h1 _).mdifferentiableAt (by simp))
      (A.differentiableAt.mdifferentiableAt)
    rw [Manifold.Orientation.neg_neg] at h2
    convert h2 using 1
    ext y
    simp [A]

/-- **Charts** off a closed set which does not disconnect the manifold agree on compact parts of the
plane, up to a diffeomorphism. -/
theorem IsChartOff.exists_diffeomorph [T2Space Y] (o : Manifold.Orientation (𝓡 3) Y)
    (hS : IsClosed S) (hSc : IsPreconnected Sᶜ) (hκ : IsChartOff S κ) (hκ' : IsChartOff S κ')
    {Z : Set ℂ} (hZ : IsCompact Z) : ∃ g : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y,
      o.Preserves o g ∧ EqOn g id S ∧ ∀ z ∈ Z, g (κ (z, 0)) = κ' (z, 0) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨κ₁, h1, h2, h3⟩ := hκ.exists_preserves o e
  obtain ⟨κ₂, h1', h2', h3'⟩ := hκ'.exists_preserves o e
  obtain ⟨r, hr, hZr⟩ : ∃ r > 0, ∀ z ∈ Z, ‖e.symm (z, 0)‖ ≤ r := by
    obtain ⟨r, hr⟩ := (hZ.image_of_continuousOn (f := fun z => e.symm (z, 0))
      (by fun_prop)).isBounded.exists_norm_le
    exact ⟨max r 1, by simp, fun z hz => (hr _ ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨g, hg, ⟨C, -, hCS, hC⟩, hgr⟩ :=
    Manifold.exists_diffeomorph_eqOn_closedBall_of_isPreconnected o hS.isOpen_compl hSc
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hr (lt_add_one r)
      (f := κ₁ ∘ e) (f' := κ₂ ∘ e)
      (fun x => (e.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (h1.isLocalDiffeomorph _))
      (h1.injective.comp e.injective).injOn h3
      (fun x _ => disjoint_left.1 h1.disjoint (mem_range_self _))
      (fun x => (e.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (h1'.isLocalDiffeomorph _))
      (h1'.injective.comp e.injective).injOn h3'
      (fun x _ => disjoint_left.1 h1'.disjoint (mem_range_self _))
  refine ⟨g, hg o, fun x hx => hC x fun h => hCS h hx, fun z hz => ?_⟩
  have h4 := hgr _ (mem_closedBall_zero_iff.2 (hZr z hz))
  simpa [h2, h2'] using h4

end SingularCube

namespace Orbifold

open SingularCube

/-- **The homology of circles in a plane** in any chart off the knot and the boundary of its
meridian disk. -/
theorem Ground.LinkSlice.nonempty_equiv_planeLink_of_isChartOff
    {G : Ground (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : InjOn vertProj K.carrier)
    (hK' : ∀ s, vertProj (deriv (K 0) s) ≠ 0) {t : ℝ} {v : TangentSpace (𝓡 3) (K.toSphere 0 t)}
    (D : MeridianDisk K.toSphere 0 t v) (hD : ∀ w : ℂ, ‖w‖ ≤ 1 → D w ∈ range Knot.stereoInv)
    (hG : ∀ {C : ConeStructure (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {T : MetricFrame (𝓡 3) (ConeManifold C) 3} {F : QuaternionBundle T}, G.IsLink F →
      ∀ {m : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A : Form},
      IsSingularModel Γ A → C.zeros = Γ.link.carrier →
      Γ.arc '' Icc 0 1 = D.arcLink.arc '' Icc 0 1 → F.IsModelled Γ)
    {κ : ℂ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hκ : IsChartOff (D.arcLink.link.carrier ∪ D.arcLink.arc '' Icc 0 1) κ)
    {N : G.LinkSlice FloerSlice} {o f : ℂ → ℝ} (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)
    (hf : IsPicture o f) (hN : N.link.zeros = planeLink κ D.arcLink.link.carrier (f ⁻¹' {0})) :
    Nonempty (N.slice.homology ≃+ (({C // IsCircleOf (f ⁻¹' {0}) C} → Bool) → ℤ)) := by
  have := Manifold.connectedSpace_sphere 3
  set S := D.arcLink.link.carrier ∪ D.arcLink.arc '' Icc 0 1 with hSdef
  have hS : IsClosed S := (isClosed_iUnion_of_finite fun i =>
    (D.arcLink.link.isCompact_range i).isClosed).union
      (isCompact_Icc.image D.arcLink.contMDiff_arc.continuous).isClosed
  have hSc : IsPreconnected Sᶜ := by
    rw [compl_eq_univ_sdiff]
    refine Manifold.isPreconnected_sdiff_of_curves (I := 𝓡 3) (by simp) isOpen_univ
      isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (c := fun i : Option (Fin _) => i.elim D.arcLink.arc D.arcLink.link) (D := fun _ => univ)
      (fun _ => isOpen_univ) (fun i => ?_) (inter_subset_left.trans (union_subset
        (iUnion_subset fun i => subset_iUnion_of_subset (some i) image_univ.ge)
          ((image_mono (subset_univ _)).trans (subset_iUnion_of_subset none subset_rfl))))
    rcases i with _ | i
    exacts [(D.arcLink.contMDiff_arc.of_le (by simp)).contMDiffOn,
      ((D.arcLink.link.contMDiff i).of_le (by simp)).contMDiffOn]
  have hSD : S ⊆ Knot.stereoInv '' K.carrier ∪ D '' Metric.closedBall 0 1 := by
    rw [hSdef, carrier_arcLink, Knot.Link.carrier_toSphere, union_assoc]
    refine union_subset_union_right _ (union_subset (image_mono Metric.sphere_subset_closedBall) ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, by simpa [abs_le] using ⟨by linarith [hs.1], hs.2⟩, rfl⟩
  -- a plane below the link and the disk
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ q, q ∈ K.carrier ∨ Knot.stereoInv q ∈ D '' Metric.closedBall 0 1 →
      c + 2 < q 2 := by
    have h1 : IsCompact (Knot.stereoInv ⁻¹' (D '' Metric.closedBall 0 1)) :=
      Knot.isOpenEmbedding_stereoInv.isInducing.isCompact_preimage'
        ((ProperSpace.isCompact_closedBall 0 1).image D.contMDiff.continuous)
        (image_subset_iff.2 fun w hw => hD w (mem_closedBall_zero_iff.1 hw))
    have h2 : IsCompact K.carrier := isCompact_iUnion fun i => K.isCompact_range i
    obtain ⟨c, hc⟩ := ((h2.union h1).image (f := fun q : EuclideanSpace ℝ (Fin 3) => q 2)
      (by fun_prop)).bddBelow
    exact ⟨c - 3, fun q hq => by linarith [hc ⟨q, hq, rfl⟩]⟩
  have hH : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin 2) => c := contDiff_const
  have hκ₀ : IsChartOff S (Knot.stereoInv ∘ slab (fun _ => c) 1) := by
    refine ⟨fun p => (isLocalDiffeomorph_slab hH one_ne_zero p).comp _ _
      (Manifold.isLocalDiffeomorph_stereoInv _), Knot.stereoInv_injective.comp
        (injective_slab one_ne_zero), disjoint_left.2 ?_⟩
    rintro _ ⟨p, rfl⟩ hp
    have h1 := hc (slab (fun _ => c) 1 p) ((hSD hp).imp_left fun ⟨q, hq, h⟩ =>
      Knot.stereoInv_injective h ▸ hq)
    have h2 : slab (fun _ => c) 1 p 2 = c + 1 * Real.arctan p.2 := rfl
    linarith [Real.arctan_lt_pi_div_two p.2, Real.pi_lt_four]
  obtain ⟨g, hg, hgS, hgZ⟩ :=
    hκ₀.exists_diffeomorph (Manifold.sphereOrientation 3) hS hSc hκ (hf.isCompact ho)
  have hgL {A} (hA : A ⊆ S) : g '' A = A := by
    rw [(hgS.mono hA).image_eq, image_id]
  refine nonempty_equiv_planeLink hg hK hK' D hH (fun q hq => by linarith [hc q (.inl hq)])
    (fun w hw q hq => ne_of_gt ?_) (fun hF _ _ _ hA hC hΓ => hG hF hA hC ?_) ho hf (δ := 1) ?_
  · linarith [hc q (.inr ⟨w, mem_closedBall_zero_iff.2 hw, hq.symm⟩)]
  · rw [hΓ, hgL subset_union_right]
  · rw [hN, hgL subset_union_left, planeLink, planeLink]
    exact congrArg _ (image_congr fun z hz => (hgZ z hz).symm)

end Orbifold

end FurtherProofs
