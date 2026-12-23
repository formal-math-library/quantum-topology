/-
Links which contain a given meridian disk.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SubmanifoldChart
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SurfaceMoves
import Canon.Lemmas.FurtherProofs.SingularCube.StrandDisk
import Canon.Lemmas.FurtherProofs.TightWeb.Link

/-!
# Links which contain a meridian disk

Submanifolds of codimension two in a closed 3-manifold are links.  When such a link is near a
meridian disk the old link with the boundary of the disk, then the disk is also a meridian disk of
the new link without this boundary.

## Main results

* `FurtherProofs.SingularCube.exists_link_of_forall_isSubmanifoldAt`
* `FurtherProofs.SingularCube.exists_meridianDisk_of_isSubmanifoldAt`
-/

open Set Filter Function Manifold Module SingularInstanton Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {L : Set Y}

/-- **A submanifold of codimension two in a 3-manifold** is a line in a chart. -/
theorem IsSubmanifoldAt.exists_lineChart {x : Y} (h : IsSubmanifoldAt (𝓡 3) L x) (hx : x ∈ L) :
    ∃ φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source ∧ φ x = 0 ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.source, y ∈ L ↔ φ y 1 = 0 ∧ φ y 2 = 0 := by
  obtain ⟨e, hxe, he, he', heL⟩ := h.exists_chart hx
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)) -
      finrank ℝ ℂ))) = finrank ℝ ℝ := by simp
  let A := ContinuousLinearEquiv.ofFinrankEq hd
  let B : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1, p.2.re, p.2.im]
      invFun := fun u => (u 0, ⟨u 1, u 2⟩)
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun r a => by ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun u => by ext i; fin_cases i <;> simp }
  let C := (A.prodCongr (.refl ℝ ℂ)).trans B
  have hC1 (v) : C v 1 = v.2.re := rfl
  have hC2 (v) : C v 2 = v.2.im := rfl
  let T : Homeomorph _ (EuclideanSpace ℝ (Fin 3)) :=
    C.toHomeomorph.trans (Homeomorph.subRight (C (e x)))
  have hT (v) : T v = C v - C (e x) := rfl
  have hT' (u) : T.symm u = C.symm (u + C (e x)) := rfl
  have h0 := (heL x hxe).1 hx
  refine ⟨e.transHomeomorph T, hxe, sub_self _, ?_, ?_, fun y hy => ?_⟩
  · exact ((C.contDiff.sub contDiff_const).contMDiff).comp_contMDiffOn he
  · exact he'.comp (C.symm.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn
      fun y hy => hy
  · rw [heL y hy]
    simp [hT, hC1, hC2, h0, Complex.ext_iff]

/-- **Submanifolds of codimension two** in a closed 3-manifold are links. -/
theorem exists_link_of_forall_isSubmanifoldAt [CompactSpace Y]
    (h : ∀ x, IsSubmanifoldAt (𝓡 3) L x) :
    ∃ (m : ℕ) (K : Knot.Link (𝓡 3) Y m), K.carrier = L :=
  ⟨_, TightWeb.IsWeb.exists_link ⟨isClosed_of_forall_isSubmanifoldAt h, finite_empty,
    fun x hx => (h x).exists_lineChart hx.1, fun _ h => h.elim⟩⟩

variable {n : ℕ} {K : Knot.Link (𝓡 3) Y n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- The velocity of a curve in a submanifold is tangent to it. -/
private theorem mfderiv_apply_eq_zero {L : Set Y} {x : Y} {g : Y → ℂ}
    (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g y ∧ (y ∈ L ↔ g y = 0)) {c : ℝ → Y} {t : ℝ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c t) (hx : c t = x) (hL : ∀ᶠ s in 𝓝 t, c s ∈ L) :
    (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g x : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) = 0 := by
  subst hx
  have h1 : g ∘ c =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hL, hc.continuousAt.eventually hg] with s hs hs' using hs'.2.1 hs
  have h2 := mfderiv_comp t (hg.self_of_nhds.1.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, mfderiv_const] at h2
  exact (DFunLike.congr_fun h2 (1 : ℝ)).symm

/-- **Links which contain a meridian disk.**  A submanifold which is near a meridian disk the link
with the boundary of the disk is the link of another meridian disk, with the same map. -/
theorem exists_meridianDisk_of_isSubmanifoldAt [CompactSpace Y] (D : MeridianDisk K i t v)
    {U : Set Y} (hU : IsOpen U) (hD : D '' closedBall 0 1 ⊆ U) (hL : ∀ x, IsSubmanifoldAt (𝓡 3) L x)
    (h : ∀ x ∈ U, x ∈ L ↔ x ∈ D.arcLink.link.carrier) :
    ∃ (n' : ℕ) (K' : Knot.Link (𝓡 3) Y n') (i' : Fin n') (t' : ℝ)
      (v' : TangentSpace (𝓡 3) (K' i' t')) (D' : MeridianDisk K' i' t' v'),
      D'.arcLink.link.carrier = L ∧ ∀ z, D' z = D z := by
  rw [carrier_arcLink] at h
  have hDU {z : ℂ} (hz : ‖z‖ ≤ 1) : D z ∈ U := hD ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  have hm : IsClosed (D '' sphere 0 1) :=
    ((isCompact_sphere 0 1).image D.contMDiff.continuous).isClosed
  have hK : IsClosed K.carrier := isClosed_iUnion_of_finite fun j => (K.isCompact_range j).isClosed
  have hKm {x : Y} (hx : x ∈ K.carrier) : x ∉ D '' sphere 0 1 := by
    rintro ⟨z, hz, rfl⟩
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hx
    rw [mem_sphere_zero_iff_norm] at hz
    exact one_ne_zero (hz.symm.trans (norm_eq_zero.2 (D.eq_zero_of_apply_eq hz.le hs.symm)))
  have hKL {x : Y} (hx : x ∈ K.carrier) (hxU : x ∈ U) : x ∈ L \ D '' sphere 0 1 :=
    ⟨(h x hxU).2 (.inl hx), hKm hx⟩
  have h1 (x : Y) : IsSubmanifoldAt (𝓡 3) (L \ D '' sphere 0 1) x := by
    by_cases hx : x ∈ D '' sphere 0 1
    · have hxU : x ∈ U := hD (image_mono sphere_subset_closedBall hx)
      refine ⟨fun _ => 1, ?_, fun h => absurd hx h.2⟩
      filter_upwards [hU.mem_nhds hxU, hK.isOpen_compl.mem_nhds fun h => hKm h hx] with y hy hy'
      exact ⟨contMDiffAt_const, iff_of_false (fun h' => h'.2 (((h y hy).1 h'.1).resolve_left hy'))
        one_ne_zero⟩
    · exact (hL x).congr (by
        filter_upwards [hm.isOpen_compl.mem_nhds hx] with y hy using (and_iff_left hy).symm)
  obtain ⟨n', K', hK'⟩ := exists_link_of_forall_isSubmanifoldAt h1
  have hKt : K i t ∈ K.carrier := mem_iUnion.2 ⟨i, t, rfl⟩
  have hKU : K i t ∈ U := D.apply_zero ▸ hDU (z := 0) (by simp)
  obtain ⟨i', t', ht'⟩ := mem_iUnion.1 (hK'.ge (hKL hKt hKU))
  have hx : D 0 = K' i' t' := D.apply_zero.trans ht'.symm
  refine ⟨n', K', i', t', (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 (1 : ℂ) : EuclideanSpace ℝ (Fin 3)),
    ⟨D, D.contMDiff, fun _ => D.mfderiv_injective, D.injOn, hx, fun z hz j s hs => ?_,
      fun z hz => ?_, rfl⟩, ?_, fun _ => rfl⟩
  · have h2 : D z ∈ L \ D '' sphere 0 1 := hK'.le (mem_iUnion.2 ⟨j, s, hs.symm⟩)
    obtain ⟨j', s', hs'⟩ := mem_iUnion.1 (((h _ (hDU hz)).1 h2.1).resolve_right h2.2)
    exact D.eq_zero_of_apply_eq hz hs'.symm
  · obtain ⟨g, hg, hgs⟩ := h1 (K i t)
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g (K i t)
    let a : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)
    let b : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K' i') t' (1 : ℝ)
    have hA : finrank ℝ A.ker = 1 := by
      have h2 := A.toLinearMap.finrank_range_add_finrank_ker
      have h3 : A.range = ⊤ := LinearMap.range_eq_top.2 (hgs (hKL hKt hKU))
      rw [h3, finrank_top, Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h2
      omega
    have ha : A a = 0 := mfderiv_apply_eq_zero hg (K.contMDiff i t) rfl (by
      filter_upwards [(K.contMDiff i).continuous.continuousAt.eventually (hU.mem_nhds hKU)]
        with s hs using hKL (mem_iUnion.2 ⟨i, s, rfl⟩) hs)
    have hb : A b = 0 := mfderiv_apply_eq_zero hg (K'.contMDiff i' t') ht' (.of_forall fun s =>
      hK'.le (mem_iUnion.2 ⟨i', s, rfl⟩))
    have hb0 : b ≠ 0 := fun h0 => K'.mfderiv_ne_zero i' t' (ContinuousLinearMap.ext_ring h0)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨b, hb⟩ : A.ker)
      (Subtype.coe_ne_coe.1 hb0)).1 hA ⟨a, ha⟩
    exact D.mfderiv_ne (c • z) ((map_smul (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0) c z).trans
      ((congrArg (c • ·) hz).trans (congrArg Subtype.val hc)))
  · exact (carrier_arcLink _).trans ((congrArg (· ∪ _) hK').trans (sdiff_union_of_subset
      (image_subset_iff.2 fun z hz => (h _ (hDU (mem_sphere_zero_iff_norm.1 hz).le)).2
        (.inr ⟨z, hz, rfl⟩))))

end FurtherProofs.SingularCube
