/-
The instanton homology of the resolutions of a diagram, with a meridian of the marked circle.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.KhovanovPage
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Beside
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Proofs.Homology
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCube

/-!
# The homology of the resolutions of a marked diagram

The resolutions of a diagram are unlinks.  So the homology of a resolution with a meridian of its
marked circle is free on the labellings of the other circles.  The same holds for the marked circle
with its meridian and circles on a graph below them.

## Main results

* `FurtherProofs.SingularCube.PlanarCube.exists_meridianDisk`
* `FurtherProofs.SingularCube.SaddleCube.IsPlanarAt.nonempty_equiv`
* `FurtherProofs.SingularCube.SaddleCube.IsPlanarAt.nonempty_equiv_planeLink`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric SingularInstanton Diagram KhovanovB FurtherProofs.Orbifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : PD} {p : P.mirror.Edge}

/-- **The disk across the marked strand** is a meridian disk of each resolution. -/
theorem PlanarCube.exists_meridianDisk (C : PlanarCube P p) (v : P.Crossing → Fin 2) :
    ∃ (t : ℝ) (u : _) (D : MeridianDisk (C.link (vertexIndex v)).toSphere
      (C.corners.component v (P.mirror.circleOf (mirrorState v) p)) t u),
      ∀ w, D w = Knot.stereoInv (crossDisk C.strand w) := by
  obtain ⟨t, ht⟩ := C.strand_mem v
  have h0 (q) : C.strand q ∉ ⋃ i, C.chart i '' closedBall 0 1 := fun h => by
    obtain ⟨i, h⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (C.disjoint_range i) ⟨q, rfl⟩ (image_subset_range _ _ h)
  have h1 : ∀ᶠ x in 𝓝 (C.strand 0), x ∉ ⋃ i, C.chart i '' closedBall 0 1 := by
    refine (isClosed_iUnion_of_finite fun i => ?_).isOpen_compl.mem_nhds (h0 0)
    exact ((isCompact_closedBall _ _).image
      (C.isChartSystem.isCrossingChart i).isOrientedBall.1.continuous).isClosed
  obtain ⟨u, D, hD⟩ := C.isStrandChart.exists_meridianDisk (L := C.link (vertexIndex v))
    (h1.mono fun x hx => by rw [C.carrier_eq, mem_smoothing_iff_of_notMem _ hx]) (fun w _ h => by
      have h2 : crossDisk C.strand w ∉ ⋃ i, C.chart i '' closedBall 0 1 := h0 _
      rw [C.carrier_eq, mem_smoothing_iff_of_notMem _ h2, crossDisk, C.isStrandChart.mem_iff] at h
      exact Complex.ext h.2 h.1) ht
  exact ⟨t, u, D, hD⟩

/-- The labellings of the circles without the marked one. -/
private def reducedLabellingEquiv (v : P.Crossing → Fin 2) :
    ReducedLabelling p v ≃ ({c // c ≠ P.mirror.circleOf (mirrorState v) p} → Bool) := by
  classical
  exact
  { toFun x c := x.1 c
    invFun y := ⟨fun c => if h : c = P.mirror.circleOf (mirrorState v) p then false else y ⟨c, h⟩,
      dif_pos rfl⟩
    left_inv x := Subtype.ext <| funext fun c => by
      by_cases h : c = P.mirror.circleOf (mirrorState v) p
      · subst h
        exact (dif_pos rfl).trans x.2.symm
      · exact dif_neg h
    right_inv y := funext fun c => dif_neg c.2 }

/-- **The homology of a resolution** with a meridian of its marked circle. -/
theorem SaddleCube.IsPlanarAt.nonempty_equiv {N : ℕ} {X : SaddleCube N} {C : PlanarCube P p}
    {c : P.Crossing → Fin N} {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {Φ}
    (hX : X.IsPlanarAt C c w Φ) (v : P.Crossing → Fin 2) {M : FloerSlice}
    (hM : M.bundle.IsModelled (X.link (w (raise _ v)))) :
    Nonempty (M.homology ≃+ (ReducedLabelling p v → ℤ)) := by
  obtain ⟨t, u, D, hD⟩ := C.exists_meridianDisk v
  have h01 : ∀ i, vertexIndex v i ≠ 2 := fun i =>
    (by decide : ∀ j : Fin 2, ((j : ℕ) : ZMod 3) ≠ 2) (v i)
  have hc : IsCompact (C.link (vertexIndex v)).carrier :=
    isCompact_iUnion fun j => (C.link _).isCompact_range_component j
  have hL : (C.link (vertexIndex v)).IsotopicB (Knot.unlink _) := by
    obtain ⟨b, hb⟩ := (hc.image (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).bddBelow
    refine isotopicB_unlink_of_graph (H := fun _ => b - 1) contDiff_const hc.isClosed
      (C.injOn_vertProj _ h01) (fun i t _ => C.vertProj_deriv_ne_zero _ h01 i t) (fun q hq => ?_)
      fun q hq => (hq.2 hq.1).elim
    exact (sub_one_lt b).trans_le (hb ⟨q, hq, rfl⟩)
  have h1 : D.arcLink.link.carrier = Knot.stereoInv ''
      ((C.link (vertexIndex v)).carrier ∪ crossDisk C.strand '' sphere 0 1) := by
    rw [carrier_arcLink, Knot.Link.carrier_toSphere, image_union]
    exact congrArg (_ ∪ ·) ((image_congr fun z _ => hD z).trans (image_image _ _ _).symm)
  obtain ⟨e⟩ := FloerSlice.nonempty_equiv_of_unlink hL.symm.toSphere D
    (hM.map (Φ := Φ.symm) hX.preserves.diffeomorph_symm (by
      rw [hX.carrier_link, h1]
      exact Φ.toEquiv.symm_image_image _) (by
      rw [hX.image_arc, image_image]
      exact image_congr fun s _ => (Φ.symm_apply_apply _).trans (hD s).symm))
  exact ⟨e.trans (AddEquiv.arrowCongr ((reducedLabellingEquiv v).trans (Equiv.arrowCongr
    ((C.corners.component v).subtypeEquiv fun c => (C.corners.component v).injective.ne_iff.symm)
      (.refl _))).symm (.refl ℤ))⟩

/-- A meridian disk of a link is one of the component which it meets. -/
private theorem exists_component {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {i : Fin n} {t : ℝ} {u : TangentSpace (𝓡 3) (L.toSphere i t)}
    (D : MeridianDisk L.toSphere i t u) : ∃ (u' : TangentSpace (𝓡 3) ((L.component i).toSphere 0 t))
      (D' : MeridianDisk (L.component i).toSphere 0 t u'), ∀ w, D' w = D w :=
  ⟨u, ⟨D, D.contMDiff, fun _ hw => D.mfderiv_injective hw, D.injOn, D.apply_zero,
    fun _ hw _ _ h => D.eq_zero_of_apply_eq hw (j := i) h, D.mfderiv_ne, D.mfderiv_one⟩,
      fun _ => rfl⟩

/-- **The homology of circles on a graph** below the marked circle of a resolution, with its
meridian. -/
theorem SaddleCube.IsPlanarAt.nonempty_equiv_planeLink {N : ℕ} {X : SaddleCube N}
    {C : PlanarCube P p} {c : P.Crossing → Fin N} {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {Φ}
    (hX : X.IsPlanarAt C c w Φ) (v : P.Crossing → Fin 2) {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ ∞ H)
    (hCH : ∀ q ∈ C.circle v p ∪ crossDisk C.strand '' closedBall 0 1, H (vertProj q) < q 2)
    {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hG : ∀ {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {T : MetricFrame (𝓡 3) (ConeManifold C) 3} {F : QuaternionBundle T}, G.IsLink F →
      ∀ {m : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A : Form},
      IsSingularModel Γ A → C.zeros = Γ.link.carrier →
      (∀ v, Γ.arc '' Icc 0 1 = (X.link v).arc '' Icc 0 1) → F.IsModelled Γ)
    {M : G.LinkSlice FloerSlice} {ε : ℝ} {o f : ℂ → ℝ} (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)
    (hf : IsPicture o f)
    (hM : M.link.zeros = planeLink (Φ ∘ Knot.stereoInv ∘ slab H ε)
      (Φ ∘ Knot.stereoInv '' (C.circle v p ∪ crossDisk C.strand '' sphere 0 1)) (f ⁻¹' {0})) :
    Nonempty (M.slice.homology ≃+ (({C // IsCircleOf (f ⁻¹' {0}) C} → Bool) → ℤ)) := by
  obtain ⟨t, u, D, hD⟩ := C.exists_meridianDisk v
  obtain ⟨u', D', hD'⟩ := exists_component D
  have hD (w) : D' w = Knot.stereoInv (crossDisk C.strand w) := (hD' w).trans (hD w)
  have h01 : ∀ i, vertexIndex v i ≠ 2 := fun i =>
    (by decide : ∀ j : Fin 2, ((j : ℕ) : ZMod 3) ≠ 2) (v i)
  have hL : ((C.link (vertexIndex v)).component _).carrier = C.circle v p :=
    (C.link (vertexIndex v)).carrier_component _
  have hM' : M.link.zeros = planeLink (Φ ∘ Knot.stereoInv ∘ slab H ε) (Φ '' D'.arcLink.link.carrier)
      (f ⁻¹' {0}) := by
    rw [hM, carrier_arcLink, Knot.Link.carrier_toSphere, hL, image_comp, image_union]
    exact congrArg (fun A => planeLink _ (Φ '' (_ ∪ A)) _)
      ((image_image _ _ _).trans (image_congr fun z _ => (hD z).symm))
  refine Ground.LinkSlice.nonempty_equiv_planeLink hX.preserves (hL ▸ (C.injOn_vertProj _ h01).mono
    (subset_iUnion (fun j => range (C.link _ j)) _)) (fun s => C.vertProj_deriv_ne_zero _ h01 _ s)
      D' hH (fun q hq => hCH q (.inl (hL ▸ hq))) (fun z hz q hq => ?_)
        (fun {_ _ _} hF {_ _ _} hA hC ha => ?_) ho hf hM'
  · rw [Knot.stereoInv_injective (hq.trans (hD z))]
    exact (hCH _ (.inr ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩)).ne'
  · refine hG hF hA hC fun v' => ha.trans ?_
    rw [X.image_arc v' (w (raise _ v)), hX.image_arc, image_image]
    exact image_congr fun s _ => congrArg Φ (hD s)

end FurtherProofs.SingularCube
