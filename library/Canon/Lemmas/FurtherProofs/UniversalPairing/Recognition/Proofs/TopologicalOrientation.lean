/-
The topological orientation of a smooth oriented three-manifold.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopOrientation
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalSign
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.SmoothRel

/-!
# The topological orientation of a smooth oriented manifold

A smooth orientation of a three-manifold, with or without boundary, gives an orientation in local
homology: positive coordinates carry the standard classes of space to it.  A map which is smooth and
preserves orientation on a dense set then preserves the topological orientations.  So a
homeomorphism of two manifolds bounded by a surface which is the identity on the surface gives an
equivalence if it preserves the topological orientation at a point of every closed component.

## Main definitions and results

* `UniversalPairing.IsTopologicalOrientation o o'`: the topological orientation `o'` is that of the
  smooth orientation `o`.
* `UniversalPairing.exists_isTopologicalOrientation`: existence.
* `UniversalPairing.IsTopologicalOrientation.preservesOn_of_dense`: smooth maps.
* `UniversalPairing.equiv_of_homeomorph_of_carries`,
  `UniversalPairing.equiv_of_homeomorph_of_preservesOn`: the equivalence.
-/

open AlgebraicTopology Set Filter Topology Manifold TopManifold DoubleModels BordismB
open FiniteTypeFoundations (spaceClass exists_reflection_three exists_transition
  isOrientationPreservingAt_or_reflect carries_spaceClass_of_isOrientationPreservingAt
  isFamilyOn_spaceClass)
open KneserMilnor (Carries localClass IsFamilyOn ClassFamily)

open scoped ContDiff

noncomputable section

namespace UniversalPairing

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Agree

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E3 H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {o' : TopManifold.Orientation 3 M} {f : E3 → M} {U : Set E3} {z : E3}

/-- The topological orientation `o'` is that of the smooth orientation `o`: an injective continuous
map of an open set of space carries the standard classes to those of `o'` at the points over the
interior where it has local sign one. -/
def IsTopologicalOrientation (o : Manifold.Orientation I M) (o' : TopManifold.Orientation 3 M) :
    Prop :=
  ∀ ⦃f : E3 → M⦄ ⦃U : Set E3⦄ ⦃z : E3⦄, IsOpen U → z ∈ U → ContinuousOn f U → InjOn f U →
    f z ∈ manifoldInterior 3 M → o.HasLocalSign f z 1 → Carries spaceClass (localClass o') f z

/-- A map followed by the reflection of the source has the other sign. -/
private theorem hasLocalSign_comp_reflect {s : ℤ} (h : o.HasLocalSign f z s) :
    o.HasLocalSign (f ∘ reflect 3) (reflect 3 z) (-s) := by
  obtain ⟨R, hR, hdet⟩ := exists_reflection_three
  have h1 : o.HasLocalSign (fun w => f (R.toContinuousLinearEquiv w + 0)) (reflect 3 z)
      (-1 * s) := by
    refine Manifold.Orientation.HasLocalSign.comp_linear_add _ 0
      (Or.inr ⟨rfl, lt_of_eq_of_lt hdet (by norm_num)⟩) ?_
    have : R.toContinuousLinearEquiv (reflect 3 z) + 0 = z := by
      show R (reflect 3 z) + 0 = z
      rw [hR, reflect_reflect, add_zero]
    rwa [this]
  rw [neg_one_mul] at h1
  refine h1.congr (Eventually.of_forall fun w => ?_)
  show f (R w + 0) = f (reflect 3 w)
  rw [hR, add_zero]

/-- Two positive maps differ by a map of local degree one. -/
private theorem isOrientationPreservingAt_of_hasLocalSign {T : E3 → E3} {W : Set E3} {y : E3}
    (hW : IsOpen W) (hTc : ContinuousOn T W) (hTi : InjOn T W) (hTm : MapsTo T W U) (hy : y ∈ W)
    (hfc : ContinuousOn f U) (hfi : InjOn f U) (h : o.HasLocalSign f (T y) 1)
    (h' : o.HasLocalSign (f ∘ T) y 1) : IsOrientationPreservingAt T y := by
  refine (isOrientationPreservingAt_or_reflect hW hTc hTi hy).resolve_right fun hT => ?_
  have h3 : o.HasLocalSign (f ∘ T) y (-1) :=
    ((hasLocalSign_comp_reflect h).comp_isOrientationPreservingAt (g := reflect 3 ∘ T) hT).congr
      (Eventually.of_forall fun w => congrArg f (reflect_reflect 3 _))
  exact absurd (h'.unique hW (hfc.comp hTc hTm) (hfi.comp hTi hTm) hy h3) (by norm_num)

/-- Around every interior point there are positive coordinates. -/
theorem exists_positive_coordinates (hM : IsTopologicalManifold 3 M)
    (o : Manifold.Orientation I M) {x : M} (hx : x ∈ manifoldInterior 3 M) :
    ∃ φ : OpenPartialHomeomorph E3 M, x ∈ φ.target ∧ ∀ a ∈ φ.source, o.HasLocalSign φ a 1 := by
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph M E3, x ∈ e.source := by
    rcases hM.2.2 x with h | ⟨_, e, h, h0⟩
    · exact h
    · exact absurd ⟨e, h, h0⟩ hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source he)
  have hB : IsOpen (Metric.ball (e x) r) := Metric.isOpen_ball
  have hz : e x ∈ Metric.ball (e x) r := Metric.mem_ball_self hr
  have hc : ContinuousOn e.symm (Metric.ball (e x) r) := e.continuousOn_symm.mono hsub
  have hi : InjOn e.symm (Metric.ball (e x) r) := e.symm.injOn.mono hsub
  obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) o hB hc hi hz
  have hs' : ∀ a ∈ Metric.ball (e x) r, o.HasLocalSign e.symm a s := fun a ha =>
    hs.of_isPreconnected (by norm_num) hB hc hi (convex_ball _ r).isPreconnected Subset.rfl hz ha
  let φ : OpenPartialHomeomorph E3 M := e.symm.restrOpen _ hB
  have hx' : x ∈ φ.target := by
    have := φ.map_source (x := e x) ⟨e.map_source he, hz⟩
    rwa [show φ (e x) = x from e.left_inv he] at this
  rcases hs.eq_one_or_neg_one with rfl | rfl
  · exact ⟨φ, hx', fun a ha => hs' a ha.2⟩
  · refine ⟨(reflectHomeomorph 3).toOpenPartialHomeomorph.trans φ, ⟨hx', trivial⟩, fun a ha => ?_⟩
    · have := hasLocalSign_comp_reflect (hs' (reflect 3 a) ha.2.2)
      rwa [reflect_reflect, neg_neg] at this

/-- **A smooth oriented manifold has a topological orientation.** -/
theorem exists_isTopologicalOrientation (hM : IsTopologicalManifold 3 M)
    (o : Manifold.Orientation I M) :
    ∃ o' : TopManifold.Orientation 3 M, IsTopologicalOrientation o o' := by
  classical
  have := hM.2.1
  have hex : ∀ x : M, ∃ ν : ClassFamily 3 M, x ∈ manifoldInterior 3 M →
      ∃ φ : OpenPartialHomeomorph E3 M, x ∈ φ.target ∧ (∀ a ∈ φ.source, o.HasLocalSign φ a 1) ∧
        ∀ a ∈ φ.source, Carries spaceClass ν φ a := fun x => by
    by_cases hx : x ∈ manifoldInterior 3 M
    · obtain ⟨φ, hφ, hs⟩ := exists_positive_coordinates hM o hx
      obtain ⟨ν, hν⟩ := KneserMilnor.exists_carries φ.open_source φ.isOpenEmbedding_restrict
        spaceClass
      exact ⟨ν, fun _ => ⟨φ, hφ, hs, hν⟩⟩
    · exact ⟨0, by intro h; contradiction⟩
  choose ν hν using hex
  let μ : ClassFamily 3 M := fun x => ν x x
  have key : ∀ ⦃f : E3 → M⦄ ⦃U : Set E3⦄ ⦃z : E3⦄, IsOpen U → z ∈ U → ContinuousOn f U →
      InjOn f U → f z ∈ manifoldInterior 3 M → o.HasLocalSign f z 1 →
      Carries spaceClass μ f z := by
    intro f U z hU hz hc hi hfz hf
    obtain ⟨φ, hφ, hs, hν'⟩ := hν _ hfz
    obtain ⟨W, T, hW, hzW, hTc, hTi, hTm, hTz, hT⟩ := exists_transition hU hc hi hz
      φ.isOpenEmbedding_restrict (φ.map_target hφ) (φ.right_inv hφ).symm
    have hop : IsOrientationPreservingAt T z :=
      isOrientationPreservingAt_of_hasLocalSign hW hTc hTi hTm hzW φ.continuousOn φ.injOn
        (hs _ (hTm hzW)) (hf.congr hT.symm)
    have h1 : Carries spaceClass spaceClass T z :=
      carries_spaceClass_of_isOrientationPreservingAt hW hTc hTi hzW hop
    exact ((h1.comp (hν' _ (hTm hzW))).congr hT).congr_target rfl
  have hfam : IsFamilyOn μ (manifoldInterior 3 M) := by
    refine IsFamilyOn.of_local fun x hx => ?_
    obtain ⟨φ, hφ, hs, -⟩ := hν x hx
    have hint : φ.target ⊆ manifoldInterior 3 M := fun y hy {_} =>
      notMem_boundary_of_mem_source φ.symm hy
    refine ⟨φ.target, hφ, hint, ?_⟩
    rw [← φ.image_source_eq_target]
    refine IsFamilyOn.image (μ := spaceClass) ?_ φ.isOpenEmbedding_restrict fun a ha =>
      key φ.open_source ha φ.continuousOn φ.injOn (hint (φ.map_source ha)) (hs a ha)
    exact isFamilyOn_spaceClass.mono φ.open_source (subset_univ _)
  obtain ⟨o', ho'⟩ := KneserMilnor.exists_orientation hM hfam
  exact ⟨o', fun f U z hU hz hc hi hfz hf => (key hU hz hc hi hfz hf).congr_target (ho' _ hfz).symm⟩

/-- A map which carries the standard classes to the topological orientation has local sign one. -/
theorem IsTopologicalOrientation.hasLocalSign_one (h : IsTopologicalOrientation o o')
    (hM : IsTopologicalManifold 3 M) (hU : IsOpen U) (hz : z ∈ U) (hc : ContinuousOn f U)
    (hi : InjOn f U) (hfz : f z ∈ manifoldInterior 3 M)
    (hf : Carries spaceClass (localClass o') f z) : o.HasLocalSign f z 1 := by
  have := hM.2.1
  obtain ⟨φ, hφ, hs⟩ := exists_positive_coordinates hM o hfz
  obtain ⟨W, T, hW, hzW, hTc, hTi, hTm, hTz, hT⟩ := exists_transition hU hc hi hz
    φ.isOpenEmbedding_restrict (φ.map_target hφ) (φ.right_inv hφ).symm
  have hφT : φ (T z) = f z := hT.self_of_nhds
  have h1 : Carries spaceClass (localClass o') φ (T z) :=
    h φ.open_source (hTm hzW) φ.continuousOn φ.injOn (hφT ▸ hfz) (hs _ (hTm hzW))
  have hop : IsOrientationPreservingAt T z :=
    FiniteTypeFoundations.isOrientationPreservingAt_of_carries_comp hW hTc hTi hzW
      ((KneserMilnor.isFamilyOn_localClass o' hM).ne_neg hfz) h1 hf hT
  exact ((hs _ (hTm hzW)).comp_isOrientationPreservingAt hop).congr hT

variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E3 H'} {N : Type}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {p : Manifold.Orientation J N}
  {p' : TopManifold.Orientation 3 N} {g : M → N} {x : M}

/-- In positive coordinates an embedding which carries the one topological orientation to the other
is positive, and conversely. -/
theorem IsTopologicalOrientation.carries_iff_hasLocalSign (h : IsTopologicalOrientation o o')
    (h' : IsTopologicalOrientation p p') (hM : IsTopologicalManifold 3 M)
    (hN : IsTopologicalManifold 3 N) {W : Set M} (hW : IsOpen W)
    (hg : IsOpenEmbedding (W.domRestrict g)) {φ : OpenPartialHomeomorph E3 M} (hz : z ∈ φ.source)
    (hzW : φ z ∈ W) (hs : o.HasLocalSign φ z 1) :
    Carries (localClass o') (localClass p') g (φ z) ↔ p.HasLocalSign (g ∘ φ) z 1 := by
  have := hM.2.1
  have hφz : φ z ∈ manifoldInterior 3 M := fun {_} =>
    notMem_boundary_of_mem_source φ.symm (φ.map_source hz)
  have hgz : g (φ z) ∈ manifoldInterior 3 N :=
    (KneserMilnor.mem_manifoldInterior_iff_of_embedding hW hg hzW).2 hφz
  have h1 : Carries spaceClass (localClass o') φ z :=
    h φ.open_source hz φ.continuousOn φ.injOn hφz hs
  have hU : IsOpen (φ.source ∩ φ ⁻¹' W) := φ.continuousOn.isOpen_inter_preimage φ.open_source hW
  have hc : ContinuousOn (g ∘ φ) (φ.source ∩ φ ⁻¹' W) :=
    (continuousOn_iff_continuous_domRestrict.2 hg.continuous).comp
      (φ.continuousOn.mono inter_subset_left) fun _ hv => hv.2
  have hi : InjOn (g ∘ φ) (φ.source ∩ φ ⁻¹' W) := fun a ha b hb e =>
    φ.injOn ha.1 hb.1 (injOn_iff_injective.2 hg.injective ha.2 hb.2 e)
  exact ⟨fun hc' => h'.hasLocalSign_one hN hU ⟨hz, hzW⟩ hc hi hgz (h1.comp hc'),
    fun h2 => h1.of_comp φ.open_source hz φ.isOpenEmbedding_restrict
      (h' hU ⟨hz, hzW⟩ hc hi hgz h2)⟩

/-- **Smooth maps which preserve orientation preserve the topological orientations.** -/
theorem IsTopologicalOrientation.carries_of_preservesAt [IsManifold I ∞ M] [IsManifold J ∞ N]
    (h : IsTopologicalOrientation o o') (h' : IsTopologicalOrientation p p')
    (hM : IsTopologicalManifold 3 M) (hN : IsTopologicalManifold 3 N)
    (hx : x ∈ manifoldInterior 3 M) (hg : IsLocalDiffeomorphAt I J ∞ g x)
    (hgo : o.PreservesAt p g x) : Carries (localClass o') (localClass p') g x := by
  have := hM.2.1
  obtain ⟨φ, hφ, hs⟩ := exists_positive_coordinates hM o hx
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ φ.source, φ w = x := ⟨φ.symm x, φ.map_target hφ, φ.right_inv hφ⟩
  have h1 : p.HasLocalSign (g ∘ φ) w 1 :=
    (hs w hw).comp_preservesAt φ.open_source φ.continuousOn φ.injOn hw hg hgo
  obtain ⟨Φ, hΦ, hΦg⟩ := hg
  refine (h.carries_iff_hasLocalSign h' hM hN Φ.open_source ?_ hw hΦ (hs w hw)).2 h1
  rw [show Φ.source.domRestrict g = Φ.toOpenPartialHomeomorph.source.domRestrict
    Φ.toOpenPartialHomeomorph from funext fun y => hΦg y.2]
  exact Φ.toOpenPartialHomeomorph.isOpenEmbedding_restrict

/-- **A map which is smooth and preserves orientation on a dense set** preserves the topological
orientations. -/
theorem IsTopologicalOrientation.preservesOn_of_dense [IsManifold I ∞ M] [IsManifold J ∞ N]
    (h : IsTopologicalOrientation o o') (h' : IsTopologicalOrientation p p')
    (hM : IsTopologicalManifold 3 M) (hN : IsTopologicalManifold 3 N) {W : Set M} (hW : IsOpen W)
    (hg : IsOpenEmbedding (W.domRestrict g))
    (hd : W ⊆ closure {x | IsLocalDiffeomorphAt I J ∞ g x ∧ o.PreservesAt p g x}) :
    o'.PreservesOn p' g W := by
  have := hM.2.1
  have := hN.2.1
  have := KneserMilnor.regularSpace_of_manifold hM
  have := KneserMilnor.regularSpace_of_manifold hN
  refine (KneserMilnor.preservesOn_iff hM hN hW hg).2 fun x hxW hx => ?_
  obtain ⟨φ, hφ, hs⟩ := exists_positive_coordinates hM o hx
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ φ.source, φ w = x := ⟨φ.symm x, φ.map_target hφ, φ.right_inv hφ⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
    (φ.continuousOn.isOpen_inter_preimage φ.open_source hW) w ⟨hw, hxW⟩
  have hV : IsOpen (φ '' Metric.ball w r) :=
    φ.isOpen_image_of_subset_source Metric.isOpen_ball (hsub.trans inter_subset_left)
  have hwV : φ w ∈ φ '' Metric.ball w r := mem_image_of_mem _ (Metric.mem_ball_self hr)
  have hVW : φ '' Metric.ball w r ⊆ W := image_subset_iff.2 (hsub.trans inter_subset_right)
  have hVc : IsPreconnected (φ '' Metric.ball w r) :=
    (convex_ball w r).isPreconnected.image _ (φ.continuousOn.mono (hsub.trans inter_subset_left))
  have hVi : φ '' Metric.ball w r ⊆ manifoldInterior 3 M := by
    rintro _ ⟨v, hv, rfl⟩ _
    exact notMem_boundary_of_mem_source φ.symm (φ.map_source (hsub hv).1)
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 (hd hxW) _ hV hwV
  refine KneserMilnor.carries_of_carries
    ((KneserMilnor.isFamilyOn_localClass o' hM).mono hV hVi)
    (KneserMilnor.isFamilyOn_localClass p' hN) hVc
    (hg.comp (.inclusion hVW (hV.preimage continuous_subtype_val))) (fun v hv =>
      (KneserMilnor.mem_manifoldInterior_iff_of_embedding hW hg (hVW hv)).2 (hVi hv)) hyV
    (h.carries_of_preservesAt h' hM hN (hVi hyV) hy.1 hy.2) hwV

end Agree

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}

/-- A manifold bounded by a surface is a topological manifold. -/
private theorem isTopologicalManifold_sigma (A : SigmaManifold S) :
    IsTopologicalManifold 3 A.carrier :=
  isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩

/-- The points of a component without boundary are in the topological interior. -/
private theorem mem_manifoldInterior_of_closed {x y : A.carrier}
    (hx : ∀ p, A.boundaryMap p ∉ connectedComponent x) (hy : y ∈ connectedComponent x) :
    y ∈ manifoldInterior 3 A.carrier := fun {_} hb => by
  rw [boundary_eq_modelBoundary, ← A.isBoundary_boundaryMap.2.2.1] at hb
  obtain ⟨p, rfl⟩ := hb
  exact hx p hy

/-- **A homeomorphism which is the identity on the surface gives an equivalence**, if it carries
the one topological orientation to the other at one point of every component without boundary. -/
theorem equiv_of_homeomorph_of_carries {oA : TopManifold.Orientation 3 A.carrier}
    {oB : TopManifold.Orientation 3 B.carrier} (hA : IsTopologicalOrientation A.orientation oA)
    (hB : IsTopologicalOrientation B.orientation oB) (ψ : A.carrier ≃ₜ B.carrier)
    (hψ : ∀ p, ψ (A.boundaryMap p) = B.boundaryMap p)
    (hc : ∀ x, (∀ p, A.boundaryMap p ∉ connectedComponent x) →
      ∃ y ∈ connectedComponent x, Carries (localClass oA) (localClass oB) ψ y) :
    A.Equiv B := by
  refine equiv_of_homeomorph_of_sign ψ hψ fun x hx => ?_
  obtain ⟨y, hyx, hy⟩ := hc x hx
  obtain ⟨φ, hφ, hs⟩ := exists_positive_coordinates (isTopologicalManifold_sigma A)
    A.orientation (mem_manifoldInterior_of_closed hx hyx)
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ φ.source, φ w = y := ⟨φ.symm y, φ.map_target hφ, φ.right_inv hφ⟩
  exact ⟨φ, φ.source, w, 1, φ.open_source, hw, φ.continuousOn, φ.injOn, hyx, hs w hw,
    (hA.carries_iff_hasLocalSign hB (isTopologicalManifold_sigma A)
      (isTopologicalManifold_sigma B) isOpen_univ
      (ψ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) hw (mem_univ _)
      (hs w hw)).1 hy⟩

/-- **A homeomorphism which preserves the topological orientations** and is the identity on the
surface gives an equivalence. -/
theorem equiv_of_homeomorph_of_preservesOn {oA : TopManifold.Orientation 3 A.carrier}
    {oB : TopManifold.Orientation 3 B.carrier} (hA : IsTopologicalOrientation A.orientation oA)
    (hB : IsTopologicalOrientation B.orientation oB) (ψ : A.carrier ≃ₜ B.carrier)
    (hψ : ∀ p, ψ (A.boundaryMap p) = B.boundaryMap p) (h : oA.PreservesOn oB ψ univ) :
    A.Equiv B :=
  equiv_of_homeomorph_of_carries hA hB ψ hψ fun x hx => ⟨x, mem_connectedComponent,
    (KneserMilnor.preservesOn_iff (isTopologicalManifold_sigma A)
      (isTopologicalManifold_sigma B) isOpen_univ
      (ψ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).1 h x (mem_univ _)
        (mem_manifoldInterior_of_closed hx mem_connectedComponent)⟩

end UniversalPairing
