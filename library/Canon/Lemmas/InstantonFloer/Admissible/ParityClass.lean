/-
Curves that meet the surfaces of a piece with the same parity: the comparison with cohomology.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SameParity
import Canon.Lemmas.InstantonFloer.Admissible.SurfaceCount
import Canon.Lemmas.InstantonFloer.Admissible.SurfaceOfClass
import Canon.Lemmas.InstantonFloer.Admissible.TwoLinks
import Canon.Lemmas.FurtherNotions.CurveCrossing
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# Parity on surfaces and classes modulo two

Curves in two 3-manifolds meet the surfaces of a common piece with the same parity exactly when
their dual classes modulo two restrict to one class of the piece.  A class modulo two is determined
by its values on maps of closed surfaces, and the value of a dual class on a surface is the number
of its crossings with the curves.

## Main results

* `RefinedNotions.meetSurfacesWithSameParity_iff_map_interior_eq`: the comparison for a piece with
  local diffeomorphisms to the two manifolds.
* `RefinedNotions.meetSurfacesWithSameParity_iff_map_eq`: the comparison for two closures of a sutured
  manifold.
* `RefinedNotions.IsDualModTwo.eq`: the dual class of a link is unique.
-/

open AlgebraicTopology Set Function
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] {n : ℕ} {L : Knot.Link I Y n}
  {c : singularCohomologyB (ZMod 2) Y (ZMod 2) 2}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  {Y' : Type} [TopologicalSpace Y'] [ChartedSpace H' Y'] {n' : ℕ} {L' : Knot.Link I' Y' n'}
  {c' : singularCohomologyB (ZMod 2) Y' (ZMod 2) 2}

/-- Two links cross a closed connected surface with the same parity exactly when their dual classes
pull back to the same class of the surface. -/
theorem even_add_ncard_iff [ConnectedSpace F] (hc : IsDualModTwo L c) (hc' : IsDualModTwo L' c')
    {g : C(F, Y)} (hg : ContMDiff (𝓡 2) I ∞ g)
    (ht : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I g (L k)) {g' : C(F, Y')}
    (hg' : ContMDiff (𝓡 2) I' ∞ g')
    (ht' : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I' g' (L' k)) :
    Even ((g ⁻¹' L.carrier).ncard + (g' ⁻¹' L'.carrier).ncard) ↔
      singularCohomologyB.map (ZMod 2) (ZMod 2) 2 g c =
        singularCohomologyB.map (ZMod 2) (ZMod 2) 2 g' c' := by
  rw [Nat.even_add', ← map_ne_zero_iff_odd_ncard hc g hg ht,
    ← map_ne_zero_iff_odd_ncard hc' g' hg' ht']
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  by_cases h0 : singularCohomologyB.map (ZMod 2) (ZMod 2) 2 g c = 0
  · rw [h0, not_not.1 fun h1 => h.2 h1 h0]
  · exact eq_of_ne_zero h0 (h.1 h0)

omit [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F] in
/-- Transverse maps stay transverse on open subsets. -/
theorem _root_.Manifold.Transverse.comp_opens_val {g : F → Y} {γ : ℝ → Y}
    (h : Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I g γ) (hg : MDifferentiable (𝓡 2) I g)
    (U : TopologicalSpace.Opens F) :
    Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I (fun x : U => g x) γ := fun a b hab y => by
  obtain ⟨⟨u, v⟩, huv⟩ := h a b hab y
  refine ⟨(u, v), Eq.trans ?_ huv⟩
  have h1 := mfderiv_comp a (hg a) ((contMDiff_subtype_val (I := 𝓡 2) (n := 1)
    (U := U)).mdifferentiableAt one_ne_zero)
  rw [Manifold.mfderiv_opens_subtype_val] at h1
  exact congrArg (fun φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
    φ u + (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) I γ b v)) h1

/-- Two links cross a closed surface, which need not be connected, with the same parity if their
dual classes pull back to the same class. -/
theorem even_add_ncard_of_map_eq (hc : IsDualModTwo L c) (hc' : IsDualModTwo L' c')
    {g : C(F, Y)} (hg : ContMDiff (𝓡 2) I ∞ g)
    (ht : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I g (L k)) {g' : C(F, Y')}
    (hg' : ContMDiff (𝓡 2) I' ∞ g')
    (ht' : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I' g' (L' k))
    (h : singularCohomologyB.map (ZMod 2) (ZMod 2) 2 g c =
      singularCohomologyB.map (ZMod 2) (ZMod 2) 2 g' c') :
    Even ((g ⁻¹' L.carrier).ncard + (g' ⁻¹' L'.carrier).ncard) := by
  have : LocallyConnectedSpace F := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have hsum : ∀ S : Set F, S.Finite →
      S.ncard = ∑ᶠ K : ConnectedComponents F, (S ∩ ConnectedComponents.mk ⁻¹' {K}).ncard := by
    intro S hS
    rw [← ncard_iUnion_of_finite (fun K => hS.subset inter_subset_left) fun K K' hK =>
      disjoint_left.2 fun x hx hx' => hK (hx.2.symm.trans hx'.2), ← inter_iUnion, ← preimage_iUnion,
      iUnion_of_singleton, preimage_univ, inter_univ]
  rw [hsum _ (FurtherNotions.CurveCrossing.finite_preimage_carrier hg ht),
    hsum _ (FurtherNotions.CurveCrossing.finite_preimage_carrier hg' ht'),
    ← finsum_add_distrib (toFinite _) (toFinite _)]
  refine finsum_induction (fun m => Even m) (by simp) (fun _ _ => Even.add) fun K => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  let U : TopologicalSpace.Opens F := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  let i : C(U, F) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : ContMDiff (𝓡 2) (𝓡 2) ∞ i := contMDiff_subtype_val
  have hcard : ∀ S : Set F, (S ∩ ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x}).ncard =
      (i ⁻¹' S).ncard := fun S => by
    rw [← ncard_image_of_injective _ Subtype.val_injective, connectedComponents_preimage_singleton,
      inter_comm]
    exact congrArg ncard (Subtype.image_preimage_coe (connectedComponent x) S).symm
  have h1 := (even_add_ncard_iff hc hc' (g := g.comp i) (hg.comp hi) ?_ (g' := g'.comp i)
    (hg'.comp hi) ?_).2 ?_
  · rw [hcard, hcard]
    exact h1
  · exact fun k => (ht k).comp_opens_val (hg.mdifferentiable (by simp)) U
  · exact fun k => (ht' k).comp_opens_val (hg'.mdifferentiable (by simp)) U
  · rw [singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.comp_apply, h,
      LinearMap.comp_apply]

variable {HM : Type*} [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) HM} [IsManifold J ∞ M] [T2Space M]
  [IsManifold I ∞ Y] [IsManifold I' ∞ Y'] {j : M → Y} {j' : M → Y'}

open InstantonFloer.Admissible FurtherNotions.CurveCrossing

/-- **Curves that meet the surfaces of a piece with the same parity** are those whose dual classes
modulo two restrict to the same class of the interior of the piece. -/
theorem meetSurfacesWithSameParity_iff_map_interior_eq (hc : IsDualModTwo L c)
    (hc' : IsDualModTwo L' c') (hj : ContMDiffOn J I ∞ j (J.interior M))
    (hjs : ∀ x ∈ J.interior M, Surjective (mfderiv J I j x))
    (hj' : ContMDiffOn J I' ∞ j' (J.interior M))
    (hjs' : ∀ x ∈ J.interior M, Surjective (mfderiv J I' j' x)) :
    MeetSurfacesWithSameParity J I I' j L.carrier j' L'.carrier ↔
      singularCohomologyB.map (ZMod 2) (ZMod 2) 2
          (⟨fun x => j x, hj.continuousOn.domRestrict⟩ : C(J.interior M, Y)) c =
        singularCohomologyB.map (ZMod 2) (ZMod 2) 2
          (⟨fun x => j' x, hj'.continuousOn.domRestrict⟩ : C(J.interior M, Y')) c' := by
  refine ⟨fun ⟨_, _, m, m', K, K', hK, hK', h⟩ => by_contra fun hne => ?_, fun h =>
    ⟨hj, hj', n, n', L, L', rfl, rfl, fun F _ _ _ _ _ f hf ht ht' => ?_⟩⟩
  · obtain ⟨F, _, _, _, _, _, _, f, hf⟩ := exists_surface_map_ne_zero (sub_ne_zero.2 hne)
    obtain ⟨g, hfg, hg, ht, ht'⟩ := exists_homotopic_transverse (IA := 𝓡 2) hj hjs hj' hjs' L L' f
    rw [singularCohomologyB.map_eq_of_homotopic _ _ _ hfg, map_sub, sub_ne_zero,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      ← singularCohomologyB.map_comp] at hf
    refine hf ((even_add_ncard_iff hc hc' (hj.comp_contMDiff hg fun x => (g x).2) ht
      (hj'.comp_contMDiff hg fun x => (g x).2) ht').1 ?_)
    exact h F ⟨_, hg⟩ (range_subset_iff.2 fun x => (g x).2) (transverse_of_carrier_eq hK.symm ht)
      (transverse_of_carrier_eq hK'.symm ht')
  · let g : C(F, J.interior M) := ⟨fun x => ⟨f x, hf ⟨x, rfl⟩⟩, f.contMDiff.continuous.subtype_mk _⟩
    let i : C(J.interior M, Y) := ⟨fun x => j x, hj.continuousOn.domRestrict⟩
    let i' : C(J.interior M, Y') := ⟨fun x => j' x, hj'.continuousOn.domRestrict⟩
    have h1 : singularCohomologyB.map (ZMod 2) (ZMod 2) 2 (i.comp g) c =
        singularCohomologyB.map (ZMod 2) (ZMod 2) 2 (i'.comp g) c' := by
      rw [singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.comp_apply, h,
        LinearMap.comp_apply]
    exact even_add_ncard_of_map_eq hc hc' (g := i.comp g) (g' := i'.comp g)
      (hj.comp_contMDiff f.contMDiff fun x => hf ⟨x, rfl⟩) ht
      (hj'.comp_contMDiff f.contMDiff fun x => hf ⟨x, rfl⟩) ht' h1

/-- A class of a compact manifold is determined by its restriction to the interior. -/
theorem map_interior_injective {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [CompactSpace N] [T2Space N] :
    Injective (singularCohomologyB.map (ZMod 2) (ZMod 2) 2
      (⟨Subtype.val, continuous_subtype_val⟩ : C((𝓡∂ 3).interior N, N))) := by
  obtain ⟨G, hG0, hG1, -⟩ := TopManifold.exists_push_off_boundary (n := 3) (X := N)
    (TopManifold.isTopologicalManifold_of_compactSpace fun x => ⟨chartAt _ x, mem_chart_source _ x⟩)
  let r : C(N, (𝓡∂ 3).interior N) := ⟨fun x => ⟨G (x, 1), by
    have h := hG1 x
    rwa [TopManifold.boundary_eq_modelBoundary, ← mem_compl_iff, (𝓡∂ 3).compl_boundary] at h⟩,
    by fun_prop⟩
  have h : ((⟨Subtype.val, continuous_subtype_val⟩ : C((𝓡∂ 3).interior N, N)).comp r).Homotopic
      (ContinuousMap.id N) := ContinuousMap.Homotopic.symm
    ⟨{ toFun := fun p => G (p.2, p.1)
       map_zero_left := hG0
       map_one_left := fun _ => rfl }⟩
  refine LeftInverse.injective (g := singularCohomologyB.map (ZMod 2) (ZMod 2) 2 r) fun a => ?_
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    singularCohomologyB.map_eq_of_homotopic _ _ _ h, singularCohomologyB.map_id, LinearMap.id_apply]

/-- The inclusion of a sutured manifold into a closure has surjective differentials on the
interior. -/
theorem surjective_mfderiv_inclM {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]
    {o : Manifold.Orientation (𝓡∂ 3) N} {γ : Sutured.SuturedManifold o}
    {oY : Manifold.Orientation I Y} {g : ℕ} (C : γ.Closure oY g) {x : N}
    (hx : x ∈ (𝓡∂ 3).interior N) : Surjective (mfderiv (𝓡∂ 3) I C.inclM x) := by
  obtain ⟨b, b', -, -, h⟩ := C.positive x (interior_subset_compl_corners γ hx)
  have h1 : ⊤ ≤ (mfderiv (𝓡∂ 3) I C.inclM x).range :=
    b'.span_eq.ge.trans (Submodule.span_le.2 (range_subset_iff.2 fun k => ⟨b k, (h k).symm⟩))
  exact LinearMap.range_eq_top.1 (top_le_iff.1 h1)

/-- **The bundles of two closures.**  Curves in two closures of a sutured manifold meet its surfaces
with the same parity exactly when their dual classes modulo two restrict to the same class of the
sutured manifold. -/
theorem meetSurfacesWithSameParity_iff_map_eq {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]
    {o : Manifold.Orientation (𝓡∂ 3) N} {γ : Sutured.SuturedManifold o}
    {oY : Manifold.Orientation I Y} {oY' : Manifold.Orientation I' Y'} {g g' : ℕ}
    (C : γ.Closure oY g) (C' : γ.Closure oY' g') (hc : IsDualModTwo L c)
    (hc' : IsDualModTwo L' c') :
    MeetSurfacesWithSameParity (𝓡∂ 3) I I' C.inclM L.carrier C'.inclM L'.carrier ↔
      singularCohomologyB.map (ZMod 2) (ZMod 2) 2 C.inclM c =
        singularCohomologyB.map (ZMod 2) (ZMod 2) 2 C'.inclM c' := by
  rw [meetSurfacesWithSameParity_iff_map_interior_eq hc hc'
    (C.contMDiffOn_inclM.mono (interior_subset_compl_corners γ))
    (fun _ => surjective_mfderiv_inclM C)
    (C'.contMDiffOn_inclM.mono (interior_subset_compl_corners γ))
    (fun _ => surjective_mfderiv_inclM C'), ← (map_interior_injective (N := N)).eq_iff,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_comp]
  rfl

/-- A link in a manifold without boundary has at most one dual class. -/
theorem IsDualModTwo.eq [T2Space Y] [BoundarylessManifold I Y] (h : IsDualModTwo L c)
    {b : singularCohomologyB (ZMod 2) Y (ZMod 2) 2} (hb : IsDualModTwo L b) : c = b := by
  have hid : ContMDiffOn I I ∞ id (I.interior Y) := contMDiffOn_id
  have hids : ∀ x ∈ I.interior Y, Surjective (mfderiv I I id x) := fun x _ => by
    rw [mfderiv_id]
    exact surjective_id
  have h1 := (meetSurfacesWithSameParity_iff_map_interior_eq h hb hid hids hid hids).1
    ⟨hid, hid, n, n, L, L, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ => ⟨_, rfl⟩⟩
  let r : C(Y, I.interior Y) := ⟨fun x => ⟨x, by simp [I.interior_eq_univ]⟩, by fun_prop⟩
  have h2 := congrArg (singularCohomologyB.map (ZMod 2) (ZMod 2) 2 r) h1
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp] at h2
  exact (congrArg (fun φ => φ c) (singularCohomologyB.map_id ..).symm).trans
    (h2.trans (congrArg (fun φ => φ b) (singularCohomologyB.map_id ..)))

end RefinedNotions
