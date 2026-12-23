/-
A pants cutting of a compact surface and a pants system of its interior are the same curves.
-/
import Canon.Lemmas.BordismPresentation.Markings.Complete.PantsChart
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Cutting
import Canon.Lemmas.FurtherTheory.SeamSystem.Annuli
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel.InjectiveOpen
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PantsType
import Canon.Teichmuller.TwistCoordinate

/-!
# Pants cuttings and pants systems

A `BordismPresentation.Markings.PantsCutting` of a compact surface is a set of curves with a map of
the closed standard pair of pants for every piece.  A `Teichmuller.IsPantsSystem` is a family of
curves of a surface without boundary whose complement consists of spheres with three punctures.
For a compact surface of genus `g` with `n` boundary circles, finitely many simple closed curves of
its interior, no two with the same image, are a pants system of the interior exactly when they are
the curves of a pants cutting of the surface.

## Main results

* `Published2.Links.Teichmuller.isPantsSystem_iff`
-/

open Set Topology Metric Function Surface BordismPresentation.Markings
open scoped Manifold

namespace Published2.Links.Teichmuller

variable {K : Type*} [TopologicalSpace K]

/-- The open standard pair of pants is a sphere with three punctures. -/
theorem isOfType_openHoledDisc : IsOfType (Planar.openHoledDisc 2 Planar.pantsHoles) 0 0 3 := by
  have hval : IsEmbedding fun x : (PantsModel.lift '' PantsModel.pants.inner : Set _) =>
      ((x : PantsModel.Pants) : ℂ) := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  refine PantsModel.isOfType_pantsInterior.of_homeomorph
    (hval.toHomeomorph.trans (Homeomorph.setCongr ?_))
  rw [← PantsModel.inner_eq]
  ext z
  constructor
  · rintro ⟨⟨_, w, hw, rfl⟩, rfl⟩
    show (PantsModel.lift w : ℂ) ∈ _
    rwa [PantsModel.val_lift (PantsModel.pants.inner_subset_carrier hw)]
  · exact fun hz => ⟨⟨_, mem_image_of_mem _ hz⟩,
      PantsModel.val_lift (PantsModel.pants.inner_subset_carrier hz)⟩

/-- The image of the open standard pair of pants under an injective map into a surface without
boundary is open, connected and a sphere with three punctures. -/
theorem image_openHoledDisc {S : Type*} [TopologicalSpace S] (hS : ∀ x : S, IsPlanarAt x)
    {f : ℂ → S} (hf : ContinuousOn f (Planar.openHoledDisc 2 Planar.pantsHoles))
    (hi : InjOn f (Planar.openHoledDisc 2 Planar.pantsHoles)) :
    IsOpen (f '' Planar.openHoledDisc 2 Planar.pantsHoles) ∧
      IsPreconnected (f '' Planar.openHoledDisc 2 Planar.pantsHoles) ∧
      IsOfType (f '' Planar.openHoledDisc 2 Planar.pantsHoles) 0 0 3 := by
  have hO : IsOpen (Planar.openHoledDisc 2 Planar.pantsHoles) :=
    PantsModel.inner_eq ▸ PantsModel.pants.isOpen_inner
  let O : TopologicalSpace.Opens ℂ := ⟨_, hO⟩
  have hF : IsOpenMap fun z : O => f z := StableMappingClass.EarleEells.isOpenMap_of_injective hS
    (continuousOn_iff_continuous_domRestrict.1 hf) (injOn_iff_injective.1 hi)
  have he : IsOpenEmbedding fun z : O => f z := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.1 hf) (injOn_iff_injective.1 hi) hF
  have hr : range (fun z : O => f z) = f '' Planar.openHoledDisc 2 Planar.pantsHoles :=
    (image_eq_range _ _).symm
  exact ⟨hr ▸ he.isOpen_range, (PantsModel.inner_eq ▸ PantsModel.isPreconnected_inner).image _ hf,
    isOfType_openHoledDisc.of_homeomorph
      (he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr))⟩

/-- The curves of a pants cutting of a compact surface are a pants system of its interior. -/
theorem isPantsSystem_of_curves_eq {g n : ℕ} (hK : IsOfType K g n 0) (P : PantsCutting K)
    {κ : Type*} [Finite κ] {c : κ → C(Circle, {x : K // IsPlanarAt x})}
    (hc : ∀ i, IsEmbedding (c i)) (hi : Injective fun i => range (c i))
    (hP : P.curves = range fun i => Subtype.val '' range (c i)) :
    Teichmuller.IsPantsSystem c := by
  have hU : ∀ q : {x : K // IsPlanarAt x}, q ∈ (⋃ i, range (c i)) ↔ (q : K) ∈ ⋃₀ P.curves := by
    intro q
    rw [hP, sUnion_range, mem_iUnion, mem_iUnion]
    exact exists_congr fun i => (Subtype.val_injective.mem_set_image).symm
  refine ⟨hc, fun i j hij => ?_, fun y hy => ?_, ⟨g, n, by simpa using hK.setOf_isPlanarAt⟩, ‹_›⟩
  · exact (disjoint_image_iff Subtype.val_injective).1 (P.pairwise_disjoint
      (hP ▸ mem_range_self i) (hP ▸ mem_range_self j)
      fun h => hij (hi (Subtype.val_injective.image_injective h)))
  · have hS : ∀ x : {x : K // IsPlanarAt x}, IsPlanarAt x := fun x =>
      (isPlanarAt_subtype_iff isOpen_setOf_isPlanarAt).1 x.2
    have hsub : Planar.openHoledDisc 2 Planar.pantsHoles ⊆ Planar.holedDisc 2 Planar.pantsHoles :=
      BordismPresentation.openHoledDisc_subset 2 _
    have hy' : (y : K) ∉ ⋃₀ P.curves := fun h => hy ((hU y).2 h)
    -- the pieces among the planar points
    have key : ∀ ψ ∈ P.maps, ∃ f : ℂ → {x : K // IsPlanarAt x},
        ∀ z ∈ Planar.openHoledDisc 2 Planar.pantsHoles, (f z : K) = ψ z := fun ψ hψ => by
      classical
      exact ⟨fun z => if h : IsPlanarAt (ψ z) then ⟨ψ z, h⟩ else y, fun z hz =>
        congrArg Subtype.val (dif_pos (P.image_subset ψ hψ (mem_image_of_mem ψ hz)).1)⟩
    have : Nonempty {x : K // IsPlanarAt x} := ⟨y⟩
    choose! f hf using key
    have himg : ∀ ψ ∈ P.maps, ∀ q : {x : K // IsPlanarAt x},
        q ∈ f ψ '' Planar.openHoledDisc 2 Planar.pantsHoles ↔
          (q : K) ∈ ψ '' Planar.openHoledDisc 2 Planar.pantsHoles := fun ψ hψ q =>
      exists_congr fun z => and_congr_right fun hz => by rw [← hf ψ hψ z hz, Subtype.val_inj]
    have hpiece := fun ψ (hψ : ψ ∈ P.maps) => image_openHoledDisc hS (f := f ψ)
      (IsInducing.subtypeVal.continuousOn_iff.2
        (((P.continuousOn ψ hψ).mono hsub).congr fun z hz => hf ψ hψ z hz))
      (fun z hz w hw h => P.injOn ψ hψ hz hw (by rw [← hf ψ hψ z hz, h, hf ψ hψ w hw]))
    obtain ⟨ψ, hψ, hyψ⟩ := P.cover _ y.2 hy'
    rw [← himg ψ hψ] at hyψ
    have hoff : ∀ φ ∈ P.maps,
        f φ '' Planar.openHoledDisc 2 Planar.pantsHoles ⊆ (⋃ i, range (c i))ᶜ := fun φ hφ q hq h =>
      (P.image_subset φ hφ ((himg φ hφ q).1 hq)).2 ((hU q).1 h)
    have hcomp : connectedComponentIn (⋃ i, range (c i))ᶜ y =
        f ψ '' Planar.openHoledDisc 2 Planar.pantsHoles := by
      refine Subset.antisymm ?_ ((hpiece ψ hψ).2.1.subset_connectedComponentIn hyψ (hoff ψ hψ))
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hpiece ψ hψ).1
        (isOpen_biUnion fun φ (hφ : φ ∈ P.maps \ {ψ}) => (hpiece φ hφ.1).1) ?_ ?_
        ⟨y, mem_connectedComponentIn hy, hyψ⟩
      · exact disjoint_iUnion₂_right.2 fun φ hφ => disjoint_left.2 fun r hr hr' =>
          hφ.2 (P.eq_of_inter_nonempty φ hφ.1 ψ hψ
            ⟨_, (himg φ hφ.1 r).1 hr', (himg ψ hψ r).1 hr⟩)
      · intro q hq
        obtain ⟨φ, hφ, hqφ⟩ := P.cover _ q.2
          fun h => connectedComponentIn_subset _ _ hq ((hU q).2 h)
        rw [← himg φ hφ] at hqφ
        by_cases hφψ : φ = ψ
        · exact Or.inl (hφψ ▸ hqφ)
        · exact Or.inr (mem_biUnion (x := φ) ⟨hφ, hφψ⟩ hqφ)
    rw [hcomp]
    exact (hpiece ψ hψ).2.2

open FloerAnalysis.Diag.Hyperelliptic in
/-- A pair of pants cut out of a closed surface by disjoint curves is the image of the standard one
under a map of the closed pair of pants which takes its three circles onto curves. -/
theorem exists_pantsMap {g : ℕ} {κ : Type*} [Finite κ] {c : κ → C(Circle, Curve g)}
    (hc : ∀ i, IsEmbedding (c i)) (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    {y : Curve g} (hy : y ∈ (⋃ i, range (c i))ᶜ)
    (hW : IsOfType (connectedComponentIn (⋃ i, range (c i))ᶜ y) 0 0 3) :
    ∃ φ : ℂ → Curve g, ContinuousOn φ (Planar.holedDisc 2 Planar.pantsHoles) ∧
      InjOn φ (Planar.openHoledDisc 2 Planar.pantsHoles) ∧
      φ '' Planar.openHoledDisc 2 Planar.pantsHoles = connectedComponentIn (⋃ i, range (c i))ᶜ y ∧
      ∀ C ∈ Planar.circles 2 Planar.pantsHoles, InjOn φ C ∧ ∃ i, φ '' C = range (c i) := by
  obtain ⟨a, k, ha, -, ha0, hka, hk, -, hkm, hkd, -, hcore⟩ :=
    FurtherTheory.SeamSystem.exists_ends (isOfType g) (ι := id) IsOpenEmbedding.id (by simp) hc hd
  obtain ⟨o, -⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation (Curve g)
  have : LocallyConnectedSpace (Curve g) := ChartedSpace.locallyConnectedSpace ℂ _
  set V := (⋃ i, range (c i))ᶜ with hVdef
  set W := connectedComponentIn V y with hWdef
  have hV : IsOpen V :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range (c i).continuous).isClosed).isOpen_compl
  have hb : (𝓘(ℝ, ℂ)).boundary (Curve g) = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  let X : ESurface 𝓘(ℝ, ℂ) (Curve g) := {
    orientation := o
    finrank_eq_two := Complex.finrank_real_complex
    t2Space := inferInstance
    compactSpace := inferInstance
    markedPoints := ∅
    markedPoints_subset := empty_subset _
    existsUnique_markedPoint := fun x hx => by simp [hb] at hx }
  have hcut : IsCutComponent 𝓘(ℝ, ℂ) (range fun i => range (c i)) W :=
    ⟨y, by rwa [hb, empty_union, sUnion_range], by rw [hb, empty_union, sUnion_range]⟩
  -- an annulus that meets the piece lies in it
  have hJ : ∀ j, ∀ q ∈ univ ×ˢ Ioo (0 : ℝ) 1, k j q ∈ W → MapsTo (k j) (univ ×ˢ Ioo 0 1) W := by
    intro j q hq hqW
    have h := ((isPreconnected_univ.prod isPreconnected_Ioo).image _
      (hk j)).subset_connectedComponentIn (mem_image_of_mem _ hq) (hkm j).image_subset
    rw [← connectedComponentIn_eq hqW] at h
    exact mapsTo_iff_image_subset.2 h
  let J := {j : κ × ℤˣ // MapsTo (k (Sum.inl j)) (univ ×ˢ Ioo 0 1) W}
  let s : J → Circle × ℝ → Curve g := fun j q => k (Sum.inl j.1) (q.1, q.2 / 2)
  have hs : ∀ j q, s j q = a j.1.1 (q.1, (j.1.2 : ℤ) * (q.2 / 2)) := fun j q => hka _ _ _
  have hhalf : ∀ {q : Circle × ℝ}, q ∈ univ ×ˢ Ioc (0 : ℝ) 1 →
      (q.1, q.2 / 2) ∈ (univ : Set Circle) ×ˢ Ioo (0 : ℝ) 1 := fun {q} hq =>
    ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  obtain ⟨φ, hφ, hφW⟩ := exists_pieceChart_of_sides X (V := univ) hcut hW (c := s)
    (fun j => Continuous.continuousOn (((ha _).continuous.comp (f := fun q : Circle × ℝ =>
      (q.1, ((j.1.2 : ℤ) : ℝ) * (q.2 / 2))) (by fun_prop)).congr fun q => (hs j q).symm))
    (fun j p _ q _ h => by
      rw [hs, hs] at h
      have h' := Prod.ext_iff.1 ((ha _).injective h)
      have hε : ((j.1.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast j.1.2.ne_zero
      exact Prod.ext h'.1 (by linarith [mul_left_cancel₀ hε h'.2]))
    (fun j q hq => j.2 (hhalf hq))
    (fun i j hij => disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
      exact disjoint_left.1 (hkd (Sum.inl_injective.ne (Subtype.val_injective.ne hij)))
        (mem_image_of_mem _ (hhalf hp)) ⟨_, hhalf hq, h⟩))
    (fun j => Or.inl ⟨j.1.1, by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨(z, 0), ⟨mem_univ _, rfl⟩, by rw [hs]; simp [ha0]⟩
      · rintro ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
        exact ⟨z, by rw [hs]; simp [ha0]⟩⟩)
    (fun j => mem_univ _)
    (fun δ hδ => by
      have hO : IsOpen (⋃ x ∈ V \ W, connectedComponentIn V x) :=
        isOpen_biUnion fun x _ => hV.connectedComponentIn
      convert (hcore (δ / 2) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩).diff hO using 1
      ext x
      constructor
      · rintro ⟨hxW, hx⟩
        refine ⟨⟨connectedComponentIn_subset _ _ hxW, fun h => hx ?_⟩, fun h => ?_⟩
        · obtain ⟨j | j, q, hq, rfl⟩ := mem_iUnion.1 h
          · have hq' : q ∈ univ ×ˢ Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2.1, by linarith [hq.2.2, hδ.2]⟩
            exact mem_iUnion.2 ⟨⟨j, hJ _ q hq' hxW⟩, (q.1, 2 * q.2),
              ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩, by simp [s]⟩
          · exact (j.2 (mem_range_self _)).elim
        · obtain ⟨x', hx', hxx⟩ := mem_iUnion₂.1 h
          refine hx'.2 ?_
          rw [show W = connectedComponentIn V x' from
            (connectedComponentIn_eq hxW).trans (connectedComponentIn_eq hxx).symm]
          exact mem_connectedComponentIn hx'.1
      · rintro ⟨⟨hxV, hxk⟩, hxO⟩
        refine ⟨by_contra fun h => hxO
          (mem_iUnion₂.2 ⟨x, ⟨hxV, h⟩, mem_connectedComponentIn hxV⟩), fun h => hxk ?_⟩
        obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨Sum.inl j.1, (q.1, q.2 / 2),
          ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩, rfl⟩)
  obtain ⟨hφc, hφi, -, -, hφC, -⟩ := hφ
  exact ⟨φ, hφc, hφi, hφW, fun C hC => ⟨(hφC C hC).1,
    ((hφC C hC).2.resolve_right fun ⟨x, hx, _⟩ => by simp [hb] at hx).imp fun _ => Eq.symm⟩⟩

open FloerAnalysis.Diag.Hyperelliptic in
/-- A compact surface is a closed surface without open discs, and its planar points are the points
off the closed discs. -/
theorem exists_embedding_curve {g n : ℕ} (hK : IsOfType K g n 0) :
    ∃ (f : K → Curve g) (E : Fin n → ℂ → Curve g), IsEmbedding f ∧ (∀ j, IsOpenEmbedding (E j)) ∧
      (Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1)) ∧
      range f = (⋃ j, E j '' ball 0 1)ᶜ ∧
      ∀ x, IsPlanarAt x ↔ f x ∈ (⋃ j, E j '' closedBall 0 1)ᶜ := by
  obtain ⟨D, P, hD, hDd, -, hP, ⟨e⟩⟩ := hK
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  obtain ⟨θ⟩ := exists_homeomorph_standard g
  let L := Complex.orthonormalBasisOneI.repr
  have hE : ∀ j (B : Set ℂ), (θ ∘ D j ∘ L) '' B = θ '' (D j '' (L '' B)) := fun j B => by
    rw [image_comp, image_comp]
  have hc : ∀ j, (θ ∘ D j ∘ L) '' closedBall 0 1 = θ '' (D j '' closedBall 0 1) := fun j => by
    rw [hE, L.image_closedBall, map_zero]
  have ho : ∀ j, (θ ∘ D j ∘ L) '' ball 0 1 = θ '' (D j '' ball 0 1) := fun j => by
    rw [hE, L.image_ball, map_zero]
  refine ⟨fun x => θ (e x), fun j => θ ∘ D j ∘ L,
    θ.isEmbedding.comp (IsEmbedding.subtypeVal.comp e.isEmbedding), fun j =>
      θ.isOpenEmbedding.comp ((hD j).comp L.toHomeomorph.isOpenEmbedding), fun i j hij => ?_, ?_,
    fun x => ?_⟩
  · simp only [hc]
    exact disjoint_image_of_injective θ.injective (hDd hij)
  · simp only [ho]
    rw [← image_iUnion, ← image_compl_eq θ.bijective]
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_image_of_mem _ fun h => (e x).2 (Or.inl h)
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e.symm ⟨w, fun h => hw (h.resolve_right (by simp))⟩, by simp⟩
  · have hM : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
    have h := isPlanarAt_compl_discs_iff D _ hM (fun j => (hD j).continuous)
      (∅ : Finset (standard g)).finite_toSet (e x)
    simp only [hc]
    rw [← image_iUnion, ← image_compl_eq θ.bijective, θ.injective.mem_set_image,
      ← isPlanarAt_homeomorph_iff e, h]
    exact not_congr (or_iff_left (Finset.notMem_empty _))

/-- A piece of a compact surface cut along a pants system of its interior is the image of the
standard pair of pants, whose circles go onto curves of the system or into the boundary. -/
theorem exists_pieceMap {g n : ℕ} (hK : IsOfType K g n 0) {κ : Type*} [Finite κ]
    {c : κ → C(Circle, {x : K // IsPlanarAt x})} (hc : Teichmuller.IsPantsSystem c)
    {y : {x : K // IsPlanarAt x}} (hy : y ∈ (⋃ i, range (c i))ᶜ) :
    ∃ ψ : ℂ → K, ContinuousOn ψ (Planar.holedDisc 2 Planar.pantsHoles) ∧
      InjOn ψ (Planar.openHoledDisc 2 Planar.pantsHoles) ∧
      IsOpen (ψ '' Planar.openHoledDisc 2 Planar.pantsHoles) ∧
      ψ '' Planar.openHoledDisc 2 Planar.pantsHoles =
        Subtype.val '' connectedComponentIn (⋃ i, range (c i))ᶜ y ∧
      ∀ C ∈ Planar.circles 2 Planar.pantsHoles, InjOn ψ C ∧
        ((∃ i, ψ '' C = Subtype.val '' range (c i)) ∨ ∀ x ∈ ψ '' C, ¬ IsPlanarAt x) := by
  obtain ⟨f, E, hf, hE, hEd, hfr, hfp⟩ := exists_embedding_curve hK
  have : LocallyConnectedSpace (FloerAnalysis.Diag.Hyperelliptic.Curve g) :=
    ChartedSpace.locallyConnectedSpace ℂ _
  have hBD : (⋃ j, E j '' ball 0 1) ⊆ ⋃ j, E j '' closedBall 0 1 :=
    iUnion_mono fun j => image_mono ball_subset_closedBall
  have hEeq : ∀ {i j : Fin n} {v w : ℂ}, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → E i v = E j w → v = w :=
    fun {i j v w} hv hw h => by
      obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hEd hij)
        (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv))
        ⟨w, mem_closedBall_zero_iff.2 hw, h.symm⟩
      exact (hE i).injective h
  -- the interior in the closed surface
  let h : {x : K // IsPlanarAt x} → FloerAnalysis.Diag.Hyperelliptic.Curve g := fun x => f x
  have hhr : range h = (⋃ j, E j '' closedBall 0 1)ᶜ := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact (hfp x).1 x.2
    · intro hv
      obtain ⟨x, rfl⟩ : v ∈ range f := hfr ▸ fun h => hv (hBD h)
      exact ⟨⟨x, (hfp x).2 hv⟩, rfl⟩
  have hh : IsOpenEmbedding h := ⟨hf.comp IsEmbedding.subtypeVal, hhr ▸
    (isClosed_iUnion_of_finite fun j =>
      ((isCompact_closedBall (0 : ℂ) 1).image (hE j).continuous).isClosed).isOpen_compl⟩
  -- the curves and the boundary circles in the closed surface
  let c' : κ ⊕ Fin n → C(Circle, FloerAnalysis.Diag.Hyperelliptic.Curve g) :=
    Sum.elim (fun i => ⟨h ∘ c i, hh.continuous.comp (c i).continuous⟩)
      fun j => ⟨fun z => E j z, (hE j).continuous.comp continuous_subtype_val⟩
  have hb : ∀ j z, c' (Sum.inr j) z ∈ E j '' closedBall 0 1 := fun j z =>
    ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le, rfl⟩
  have hab : ∀ i j z, c' (Sum.inl i) z ∉ E j '' closedBall 0 1 := fun i j z hz =>
    (hfp _).1 (c i z).2 (mem_iUnion.2 ⟨j, hz⟩)
  have hV : ∀ x, h x ∈ (⋃ i, range (c' i))ᶜ ↔ x ∈ (⋃ i, range (c i))ᶜ := fun x => by
    refine not_congr ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨i | j, z, hz⟩ := mem_iUnion.1 hx
      · exact mem_iUnion.2 ⟨i, z, hh.injective hz⟩
      · exact ((hfp x).1 x.2 (mem_iUnion.2 ⟨j, (hz ▸ hb j z : h x ∈ _)⟩)).elim
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨Sum.inl i, z, rfl⟩
  have hy' := (hV y).2 hy
  have hcomp : connectedComponentIn (⋃ i, range (c' i))ᶜ (h y) =
      h '' connectedComponentIn (⋃ i, range (c i))ᶜ y := by
    have hsub : connectedComponentIn (⋃ i, range (c' i))ᶜ (h y) ⊆ range h := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hh.isOpen_range
        (isOpen_iUnion fun j => (hE j).isOpenMap _ isOpen_ball)
        (hhr ▸ disjoint_compl_left.mono_right hBD) (fun v hv => ?_)
        ⟨h y, mem_connectedComponentIn hy', mem_range_self y⟩
      by_cases hvD : v ∈ ⋃ j, E j '' closedBall 0 1
      · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hvD
        refine Or.inr (mem_iUnion.2 ⟨j, w, mem_ball_zero_iff.2
          ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun hw1 => ?_), rfl⟩)
        exact connectedComponentIn_subset _ _ hv (mem_iUnion.2 ⟨Sum.inr j,
          ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩, rfl⟩)
      · exact Or.inl (hhr ▸ hvD)
    refine Subset.antisymm (fun v hv => ?_)
      ((isPreconnected_connectedComponentIn.image h hh.continuous.continuousOn)
        |>.subset_connectedComponentIn (mem_image_of_mem h (mem_connectedComponentIn hy)) ?_)
    · obtain ⟨x, rfl⟩ := hsub hv
      have hpre : IsPreconnected (h ⁻¹' connectedComponentIn (⋃ i, range (c' i))ᶜ (h y)) :=
        hh.isInducing.isPreconnected_image.1 (by
          rw [image_preimage_eq_of_subset hsub]
          exact isPreconnected_connectedComponentIn)
      exact mem_image_of_mem h (hpre.subset_connectedComponentIn (mem_connectedComponentIn hy')
        (fun x hx => (hV x).1 (connectedComponentIn_subset _ _ hx)) hv)
    · rintro _ ⟨x, hx, rfl⟩
      exact (hV x).2 (connectedComponentIn_subset _ _ hx)
  obtain ⟨φ, hφ, hφi, hφW, hφC⟩ := exists_pantsMap (c := c')
    (by
      rintro (i | j)
      exacts [hh.isEmbedding.comp (hc.1 i), (hE j).isEmbedding.comp IsEmbedding.subtypeVal])
    (by
      rintro (i | i) (j | j) hij <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      · exact disjoint_left.1 (hc.2.1 fun e => hij (congrArg _ e)) (mem_range_self z)
          ⟨w, hh.injective hw⟩
      · exact hab i j z (hw ▸ hb j w)
      · exact hab j i w (hw ▸ hb i z)
      · exact disjoint_left.1 (hEd fun e => hij (congrArg _ e)) (hb i z) (hw ▸ hb j w))
    hy' (hcomp ▸ (hc.2.2.1 y hy).of_homeomorph (hh.isEmbedding.homeomorphImage _))
  -- the map runs in the surface
  have hcr : ∀ i z, c' i z ∈ range f := by
    rintro (i | j) z
    · exact mem_range_self _
    · rw [hfr]
      intro hz
      obtain ⟨l, w, hw, hwz⟩ := mem_iUnion.1 hz
      have hw1 := mem_ball_zero_iff.1 hw
      have := hEeq hw1.le (Circle.norm_coe z).le hwz
      rw [this, Circle.norm_coe] at hw1
      exact hw1.false
  have hφr : ∀ z ∈ Planar.holedDisc 2 Planar.pantsHoles, ∃ x, f x = φ z := fun z hz => by
    by_cases hzo : z ∈ Planar.openHoledDisc 2 Planar.pantsHoles
    · obtain ⟨x, -, hx⟩ := (hφW.trans hcomp).subset (mem_image_of_mem φ hzo)
      exact ⟨x, hx⟩
    · obtain ⟨k, hk⟩ := exists_side_of_notMem_openPants hz hzo
      obtain ⟨i, hi⟩ := (hφC _ (circles_eq_range_sideModel.symm ▸ mem_range_self k)).2
      obtain ⟨w, hw⟩ := hi.subset (mem_image_of_mem φ hk)
      exact hw ▸ hcr i w
  have : Nonempty K := ⟨y⟩
  choose! ψ hψ using hφr
  have hsub := BordismPresentation.openHoledDisc_subset 2 Planar.pantsHoles
  have himg : ∀ B ⊆ Planar.holedDisc 2 Planar.pantsHoles, f '' (ψ '' B) = φ '' B := fun B hB => by
    rw [← image_comp]
    exact image_congr fun z hz => hψ z (hB hz)
  have hinj : ∀ B ⊆ Planar.holedDisc 2 Planar.pantsHoles, InjOn φ B → InjOn ψ B :=
    fun B hB h z hz w hw e => h hz hw (by rw [← hψ z (hB hz), e, hψ w (hB hw)])
  have himgO : ψ '' Planar.openHoledDisc 2 Planar.pantsHoles =
      Subtype.val '' connectedComponentIn (⋃ i, range (c i))ᶜ y :=
    hf.injective.image_injective (by
      rw [himg _ hsub, hφW, hcomp, ← image_comp]
      rfl)
  refine ⟨ψ, hf.isInducing.continuousOn_iff.2 (hφ.congr hψ), hinj _ hsub hφi, ?_, himgO,
    fun C hC => ?_⟩
  · rw [← preimage_image_eq (ψ '' _) hf.injective, himg _ hsub, hφW]
    exact (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (c' i).continuous).isClosed).isOpen_compl.connectedComponentIn.preimage
        hf.continuous
  · have hCK : C ⊆ Planar.holedDisc 2 Planar.pantsHoles := by
      obtain ⟨k, rfl⟩ := exists_eq_image_sphere hC
      rintro _ ⟨z, rfl⟩
      exact PantsModel.carrier_eq ▸ sideModel_mem k z
    refine ⟨hinj C hCK (hφC C hC).1, ?_⟩
    obtain ⟨i | j, hi⟩ := (hφC C hC).2
    · exact Or.inl ⟨i, hf.injective.image_injective (by
        rw [himg C hCK, hi, ← image_comp]
        exact range_comp (f ∘ Subtype.val) (c i))⟩
    · refine Or.inr fun x hx hxp => ?_
      obtain ⟨z, hz⟩ := ((himg C hCK).trans hi).subset (mem_image_of_mem f hx)
      exact (hfp x).1 hxp (mem_iUnion.2 ⟨j, hz ▸ hb j z⟩)

/-- A pants system of finitely many curves in the interior of a compact surface cuts the surface
into pairs of pants. -/
theorem exists_curves_eq {g n : ℕ} (hK : IsOfType K g n 0) {κ : Type*} [Finite κ]
    {c : κ → C(Circle, {x : K // IsPlanarAt x})} (hc : Teichmuller.IsPantsSystem c) :
    ∃ P : PantsCutting K, P.curves = range fun i => Subtype.val '' range (c i) := by
  set V := (⋃ i, range (c i))ᶜ with hV
  have hVc : ∀ x : {x : K // IsPlanarAt x},
      (x : K) ∈ (⋃₀ range fun i => Subtype.val '' range (c i)) ↔ x ∉ V := fun x => by
    rw [hV, notMem_compl_iff, sUnion_range, mem_iUnion, mem_iUnion]
    exact exists_congr fun i => Subtype.val_injective.mem_set_image
  have key : ∀ W : {W : Set {x : K // IsPlanarAt x} // ∃ y ∈ V, connectedComponentIn V y = W},
      ∃ ψ : ℂ → K, ContinuousOn ψ (Planar.holedDisc 2 Planar.pantsHoles) ∧
      InjOn ψ (Planar.openHoledDisc 2 Planar.pantsHoles) ∧
      IsOpen (ψ '' Planar.openHoledDisc 2 Planar.pantsHoles) ∧
      ψ '' Planar.openHoledDisc 2 Planar.pantsHoles = Subtype.val '' W.1 ∧
      ∀ C ∈ Planar.circles 2 Planar.pantsHoles, InjOn ψ C ∧
        ((∃ i, ψ '' C = Subtype.val '' range (c i)) ∨ ∀ x ∈ ψ '' C, ¬ IsPlanarAt x) := by
    rintro ⟨_, y, hy, rfl⟩
    exact exists_pieceMap hK hc hy
  choose ψ hψ hψi hψo hψW hψC using key
  refine ⟨{
    curves := range fun i => Subtype.val '' range (c i)
    maps := range ψ
    finite_curves := finite_range _
    isSimpleClosedCurve := ?_
    pairwise_disjoint := ?_
    isPlanarAt := ?_
    continuousOn := ?_
    injOn := ?_
    isOpen_image := ?_
    image_subset := ?_
    eq_of_inter_nonempty := ?_
    cover := ?_
    injOn_circle := ?_
    circle := ?_ }, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, IsEmbedding.subtypeVal.comp (hc.1 i), range_comp _ _⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact (disjoint_image_iff Subtype.val_injective).2 (hc.2.1 fun e => hij (e ▸ rfl))
  · rintro _ ⟨i, rfl⟩ _ ⟨x, -, rfl⟩
    exact x.2
  · rintro _ ⟨W, rfl⟩
    exact hψ W
  · rintro _ ⟨W, rfl⟩
    exact hψi W
  · rintro _ ⟨W, rfl⟩
    exact hψo W
  · rintro _ ⟨W, rfl⟩
    rw [hψW]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, -, hy⟩ := W.2
    exact ⟨x.2, fun h => (hVc x).1 h (connectedComponentIn_subset V y (hy ▸ hx))⟩
  · rintro _ ⟨W, rfl⟩ _ ⟨W', rfl⟩ h
    rw [hψW, hψW] at h
    obtain ⟨_, ⟨x, hx, rfl⟩, x', hx', e⟩ := h
    obtain rfl := Subtype.val_injective e
    obtain ⟨y, -, hy⟩ := W.2
    obtain ⟨y', -, hy'⟩ := W'.2
    rw [← hy] at hx
    rw [← hy'] at hx'
    exact congrArg ψ (Subtype.ext (hy.symm.trans ((connectedComponentIn_eq hx).trans
      ((connectedComponentIn_eq hx').symm.trans hy'))))
  · intro x hx hxc
    have hxV := not_not.1 fun h => hxc ((hVc ⟨x, hx⟩).2 h)
    refine ⟨_, ⟨⟨_, ⟨x, hx⟩, hxV, rfl⟩, rfl⟩, ?_⟩
    rw [hψW]
    exact ⟨_, mem_connectedComponentIn hxV, rfl⟩
  · rintro _ ⟨W, rfl⟩ C hC
    exact (hψC W C hC).1
  · rintro _ ⟨W, rfl⟩ C hC
    exact (hψC W C hC).2.imp_left fun ⟨i, hi⟩ => ⟨i, hi.symm⟩

/-- Finitely many simple closed curves in the interior of a compact surface, no two with the same
image, are a pants system of the interior exactly when they are the curves of a pants cutting of
the surface. -/
theorem isPantsSystem_iff {g n : ℕ} (hK : IsOfType K g n 0) {κ : Type*} [Finite κ]
    {c : κ → C(Circle, {x : K // IsPlanarAt x})} (hc : ∀ i, IsEmbedding (c i))
    (hi : Injective fun i => range (c i)) :
    Teichmuller.IsPantsSystem c ↔
      ∃ P : PantsCutting K, P.curves = range fun i => Subtype.val '' range (c i) :=
  ⟨exists_curves_eq hK, fun ⟨P, hP⟩ => isPantsSystem_of_curves_eq hK P hc hi hP⟩

end Published2.Links.Teichmuller
