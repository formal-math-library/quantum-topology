import Canon.Lemmas.Links2.Proofs.SmoothComplex.Regular
import Canon.Topology.ThreeManifold.Moise.Proofs.PLHomeomorphism
import Canon.Topology.ThreeManifold.Moise.Proofs.Realisation
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.VertexMap

/-!
# Triangulations of class `C¹`

The faces of a triangulation with `Canon.IsC1Triangulation` are cut into simplices on which the map
is regular.  So these are the triangulations that become triangulations of class `C¹`,
`Published2.SmoothComplex.IsOfClass`, after a subdivision.

## Main result

* `Published2.Links.SmoothComplex.isC1Triangulation_iff`.
-/

open Canon Filter Set Topology
open Geometry (SimplicialComplex)
open Geometry.SimplicialComplex
open scoped Manifold

namespace Published2.Links.SmoothComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K T : SimplicialComplex ℝ E} {M : Type*} [TopologicalSpace M] {f : E → M}

/-- When each face of a locally finite complex is covered by finitely many simplices, a subdivision
has each of its faces in one of these simplices. -/
theorem exists_subdivision_subset (hK : K.IsStarFinite) (hcount : K.faces.Countable)
    {S : Finset E → Set (Finset E)} (hS : ∀ s ∈ K.faces, (S s).Finite)
    (hcov : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ ⋃ v ∈ S s, convexHull ℝ (v : Set E)) :
    ∃ T : SimplicialComplex ℝ E, T.IsSubdivisionOf K ∧ ∀ σ ∈ T.faces, ∃ s ∈ K.faces, ∃ v ∈ S s,
      convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (v : Set E) := by
  classical
  have hdata : ∀ s ∈ K.faces, ∃ H : Set (E →ᵃ[ℝ] ℝ), H.Finite ∧ ∀ σ : Finset E, σ.Nonempty →
      convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) →
      (∀ ℓ ∈ H, (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ℓ x) ∨
        (∀ x ∈ convexHull ℝ (σ : Set E), ℓ x ≤ 0)) →
      ∃ v ∈ S s, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (v : Set E) := by
    intro s hs
    set E₀ : Submodule ℝ E := Submodule.span ℝ (⋃ v ∈ S s, (v : Set E))
    have hE₀ : FiniteDimensional ℝ E₀ :=
      Module.Finite.span_of_finite ℝ ((hS s hs).biUnion fun v _ => v.finite_toSet)
    obtain ⟨R, hR⟩ := Submodule.ClosedComplemented.of_finiteDimensional E₀
    have hRv : ∀ v ∈ S s, ∀ x ∈ convexHull ℝ (v : Set E), (R x : E) = x := fun v hv x hx =>
      congrArg Subtype.val (hR ⟨x, convexHull_min (fun y hy => Submodule.subset_span
        (mem_biUnion hv hy)) E₀.convex hx⟩)
    obtain ⟨W, hW⟩ := exists_isSignClosed_convexHull ((hS s hs).image fun v => v.image R)
    refine ⟨(fun h : E₀ →ᴬ[ℝ] ℝ => ((h.comp R.toContinuousAffineMap : E →ᴬ[ℝ] ℝ) : E →ᵃ[ℝ] ℝ)) ''
      (W : Set _), W.finite_toSet.image _, fun σ hσ hσs hsign => ?_⟩
    obtain ⟨v, hv, hcv⟩ := mem_iUnion₂.1 (hcov s hs (hσs (openFace_subset_convexHull σ
      (mean_mem_openFace hσ))))
    refine ⟨v, hv, fun z hz => ?_⟩
    have himg :
        R '' convexHull ℝ (v : Set E) = convexHull ℝ ((v.image R : Finset E₀) : Set E₀) := by
      rw [Finset.coe_image]
      exact (R : E →ₗ[ℝ] E₀).image_convexHull _
    have hz' : R z ∈ convexHull ℝ ((v.image R : Finset E₀) : Set E₀) :=
      hW _ (mem_image_of_mem _ hv) _ (himg.subset (mem_image_of_mem R hcv)) _ fun h =>
        sign_eq_zero_or_eq_of_weakSign hσ (hsign _ (mem_image_of_mem _ h.2)) hz
    rw [← himg] at hz'
    obtain ⟨y, hy, hyz⟩ := hz'
    obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 (hcov s hs (hσs hz))
    rwa [← hRv u hu z hzu, ← hyz, hRv v hv y hy]
  choose! H hH hgood using hdata
  obtain ⟨T, -, hT, hsign⟩ := exists_subdivision_sign_locallyFinite K hK hcount H hH
  refine ⟨T, hT, fun σ hσ => ?_⟩
  obtain ⟨s, hs, hσs⟩ := hT.2.1 σ hσ
  exact ⟨s, hs, hgood s hs σ (T.nonempty_of_mem_faces hσ) hσs fun ℓ hℓ => hsign σ hσ s hs hσs ℓ hℓ⟩

/-- A bijection of the space of a complex onto a manifold that is continuous on the faces, and for
which compact sets meet finitely many faces, is a triangulation. -/
theorem exists_spaceTriangulation [T2Space M] [LocallyCompactSpace M] (hbij : BijOn f K.space univ)
    (hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)))
    (hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite) :
    ∃ T : SpaceTriangulation M E, T.complex = K ∧
      ∀ x : T.complex.Polyhedron, f x.1 = T.homeo x := by
  classical
  have hg : ∀ p, Function.invFunOn f K.space p ∈ K.space := fun p =>
    Function.invFunOn_mem (hbij.surjOn (mem_univ p))
  refine ⟨⟨K, { toFun := fun x => f x.1
                invFun := fun p => ⟨Function.invFunOn f K.space p, hg p⟩
                left_inv := fun x => Subtype.ext (hbij.injOn.leftInvOn_invFunOn x.2)
                right_inv := fun p => Function.invFunOn_eq (hbij.surjOn (mem_univ p))
                continuous_toFun := continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2
                  (continuousOn_iff_continuous_domRestrict.1 (hcont s.1 s.2))
                continuous_invFun := continuous_iff_continuousAt.2 fun p => ?_ }⟩,
    rfl, fun _ => rfl⟩
  let φ : E → K.Polyhedron := fun x => if hx : x ∈ K.space then ⟨x, hx⟩ else ⟨_, hg p⟩
  have hφ : ∀ s ∈ K.faces, ContinuousOn φ (convexHull ℝ (s : Set E)) := fun s hs => by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_iSup_rng (i := (⟨s, hs⟩ : K.faces)) continuous_coinduced_rng).congr
      fun x => (dif_pos (K.convexHull_subset_space hs x.2)).symm
  refine ((Manifold3.continuous_comp_invFunOn hbij hcont hfin hφ).congr fun q => ?_).continuousAt
  exact dif_pos (hg q)

/-- A face of a complex is covered by the faces of a subdivision that it contains. -/
theorem convexHull_subset_iUnion (hT : T.IsSubdivisionOf K) {s : Finset E} (hs : s ∈ K.faces) :
    convexHull ℝ (s : Set E) ⊆
      ⋃ σ ∈ {σ ∈ T.faces | convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)},
        convexHull ℝ (σ : Set E) := fun x hx => by
  obtain ⟨σ, hσ, hxσ⟩ := exists_face_mem_openFace T (hT.1.symm ▸ K.convexHull_subset_space hs hx)
  obtain ⟨t, ht, hσt⟩ := hT.2.1 σ hσ
  exact mem_iUnion₂.2 ⟨σ, ⟨hσ, convexHull_subset_of_openFace_mem ht hs
    ((subset_convexHull ℝ _).trans hσt) hxσ hx⟩, openFace_subset_convexHull σ hxσ⟩

/-- A map that is continuous on the faces of a subdivision is continuous on the faces. -/
theorem continuousOn_of_isSubdivisionOf (hT : T.IsSubdivisionOf K)
    (hcont : ∀ σ ∈ T.faces, ContinuousOn f (convexHull ℝ (σ : Set E))) {s : Finset E}
    (hs : s ∈ K.faces) : ContinuousOn f (convexHull ℝ (s : Set E)) := by
  have := (hT.2.2 s hs).to_subtype
  refine ((locallyFinite_of_finite fun σ : {σ ∈ T.faces | convexHull ℝ (σ : Set E) ⊆
    convexHull ℝ (s : Set E)} => convexHull ℝ ((σ : Finset E) : Set E)).continuousOn_iUnion
      (fun σ => (σ : Finset E).finite_toSet.isClosed_convexHull ℝ) fun σ => hcont σ σ.2.1).mono
        fun x hx => ?_
  obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 (convexHull_subset_iUnion hT hs hx)
  exact mem_iUnion.2 ⟨⟨σ, hσ⟩, hxσ⟩

/-- If a subdivision of a complex triangulates a locally compact space, a compact subset meets the
images of finitely many faces of the complex. -/
theorem finite_meet_of_isSubdivisionOf [LocallyCompactSpace M] (T : SpaceTriangulation M E)
    (hT : T.complex.IsSubdivisionOf K) (hf : ∀ x : T.complex.Polyhedron, f x.1 = T.homeo x)
    (hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E))) {C : Set M}
    (hC : IsCompact C) : {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite := by
  let ι : T.complex.Polyhedron → K.Polyhedron := fun x => ⟨x.1, hT.1.subset x.2⟩
  have hι : Continuous ι := by
    refine continuous_iSup_dom.2 fun σ => continuous_coinduced_dom.2 ?_
    obtain ⟨s, hs, hσs⟩ := hT.2.1 σ.1 σ.2
    have h : Continuous fun x : convexHull ℝ (s : Set E) =>
        (show K.Polyhedron from ⟨x.1, K.convexHull_subset_space hs x.2⟩) :=
      continuous_iSup_rng (i := (⟨s, hs⟩ : K.faces)) continuous_coinduced_rng
    exact h.comp (continuous_inclusion hσs)
  let T₁ : SpaceTriangulation M E := ⟨K,
    { toFun := fun x => f x.1
      invFun := fun p => ι (T.homeo.symm p)
      left_inv := fun x => congrArg ι ((congrArg T.homeo.symm
        (hf ⟨x.1, hT.1.superset x.2⟩)).trans (T.homeo.symm_apply_apply _))
      right_inv := fun p => (hf _).trans (T.homeo.apply_symm_apply p)
      continuous_toFun := continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2
        (continuousOn_iff_continuous_domRestrict.1 (hcont s.1 s.2))
      continuous_invFun := hι.comp T.homeo.symm.continuous }⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · exact finite_empty.subset fun s hs => hs.2.elim fun p _ => hM.elim p
  obtain ⟨g, -, -, hfin, hg⟩ := T₁.exists_map
  refine (hfin C hC).subset fun s hs => ⟨hs.1, ?_⟩
  have h : g '' convexHull ℝ (s : Set E) = f '' convexHull ℝ (s : Set E) :=
    image_congr fun x hx => hg ⟨x, K.convexHull_subset_space hs.1 hx⟩
  exact h.symm ▸ hs.2

/-- On a manifold, `Canon.IsC1Triangulation` holds for a map of a complex if and only if the map,
on a subdivision of the complex, is a triangulation of class `C¹`. -/
theorem isC1Triangulation_iff [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) 1 M] {𝔄 : Set (OpenPartialHomeomorph M F)}
    (h𝔄 : 𝔄 ⊆ IsManifold.maximalAtlas 𝓘(ℝ, F) 1 M) (hcov : ∀ p : M, ∃ φ ∈ 𝔄, p ∈ φ.source) :
    IsC1Triangulation 𝔄 K f ↔ ∃ T : SpaceTriangulation M E, T.complex.IsSubdivisionOf K ∧
      (∀ x : T.complex.Polyhedron, f x.1 = T.homeo x) ∧
        Published2.SmoothComplex.IsOfClass 𝓘(ℝ, F) 1 T := by
  constructor
  · intro hf
    choose! S hS hScov hSreg using hf.regular
    obtain ⟨T, hT, hTS⟩ := exists_subdivision_subset
      (Manifold3.isStarFinite_of_finite_meet hf.finite_meet)
      (Manifold3.countable_faces hf.finite_meet) hS hScov
    have hcont : ∀ σ ∈ T.faces, ContinuousOn f (convexHull ℝ (σ : Set E)) := fun σ hσ => by
      obtain ⟨s, hs, hσs⟩ := hT.2.1 σ hσ
      exact (hf.continuousOn s hs).mono hσs
    obtain ⟨T', rfl, hT'⟩ := exists_spaceTriangulation (hT.1.symm ▸ hf.bijOn) hcont
      fun C hC => Manifold3.finite_meet_of_isSubdivisionOf hT hf.finite_meet hC
    refine ⟨T', hT, hT', fun σ hσ => ⟨f, fun x _ => hT' x, ?_⟩⟩
    obtain ⟨s, hs, v, hv, hσv⟩ := hTS σ hσ
    exact (isRegularOn_iff h𝔄 hcov (hcont σ hσ)).1
      ((hSreg s hs v hv).2.mono ((subset_convexHull ℝ _).trans hσv))
  · rintro ⟨T, hT, hf, hclass⟩
    have hreg : ∀ σ ∈ T.complex.faces, ContinuousOn f (convexHull ℝ (σ : Set E)) ∧
        IsRegularOn 𝔄 f σ := fun σ hσ => by
      obtain ⟨g, hg, hgσ⟩ := hclass σ hσ
      have hfg : EqOn f g (convexHull ℝ (σ : Set E)) := fun x hx =>
        (hf ⟨x, T.complex.convexHull_subset_space hσ hx⟩).trans (hg ⟨x, _⟩ hx).symm
      exact ⟨hgσ.2.1.continuousOn.congr hfg,
        ((isRegularOn_iff h𝔄 hcov hgσ.2.1.continuousOn).2 hgσ).congr hfg⟩
    have hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)) := fun s hs =>
      continuousOn_of_isSubdivisionOf hT (fun σ hσ => (hreg σ hσ).1) hs
    refine ⟨?_, hcont, fun C hC => finite_meet_of_isSubdivisionOf T hT hf hcont hC, fun s hs =>
      ⟨_, hT.2.2 s hs, convexHull_subset_iUnion hT hs, fun σ hσ =>
        ⟨(subset_convexHull ℝ _).trans hσ.2, (hreg σ hσ.1).2⟩⟩⟩
    rw [← hT.1]
    refine ⟨mapsTo_univ _ _, fun x hx y hy hxy => ?_, fun p _ => ?_⟩
    · rw [hf ⟨x, hx⟩, hf ⟨y, hy⟩] at hxy
      exact congrArg Subtype.val (T.homeo.injective hxy)
    · exact ⟨(T.homeo.symm p).1, (T.homeo.symm p).2, (hf _).trans (T.homeo.apply_symm_apply p)⟩

end Published2.Links.SmoothComplex
