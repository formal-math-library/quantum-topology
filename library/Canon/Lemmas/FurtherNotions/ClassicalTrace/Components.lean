/-
Hyperbolic structures on one component of a triangulated surface.
-/
import Canon.Lemmas.QuantumTrace.Components.Restrict
import Canon.Lemmas.Surface.NormalCurve
import Canon.Teichmuller.HolonomyLift
import Canon.Teichmuller.Shear

/-!
# Hyperbolic structures on one component of a triangulated surface

The faces of an ideal triangulation of a surface that lie in an open and closed part `U`
triangulate `U` (`Surface.IdealTriangulation.restrictClopen`).  A map `π : X → S` with values in `U`
is read as a map to `U`, and so are the closed curves in `U`.

## Main statements

* `FurtherNotions.ClassicalTrace.isShearCoordinates_congr`: shear parameters on homeomorphic surfaces.
* `FurtherNotions.ClassicalTrace.isShearCoordinates_restrictClopen_univ`,
  `FurtherNotions.ClassicalTrace.isShearCoordinates_restrictClopen_inl`: shear parameters along the
  restriction of a triangulation to the whole surface, and to the first of two disjoint surfaces.
* `FurtherNotions.ClassicalTrace.isDevelopment_codRestrict`,
  `FurtherNotions.ClassicalTrace.isHolonomyLift_comp`: a developing map of a part of the surface, and
  the lift of its holonomy, as one of the surface.
* `FurtherNotions.ClassicalTrace.isCutStructure_restrictClopen`: the cut structure of a closed curve
  in a part.
-/

open UpperHalfPlane Topology Surface Set Teichmuller
open scoped MatrixGroups

namespace FurtherNotions.ClassicalTrace

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]
  {T : IdealTriangulation S F E} {π : X → S} {dev : X → ℍ}

/-- The shear parameters of a map do not change when the surface is replaced by a homeomorphic one
and its faces and edges are renamed. -/
theorem isShearCoordinates_congr {S' F' E' : Type*} [TopologicalSpace S']
    {T' : IdealTriangulation S' F' E'} (h : S ≃ₜ S') (a : F ≃ F') (b : E ≃ E')
    (hs : ∀ f k, T'.side (a f) k = b (T.side f k))
    (hf : ∀ f y, T'.faceMap (a f) y = h (T.faceMap f y)) {x : E' → ℝ} :
    IsShearCoordinates T' (h ∘ π) dev x ↔ IsShearCoordinates T π dev (x ∘ b) := by
  have hJ (f : F) (J : idealTriangle → X) : IsFaceLift T π f J ↔ IsFaceLift T' (h ∘ π) (a f) J :=
    and_congr_right' (forall_congr' fun y => by rw [hf]; exact h.injective.eq_iff.symm)
  have hb (e : E) : T.IsBoundaryEdge e ↔ T'.IsBoundaryEdge (b e) := by
    refine (a.prodCongr (Equiv.refl _)).existsUnique_congr fun p => ?_
    change _ ↔ T'.side (a p.1) p.2 = b e
    rw [hs, b.injective.eq_iff]
  refine and_congr (and_congr_right' (and_congr (IsCoveringMap.homeomorph_comp_iff h)
    (h.toEquiv.comp_surjective π))) (and_congr_right' (and_congr
      (b.forall_congr fun _ => Iff.rfl).symm
      (and_congr (b.forall_congr fun e => imp_congr (hb e) Iff.rfl).symm (and_congr
        (a.forall_congr fun f => forall_congr' fun J => imp_congr (hJ f J) Iff.rfl).symm ?_))))
  refine (a.forall_congr fun f => a.forall_congr fun f' => forall₂_congr fun k k' =>
    imp_congr ?_ (imp_congr ?_ (forall₂_congr fun J J' => imp_congr (hJ f J) (imp_congr (hJ f' J')
      (imp_congr ?_ ?_))))).symm
  · rw [ne_eq, ne_eq, Prod.mk.injEq, Prod.mk.injEq, a.injective.eq_iff]
  · rw [hs, hs, b.injective.eq_iff]
  · simp only [hf, h.injective.eq_iff]
  · rw [hs]
    rfl

/-- The shear parameters along the restriction of a triangulation to the whole surface are those
along the triangulation. -/
theorem isShearCoordinates_restrictClopen_univ (hπ : ∀ a, π a ∈ (univ : Set S)) {x : E → ℝ} :
    IsShearCoordinates (T.restrictClopen isClopen_univ) (codRestrict π univ hπ) dev (fun e => x e) ↔
      IsShearCoordinates T π dev x :=
  isShearCoordinates_congr (Homeomorph.Set.univ S).symm
    (Equiv.subtypeUnivEquiv fun _ => subset_univ _).symm
    (Equiv.subtypeUnivEquiv fun _ => subset_univ _).symm (fun _ _ => rfl) fun _ _ => rfl

/-- The shear parameters along the restriction of a triangulation of two disjoint surfaces to the
first one are those along its triangulation. -/
theorem isShearCoordinates_restrictClopen_inl {S' F' E' : Type*} [TopologicalSpace S']
    {T' : IdealTriangulation S' F' E'} (hπ : ∀ a, Sum.inl (π a) ∈ range (Sum.inl : S → S ⊕ S'))
    {x : E ⊕ E' → ℝ} :
    IsShearCoordinates ((T.sum T').restrictClopen isClopen_range_inl)
        (codRestrict (Sum.inl ∘ π) _ hπ) dev (fun e => x e) ↔
      IsShearCoordinates T π dev (x ∘ Sum.inl) := by
  let h : S ≃ₜ range (Sum.inl : S → S ⊕ S') := IsEmbedding.inl.toHomeomorph
  have hR : (T.sum T').IsRestriction (range Sum.inl) (T.congr h) Sum.inl Sum.inl :=
    ⟨Sum.inl_injective, Sum.inl_injective, fun _ _ => rfl, fun _ _ => rfl⟩
  let a : F ≃ {f // (T.sum T').faceSet f ⊆ range (Sum.inl : S → S ⊕ S')} :=
    .ofBijective (fun f => ⟨Sum.inl f, hR.faceSet_subset f⟩)
      ⟨fun _ _ h => Sum.inl_injective (congrArg Subtype.val h),
        fun f => (hR.exists_face_eq f.2).imp fun _ => Subtype.ext⟩
  let b : E ≃ {e // (T.sum T').edgeSet e ⊆ range (Sum.inl : S → S ⊕ S')} :=
    .ofBijective (fun e => ⟨Sum.inl e, hR.edgeSet_subset e⟩)
      ⟨fun _ _ h => Sum.inl_injective (congrArg Subtype.val h),
        fun e => (hR.exists_edge_eq isClopen_range_inl e.2).imp fun _ => Subtype.ext⟩
  exact isShearCoordinates_congr h a b (fun _ _ => rfl) fun _ _ => rfl

/-- A developing map of a surface, on a covering space of a part of it, is one of this part. -/
theorem isDevelopment_codRestrict {U : Set S} (hπ : ∀ a, π a ∈ U) (h : IsDevelopment π dev)
    (hU : IsCoveringMap (codRestrict π U hπ)) : IsDevelopment (codRestrict π U hπ) dev := by
  refine ⟨hU, h.2.1, h.2.2.1, fun a b hab => ?_⟩
  obtain ⟨φ, g, h₁, h₂, h₃⟩ := h.2.2.2 a b (congrArg Subtype.val hab)
  exact ⟨φ, g, h₁, fun c => Subtype.ext (h₂ c), h₃⟩

/-- A developing map of an open and closed part of a space is one of the space. -/
theorem isDevelopment_comp {S' : Type*} [TopologicalSpace S'] {j : S → S'} (hj : IsOpenEmbedding j)
    (hj' : IsClosed (range j)) (h : IsDevelopment π dev) : IsDevelopment (j ∘ π) dev := by
  refine ⟨fun s => ?_, h.2.1, h.2.2.1, fun a b hab => ?_⟩
  · by_cases hs : s ∈ range j
    · exact (IsEvenlyCovered.subtypeVal_comp _ hj.isOpen_range
        (h.1.homeomorph_comp hj.toIsEmbedding.toHomeomorph ⟨s, hs⟩)).to_isEvenlyCovered_preimage
    · exact (IsEvenlyCovered.of_preimage_eq_empty Empty (hj'.isOpen_compl.mem_nhds hs)
        (eq_empty_of_forall_notMem fun a ha => ha ⟨π a, rfl⟩)).to_isEvenlyCovered_preimage
  · obtain ⟨φ, g, h₁, h₂, h₃⟩ := h.2.2.2 a b (hj.injective hab)
    exact ⟨φ, g, h₁, fun c => congrArg j (h₂ c), h₃⟩

/-- The canonical lift of the holonomy along a closed curve of an open and closed part of a space is
one along this curve in the space. -/
theorem isHolonomyLift_comp {S' : Type*} [TopologicalSpace S'] {j : S → S'} (hj : IsOpenEmbedding j)
    (hj' : IsClosed (range j)) {γ : ℝ → S} {M : SL(2, ℝ)} (h : IsHolonomyLift π dev γ M) :
    IsHolonomyLift (j ∘ π) dev (j ∘ γ) M := by
  obtain ⟨hd, hp, κ, hκ, hκγ, hM⟩ := h
  exact ⟨isDevelopment_comp hj hj' hd, fun t => congrArg j (hp t), κ, hκ,
    fun t => congrArg j (hκγ t), hM⟩

/-- A closed curve in an open and closed part of a triangulated surface has in this part the cut
structure that it has in the surface. -/
theorem isCutStructure_restrictClopen {U : Set S} (hU : IsClopen U) {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ}
    {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} (h : T.IsCutStructure γ m t f a b y)
    (hγ : ∀ s, γ s ∈ U) :
    ∃ hf : ∀ j, T.faceSet (f j) ⊆ U, (T.restrictClopen hU).IsCutStructure (codRestrict γ U hγ) m t
      (fun j => ⟨f j, hf j⟩) a b y := by
  have hf (j : ℤ) : T.faceSet (f j) ⊆ U := by
    obtain ⟨hy, he⟩ := h.lift j (t j) ⟨le_rfl, h.strictMono.monotone (by lia)⟩
    exact T.faceSet_subset_of_mem hU ⟨_, he⟩ (hγ _)
  have hE (e : {e : E // T.edgeSet e ⊆ U}) (s : U) :
      s ∈ (T.restrictClopen hU).edgeSet e ↔ (s : S) ∈ T.edgeSet e :=
    (T.isRestriction_restrictClopen hU).mem_edgeSet_iff s e
  exact ⟨hf, { h with
    f_add := fun j => Subtype.ext (h.f_add j)
    mem_edgeSet_iff := fun s => by
      rw [← h.mem_edgeSet_iff]
      exact ⟨fun ⟨e, he⟩ => ⟨e, (hE e _).1 he⟩,
        fun ⟨e, he⟩ => ⟨⟨e, T.edgeSet_subset_of_mem hU he (hγ s)⟩, (hE _ _).2 he⟩⟩
    lift := fun j s hs => (h.lift j s hs).imp fun _ => Subtype.ext
    side_eq := fun j => Subtype.ext (h.side_eq j)
    side_ne := fun j hj => h.side_ne j (Prod.ext (congrArg (fun p => p.1.1) hj)
      (congrArg (fun p => p.2) hj)) }⟩

end FurtherNotions.ClassicalTrace
