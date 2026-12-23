/-
The morphisms of the modular groupoid: the notion used in the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Smoothing
import Canon.Lemmas.Surface.IdealRealization.EulerCharacteristic
import Canon.Other.Proofs.Manifold.Surface.ModularGroupoid
import Canon.Published2.ModularGroupoid.Morphism

/-!
# The morphisms of the modular groupoid

For a marked surface the proofs take pairs of smooth ideal triangulations up to isotopy and up to
the orientation preserving diffeomorphisms that preserve the marked points
(`Canon.ModularMorphism`).  The official notion (`Published2.ModularGroupoid.Morphism`) takes pairs
of ideal triangulations of the punctured surface by glued triangles, up to isotopy and up to a group
of homeomorphisms.  They agree when this group consists of the restrictions of those
diffeomorphisms.

## Main definitions

* `Published2.Links.ModularGroupoid.automorphisms`: the group.

## Main results

* `Published2.Links.ModularGroupoid.isImage_iff`: images of triangulations agree.
* `Published2.Links.ModularGroupoid.graphPairSetoid_iff`: equivalent pairs agree.
* `Published2.Links.ModularGroupoid.morphismEquiv`: the morphisms correspond.
-/

open Set

noncomputable section

namespace Published2.Links.ModularGroupoid

open IdealTriangulation (toOfficial image_edgeSet_toOfficial)

variable {M : Canon.MarkedSurface}

/-- An automorphism of a marked surface, restricted to the complement of the marked points. -/
def restrict (f : M.Iso M) : M.punctured ≃ₜ M.punctured :=
  f.toDiffeomorph.toHomeomorph.subtype fun x => not_congr <| by
    show x ∈ (M.marked : Set M.carrier) ↔ f.toDiffeomorph x ∈ (M.marked : Set M.carrier)
    conv_rhs => rw [← f.image_marked]
    exact (f.toDiffeomorph.injective.mem_set_image).symm

/-- The group of the homeomorphisms of the punctured surface that are restrictions of automorphisms
of the marked surface. -/
def automorphisms (M : Canon.MarkedSurface) : Subgroup (M.punctured ≃ₜ M.punctured) where
  carrier := range restrict
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨g.trans f, Homeomorph.ext fun x => rfl⟩
  one_mem' := ⟨.refl M, Homeomorph.ext fun x => rfl⟩
  inv_mem' := by
    rintro _ ⟨f, rfl⟩
    exact ⟨f.symm, Homeomorph.ext fun x => rfl⟩

/-- The isotopies of the surface relative to the marked points, after an automorphism. -/
theorem isotopicB_restrict_iff (f : M.Iso M) {g : M.punctured ≃ₜ M.punctured} :
    (restrict f).IsotopicB g ↔ ∃ φ : M.carrier ≃ₜ M.carrier,
      Canon.MarkedSurface.IsIsotopicToId φ ∧ ∀ x : M.punctured, φ (f.toDiffeomorph x) = g x := by
  have h1 : (restrict f).IsotopicB g ↔ (Homeomorph.refl M.punctured).IsotopicB
      ((restrict f).symm.trans g) := by
    constructor
    · intro h
      have := (Homeomorph.IsotopicB.refl (restrict f).symm).trans_homeomorph h
      rwa [Homeomorph.symm_trans_self] at this
    · intro h
      have := (Homeomorph.IsotopicB.refl (restrict f)).trans_homeomorph h
      have h1 : (restrict f).trans ((restrict f).symm.trans g) = g :=
        Homeomorph.ext fun x => congrArg g ((restrict f).symm_apply_apply x)
      rwa [h1] at this
  rw [h1, SharedLemmasB.TriangulationIsotopy.isotopicB_refl_iff]
  refine exists_congr fun φ => and_congr_right fun _ => ⟨fun h x => ?_, fun h x => ?_⟩
  · have := h (restrict f x)
    rwa [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at this
  · have := h ((restrict f).symm x)
    rwa [show f.toDiffeomorph ((restrict f).symm x : M.punctured) = (x : M.carrier) from
      congrArg Subtype.val ((restrict f).apply_symm_apply x)] at this

/-- **Images of triangulations.**  For every automorphism `f` of a marked surface and all ideal
triangulations `T` and `U`, the mapping class of `f` carries `T` to `U` in the sense of the proofs
if and only if they have equally many edges and the mapping class of the restriction of `f` carries
the triangulation of the punctured surface with the edges of `T` to the one with the edges of `U`.
-/
theorem isImage_iff (f : M.Iso M) (T U : Canon.IdealTriangulation M) :
    Canon.IdealTriangulation.IsImage f T U ↔ ∃ h : T.numEdges = U.numEdges,
      Published2.ModularGroupoid.IsImage (restrict f) (toOfficial T)
        ((toOfficial U).relabel (finCongr h.symm)) := by
  have key : ∀ (h : T.numEdges = U.numEdges) (φ : M.carrier ≃ₜ M.carrier)
      (g : M.punctured ≃ₜ M.punctured), (∀ x : M.punctured, φ (f.toDiffeomorph x) = g x) → ∀ i,
      (φ '' (f.toDiffeomorph '' (T.edge i).inner) = (U.edge (Fin.cast h i)).inner ↔
        g '' (toOfficial T).edgeSet i = ((toOfficial U).relabel (finCongr h.symm)).edgeSet i) := by
    intro h φ g hg i
    have h1 : ((toOfficial U).relabel (finCongr h.symm)).edgeSet i =
        (toOfficial U).edgeSet (Fin.cast h i) :=
      (toOfficial U).relabel_edgeSet (finCongr h.symm) (Fin.cast h i)
    rw [h1, ← Subtype.val_injective.image_injective.eq_iff, image_edgeSet_toOfficial,
      ← image_edgeSet_toOfficial T, image_image, image_image, image_image]
    simp only [hg]
  constructor
  · rintro ⟨h, φ, hφ, he⟩
    obtain ⟨g, hg⟩ := SharedLemmasB.TriangulationIsotopy.exists_restrict hφ
    have hg' : ∀ x : M.punctured, φ (f.toDiffeomorph x) = ((restrict f).trans g x) :=
      fun x => hg (restrict f x)
    exact ⟨h, (restrict f).trans g, (isotopicB_restrict_iff f).2 ⟨φ, hφ, hg'⟩,
      fun i => (key h φ _ hg' i).1 (he i)⟩
  · rintro ⟨h, g, hg, he⟩
    obtain ⟨φ, hφ, hg'⟩ := (isotopicB_restrict_iff f).1 hg
    exact ⟨h, φ, hφ, fun i => (key h φ _ hg' i).2 (he i)⟩

/-! ### The morphisms -/

variable (T₀ : Canon.IdealTriangulation M)

/-- All triangulations of a marked surface have the same number of faces. -/
theorem numFaces_eq (T : Canon.IdealTriangulation M) : T.numFaces = T₀.numFaces := by
  simpa using (toOfficial T).card_faces_eq_card_faces (toOfficial T₀)

/-- All triangulations of a marked surface have the same number of edges. -/
theorem numEdges_eq (T : Canon.IdealTriangulation M) : T.numEdges = T₀.numEdges := by
  simpa using (toOfficial T).card_edges_eq_card_edges (toOfficial T₀)

/-- The triangulation of the punctured surface with the same edges, with faces and edges numbered up
to the numbers of faces and of edges of a fixed triangulation. -/
def official (T : Canon.IdealTriangulation M) :
    Surface.IdealTriangulation M.punctured (Fin T₀.numFaces) (Fin T₀.numEdges) :=
  numFaces_eq T₀ T ▸ numEdges_eq T₀ T ▸ toOfficial T

/-- Its edges. -/
theorem edgeSet_official (T : Canon.IdealTriangulation M) (i : Fin T.numEdges) :
    (official T₀ T).edgeSet (Fin.cast (numEdges_eq T₀ T) i) = (toOfficial T).edgeSet i := by
  have key : ∀ {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
      (T : Surface.IdealTriangulation M.punctured (Fin m) (Fin n)) (i : Fin n),
      (hm ▸ hn ▸ T : Surface.IdealTriangulation M.punctured (Fin m') (Fin n')).edgeSet
        (Fin.cast hn i) = T.edgeSet i := by
    rintro m n _ _ rfl rfl T i
    rfl
  exact key _ _ _ _

/-- Images of triangulations, with the fixed numbering. -/
theorem isImage_official_iff (f : M.Iso M) (T U : Canon.IdealTriangulation M) :
    Canon.IdealTriangulation.IsImage f T U ↔
      Published2.ModularGroupoid.IsImage (restrict f) (official T₀ T) (official T₀ U) := by
  have h : T.numEdges = U.numEdges := (numEdges_eq T₀ T).trans (numEdges_eq T₀ U).symm
  rw [isImage_iff, exists_prop_of_true h]
  refine exists_congr fun g => and_congr_right fun _ => ?_
  have h1 : ∀ i, ((toOfficial U).relabel (finCongr h.symm)).edgeSet i =
      (official T₀ U).edgeSet (Fin.cast (numEdges_eq T₀ T) i) := fun i => by
    rw [← Fin.cast_cast h (numEdges_eq T₀ U), edgeSet_official]
    exact (toOfficial U).relabel_edgeSet (finCongr h.symm) (Fin.cast h i)
  simp only [h1, ← edgeSet_official T₀ T]
  exact (finCongr (numEdges_eq T₀ T)).forall_congr_right (q := fun i =>
    g '' (official T₀ T).edgeSet i = (official T₀ U).edgeSet i)

/-- Up to isotopy, every triangulation of the punctured surface with these numbers of faces and
edges comes from the marked surface. -/
theorem exists_isImage_official
    (T : Surface.IdealTriangulation M.punctured (Fin T₀.numFaces) (Fin T₀.numEdges)) :
    ∃ U : Canon.IdealTriangulation M,
      Published2.ModularGroupoid.IsImage 1 T (official T₀ U) := by
  obtain ⟨U, hm, g, hg, h⟩ := IdealTriangulation.exists_isIsotopic_toOfficial T (Equiv.refl _)
  refine ⟨U, g, hg, fun e => (h e).trans ?_⟩
  exact (edgeSet_official T₀ U (Fin.cast hm e)).symm

/-- **Equivalent pairs.**  Two pairs of ideal triangulations of a marked surface are equivalent in
the sense of the proofs if and only if the pairs of triangulations of the punctured surface with the
same edges are equivalent under the restrictions of the automorphisms of the marked surface. -/
theorem graphPairSetoid_iff (P Q : Canon.IdealTriangulation M × Canon.IdealTriangulation M) :
    Canon.graphPairSetoid M P Q ↔
      Published2.ModularGroupoid.pairSetoid (automorphisms M) (Fin T₀.numFaces) (Fin T₀.numEdges)
        (P.map (official T₀) (official T₀)) (Q.map (official T₀) (official T₀)) := by
  constructor
  · rintro ⟨f, h1, h2⟩
    exact ⟨restrict f, mem_range_self f, (isImage_official_iff T₀ f _ _).1 h1,
      (isImage_official_iff T₀ f _ _).1 h2⟩
  · rintro ⟨_, ⟨f, rfl⟩, h1, h2⟩
    exact ⟨f, (isImage_official_iff T₀ f _ _).2 h1, (isImage_official_iff T₀ f _ _).2 h2⟩

/-- **The morphisms.**  For every marked surface with an ideal triangulation, the morphisms of the
modular groupoid in the sense of the proofs correspond to the official morphisms for the punctured
surface and the group of the restrictions of automorphisms: the class of a pair goes to the class of
the pair of triangulations with the same edges.  The numbers of faces and edges are those of any
triangulation. -/
def morphismEquiv : Canon.ModularMorphism M ≃
    Published2.ModularGroupoid.Morphism (automorphisms M) (Fin T₀.numFaces) (Fin T₀.numEdges) :=
  Equiv.ofBijective
    (Quotient.map (Prod.map (official T₀) (official T₀)) fun P Q => (graphPairSetoid_iff T₀ P Q).1)
    ⟨fun p q => by
      induction p using Quotient.inductionOn with | _ P
      induction q using Quotient.inductionOn with | _ Q
      exact fun h => Quotient.sound ((graphPairSetoid_iff T₀ P Q).2 (Quotient.exact h)),
    fun q => by
      induction q using Quotient.inductionOn with | _ Q
      obtain ⟨U, hU⟩ := exists_isImage_official T₀ Q.1
      obtain ⟨V, hV⟩ := exists_isImage_official T₀ Q.2
      exact ⟨Quotient.mk _ (U, V), Quotient.sound
        ((Published2.ModularGroupoid.pairSetoid _ _ _).symm
          ⟨1, (automorphisms M).one_mem, hU, hV⟩)⟩⟩

/-- For a marked surface without ideal triangulations there are no morphisms of either kind. -/
theorem isEmpty_morphism [h : IsEmpty (Canon.IdealTriangulation M)]
    (G : Subgroup (M.punctured ≃ₜ M.punctured)) (F E : Type*) :
    IsEmpty (Canon.ModularMorphism M) ∧ IsEmpty (Published2.ModularGroupoid.Morphism G F E) := by
  constructor <;> refine ⟨fun p => ?_⟩ <;> induction p using Quotient.inductionOn with | _ P
  · exact h.elim P.1
  · have := P.1.finite_edges
    have := Fintype.ofFinite E
    exact h.elim (IdealTriangulation.exists_isIsotopic_toOfficial P.1 (Fintype.equivFin E)).choose

end Published2.Links.ModularGroupoid
