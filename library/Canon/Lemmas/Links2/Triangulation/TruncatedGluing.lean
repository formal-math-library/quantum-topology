/-
How the space glued from truncated tetrahedra lies in the complex glued from whole ones.
-/
import Canon.Published2.Triangulation.TruncatedGluing

/-!
# Truncated tetrahedra inside whole ones

The inclusions of the truncated tetrahedra into the whole ones induce an injective continuous map
from the space glued from the former into the complex glued from the latter. It carries the
corners that are not truncated to the vertices that are not ideal.
-/

open Set

namespace Published2.Triangulation

variable (G : TruncatedTetrahedralGluing)

/-- Points of truncated tetrahedra that a face pairing matches give one point of the glued
space. -/
theorem GluedSpace.mk_eq_mk {p q : G.Pieces} (h : G.rel p q) : mk G p = mk G q :=
  Quot.sound h

/-- A map on the glued space is continuous if it is continuous on the truncated tetrahedra. -/
theorem GluedSpace.isQuotientMap_mk : Topology.IsQuotientMap (mk G) :=
  isQuotientMap_quot_mk

/-- Every point of the glued space comes from one of the truncated tetrahedra. -/
theorem GluedSpace.mk_surjective : Function.Surjective (mk G) :=
  Quot.mk_surjective

/-- A truncated tetrahedron lies in the whole one. -/
def wholePoint (p : G.Pieces) : Σ _ : G.ι, stdSimplex ℝ (Fin 4) :=
  ⟨p.1, p.2.1, p.2.2.1⟩

/-- The inclusions of the truncated tetrahedra respect the gluings. -/
theorem glued_wholePoint {p q : G.Pieces} (h : G.rel p q) :
    G.toTetrahedralGluing.Glued (wholePoint G p) (wholePoint G q) :=
  h

/-- The map from the space glued from truncated tetrahedra to the complex glued from whole ones. -/
def toComplex : GluedSpace G → G.toTetrahedralGluing.space :=
  Quot.map (wholePoint G) fun _ _ => glued_wholePoint G

theorem toComplex_mk (p : G.Pieces) :
    toComplex G (GluedSpace.mk G p) = Quot.mk _ (wholePoint G p) :=
  rfl

theorem continuous_toComplex : Continuous (toComplex G) :=
  (GluedSpace.isQuotientMap_mk G).continuous_iff.2 <| continuous_quot_mk.comp <|
    continuous_sigma fun _ => continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)

/-- A point of a tetrahedron survives the truncation. -/
def Survives (x : Σ _ : G.ι, stdSimplex ℝ (Fin 4)) : Prop :=
  ∀ k, G.truncated x.1 k → (x.2 : Fin 4 → ℝ) k ≤ 2 / 3

variable {G}

/-- Glued points survive the truncation together. -/
theorem survives_iff_of_glued {x y : Σ _ : G.ι, stdSimplex ℝ (Fin 4)}
    (h : G.toTetrahedralGluing.Glued x y) : Survives G x ↔ Survives G y := by
  obtain ⟨t, x⟩ := x
  obtain ⟨t', y⟩ := y
  obtain ⟨a, ha, rfl, hxy⟩ := h
  have key (k : Fin 4) (hk : k ≠ a) := G.truncated_glue (t, a) k hk
  constructor
  · intro hx k hk
    obtain ⟨k, rfl⟩ := (G.toTetrahedralGluing.vertexMap (t, a)).surjective k
    by_cases h : k = a
    · subst h
      exact (hxy k).le.trans (ha.le.trans (by norm_num))
    · exact (hxy k).le.trans (hx k ((key k h).2 hk))
  · intro hy k hk
    by_cases h : k = a
    · subst h
      exact ha.le.trans (by norm_num)
    · exact (hxy k).ge.trans (hy _ ((key k h).1 hk))

open Classical in
/-- The map from the space glued from truncated tetrahedra to the whole complex is injective. -/
theorem toComplex_injective : Function.Injective (toComplex G) := by
  let F (x : Σ _ : G.ι, stdSimplex ℝ (Fin 4)) : Option (GluedSpace G) :=
    if h : Survives G x then some (GluedSpace.mk G ⟨x.1, x.2.1, x.2.2, h⟩) else none
  have hF : ∀ x y, G.toTetrahedralGluing.Glued x y → F x = F y := by
    intro x y h
    by_cases hx : Survives G x
    · have hy := (survives_iff_of_glued h).1 hx
      simp only [F, dif_pos hx, dif_pos hy]
      exact congrArg some (GluedSpace.mk_eq_mk G h)
    · have hy := fun hy => hx ((survives_iff_of_glued h).2 hy)
      simp only [F, dif_neg hx, dif_neg hy]
  have hmk (p : G.Pieces) : F (wholePoint G p) = some (GluedSpace.mk G p) := dif_pos p.2.2.2
  intro v w h
  obtain ⟨p, rfl⟩ := GluedSpace.mk_surjective G v
  obtain ⟨q, rfl⟩ := GluedSpace.mk_surjective G w
  have := congrArg (Quot.lift F hF) h
  exact Option.some.inj ((hmk p).symm.trans (this.trans (hmk q)))

/-- A point of the glued space lies on a truncation triangle in every tetrahedron that contains it
or in none. -/
theorem mk_mem_truncationTriangles_iff {p : G.Pieces} :
    GluedSpace.mk G p ∈ truncationTriangles G ↔ p ∈ G.truncationTriangles := by
  have hrel : ∀ p q, G.rel p q → (p ∈ G.truncationTriangles) = (q ∈ G.truncationTriangles) := by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨a, ha, rfl, hxy⟩
    refine propext ⟨fun ⟨k, hk, hx⟩ => ?_, fun ⟨k, hk, hy⟩ => ?_⟩
    · have h : k ≠ a := fun h => by
        subst h
        exact absurd (ha.symm.trans hx) (by norm_num)
      exact ⟨_, (G.truncated_glue (t, a) k h).1 hk, (hxy k).trans hx⟩
    · obtain ⟨k, rfl⟩ := (G.toTetrahedralGluing.vertexMap (t, a)).surjective k
      have hx := (hxy k).symm.trans hy
      have h : k ≠ a := fun h => by
        subst h
        exact absurd (ha.symm.trans hx) (by norm_num)
      exact ⟨k, (G.truncated_glue (t, a) k h).2 hk, hx⟩
  refine ⟨fun ⟨q, hq, e⟩ => ?_, fun h => ⟨p, h, rfl⟩⟩
  exact (iff_of_eq (congrArg (Quot.lift (· ∈ G.truncationTriangles) hrel) e)).1 hq

/-- The points of the complex that come from the truncated tetrahedra are those that survive the
truncation in one tetrahedron that contains them, and hence in all. -/
theorem mk_mem_range_toComplex_iff {x : Σ _ : G.ι, stdSimplex ℝ (Fin 4)} :
    Quot.mk _ x ∈ range (toComplex G) ↔ Survives G x := by
  refine ⟨fun ⟨v, h⟩ => ?_, fun h => ⟨GluedSpace.mk G ⟨x.1, x.2.1, x.2.2, h⟩, rfl⟩⟩
  obtain ⟨p, rfl⟩ := GluedSpace.mk_surjective G v
  exact (iff_of_eq (congrArg (Quot.lift (Survives G) fun x y h =>
    propext (survives_iff_of_glued h)) h)).1 p.2.2.2

/-- A corner of a tetrahedron survives the truncation exactly when it is not truncated. -/
theorem vertex_mem_range_toComplex_iff {t : G.ι} {a : Fin 4} :
    G.toTetrahedralGluing.vertex t a ∈ range (toComplex G) ↔ ¬G.truncated t a := by
  refine mk_mem_range_toComplex_iff.trans ⟨fun h ha => ?_, fun ha k hk => ?_⟩
  · have := h a ha
    simp only [Pi.single_eq_same] at this
    norm_num at this
  · change (Pi.single a 1 : Fin 4 → ℝ) k ≤ 2 / 3
    rw [Pi.single_eq_of_ne (by rintro rfl; exact ha hk)]
    norm_num

/-- The vertex that a corner of a tetrahedron gives is ideal exactly when this corner is
truncated. -/
theorem isIdealVertex_vertex {t : G.ι} {a : Fin 4} :
    IsIdealVertex G (G.toTetrahedralGluing.vertex t a) ↔ G.truncated t a := by
  refine ⟨fun ⟨_, _, h, e⟩ => ?_, fun h => ⟨t, a, h, rfl⟩⟩
  by_contra ha
  exact vertex_mem_range_toComplex_iff.1 (e ▸ vertex_mem_range_toComplex_iff.2 ha) h

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (T : PartiallyIdealTriangulation M)

/-- The homeomorphism of a partially ideal triangulation from its glued space onto the manifold. -/
def gluedHomeo : GluedSpace T.gluing ≃ₜ M :=
  T.homeo

theorem gluedHomeo_mk (p : T.gluing.Pieces) :
    gluedHomeo T (GluedSpace.mk T.gluing p) = T.pieceMap p :=
  rfl

end

end Published2.Triangulation
