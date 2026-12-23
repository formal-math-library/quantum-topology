/-
Diffeomorphisms act on the transitive systems of the complexes of families of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.CircleSystem

/-!
# Diffeomorphisms and transitive systems

Let a diffeomorphism of the surface of a diagram, which preserves the orientation and the
basepoints, carry the families of circles of one transitive system to those of another one.  Then
the relabelling of the generators commutes with the identifications of the two systems.  So the
diffeomorphism gives an isomorphism of the complex of every vertex of the first system with that of
every vertex of the second one.

## Main definitions

* `FurtherProofs.FloerNaturality.SurfaceMotion`: the diffeomorphisms.
* `FurtherProofs.FloerNaturality.SurfaceMotion.Carries`: one system is carried to another one.
* `FurtherProofs.FloerNaturality.MovedPath`: a path for a vertex and for its image.
* `FurtherProofs.FloerNaturality.moveIso`: the isomorphisms.

## Main results

* `FurtherProofs.FloerNaturality.moveIso_source`: the generators are carried to their images.
* `FurtherProofs.FloerNaturality.vertexIso_moveIso`,
  `FurtherProofs.FloerNaturality.moveIso_vertexIso`: the isomorphisms are natural.
* `FurtherProofs.FloerNaturality.moveIso_trans`: the isomorphisms compose.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A diffeomorphism of the surface of `E` that preserves the orientation and the basepoints. -/
structure SurfaceMotion (E : PointedDiagram) where
  /-- The diffeomorphism. -/
  map : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface
  isOrientationPreservingOn : IsOrientationPreservingOn map univ
  comp_w : map ∘ E.w = E.w

namespace SurfaceMotion

variable {E : PointedDiagram} (X : SurfaceMotion E)

/-- The image of a family of circles. -/
abbrev family (c : CircleFamily E) : CircleFamily E := fun i => X.map ∘ c i

/-- A marked surface, marked by the diffeomorphism first. -/
abbrev marked (Y : MarkedSurface E.Surface) : MarkedSurface E.Surface :=
  markedThrough ⟨E.Surface, X.map, X.isOrientationPreservingOn⟩ Y

/-- The image of circles of a diagram. -/
theorem isDiagramFamily {c : CircleFamily E} (h : IsDiagramFamily E c) :
    IsDiagramFamily E (X.family c) where
  isSmoothEmbedding i := isSmoothEmbedding_comp_surfaceDiffeomorph X.map (h.isSmoothEmbedding i)
  disjoint i j hij := by
    simpa only [range_comp] using (disjoint_image_iff (f := ⇑X.map) X.map.injective).2
      (h.disjoint hij)
  w_notMem k hk := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hk
    obtain ⟨t, ht⟩ := hi
    exact h.w_notMem k (mem_iUnion.2 ⟨i, t, X.map.injective (ht.trans (congrFun X.comp_w k).symm)⟩)
  component p hp := by
    have := E.existsUnique_pushforward X.map h.component p hp
    rwa [X.comp_w] at this

/-- The images of two families that cross. -/
theorem crosses {a b : CircleFamily E} (ha : IsDiagramFamily E a) (hb : IsDiagramFamily E b)
    (hx : CurveFamily.Crosses a b) : CurveFamily.Crosses (X.family a) (X.family b) :=
  ((withCircles ha hb hx).pushforward X.map X.isOrientationPreservingOn).transverse

/-- Each marked surface is marked by the diffeomorphism first, in one way. -/
theorem bijective_marked : Bijective X.marked := by
  have hs := MOV.isOrientationPreservingOn_symm X.isOrientationPreservingOn
  let back : MarkedSurface E.Surface → MarkedSurface E.Surface :=
    markedThrough ⟨E.Surface, X.map.symm, hs⟩
  have key : ∀ (Y : MarkedSurface E.Surface) (μ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y.Carrier) (h),
      μ = Y.map → (⟨Y.Carrier, μ, h⟩ : MarkedSurface E.Surface) = Y := by
    rintro Y _ _ rfl
    rfl
  exact bijective_iff_has_inverse.2 ⟨back,
    fun Y => key Y _ _ (Diffeomorph.ext fun p => congrArg Y.map (X.map.apply_symm_apply p)),
    fun Y => key Y _ _ (Diffeomorph.ext fun p => congrArg Y.map (X.map.symm_apply_apply p))⟩

/-- One diffeomorphism after another. -/
def trans (X' : SurfaceMotion E) : SurfaceMotion E where
  map := X.map.trans X'.map
  isOrientationPreservingOn := (markedThrough ⟨E.Surface, X.map, X.isOrientationPreservingOn⟩
    ⟨E.Surface, X'.map, X'.isOrientationPreservingOn⟩).isOrientationPreservingOn
  comp_w := (congrArg (X'.map ∘ ·) X.comp_w).trans X'.comp_w

variable (m : Fin E.k) (S : TupleSystem E)
  (Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop)
  (a₀ b₀ : CircleFamily E) (S' : TupleSystem E)
  (Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop)
  (a₀' b₀' : CircleFamily E)

/-- The diffeomorphism carries the families related to `a₀` and `b₀`, their settings and their
tuples to those for `a₀'` and `b₀'`. -/
structure Carries : Prop where
  /-- The lower circles. -/
  lower : ∀ {a}, AreEquivalentFamilies (E.w m) a₀ a → AreEquivalentFamilies (E.w m) a₀' (X.family a)
  /-- The upper circles. -/
  upper : ∀ {b}, AreEquivalentFamilies (E.w m) b₀ b → AreEquivalentFamilies (E.w m) b₀' (X.family b)
  /-- The settings. -/
  setting : ∀ {N f} {c : Fin N → CircleFamily E} {T T'}, Q f c T T' →
    Q' f (fun i => X.family (c i)) T T'
  /-- The tuples of points. -/
  mem_iff : ∀ {a b}, IsDiagramFamily E a → IsDiagramFamily E b → CurveFamily.Crosses a b →
    AreEquivalentFamilies (E.w m) a₀ a → AreEquivalentFamilies (E.w m) b₀ b →
      ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b),
        symmetricHomeomorph X.map x ∈ S' (X.family a) (X.family b) ↔ x ∈ S a b

end SurfaceMotion

variable {E : PointedDiagram} {X : SurfaceMotion E} {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem E}
  {Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀' b₀' : CircleFamily E} [Fact (1 ≤ (3 : ℝ≥0∞))]

variable (hX : X.Carries m S Q a₀ b₀ S' Q' a₀' b₀') (v : CircleVertex m f S Q a₀ b₀)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hX in
/-- The images of the two families of a setting. -/
theorem SurfaceMotion.Carries.setting_pair {a b : CircleFamily E} (h : Q f ![a, b] {0} {1}) :
    Q' f ![X.family a, X.family b] {0} {1} := by
  have h := hX.setting h
  rwa [show (fun i => X.family (![a, b] i)) = ![X.family a, X.family b]
    from funext fun i => by fin_cases i <;> rfl] at h

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hX in
/-- The images of the three families of a setting. -/
theorem SurfaceMotion.Carries.setting_triple {a b c : CircleFamily E} {T T'}
    (h : Q f ![a, b, c] T T') : Q' f ![X.family a, X.family b, X.family c] T T' := by
  have h := hX.setting h
  rwa [show (fun i => X.family (![a, b, c] i)) = ![X.family a, X.family b, X.family c]
    from funext fun i => by fin_cases i <;> rfl] at h

/-- The generators of a vertex and those of its image. -/
def SurfaceMotion.Carries.equiv :
    {x : (withCircles v.isLower v.isUpper v.crosses).Generator | x.1 ∈ S v.lower v.upper} ≃
    {x : (withCircles (X.isDiagramFamily v.isLower) (X.isDiagramFamily v.isUpper)
      (X.crosses v.isLower v.isUpper v.crosses)).Generator |
        x.1 ∈ S' (X.family v.lower) (X.family v.upper)} :=
  (markedGenerator (withCircles v.isLower v.isUpper v.crosses)
    ⟨E.Surface, X.map, X.isOrientationPreservingOn⟩).subtypeEquiv fun x =>
      (hX.mem_iff v.isLower v.isUpper v.crosses v.related_lower v.related_upper x.1 x.2).symm

/-- A path over a marked surface for the images of the circles of the vertex `v`, and the same path
for these circles. -/
structure MovedPath (X : SurfaceMotion E) (S' : TupleSystem E)
    (v : CircleVertex m f S Q a₀ b₀) where
  /-- The marked surface. -/
  surface : MarkedSurface E.Surface
  /-- The path for the images. -/
  image : CirclePath S' (X.isDiagramFamily v.isLower) (X.isDiagramFamily v.isUpper)
    (X.crosses v.isLower v.isUpper v.crosses) surface
  /-- The path. -/
  path : CirclePath S v.isLower v.isUpper v.crosses (X.marked surface)
  path_eq : path.2.1 = image.2.1

namespace MovedPath

variable {v} (M : MovedPath X S' v)

/-- The vertex with this path. -/
abbrev source : CircleVertex m f S Q a₀ b₀ :=
  { v with surface := X.marked M.surface, path := M.path }

/-- The image vertex. -/
abbrev target : CircleVertex m f S' Q' a₀' b₀' where
  lower := X.family v.lower
  upper := X.family v.upper
  isLower := X.isDiagramFamily v.isLower
  isUpper := X.isDiagramFamily v.isUpper
  crosses := X.crosses v.isLower v.isUpper v.crosses
  related_lower := hX.lower v.related_lower
  related_upper := hX.upper v.related_upper
  isSetting := hX.setting_pair v.isSetting
  surface := M.surface
  path := M.image

/-- The morphism from the complex of the vertex to that of its image. -/
def hom : M.source.complex ⟶ (M.target hX).complex :=
  movedHom (S' := S') (e := hX.equiv v) X.isOrientationPreservingOn rfl X.comp_w m f (fun _ => rfl)
    M.path_eq

include hX in
variable (v) in
/-- There are paths over all marked surfaces. -/
theorem exists_surface_eq (Y : MarkedSurface E.Surface) :
    ∃ M : MovedPath X S' v, X.marked M.surface = Y := by
  obtain ⟨Y, rfl⟩ := X.bijective_marked.2 Y
  obtain ⟨r'⟩ : Nonempty (CirclePath S' (X.isDiagramFamily v.isLower) (X.isDiagramFamily v.isUpper)
    (X.crosses v.isLower v.isUpper v.crosses) Y) := nonempty_pathDatum _ _
  obtain ⟨r, hr⟩ := exists_circlePath_eq (S' := S') X.isOrientationPreservingOn rfl X.comp_w
    (e := hX.equiv v) (fun _ => rfl) r'
  exact ⟨⟨Y, r', r, hr⟩, rfl⟩

end MovedPath

section Naturality

variable (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀) (hQ' : IsSidedClass m S' Q')
  (hR' : HasReferences m Q' a₀' b₀')

/-- One identification after another. -/
theorem vertexIso_comp (v v' v'' : CircleVertex m f S Q a₀ b₀) :
    (vertexIso hQ hR v v').hom ≫ (vertexIso hQ hR v' v'').hom = (vertexIso hQ hR v v'').hom :=
  congrArg Iso.hom (vertexIso_trans hQ hR v v' v'')

/-- The identification of a vertex with itself. -/
theorem vertexIso_self (v : CircleVertex m f S Q a₀ b₀) : vertexIso hQ hR v v = Iso.refl _ := by
  have h := vertexIso_trans hQ hR v v v
  have := (Iso.symm_self_id_assoc (vertexIso hQ hR v v) (vertexIso hQ hR v v))
  rw [h] at this
  rw [← this, Iso.symm_self_id]

/-- The identification the other way round. -/
theorem vertexIso_inv (v v' : CircleVertex m f S Q a₀ b₀) :
    (vertexIso hQ hR v v').inv = (vertexIso hQ hR v' v).hom := by
  have h := vertexIso_comp hQ hR v v' v
  rw [vertexIso_self hQ hR v] at h
  exact (Category.comp_id _).symm.trans ((Iso.inv_comp_eq _).2 h.symm)

section Squares

omit [Fact (1 ≤ (3 : ℝ≥0∞))]

variable {C : Type*} [Category C] {A A' A'' B B' B'' V V' V'' : C}

/-- A product of morphisms, with other brackets. -/
private theorem assoc_three (a : A ⟶ B) (b : B ⟶ V) (c : V ⟶ A') (d : A' ⟶ B') :
    a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := by
  rw [Category.assoc, Category.assoc]

/-- One naturality square after another. -/
private theorem moved_comp {i : A ⟶ V} {g : V ⟶ V'} {j : V' ⟶ A'} {j' : A' ⟶ V'} (hj : j ≫ j' = 𝟙 _)
    {h : V' ⟶ V''} {l : V'' ⟶ A''} {x : A ⟶ B} {x' : A' ⟶ B'} {x'' : A'' ⟶ B''} {t : B ⟶ B'}
    {t' : B' ⟶ B''} (h₁ : i ≫ g ≫ j ≫ x' = x ≫ t) (h₂ : j' ≫ h ≫ l ≫ x'' = x' ≫ t') :
    i ≫ (g ≫ h) ≫ l ≫ x'' = x ≫ t ≫ t' := by
  rw [← reassoc_of% h₁, ← h₂, reassoc_of% hj, Category.assoc]

/-- A naturality square, run backwards. -/
private theorem moved_inv {i : A ⟶ V} {g : V ≅ V'} {j : V' ⟶ A'} {i' : V ⟶ A} {j' : A' ⟶ V'}
    (hi : i' ≫ i = 𝟙 _) (hj : j' ≫ j = 𝟙 _) {x : A ⟶ B} {x' : A' ⟶ B'} {t : B ⟶ B'} {t' : B' ⟶ B}
    (ht : t ≫ t' = 𝟙 _) (h : i ≫ g.hom ≫ j ≫ x' = x ≫ t) : j' ≫ g.inv ≫ i' ≫ x = x' ≫ t' := by
  have hx : x = i ≫ g.hom ≫ j ≫ x' ≫ t' := by
    rw [← Category.comp_id x, ← ht, ← reassoc_of% h]
  rw [hx, reassoc_of% hi, g.inv_hom_id_assoc, reassoc_of% hj]

/-- The composite of two maps that are read with other objects. -/
private theorem moved_trans {i : A ⟶ B} {x : B ⟶ B'} {j : B' ⟶ V} {j' : V ⟶ B'} {x' : B' ⟶ B''}
    {k : B'' ⟶ V'} (hj : j ≫ j' = 𝟙 _) {y : B ⟶ B''} (hy : x ≫ x' = y) :
    (i ≫ x ≫ j) ≫ j' ≫ x' ≫ k = i ≫ y ≫ k := by
  rw [← hy, Category.assoc, Category.assoc, Category.assoc, reassoc_of% hj]

end Squares

/-- The morphisms that the diffeomorphism carries to the identifications. -/
theorem isEdgeRelation_moved : IsEdgeRelation fun v v' : CircleVertex m f S Q a₀ b₀ =>
    fun g : v.complex ⟶ v'.complex => ∀ (M : MovedPath X S' v) (M' : MovedPath X S' v'),
      X.marked M.surface = v.surface → X.marked M'.surface = v'.surface →
        (vertexIso hQ hR M.source v).hom ≫ g ≫ (vertexIso hQ hR v' M'.source).hom ≫ M'.hom hX =
          M.hom hX ≫ (vertexIso hQ' hR' (M.target hX) (M'.target hX)).hom where
  upper := by
    rintro ⟨a, b, ha, hb, hx₀, ra, rb, hab, Y, r⟩ c hc hx hc₀ hs q h h' ⟨Y₁, r₁', r₁, e₁⟩
      ⟨Y₂, q₁', q₁, e₂⟩ hM hM'
    obtain rfl : X.marked Y₁ = Y := hM
    obtain rfl : Y₂ = Y₁ := X.bijective_marked.1 hM'
    let v : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hx₀, ra, rb, hab, X.marked Y₂, r⟩
    let w : CircleVertex m f S Q a₀ b₀ := ⟨a, c, ha, hc, hx, ra, hc₀, hs, X.marked Y₂, q⟩
    let M : MovedPath X S' v := ⟨Y₂, r₁', r₁, e₁⟩
    let M' : MovedPath X S' w := ⟨Y₂, q₁', q₁, e₂⟩
    have hs' := hX.setting_triple h'
    have h₁ := vertexIso_eq_pathIso hQ hR M.source r (hk := h.choose_spec.one)
      (hS := h.isDiscSetting (i := 0) (j := 1) (ha := ha) (hb := hb) (by simp) (by simp))
    have h₂ := vertexIso_eq_pathIso hQ hR w q₁ (hk := h.choose_spec.one)
      (hS := h.isDiscSetting (i := 0) (j := 2) (ha := ha) (hb := hc) (by simp) (by simp))
    have h₃ := (isEdgeRelation_vertexIso hQ' hR').upper (M.target hX)
      (hs := (M'.target hX).isSetting) (hc := X.isDiagramFamily hc)
      (hc₀ := hX.upper hc₀) q₁' (hQ'.isSided hs') hs'
    have key := upperHom_comp_movedHom X.isOrientationPreservingOn rfl X.comp_w
      (e' := hX.equiv w) (fun _ => rfl) e₂ h (hQ'.isSided hs') (e := hX.equiv v) (fun _ => rfl) e₁
    refine (congrArg₂ (fun s t => s ≫ upperHom h r q ≫ t ≫ M'.hom hX) h₁ h₂).trans
      (Eq.trans ?_ (key.trans (congrArg (M.hom hX ≫ ·) h₃.symm)))
    rw [← upperHom_comp_pathIso h r₁ q q₁, ← pathIso_comp_upperHom h r₁ r q]
    exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
  lower := by
    rintro ⟨a, b, ha, hb, hx₀, ra, rb, hab, Y, r⟩ c hc hx hc₀ hs q h h' ⟨Y₁, r₁', r₁, e₁⟩
      ⟨Y₂, q₁', q₁, e₂⟩ hM hM'
    obtain rfl : X.marked Y₁ = Y := hM
    obtain rfl : Y₂ = Y₁ := X.bijective_marked.1 hM'
    let v : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hx₀, ra, rb, hab, X.marked Y₂, r⟩
    let w : CircleVertex m f S Q a₀ b₀ := ⟨c, b, hc, hb, hx, hc₀, rb, hs, X.marked Y₂, q⟩
    let M : MovedPath X S' v := ⟨Y₂, r₁', r₁, e₁⟩
    let M' : MovedPath X S' w := ⟨Y₂, q₁', q₁, e₂⟩
    have hs' := hX.setting_triple h'
    have h₁ := vertexIso_eq_pathIso hQ hR M.source r (hk := h.choose_spec.one)
      (hS := h.isDiscSetting (i := 1) (j := 2) (ha := ha) (hb := hb) (by simp) (by simp))
    have h₂ := vertexIso_eq_pathIso hQ hR w q₁ (hk := h.choose_spec.one)
      (hS := h.isDiscSetting (i := 0) (j := 2) (ha := hc) (hb := hb) (by simp) (by simp))
    have h₃ := (isEdgeRelation_vertexIso hQ' hR').lower (M.target hX)
      (hs := (M'.target hX).isSetting) (hc := X.isDiagramFamily hc)
      (hc₀ := hX.lower hc₀) q₁' (hQ'.isSided hs') hs'
    have key := lowerHom_comp_movedHom X.isOrientationPreservingOn rfl X.comp_w
      (e' := hX.equiv w) (fun _ => rfl) e₂ h (hQ'.isSided hs') (e := hX.equiv v) (fun _ => rfl) e₁
    refine (congrArg₂ (fun s t => s ≫ lowerHom h r q ≫ t ≫ M'.hom hX) h₁ h₂).trans
      (Eq.trans ?_ (key.trans (congrArg (M.hom hX ≫ ·) h₃.symm)))
    rw [← lowerHom_comp_pathIso h r₁ q q₁, ← pathIso_comp_lowerHom h r₁ r q]
    exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
  transport := by
    rintro ⟨a, b, ha, hb, hx₀, ra, rb, hab, Y, r⟩ Z q hk hS hord h ⟨Y₁, r₁', r₁, e₁⟩
      ⟨Y₂, q₁', q₁, e₂⟩ hM hM'
    obtain rfl : X.marked Y₁ = Y := hM
    obtain rfl : X.marked Y₂ = Z := hM'
    let v : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hx₀, ra, rb, hab, X.marked Y₁, r⟩
    let w : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hx₀, ra, rb, hab, X.marked Y₂, q⟩
    let M : MovedPath X S' v := ⟨Y₁, r₁', r₁, e₁⟩
    let M' : MovedPath X S' w := ⟨Y₂, q₁', q₁, e₂⟩
    have hs' := hX.setting_pair h
    have H := (hQ'.isSided hs').isStrong (i := 0) (j := 1) (ha := X.isDiagramFamily ha)
      (hb := X.isDiagramFamily hb) (hx := X.crosses ha hb hx₀) (by simp) (by simp)
    have h₁ := (isEdgeRelation_vertexIso hQ hR).transport M.source r (hk := hk) (hS := hS)
      (hord := hord) h
    have h₂ := (isEdgeRelation_vertexIso hQ hR).transport w q₁ (hk := hk) (hS := hS)
      (hord := hord) h
    have h₃ := (isEdgeRelation_vertexIso hQ' hR').transport (M.target hX) q₁' (hk := hk)
      (hS := H.1) (hord := H.2) hs'
    have key := transport_comp_movedHom X.isOrientationPreservingOn rfl X.comp_w (m := m) (f := f)
      (e := hX.equiv v) (fun _ => rfl) e₁ e₂ (hk := hk) (hS := hS) (hord := hord) (hS' := H.1)
      (hord' := H.2)
    refine (congrArg₂ (fun s t => s ≫
      (transport (D := withCircles ha hb hx₀) m f hk hS hord r q).hom ≫ t ≫ M'.hom hX)
      h₁ h₂).trans (Eq.trans ?_ (key.trans (congrArg (M.hom hX ≫ ·) h₃.symm)))
    rw [← transport_trans (D := withCircles ha hb hx₀) m f hk hS hord r₁ r q₁,
      ← transport_trans (D := withCircles ha hb hx₀) m f hk hS hord r q q₁]
    exact assoc_three _ _ _ _
  comp {v v' v''} g h hg hh M M'' hM hM'' := by
    obtain ⟨M', hM'⟩ := MovedPath.exists_surface_eq hX (v := v') v'.surface
    have e : (vertexIso hQ hR v' M'.source).hom ≫ (vertexIso hQ hR M'.source v').hom = 𝟙 _ :=
      (vertexIso_comp hQ hR _ _ _).trans (congrArg Iso.hom (vertexIso_self hQ hR v'))
    rw [← vertexIso_comp hQ' hR' (M.target hX) (M'.target hX) (M''.target hX)]
    exact moved_comp e (hg M M' hM hM') (hh M' M'' hM' hM'')
  inv {v v'} g hg M M' hM hM' := by
    have h := hg M' M hM' hM
    have e : (vertexIso hQ hR v M'.source).hom ≫ (vertexIso hQ hR M'.source v).hom = 𝟙 _ :=
      (vertexIso_comp hQ hR _ _ _).trans (congrArg Iso.hom (vertexIso_self hQ hR v))
    have e' : (vertexIso hQ hR M.source v').hom ≫ (vertexIso hQ hR v' M.source).hom = 𝟙 _ :=
      (vertexIso_comp hQ hR _ _ _).trans (congrArg Iso.hom (vertexIso_self hQ hR M.source))
    have e'' : (vertexIso hQ' hR' (M'.target hX) (M.target hX)).hom ≫
        (vertexIso hQ' hR' (M.target hX) (M'.target hX)).hom = 𝟙 _ :=
      (vertexIso_comp hQ' hR' _ _ _).trans
        (congrArg Iso.hom (vertexIso_self hQ' hR' (M'.target hX)))
    exact moved_inv e e' e'' h

/-- **The identifications are natural.** -/
theorem vertexIso_comp_moved {v v' : CircleVertex m f S Q a₀ b₀} (M : MovedPath X S' v)
    (M' : MovedPath X S' v') :
    (vertexIso hQ hR M.source M'.source).hom ≫ M'.hom hX =
      M.hom hX ≫ (vertexIso hQ' hR' (M.target hX) (M'.target hX)).hom := by
  have h := (isEdgeRelation_moved hX hQ hR hQ' hR').vertexIso hQ hR M.source M'.source
    ⟨M.surface, M.image, M.path, M.path_eq⟩ ⟨M'.surface, M'.image, M'.path, M'.path_eq⟩ rfl rfl
  have e : ∀ v : CircleVertex m f S Q a₀ b₀, (vertexIso hQ hR v v).hom = 𝟙 _ := fun v =>
    congrArg Iso.hom (vertexIso_self hQ hR v)
  refine Eq.trans ?_ h
  refine Eq.trans ?_ (congrArg₂ (fun s t => s ≫ (vertexIso hQ hR M.source M'.source).hom ≫ t ≫
    M'.hom hX) (e M.source) (e M'.source)).symm
  exact (congrArg ((vertexIso hQ hR M.source M'.source).hom ≫ ·) (Category.id_comp _).symm).trans
    (Category.id_comp _).symm

/-- The isomorphism of the complex of the vertex with that of its image. -/
def MovedPath.iso (M : MovedPath X S' v) : M.source.complex ≅ (M.target hX).complex :=
  VariableComplex.isoOfBijective (isEquivariantChainMap_moved X.isOrientationPreservingOn rfl
    X.comp_w (e := hX.equiv v) (fun _ => rfl) M.path_eq) (bijective_relabel _)

/-- **The isomorphism of a diffeomorphism**, from the complex of a vertex of a system to that of a
vertex of the system to which the diffeomorphism carries it. -/
def moveIso (v : CircleVertex m f S Q a₀ b₀) (v' : CircleVertex m f S' Q' a₀' b₀') :
    v.complex ≅ v'.complex :=
  let M := (MovedPath.exists_surface_eq hX (v := v) v.surface).choose
  vertexIso hQ hR v M.source ≪≫ M.iso hX ≪≫ vertexIso hQ' hR' (M.target hX) v'

/-- **The isomorphism of a diffeomorphism** can be read with every vertex. -/
theorem moveIso_eq (v : CircleVertex m f S Q a₀ b₀) (v' : CircleVertex m f S' Q' a₀' b₀')
    {u : CircleVertex m f S Q a₀ b₀} (M : MovedPath X S' u) : moveIso hX hQ hR hQ' hR' v v' =
      vertexIso hQ hR v M.source ≪≫ M.iso hX ≪≫ vertexIso hQ' hR' (M.target hX) v' := by
  let M' := (MovedPath.exists_surface_eq hX (v := v) v.surface).choose
  have h := vertexIso_comp_moved hX hQ hR hQ' hR' M' M
  refine Iso.ext ?_
  change (vertexIso hQ hR v M'.source).hom ≫ M'.hom hX ≫ (vertexIso hQ' hR' (M'.target hX) v').hom =
    (vertexIso hQ hR v M.source).hom ≫ M.hom hX ≫ (vertexIso hQ' hR' (M.target hX) v').hom
  rw [← vertexIso_comp hQ hR v M'.source M.source, ← vertexIso_comp hQ' hR' (M'.target hX)
    (M.target hX) v', Category.assoc, ← reassoc_of% h]

/-- **The isomorphism of a diffeomorphism** carries the generators of a path to their images. -/
theorem moveIso_source (M : MovedPath X S' v) :
    moveIso hX hQ hR hQ' hR' M.source (M.target hX) = M.iso hX := by
  rw [moveIso_eq hX hQ hR hQ' hR' _ _ M, vertexIso_self, vertexIso_self]
  exact (Iso.refl_trans _).trans (Iso.trans_refl _)

/-- The isomorphisms are natural. -/
theorem vertexIso_moveIso (u v : CircleVertex m f S Q a₀ b₀) (v' : CircleVertex m f S' Q' a₀' b₀') :
    vertexIso hQ hR u v ≪≫ moveIso hX hQ hR hQ' hR' v v' = moveIso hX hQ hR hQ' hR' u v' := by
  obtain ⟨M, -⟩ := MovedPath.exists_surface_eq hX (v := v) v.surface
  rw [moveIso_eq hX hQ hR hQ' hR' v v' M, moveIso_eq hX hQ hR hQ' hR' u v' M, ← Iso.trans_assoc,
    vertexIso_trans]

/-- The isomorphisms are natural. -/
theorem moveIso_vertexIso (v : CircleVertex m f S Q a₀ b₀)
    (v' u' : CircleVertex m f S' Q' a₀' b₀') :
    moveIso hX hQ hR hQ' hR' v v' ≪≫ vertexIso hQ' hR' v' u' = moveIso hX hQ hR hQ' hR' v u' := by
  obtain ⟨M, -⟩ := MovedPath.exists_surface_eq hX (v := v) v.surface
  rw [moveIso_eq hX hQ hR hQ' hR' v v' M, moveIso_eq hX hQ hR hQ' hR' v u' M, Iso.trans_assoc,
    Iso.trans_assoc, vertexIso_trans]

end Naturality

section Product

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The image of a tuple of points on circles. -/
theorem symmetricHomeomorph_mem_torus (g : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface)
    {a : CircleFamily E} {x : SymmetricProductSpace E.Surface E.d} (hx : x ∈ torus (range ∘ a)) :
    symmetricHomeomorph g x ∈ torus (range ∘ fun i => g ∘ a i) := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact ⟨g ∘ p, fun k => (range_comp g (a k)).ge (mem_image_of_mem g (hp k)),
    (SymFamily.symmetricMap_mk g p).symm⟩

variable {X' : SurfaceMotion E} {S'' : TupleSystem E}
  {Q'' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀'' b₀'' : CircleFamily E} (hX' : X'.Carries m S' Q' a₀' b₀' S'' Q'' a₀'' b₀'')

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The image of a tuple of points under one diffeomorphism after another. -/
theorem SurfaceMotion.symmetricHomeomorph_trans (x : SymmetricProductSpace E.Surface E.d) :
    symmetricHomeomorph (X.trans X').map x =
      symmetricHomeomorph X'.map (symmetricHomeomorph X.map x) :=
  map_through ⟨E.Surface, X.map, X.isOrientationPreservingOn⟩
    ⟨E.Surface, X'.map, X'.isOrientationPreservingOn⟩ x

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hX hX' in
/-- One diffeomorphism after another carries the first system to the third. -/
theorem SurfaceMotion.Carries.trans : (X.trans X').Carries m S Q a₀ b₀ S'' Q'' a₀'' b₀'' where
  lower h := hX'.lower (hX.lower h)
  upper h := hX'.upper (hX.upper h)
  setting h := hX'.setting (hX.setting h)
  mem_iff {a b} h₁ h₂ h₃ ha hb x hx := by
    refine Iff.trans (iff_of_eq (congrArg (· ∈ S'' _ _) (symmetricHomeomorph_trans x))) ?_
    exact (hX'.mem_iff (X.isDiagramFamily h₁) (X.isDiagramFamily h₂) (X.crosses h₁ h₂ h₃)
      (hX.lower ha) (hX.upper hb) _ ⟨symmetricHomeomorph_mem_torus X.map hx.1,
        symmetricHomeomorph_mem_torus X.map hx.2⟩).trans (hX.mem_iff h₁ h₂ h₃ ha hb x hx)

/-- **The isomorphism of a product** is the composite. -/
theorem moveIso_trans (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
    (hQ' : IsSidedClass m S' Q') (hR' : HasReferences m Q' a₀' b₀') (hQ'' : IsSidedClass m S'' Q'')
    (hR'' : HasReferences m Q'' a₀'' b₀'') (v : CircleVertex m f S Q a₀ b₀)
    (v' : CircleVertex m f S' Q' a₀' b₀') (v'' : CircleVertex m f S'' Q'' a₀'' b₀'') :
    moveIso hX hQ hR hQ' hR' v v' ≪≫ moveIso hX' hQ' hR' hQ'' hR'' v' v'' =
      moveIso (hX.trans hX') hQ hR hQ'' hR'' v v'' := by
  obtain ⟨M₁, -⟩ := MovedPath.exists_surface_eq hX (v := v) v.surface
  obtain ⟨L, -⟩ := MovedPath.exists_surface_eq hX' (v := M₁.target hX) v.surface
  obtain ⟨r, hr⟩ := exists_circlePath_eq (S' := S') X.isOrientationPreservingOn rfl X.comp_w
    (e := hX.equiv v) (fun _ => rfl) L.path
  let M : MovedPath X S' v := ⟨X'.marked L.surface, L.path, r, hr⟩
  let K : MovedPath (X.trans X') S'' v := ⟨L.surface, L.image, r, hr.trans L.path_eq⟩
  have e : relabel (ZMod 2) f.levels (hX'.equiv (M₁.target hX)) ∘ₗ
      relabel (ZMod 2) f.levels (hX.equiv v) =
        relabel (ZMod 2) f.levels ((hX.trans hX').equiv v) :=
    (relabel_trans _ _ _).symm.trans (congrArg _ (Equiv.ext fun x =>
      Subtype.ext (Subtype.ext
        (SurfaceMotion.symmetricHomeomorph_trans (X := X) (X' := X') x.1.1).symm)))
  have key : M.hom hX ≫ L.hom hX' = K.hom (hX.trans hX') := by
    refine (VariableComplex.homMk_comp _ _).trans ?_
    unfold MovedPath.hom movedHom
    congr 1
  rw [moveIso_eq hX hQ hR hQ' hR' v v' M, moveIso_eq hX' hQ' hR' hQ'' hR'' v' v'' L,
    moveIso_eq (hX.trans hX') hQ hR hQ'' hR'' v v'' K]
  exact Iso.ext (moved_trans ((vertexIso_comp hQ' hR' _ _ _).trans
    (congrArg Iso.hom (vertexIso_self hQ' hR' L.source))) key)

end Product

end FurtherProofs.FloerNaturality
