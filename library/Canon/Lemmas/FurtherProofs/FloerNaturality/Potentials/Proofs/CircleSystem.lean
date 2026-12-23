/-
The transitive system of the complexes of related families of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.Potentials

/-!
# The transitive system of the complexes of related families of circles

On one surface consider families of lower and upper circles that are related to two given ones, with
paths over marked surfaces.  The identifications with the complexes of reference families make their
complexes a transitive system: there is one identification of any two of them, and it is a composite
of changes of circles and of complex structures.

## Main definitions

* `FurtherProofs.FloerNaturality.CircleVertex`: the families and paths.
* `FurtherProofs.FloerNaturality.IsEdgeRelation`: relations that hold for all composites.
* `FurtherProofs.FloerNaturality.vertexIso`: the identifications.

## Main results

* `FurtherProofs.FloerNaturality.vertexIso_trans`: the transitive system.
* `FurtherProofs.FloerNaturality.isEdgeRelation_vertexIso`: changes of circles.
* `FurtherProofs.FloerNaturality.IsEdgeRelation.vertexIso`: the identifications are composites.
* `FurtherProofs.FloerNaturality.vertexIso_eq_pathIso`: continuation maps.
-/

open CategoryTheory Set Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] (m : Fin E.k) (f : Flavour)
  (S : TupleSystem E)
  (Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop)
  (a₀ b₀ : CircleFamily E)

/-- A *vertex*: two families of circles, related to `a₀` and `b₀`, that are a setting of the class
`Q`, with a path over a marked surface. -/
structure CircleVertex where
  /-- The lower circles. -/
  lower : CircleFamily E
  /-- The upper circles. -/
  upper : CircleFamily E
  /-- The lower circles can serve in a diagram. -/
  isLower : IsDiagramFamily E lower
  /-- The upper circles can serve in a diagram. -/
  isUpper : IsDiagramFamily E upper
  /-- They cross. -/
  crosses : CurveFamily.Crosses lower upper
  /-- The lower circles are related to `a₀`. -/
  related_lower : AreEquivalentFamilies (E.w m) a₀ lower
  /-- The upper circles are related to `b₀`. -/
  related_upper : AreEquivalentFamilies (E.w m) b₀ upper
  /-- The two families are a setting. -/
  isSetting : Q f ![lower, upper] {0} {1}
  /-- The marked surface. -/
  surface : MarkedSurface E.Surface
  /-- The path, with its data. -/
  path : CirclePath S isLower isUpper crosses surface

variable {m f S Q a₀ b₀}

/-- The complex of a vertex. -/
abbrev CircleVertex.complex (v : CircleVertex m f S Q a₀ b₀) : VariableComplex.{0, 0} (ZMod 2) :=
  circleComplex m f v.path

/-- A relation `P` for the morphisms between the complexes of vertices that holds for the maps of
changes of the circles, for the identifications over different complex structures when the families
are a strong setting, for composites and for inverses. -/
structure IsEdgeRelation
    (P : ∀ v v' : CircleVertex m f S Q a₀ b₀, (v.complex ⟶ v'.complex) → Prop) : Prop where
  /-- Changes of the upper circles. -/
  upper : ∀ (v : CircleVertex m f S Q a₀ b₀) {c hc hx hc₀ hs}
    (q : CirclePath S v.isLower hc hx v.surface)
    (h : IsSided m f S ![v.lower, v.upper, c] {0} {1, 2}), Q f ![v.lower, v.upper, c] {0} {1, 2} →
      P v ⟨v.lower, c, v.isLower, hc, hx, v.related_lower, hc₀, hs, v.surface, q⟩
        (upperHom h v.path q)
  /-- Changes of the lower circles. -/
  lower : ∀ (v : CircleVertex m f S Q a₀ b₀) {c hc hx hc₀ hs}
    (q : CirclePath S hc v.isUpper hx v.surface)
    (h : IsSided m f S ![c, v.lower, v.upper] {0, 1} {2}), Q f ![c, v.lower, v.upper] {0, 1} {2} →
      P v ⟨c, v.upper, hc, v.isUpper, hx, hc₀, v.related_upper, hs, v.surface, q⟩
        (lowerHom h v.path q)
  /-- Changes of the complex structure. -/
  transport : ∀ (v : CircleVertex m f S Q a₀ b₀) {Z}
    (q : CirclePath S v.isLower v.isUpper v.crosses Z) {hk hS hord},
      Q .minus ![v.lower, v.upper] {0} {1} → P v { v with surface := Z, path := q }
        (transport (D := withCircles v.isLower v.isUpper v.crosses) m f hk hS hord v.path q).hom
  /-- Composites. -/
  comp : ∀ {v v' v''} {g : v.complex ⟶ v'.complex} {g' : v'.complex ⟶ v''.complex}, P v v' g →
    P v' v'' g' → P v v'' (g ≫ g')
  /-- Inverses. -/
  inv : ∀ {v v'} {g : v.complex ≅ v'.complex}, P v v' g.hom → P v' v g.inv

/-- Two edge relations at once. -/
theorem IsEdgeRelation.and
    {P P' : ∀ v v' : CircleVertex m f S Q a₀ b₀, (v.complex ⟶ v'.complex) → Prop}
    (hP : IsEdgeRelation P) (hP' : IsEdgeRelation P') :
    IsEdgeRelation fun v v' g => P v v' g ∧ P' v v' g where
  upper v _ _ _ _ _ q h h' := ⟨hP.upper v q h h', hP'.upper v q h h'⟩
  lower v _ _ _ _ _ q h h' := ⟨hP.lower v q h h', hP'.lower v q h h'⟩
  transport v _ q _ _ _ h := ⟨hP.transport v q h, hP'.transport v q h⟩
  comp h h' := ⟨hP.comp h.1 h'.1, hP'.comp h.2 h'.2⟩
  inv h := ⟨hP.inv h.1, hP'.inv h.2⟩

/-- The identification of the complex of a vertex with that of reference families. -/
def CircleVertex.potential (v : CircleVertex m f S Q a₀ b₀) {p : CircleFamily E × CircleFamily E}
    (h₁ : IsSided m f S ![v.lower, v.upper, p.2] {0} {1, 2})
    (h₂ : IsSided m .minus S ![p.1, v.lower, p.2] {0, 1} {2}) {Y} {ha : IsDiagramFamily E p.1}
    {hb : IsDiagramFamily E p.2} {hx : CurveFamily.Crosses p.1 p.2} (t : CirclePath S ha hb hx Y) :
    v.complex ⟶ circleComplex m f t :=
  FloerNaturality.potential h₁ h₂ v.path t

/-- The map `g` corresponds to the identifications with the complexes of most reference
families. -/
def IsPotentialMap (hR : HasReferences m Q a₀ b₀) (v v' : CircleVertex m f S Q a₀ b₀)
    (g : v.complex ⟶ v'.complex) : Prop :=
  ∀ᶠ p : CircleFamily E × CircleFamily E in hR.choose, ∀ h₁ h₂ h₁' h₂' {Y}
    {ha : IsDiagramFamily E p.1} {hb : IsDiagramFamily E p.2} {hx : CurveFamily.Crosses p.1 p.2}
    (t : CirclePath S ha hb hx Y), g ≫ v'.potential h₁' h₂' t = v.potential h₁ h₂ t

section References

variable (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
include hQ

/-- The maps that correspond to the identifications with reference complexes are an edge
relation. -/
theorem isEdgeRelation_isPotentialMap :
    IsEdgeRelation (IsPotentialMap (f := f) (S := S) hR) where
  upper v c hc hx hc₀ hs q h h' := by
    filter_upwards [(hR.choose_spec.2.2 f _ v.lower _ _ v.related_lower v.related_upper).2.1 h']
      with p hp h₁ h₂ h₁' h₂' Y ha hb hx t
    exact upperHom_comp_potential h₁ h₂ (hQ.isSided hp) h h₁' v.path q t
  lower v c hc hx hc₀ hs q h h' := by
    filter_upwards [(hR.choose_spec.2.2 f v.lower c v.upper c v.related_lower
      v.related_upper).2.2 h'] with p hp h₁ h₂ h₁' h₂' Y ha hb hx t
    exact lowerHom_comp_potential h₁ h₂ (hQ.isSided hp.1) (hQ.isSided hp.2) h h₁' h₂' v.path q t
  transport v Z q hk hS hord h := by
    filter_upwards [(hR.choose_spec.2.2 .minus v.lower v.lower v.upper v.upper v.related_lower
      v.related_upper).1 h] with p hp h₁ h₂ h₁' h₂' Y ha hb hx t
    have hy := h₂.choose.crosses 1 2 (by decide)
    obtain ⟨r⟩ : Nonempty (CirclePath S v.isLower hb hy v.surface) := nonempty_pathDatum _ _
    obtain ⟨r'⟩ : Nonempty (CirclePath S v.isLower hb hy Z) := nonempty_pathDatum _ _
    exact comp_potential_of_comp h₁ h₂ t r r'
      (transport_comp_upperHom (hQ.isSided hp.1) v.path q r r')
  comp {v v' v'' g g'} h h' := by
    filter_upwards [h, h', (hR.choose_spec.2.2 f v'.lower v'.lower v'.upper v'.upper
      v'.related_lower v'.related_upper).1 v'.isSetting]
      with p hp hp' hv h₁ h₂ h₁' h₂' Y ha hb hx t
    exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (hp' (hQ.isSided hv.1) (hQ.isSided hv.2)
      h₁' h₂' t)).trans (hp h₁ h₂ (hQ.isSided hv.1) (hQ.isSided hv.2) t))
  inv {v v' g} h := by
    filter_upwards [h] with p hp h₁ h₂ h₁' h₂' Y ha hb hx t
    exact (Iso.inv_comp_eq g).2 (hp h₁' h₂' h₁ h₂ t).symm

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Two of the three families of a setting. -/
theorem IsSidedClass.pair {a b c : CircleFamily E} {T T' : Set (Fin 3)} (h : Q f ![a, b, c] T T')
    {i j : Fin 3} (hij : i ≠ j) (hi : i ∈ T) (hj : j ∈ T') :
    Q f ![![a, b, c] i, ![a, b, c] j] {0} {1} := by
  rw [show ![![a, b, c] i, ![a, b, c] j] = ![a, b, c] ∘ ![i, j] from
    funext fun x => by fin_cases x <;> rfl]
  refine hQ.comp h (fun x y => ?_) le_rfl (by simpa using hi) (by simpa using hj)
  fin_cases x <;> fin_cases y <;> simp [hij, hij.symm]

include hR in
/-- The complexes of two vertices are isomorphic by a composite of edges. -/
theorem IsEdgeRelation.exists_iso
    {P : ∀ v v' : CircleVertex m f S Q a₀ b₀, (v.complex ⟶ v'.complex) → Prop}
    (hP : IsEdgeRelation P) (v v' : CircleVertex m f S Q a₀ b₀) :
    ∃ g : v.complex ≅ v'.complex, P v v' g.hom := by
  have := hR.choose_spec.1
  have hv := fun v : CircleVertex m f S Q a₀ b₀ => (hR.choose_spec.2.2 f v.lower v.lower v.upper
    v.upper v.related_lower v.related_upper).1 v.isSetting
  obtain ⟨p, ⟨hp, hp'⟩, h, h'⟩ := (hR.choose_spec.2.1.and ((hv v).and (hv v'))).exists
  have H := (hQ.isSided h.2).choose
  have ha : IsDiagramFamily E p.1 := H.isDiagramFamily 0
  have hb : IsDiagramFamily E p.2 := H.isDiagramFamily 2
  have hx : CurveFamily.Crosses p.1 p.2 := H.crosses 0 2 (by decide)
  have hs : Q .minus ![p.1, p.2] {0} {1} := hQ.pair h.2 (i := 0) (j := 2) (by decide) (by simp)
    (by simp)
  obtain ⟨t⟩ : Nonempty (CirclePath S ha hb hx v.surface) := nonempty_pathDatum _ _
  let w : CircleVertex m f S Q a₀ b₀ :=
    ⟨p.1, p.2, ha, hb, hx, hp, hp', hQ.of_minus hs, v.surface, t⟩
  have key : ∀ u : CircleVertex m f S Q a₀ b₀, Q f ![u.lower, u.upper, p.2] {0} {1, 2} →
      Q .minus ![p.1, u.lower, p.2] {0, 1} {2} → ∃ g : u.complex ≅ w.complex, P u w g.hom := by
    intro u h₁ h₂
    have hy : CurveFamily.Crosses u.lower p.2 := (hQ.isSided h₂).choose.crosses 1 2 (by decide)
    obtain ⟨q⟩ : Nonempty (CirclePath S u.isLower hb hy u.surface) := nonempty_pathDatum _ _
    obtain ⟨s⟩ : Nonempty (CirclePath S ha hb hx u.surface) := nonempty_pathDatum _ _
    let u₁ : CircleVertex m f S Q a₀ b₀ := ⟨u.lower, p.2, u.isLower, hb, hy, u.related_lower, hp',
      hQ.pair (hQ.of_minus h₂) (i := 1) (j := 2) (by decide) (by simp) (by simp), u.surface, q⟩
    let u₂ : CircleVertex m f S Q a₀ b₀ :=
      ⟨p.1, p.2, ha, hb, hx, hp, hp', hQ.of_minus hs, u.surface, s⟩
    have e₁ : P u u₁ (upperHom (hQ.isSided h₁) u.path q) := hP.upper u q (hQ.isSided h₁) h₁
    have e₂ : P u₁ u₂ (lowerHom (hQ.isSided (hQ.of_minus h₂)) q s) :=
      hP.lower u₁ s (hQ.isSided (hQ.of_minus h₂)) (hQ.of_minus h₂)
    have i₁ : IsIso (C := VariableComplex (ZMod 2)) (X := u.complex) (Y := u₁.complex)
      (upperHom (hQ.isSided h₁) u.path q) := isIso_upperHom (hQ.isSided h₁) u.path q
    have i₂ : IsIso (C := VariableComplex (ZMod 2)) (X := u₁.complex) (Y := u₂.complex)
      (lowerHom (hQ.isSided (hQ.of_minus h₂)) q s) := isIso_lowerHom _ q s
    exact ⟨@asIso _ _ _ _ _ i₁ ≪≫ @asIso _ _ _ _ _ i₂ ≪≫ _, hP.comp e₁ (hP.comp e₂
      (hP.transport u₂ t (hk := (hQ.isSided hs).choose_spec.one)
        (hS := ((hQ.isSided hs).isStrong (i := 0) (j := 1) (by simp) (by simp)).1)
        (hord := ((hQ.isSided hs).isStrong (i := 0) (j := 1) (by simp) (by simp)).2) hs))⟩
  obtain ⟨g, hg⟩ := key v h.1 h.2
  obtain ⟨g', hg'⟩ := key v' h'.1 h'.2
  exact ⟨g ≪≫ g'.symm, hP.comp hg (hP.inv hg')⟩

/-- The map that corresponds to the identifications with reference complexes is unique. -/
theorem IsPotentialMap.eq {v v' : CircleVertex m f S Q a₀ b₀} {g g' : v.complex ⟶ v'.complex}
    (hg : IsPotentialMap hR v v' g) (hg' : IsPotentialMap hR v v' g') : g = g' := by
  have := hR.choose_spec.1
  have hv := fun v : CircleVertex m f S Q a₀ b₀ => (hR.choose_spec.2.2 f v.lower v.lower v.upper
    v.upper v.related_lower v.related_upper).1 v.isSetting
  obtain ⟨p, ⟨hp, hp'⟩, h, h'⟩ := ((hg.and hg').and ((hv v).and (hv v'))).exists
  have H := (hQ.isSided h.2).choose
  obtain ⟨t⟩ : Nonempty (CirclePath S (H.isDiagramFamily 0) (H.isDiagramFamily 2)
    (H.crosses 0 2 (by decide)) v.surface) := nonempty_pathDatum _ _
  have e := (hp (hQ.isSided h.1) (hQ.isSided h.2) (hQ.isSided h'.1) (hQ.isSided h'.2) t).trans
    (hp' (hQ.isSided h.1) (hQ.isSided h.2) (hQ.isSided h'.1) (hQ.isSided h'.2) t).symm
  have : IsIso (v'.potential (hQ.isSided h'.1) (hQ.isSided h'.2) t) := isIso_potential _ _ _ _
  exact (cancel_mono _).1 e

/-- **The identifications of the complexes of two vertices.** -/
def vertexIso (v v' : CircleVertex m f S Q a₀ b₀) : v.complex ≅ v'.complex :=
  ((isEdgeRelation_isPotentialMap hQ hR).exists_iso hQ hR v v').choose

/-- They correspond to the identifications with reference complexes. -/
theorem isPotentialMap_vertexIso (v v' : CircleVertex m f S Q a₀ b₀) :
    IsPotentialMap hR v v' (vertexIso hQ hR v v').hom :=
  ((isEdgeRelation_isPotentialMap hQ hR).exists_iso hQ hR v v').choose_spec

/-- The maps that correspond to the identifications with reference complexes are the
identifications. -/
theorem vertexIso_hom_eq_iff {v v' : CircleVertex m f S Q a₀ b₀} {g : v.complex ⟶ v'.complex} :
    (vertexIso hQ hR v v').hom = g ↔ IsPotentialMap hR v v' g :=
  ⟨fun h => h ▸ isPotentialMap_vertexIso hQ hR v v',
    (isPotentialMap_vertexIso hQ hR v v').eq hQ hR⟩

/-- **The identifications** are a transitive system. -/
theorem vertexIso_trans (v v' v'' : CircleVertex m f S Q a₀ b₀) :
    vertexIso hQ hR v v' ≪≫ vertexIso hQ hR v' v'' = vertexIso hQ hR v v'' :=
  Iso.ext ((vertexIso_hom_eq_iff hQ hR).2 ((isEdgeRelation_isPotentialMap hQ hR).comp
    (isPotentialMap_vertexIso hQ hR v v') (isPotentialMap_vertexIso hQ hR v' v''))).symm

/-- **The identifications** are the maps of changes of circles and of complex structures. -/
theorem isEdgeRelation_vertexIso :
    IsEdgeRelation fun v v' : CircleVertex m f S Q a₀ b₀ => ((vertexIso hQ hR v v').hom = ·) := by
  simp only [vertexIso_hom_eq_iff]
  exact isEdgeRelation_isPotentialMap hQ hR

/-- **The identifications** are composites of such maps and their inverses. -/
theorem IsEdgeRelation.vertexIso
    {P : ∀ v v' : CircleVertex m f S Q a₀ b₀, (v.complex ⟶ v'.complex) → Prop}
    (hP : IsEdgeRelation P) (v v' : CircleVertex m f S Q a₀ b₀) :
    P v v' (vertexIso hQ hR v v').hom := by
  obtain ⟨g, hg, hg'⟩ := (hP.and (isEdgeRelation_isPotentialMap hQ hR)).exists_iso hQ hR v v'
  exact (vertexIso_hom_eq_iff hQ hR).2 hg' ▸ hg

/-- The identifications of paths over one marked surface are the classes of continuation maps. -/
theorem vertexIso_eq_pathIso (v : CircleVertex m f S Q a₀ b₀)
    (q : CirclePath S v.isLower v.isUpper v.crosses v.surface) {hk hS} :
    (vertexIso hQ hR v { v with path := q }).hom =
      (pathIso (D := withCircles v.isLower v.isUpper v.crosses) m f hk hS v.path q).hom :=
  (vertexIso_hom_eq_iff hQ hR).2 <| .of_forall fun _ h₁ h₂ _ _ _ _ _ _ t =>
    pathIso_comp_potential h₁ h₂ v.path q t

end References

end FurtherProofs.FloerNaturality
