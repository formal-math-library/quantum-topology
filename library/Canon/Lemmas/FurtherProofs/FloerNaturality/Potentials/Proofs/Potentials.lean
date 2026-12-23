/-
Identifications with the complexes of reference families.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.CircleHoms

/-!
# Identifications with the complexes of reference families

The complex of a path for two families of circles is identified with that of two reference families:
the upper circles are changed first, then the lower ones, then the complex structure of the surface.
These identifications commute with continuation maps, with changes of the circles and with changes
of the complex structure.

## Main definition

* `FurtherProofs.FloerNaturality.potential`: the identifications.

## Main results

* `FurtherProofs.FloerNaturality.isIso_potential`: they are isomorphisms.
* `FurtherProofs.FloerNaturality.comp_potential_of_comp`: changes of the complex structure.
* `FurtherProofs.FloerNaturality.upperHom_comp_potential`,
  `FurtherProofs.FloerNaturality.lowerHom_comp_potential`: changes of the circles.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Composites through isomorphic objects in between. -/
theorem comp_comp_eq_of_comp {C : Type*} [Category C] {A B B₀ D D₀ W : C} {u : A ⟶ B} {u₀ : A ⟶ B₀}
    {p : B ⟶ B₀} {l : B ⟶ D} {l₀ : B₀ ⟶ D₀} {l₁ : B ⟶ D₀} {p' : D ⟶ D₀} {t : D ⟶ W} {t₀ : D₀ ⟶ W}
    (h₁ : u ≫ p = u₀) (h₂ : p ≫ l₀ = l₁) (h₃ : l ≫ p' = l₁) (h₄ : p' ≫ t₀ = t) :
    u₀ ≫ l₀ ≫ t₀ = u ≫ l ≫ t := by
  rw [← h₁, ← h₄, Category.assoc, ← Category.assoc p, h₂, ← h₃, Category.assoc]

/-- Composites with maps that correspond to each other through a square and a triangle. -/
theorem comp_eq_of_square {C : Type*} [Category C] {A A' B B' D W : C} {x : A ⟶ A'} {u : A ⟶ B}
    {u' : A' ⟶ B'} {l₃ : B ⟶ B'} {l : B ⟶ D} {l' : B' ⟶ D} {p : D ⟶ W} {y : A' ⟶ W} {z : A ⟶ W}
    (hy : y = u' ≫ l' ≫ p) (hz : z = u ≫ l ≫ p) (h : x ≫ u' = u ≫ l₃) (h' : l₃ ≫ l' = l) :
    x ≫ y = z := by
  rw [hy, hz, ← h', ← Category.assoc, h, Category.assoc, Category.assoc]

/-- Composites with maps that correspond to each other through two squares and a triangle. -/
theorem comp_eq_of_squares {C : Type*} [Category C] {A A' B B' D D' W : C} {x : A ⟶ A'} {u : A ⟶ B}
    {u' : A' ⟶ B'} {τ : B ⟶ B'} {l : B ⟶ D} {l' : B' ⟶ D'} {σ : D ⟶ D'} {p : D ⟶ W} {p' : D' ⟶ W}
    {y : A' ⟶ W} {z : A ⟶ W} (hy : y = u' ≫ l' ≫ p') (hz : z = u ≫ l ≫ p) (h : x ≫ u' = u ≫ τ)
    (h' : τ ≫ l' = l ≫ σ) (h'' : σ ≫ p' = p) : x ≫ y = z := by
  rw [hy, hz, ← h'', ← Category.assoc, h, Category.assoc, ← Category.assoc τ, h', Category.assoc]

/-- Composites with maps that correspond to each other at the beginning. -/
theorem comp_eq_of_comp {C : Type*} [Category C] {A A' B W : C} {x : A ⟶ A'} {u : A ⟶ B}
    {u' : A' ⟶ B} {p : B ⟶ W} {y : A' ⟶ W} {z : A ⟶ W} (hy : y = u' ≫ p) (hz : z = u ≫ p)
    (h : x ≫ u' = u) : x ≫ y = z := by
  rw [hy, hz, ← h, Category.assoc]

variable {E : PointedDiagram} {m : Fin E.k} {f : Flavour} {S : TupleSystem E}

/-- Three of the families of a setting. -/
theorem IsSided.triple {N : ℕ} {c : Fin N → CircleFamily E} {T T' : Set (Fin N)}
    (h : IsSided m f S c T T') {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {T₁ T₁' : Set (Fin 3)} (hT : ∀ a ∈ T₁, ![i, j, l] a ∈ T) (hT' : ∀ a ∈ T₁', ![i, j, l] a ∈ T') :
    IsSided m f S ![c i, c j, c l] T₁ T₁' := by
  rw [show ![c i, c j, c l] = c ∘ ![i, j, l] from funext fun x => by fin_cases x <;> rfl]
  exact h.comp (injective_vec₃ hij hjl hil) (by norm_num) hT hT'

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- Each marked surface has paths that are regular in low index. -/
theorem nonempty_pathDatum {D : PointedDiagram} (S : Set D.Generator)
    (Z : MarkedSurface D.Surface) : Nonempty (PathDatum S Z) := by
  obtain ⟨A, -⟩ := exists_forall_nearDiagonal_subset (Empty.elim : Empty → AnalyticData D)
  obtain ⟨P, h, h', -⟩ := exists_common S Z A A A
  exact ⟨⟨A, P, h', h⟩⟩

/-- The identifications of paths do not change with continuation maps before them. -/
theorem pathIso_comp_transport {D : PointedDiagram} {S : Set D.Generator} {m : Fin D.k} {hk hS hord}
    {Y Z : MarkedSurface D.Surface} (r r' : PathDatum S Y) (q : PathDatum S Z) :
    (pathIso m f hk (hord.isDiscSetting hS) r r').hom ≫ (transport m f hk hS hord r' q).hom =
      (transport m f hk hS hord r q).hom := by
  rw [← transport_trans m f hk hS hord r r' q, transport_eq_pathIso]
  rfl

variable {a b a' b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {ha' : IsDiagramFamily E a'} {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b}
  {hx' : CurveFamily.Crosses a' b'} {hy : CurveFamily.Crosses a b'} {Y Z : MarkedSurface E.Surface}
  (h₁ : IsSided m f S ![a, b, b'] {0} {1, 2}) (h₂ : IsSided m .minus S ![a', a, b'] {0, 1} {2})

/-- The identification of the complex of a path of the families `a` and `b` with that of a path of
reference families `a'` and `b'`: the upper circles are changed first, then the lower ones, then the
complex structure of the surface. -/
def potential (r : CirclePath S ha hb hx Z) (t : CirclePath S ha' hb' hx' Y) :
    circleComplex m f r ⟶ circleComplex m f t :=
  have q : CirclePath S ha hb' (h₂.choose.crosses 1 2 (by decide)) Z :=
    (nonempty_pathDatum _ _).some
  have s : CirclePath S ha' hb' hx' Z := (nonempty_pathDatum _ _).some
  have h := h₂.isStrong (i := 0) (j := 2) (by simp) (by simp)
  upperHom h₁ r q ≫ lowerHom (h₂.of_minus f) q s ≫
    (transport (D := withCircles ha' hb' hx') m f h₂.choose_spec.one h.1 h.2 s t).hom

/-- The paths in between do not matter. -/
theorem potential_eq (r : CirclePath S ha hb hx Z) (t : CirclePath S ha' hb' hx' Y)
    (q : CirclePath S ha hb' hy Z) (s : CirclePath S ha' hb' hx' Z) :
    potential h₁ h₂ r t = upperHom h₁ r q ≫ lowerHom (h₂.of_minus f) q s ≫
      (transport (D := withCircles ha' hb' hx') m f h₂.choose_spec.one
        (h₂.isStrong (i := 0) (j := 2) (by simp) (by simp)).1
        (h₂.isStrong (i := 0) (j := 2) (by simp) (by simp)).2 s t).hom :=
  comp_comp_eq_of_comp (upperHom_comp_pathIso h₁ r q _)
    (pathIso_comp_lowerHom (h₂.of_minus f) q _ _) (lowerHom_comp_pathIso (h₂.of_minus f) q s _)
    (pathIso_comp_transport s _ t)

/-- **The identifications commute with continuation maps.** -/
theorem pathIso_comp_potential (r r' : CirclePath S ha hb hx Z) (t : CirclePath S ha' hb' hx' Y) :
    (pathIso (D := withCircles ha hb hx) m f h₁.choose_spec.one
      (h₁.isDiscSetting (i := 0) (j := 1) (by simp) (by simp)) r r').hom ≫ potential h₁ h₂ r' t =
        potential h₁ h₂ r t := by
  obtain ⟨q⟩ : Nonempty (CirclePath S ha hb' (h₂.choose.crosses 1 2 (by decide)) Z) :=
    nonempty_pathDatum _ _
  obtain ⟨s⟩ : Nonempty (CirclePath S ha' hb' hx' Z) := nonempty_pathDatum _ _
  exact comp_eq_of_comp (potential_eq h₁ h₂ r' t q s) (potential_eq h₁ h₂ r t q s)
    (pathIso_comp_upperHom h₁ r r' q)

/-- The identifications are isomorphisms. -/
theorem isIso_potential (r : CirclePath S ha hb hx Z) (t : CirclePath S ha' hb' hx' Y) :
    IsIso (potential h₁ h₂ r t) := by
  have q : CirclePath S ha hb' (h₂.choose.crosses 1 2 (by decide)) Z :=
    (nonempty_pathDatum _ _).some
  have s : CirclePath S ha' hb' hx' Z := (nonempty_pathDatum _ _).some
  rw [potential_eq h₁ h₂ r t q s]
  exact IsIso.comp_isIso' (isIso_upperHom h₁ r q)
    (IsIso.comp_isIso' (isIso_lowerHom (h₂.of_minus f) q s) (Iso.isIso_hom _))

/-- **The identifications commute with changes of the complex structure**, also with those that are
known only after a change of the upper circles. -/
theorem comp_potential_of_comp {r : CirclePath S ha hb hx Y} {r' : CirclePath S ha hb hx Z}
    {Y' : MarkedSurface E.Surface} (t : CirclePath S ha' hb' hx' Y') (q : CirclePath S ha hb' hy Y)
    (q' : CirclePath S ha hb' hy Z) {g : circleComplex m f r ⟶ circleComplex m f r'}
    (hg : g ≫ upperHom h₁ r' q' = upperHom h₁ r q ≫
      (transport (D := withCircles ha hb' hy) m f h₂.choose_spec.one
        (h₂.isStrong (i := 1) (j := 2) (by simp) (by simp)).1
        (h₂.isStrong (i := 1) (j := 2) (by simp) (by simp)).2 q q').hom) :
    g ≫ potential h₁ h₂ r' t = potential h₁ h₂ r t := by
  obtain ⟨s⟩ : Nonempty (CirclePath S ha' hb' hx' Y) := nonempty_pathDatum _ _
  obtain ⟨s'⟩ : Nonempty (CirclePath S ha' hb' hx' Z) := nonempty_pathDatum _ _
  exact comp_eq_of_squares (potential_eq h₁ h₂ r' t q' s') (potential_eq h₁ h₂ r t q s) hg
    (transport_comp_lowerHom h₂ q q' s s') (congrArg Iso.hom (transport_trans
      (D := withCircles ha' hb' hx') m f _ _ _ s s' t))

/-- **The identifications commute with changes of the upper circles.** -/
theorem upperHom_comp_potential {c : CircleFamily E} {hc : IsDiagramFamily E c}
    {hy : CurveFamily.Crosses a c} (h : IsSided m f S ![a, b, c, b'] {0} {1, 2, 3})
    (h₀ : IsSided m f S ![a, b, c] {0} {1, 2}) (h₁' : IsSided m f S ![a, c, b'] {0} {1, 2})
    (r : CirclePath S ha hb hx Z) (r' : CirclePath S ha hc hy Z) (t : CirclePath S ha' hb' hx' Y) :
    upperHom h₀ r r' ≫ potential h₁' h₂ r' t = potential h₁ h₂ r t := by
  obtain ⟨q⟩ : Nonempty (CirclePath S ha hb' (h₂.choose.crosses 1 2 (by decide)) Z) :=
    nonempty_pathDatum _ _
  obtain ⟨s⟩ : Nonempty (CirclePath S ha' hb' hx' Z) := nonempty_pathDatum _ _
  exact comp_eq_of_comp (potential_eq h₁' h₂ r' t q s) (potential_eq h₁ h₂ r t q s)
    (upperHom_comp h h₀ h₁' h₁ r r' q)

/-- **The identifications commute with changes of the lower circles.** -/
theorem lowerHom_comp_potential {c : CircleFamily E} {hc : IsDiagramFamily E c}
    {hy : CurveFamily.Crosses c b} (h : IsSided m f S ![c, a, b, b'] {0, 1} {2, 3})
    (h' : IsSided m .minus S ![a', c, a, b'] {0, 1, 2} {3})
    (h₀ : IsSided m f S ![c, a, b] {0, 1} {2})
    (h₁' : IsSided m f S ![c, b, b'] {0} {1, 2}) (h₂' : IsSided m .minus S ![a', c, b'] {0, 1} {2})
    (r : CirclePath S ha hb hx Z) (r' : CirclePath S hc hb hy Z) (t : CirclePath S ha' hb' hx' Y) :
    lowerHom h₀ r r' ≫ potential h₁' h₂' r' t = potential h₁ h₂ r t := by
  obtain ⟨q⟩ : Nonempty (CirclePath S ha hb' (h₂.choose.crosses 1 2 (by decide)) Z) :=
    nonempty_pathDatum _ _
  obtain ⟨q'⟩ : Nonempty (CirclePath S hc hb' (h₂'.choose.crosses 1 2 (by decide)) Z) :=
    nonempty_pathDatum _ _
  obtain ⟨s⟩ : Nonempty (CirclePath S ha' hb' hx' Z) := nonempty_pathDatum _ _
  have h₃ : IsSided m f S ![c, a, b'] {0, 1} {2} :=
    h.triple (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide) (by simp) (by simp)
  exact comp_eq_of_square (potential_eq h₁' h₂' r' t q' s) (potential_eq h₁ h₂ r t q s)
    (lowerHom_comp_upperHom h h₀ h₁' h₁ h₃ r r' q q')
    (lowerHom_comp (h'.of_minus f) h₃ (h₂'.of_minus f) (h₂.of_minus f) q q' s)

end FurtherProofs.FloerNaturality
