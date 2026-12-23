/-
Laws of the maps of changes of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.TripleHoms

/-!
# Laws of the maps of changes of circles

The classes of the triangle maps of changes of the lower and upper circles commute with continuation
maps and with each other, they compose, they are isomorphisms, and for strong settings they do not
depend on the complex structure of the surface.

## Main results

* `FurtherProofs.FloerNaturality.upperHom_comp`, `FurtherProofs.FloerNaturality.lowerHom_comp`:
  composites.
* `FurtherProofs.FloerNaturality.lowerHom_comp_upperHom`: the two kinds commute.
* `FurtherProofs.FloerNaturality.transport_comp_upperHom`,
  `FurtherProofs.FloerNaturality.transport_comp_lowerHom`: other complex structures.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {Y Z : MarkedSurface E.Surface}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The pairs of a lower and an upper family. -/
theorem IsSided.isDiscSetting {N : ℕ} {c : Fin N → CircleFamily E} {T T' : Set (Fin N)}
    (h : IsSided m f S c T T') {i j : Fin N} (hi : i ∈ T) (hj : j ∈ T')
    {ha : IsDiagramFamily E (c i)} {hb : IsDiagramFamily E (c j)}
    {hx : CurveFamily.Crosses (c i) (c j)} :
    IsDiscSetting (withCircles ha hb hx) f {x | x.1 ∈ S (c i) (c j)} :=
  h.choose_spec.isDiscSetting hi hj (h.choose_spec.ne i hi j hj)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The pairs of a lower and an upper family of a strong setting. -/
theorem IsSided.isStrong {N : ℕ} {c : Fin N → CircleFamily E} {T T' : Set (Fin N)}
    (h : IsSided m .minus S c T T') {i j : Fin N} (hi : i ∈ T) (hj : j ∈ T')
    {ha : IsDiagramFamily E (c i)} {hb : IsDiagramFamily E (c j)}
    {hx : CurveFamily.Crosses (c i) (c j)} :
    IsClassClosed (withCircles ha hb hx) {x | x.1 ∈ S (c i) (c j)} ∧
      HasDomainOrder (withCircles ha hb hx) {x | x.1 ∈ S (c i) (c j)} :=
  have H := h.choose_spec
  ⟨H.closed i hi j hj (H.ne i hi j hj),
    H.hasDomainOrder (show (-1 : ℤ) < 0 by norm_num) hi hj (H.ne i hi j hj)⟩

section Three

variable {a b c : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hc : IsDiagramFamily E c} {hx : CurveFamily.Crosses a b}

section Upper

variable {hx' : CurveFamily.Crosses a c} (h : IsSided m f S ![a, b, c] {0} {1, 2})
include h

variable (ha hb hc hx hx') in
private theorem isRuleHom_upper :
    IsRuleHom (M := h.choose.multi) m
      (IsUpperRule (M := h.choose.multi) (i := 0) (show (1 : Fin 3) ≠ 2 by decide) m f
        (h.choose.gens S)) h.choose_spec.one
        (show IsDiscSetting (withCircles ha hb hx) f {x | x.1 ∈ S a b} from
          h.isDiscSetting (i := 0) (j := 1) (by simp) (by simp))
        (show IsDiscSetting (withCircles ha hc hx') f {x | x.1 ∈ S a c} from
          h.isDiscSetting (i := 0) (j := 2) (by simp) (by simp)) (upperMaps h) :=
  isRuleHom_upperMaps h.choose (i := 0) (j := 1) (l := 2) (hij := by decide) (hil := by decide) h

/-- Changes of the upper circles do not change with continuation maps before them. -/
theorem pathIso_comp_upperHom (r r' : CirclePath S ha hb hx Z) (q : CirclePath S ha hc hx' Z) :
    (pathIso (D := withCircles ha hb hx) m f h.choose_spec.one
      (h.isDiscSetting (i := 0) (j := 1) (by simp) (by simp)) r r').hom ≫ upperHom h r' q =
        upperHom h r q :=
  (isRuleHom_upper ha hb hc hx hx' h).pathIso_comp r r' q

/-- Changes of the upper circles do not change with continuation maps after them. -/
theorem upperHom_comp_pathIso (r : CirclePath S ha hb hx Z) (q q' : CirclePath S ha hc hx' Z) :
    upperHom h r q ≫ (pathIso (D := withCircles ha hc hx') m f h.choose_spec.one
      (h.isDiscSetting (i := 0) (j := 2) (by simp) (by simp)) q q').hom = upperHom h r q' :=
  (isRuleHom_upper ha hb hc hx hx' h).comp_pathIso r q q'

/-- **Changes of the upper circles** are isomorphisms. -/
theorem isIso_upperHom (r : CirclePath S ha hb hx Z) (q : CirclePath S ha hc hx' Z) :
    IsIso (upperHom h r q) :=
  h.choose_spec.isIso_upper (isRuleHom_upper ha hb hc hx hx' h) (by simp) (by simp) (by simp) r q

omit h in
/-- **Changes of the upper circles** do not depend on the complex structure of the surface. -/
theorem transport_comp_upperHom (h : IsSided m .minus S ![a, b, c] {0} {1, 2})
    (r : CirclePath S ha hb hx Y) (r' : CirclePath S ha hb hx Z) (q : CirclePath S ha hc hx' Y)
    (q' : CirclePath S ha hc hx' Z) :
    (transport (D := withCircles ha hb hx) m f h.choose_spec.one
        (h.isStrong (i := 0) (j := 1) (by simp) (by simp)).1
        (h.isStrong (i := 0) (j := 1) (by simp) (by simp)).2 r r').hom ≫
          upperHom (h.of_minus f) r' q' =
      upperHom (h.of_minus f) r q ≫ (transport (D := withCircles ha hc hx') m f h.choose_spec.one
        (h.isStrong (i := 0) (j := 2) (by simp) (by simp)).1
        (h.isStrong (i := 0) (j := 2) (by simp) (by simp)).2 q q').hom :=
  (isRuleHom_upper ha hb hc hx hx' (h.of_minus f)).transport_comp
    (h.choose_spec.isCornerRule_upper f (by simp) (by decide) (by decide) (by decide) (by simp)
      (by simp)) ((h.of_minus f).choose_spec.hasMaps_upper (by simp) (by simp)) r r' q q'

end Upper

section Lower

variable {hx' : CurveFamily.Crosses c b} (h : IsSided m f S ![c, a, b] {0, 1} {2})
include h

variable (ha hb hc hx hx') in
private theorem isRuleHom_lower :
    IsRuleHom (M := h.choose.multi) m
      (IsLowerRule (M := h.choose.multi) (l := 2) (show (0 : Fin 3) ≠ 1 by decide) m f
        (h.choose.gens S)) h.choose_spec.one
        (show IsDiscSetting (withCircles ha hb hx) f {x | x.1 ∈ S a b} from
          h.isDiscSetting (i := 1) (j := 2) (by simp) (by simp))
        (show IsDiscSetting (withCircles hc hb hx') f {x | x.1 ∈ S c b} from
          h.isDiscSetting (i := 0) (j := 2) (by simp) (by simp)) (lowerMaps h) :=
  isRuleHom_lowerMaps h.choose (i := 0) (j := 1) (l := 2) (hjl := by decide) (hil := by decide) h

/-- Changes of the lower circles do not change with continuation maps before them. -/
theorem pathIso_comp_lowerHom (r r' : CirclePath S ha hb hx Z) (q : CirclePath S hc hb hx' Z) :
    (pathIso (D := withCircles ha hb hx) m f h.choose_spec.one
      (h.isDiscSetting (i := 1) (j := 2) (by simp) (by simp)) r r').hom ≫ lowerHom h r' q =
        lowerHom h r q :=
  (isRuleHom_lower ha hb hc hx hx' h).pathIso_comp r r' q

/-- Changes of the lower circles do not change with continuation maps after them. -/
theorem lowerHom_comp_pathIso (r : CirclePath S ha hb hx Z) (q q' : CirclePath S hc hb hx' Z) :
    lowerHom h r q ≫ (pathIso (D := withCircles hc hb hx') m f h.choose_spec.one
      (h.isDiscSetting (i := 0) (j := 2) (by simp) (by simp)) q q').hom = lowerHom h r q' :=
  (isRuleHom_lower ha hb hc hx hx' h).comp_pathIso r q q'

/-- **Changes of the lower circles** are isomorphisms. -/
theorem isIso_lowerHom (r : CirclePath S ha hb hx Z) (q : CirclePath S hc hb hx' Z) :
    IsIso (lowerHom h r q) :=
  h.choose_spec.isIso_lower (isRuleHom_lower ha hb hc hx hx' h) (by simp) (by simp) (by simp) r q

omit h in
/-- **Changes of the lower circles** do not depend on the complex structure of the surface. -/
theorem transport_comp_lowerHom (h : IsSided m .minus S ![c, a, b] {0, 1} {2})
    (r : CirclePath S ha hb hx Y) (r' : CirclePath S ha hb hx Z) (q : CirclePath S hc hb hx' Y)
    (q' : CirclePath S hc hb hx' Z) :
    (transport (D := withCircles ha hb hx) m f h.choose_spec.one
        (h.isStrong (i := 1) (j := 2) (by simp) (by simp)).1
        (h.isStrong (i := 1) (j := 2) (by simp) (by simp)).2 r r').hom ≫
          lowerHom (h.of_minus f) r' q' =
      lowerHom (h.of_minus f) r q ≫ (transport (D := withCircles hc hb hx') m f h.choose_spec.one
        (h.isStrong (i := 0) (j := 2) (by simp) (by simp)).1
        (h.isStrong (i := 0) (j := 2) (by simp) (by simp)).2 q q').hom :=
  (isRuleHom_lower ha hb hc hx hx' (h.of_minus f)).transport_comp
    (h.choose_spec.isCornerRule_lower f (by simp) (by decide) (by decide) (by decide) (by simp)
      (by simp)) ((h.of_minus f).choose_spec.hasMaps_lower (by simp) (by simp)) r r' q q'

end Lower

end Three

section Some

variable {N : ℕ} {c : Fin N → CircleFamily E} {T T' : Set (Fin N)} (hc : AreFamilies E c)
  (h : IsSided m f S c T T') {i j l o : Fin N} {hi : IsDiagramFamily E (c i)}
  {hj : IsDiagramFamily E (c j)} {hl : IsDiagramFamily E (c l)} {ho : IsDiagramFamily E (c o)}
  {hij : CurveFamily.Crosses (c i) (c j)} {hil : CurveFamily.Crosses (c i) (c l)}
  {hio : CurveFamily.Crosses (c i) (c o)} {hjl : CurveFamily.Crosses (c j) (c l)}
  {hjo : CurveFamily.Crosses (c j) (c o)} {hlo : CurveFamily.Crosses (c l) (c o)}

/-- **The class of each triangle map** of a change of the upper circles. -/
theorem upperHom_eq_homMk (h : IsSided m f S ![c i, c j, c l] {0} {1, 2}) (hij' : i ≠ j)
    (hjl' : j ≠ l) (hil' : i ≠ l) {Δ : MultiAnalyticData hc.multi} {r : CirclePath S hi hj hij Z}
    {q : CirclePath S hi hl hil Z} {φ : _}
    (hr : (markedData (D := hc.multi.pair i j hij') Z (Δ.pairData i j hij')).IsPath r.2.1)
    (hq : (markedData (D := hc.multi.pair i l hil') Z (Δ.pairData i l hil')).IsPath q.2.1)
    (hφ : IsUpperRule (M := hc.multi) hjl' m f (hc.gens S) Z Δ r.2.1 q.2.1 φ) :
    ∃ hφ, upperHom h r q = VariableComplex.homMk (C := circleComplex m f r)
      (C' := circleComplex m f q) φ hφ :=
  (isRuleHom_upperMaps hc (hk := h.choose_spec.one) (hij := hij') (hil := hil')
    (hS := h.isDiscSetting (i := 0) (j := 1) (ha := hi) (hb := hj) (by simp) (by simp))
    (hS' := h.isDiscSetting (i := 0) (j := 2) (ha := hi) (hb := hl) (by simp) (by simp)) h).eq_homMk
      hr hq hφ

/-- **The class of each triangle map** of a change of the lower circles. -/
theorem lowerHom_eq_homMk (h : IsSided m f S ![c i, c j, c l] {0, 1} {2}) (hij' : i ≠ j)
    (hjl' : j ≠ l) (hil' : i ≠ l) {Δ : MultiAnalyticData hc.multi} {r : CirclePath S hj hl hjl Z}
    {q : CirclePath S hi hl hil Z} {φ : _}
    (hr : (markedData (D := hc.multi.pair j l hjl') Z (Δ.pairData j l hjl')).IsPath r.2.1)
    (hq : (markedData (D := hc.multi.pair i l hil') Z (Δ.pairData i l hil')).IsPath q.2.1)
    (hφ : IsLowerRule (M := hc.multi) hij' m f (hc.gens S) Z Δ r.2.1 q.2.1 φ) :
    ∃ hφ, lowerHom h r q = VariableComplex.homMk (C := circleComplex m f r)
      (C' := circleComplex m f q) φ hφ :=
  (isRuleHom_lowerMaps hc (hk := h.choose_spec.one) (hjl := hjl') (hil := hil')
    (hS'' := h.isDiscSetting (i := 1) (j := 2) (ha := hj) (hb := hl) (by simp) (by simp))
    (hS' := h.isDiscSetting (i := 0) (j := 2) (ha := hi) (hb := hl) (by simp) (by simp)) h).eq_homMk
      hr hq hφ

include h

private theorem upperHom_comp_of_ne (h₁ : IsSided m f S ![c i, c j, c l] {0} {1, 2})
    (h₂ : IsSided m f S ![c i, c l, c o] {0} {1, 2})
    (h₃ : IsSided m f S ![c i, c j, c o] {0} {1, 2}) (hi' : i ∈ T) (hj' : j ∈ T') (hl' : l ∈ T')
    (ho' : o ∈ T') (hjl : j ≠ l) (hlo : l ≠ o) (hjo : j ≠ o) (r : CirclePath S hi hj hij Z)
    (q : CirclePath S hi hl hil Z) (t : CirclePath S hi ho hio Z) :
    upperHom h₁ r q ≫ upperHom h₂ q t = upperHom h₃ r t :=
  have H := h.choose_spec
  H.upper_comp (hk := H.one) (hS := H.isDiscSetting hi' hj' (H.ne _ hi' _ hj'))
    (hS' := H.isDiscSetting hi' hl' (H.ne _ hi' _ hl'))
    (hS'' := H.isDiscSetting hi' ho' (H.ne _ hi' _ ho'))
    (isRuleHom_upperMaps h.choose (hjl := hjl) h₁) (isRuleHom_upperMaps h.choose (hjl := hlo) h₂)
    (isRuleHom_upperMaps h.choose (hjl := hjo) h₃) hi' hj' hl' ho' r q t

private theorem lowerHom_comp_of_ne (h₁ : IsSided m f S ![c j, c l, c o] {0, 1} {2})
    (h₂ : IsSided m f S ![c i, c j, c o] {0, 1} {2})
    (h₃ : IsSided m f S ![c i, c l, c o] {0, 1} {2}) (hi' : i ∈ T) (hj' : j ∈ T) (hl' : l ∈ T)
    (ho' : o ∈ T') (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (r : CirclePath S hl ho hlo Z)
    (q : CirclePath S hj ho hjo Z) (t : CirclePath S hi ho hio Z) :
    lowerHom h₁ r q ≫ lowerHom h₂ q t = lowerHom h₃ r t :=
  have H := h.choose_spec
  H.lower_comp (hk := H.one) (hT'' := H.isDiscSetting hl' ho' (H.ne _ hl' _ ho'))
    (hT' := H.isDiscSetting hj' ho' (H.ne _ hj' _ ho'))
    (hS'' := H.isDiscSetting hi' ho' (H.ne _ hi' _ ho'))
    (isRuleHom_lowerMaps h.choose (hij := hjl) h₁) (isRuleHom_lowerMaps h.choose (hij := hij) h₂)
    (isRuleHom_lowerMaps h.choose (hij := hil) h₃) hi' hj' hl' ho' r q t

private theorem comm_of_ne (h₁ : IsSided m f S ![c i, c j, c l] {0, 1} {2})
    (h₂ : IsSided m f S ![c i, c l, c o] {0} {1, 2})
    (h₃ : IsSided m f S ![c j, c l, c o] {0} {1, 2})
    (h₄ : IsSided m f S ![c i, c j, c o] {0, 1} {2}) (hi' : i ∈ T) (hj' : j ∈ T) (hl' : l ∈ T')
    (ho' : o ∈ T') (hij : i ≠ j) (hlo : l ≠ o) (r : CirclePath S hj hl hjl Z)
    (q : CirclePath S hi hl hil Z) (q' : CirclePath S hj ho hjo Z) (t : CirclePath S hi ho hio Z) :
    lowerHom h₁ r q ≫ upperHom h₂ q t = upperHom h₃ r q' ≫ lowerHom h₄ q' t :=
  have H := h.choose_spec
  H.upper_lower_comm (hk := H.one) (hT := H.isDiscSetting hj' hl' (H.ne _ hj' _ hl'))
    (hT' := H.isDiscSetting hj' ho' (H.ne _ hj' _ ho'))
    (hS' := H.isDiscSetting hi' hl' (H.ne _ hi' _ hl'))
    (hS'' := H.isDiscSetting hi' ho' (H.ne _ hi' _ ho'))
    (isRuleHom_lowerMaps h.choose (hij := hij) h₁) (isRuleHom_upperMaps h.choose (hjl := hlo) h₂)
    (isRuleHom_upperMaps h.choose (hjl := hlo) h₃) (isRuleHom_lowerMaps h.choose (hij := hij) h₄)
    hi' hj' hl' ho' r q q' t

end Some

section Four

variable {a b c d : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hc : IsDiagramFamily E c} {hd : IsDiagramFamily E d} {hab : CurveFamily.Crosses a b}
  {hac : CurveFamily.Crosses a c} {had : CurveFamily.Crosses a d} {hbc : CurveFamily.Crosses b c}
  {hbd : CurveFamily.Crosses b d} {hcd : CurveFamily.Crosses c d}

/-- **Two changes of the upper circles** compose. -/
theorem upperHom_comp (h : IsSided m f S ![a, b, c, d] {0} {1, 2, 3})
    (h₁ : IsSided m f S ![a, b, c] {0} {1, 2}) (h₂ : IsSided m f S ![a, c, d] {0} {1, 2})
    (h₃ : IsSided m f S ![a, b, d] {0} {1, 2}) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S ha hc hac Z) (t : CirclePath S ha hd had Z) :
    upperHom h₁ r q ≫ upperHom h₂ q t = upperHom h₃ r t :=
  upperHom_comp_of_ne h (i := 0) (j := 1) (l := 2) (o := 3) h₁ h₂ h₃ (by simp) (by simp) (by simp)
    (by simp) (by decide) (by decide) (by decide) r q t

/-- **Two changes of the lower circles** compose. -/
theorem lowerHom_comp (h : IsSided m f S ![a, b, c, d] {0, 1, 2} {3})
    (h₁ : IsSided m f S ![b, c, d] {0, 1} {2}) (h₂ : IsSided m f S ![a, b, d] {0, 1} {2})
    (h₃ : IsSided m f S ![a, c, d] {0, 1} {2}) (r : CirclePath S hc hd hcd Z)
    (q : CirclePath S hb hd hbd Z) (t : CirclePath S ha hd had Z) :
    lowerHom h₁ r q ≫ lowerHom h₂ q t = lowerHom h₃ r t :=
  lowerHom_comp_of_ne h (i := 0) (j := 1) (l := 2) (o := 3) h₁ h₂ h₃ (by simp) (by simp) (by simp)
    (by simp) (by decide) (by decide) (by decide) r q t

/-- **Changes of the lower and of the upper circles** commute. -/
theorem lowerHom_comp_upperHom (h : IsSided m f S ![a, b, c, d] {0, 1} {2, 3})
    (h₁ : IsSided m f S ![a, b, c] {0, 1} {2}) (h₂ : IsSided m f S ![a, c, d] {0} {1, 2})
    (h₃ : IsSided m f S ![b, c, d] {0} {1, 2}) (h₄ : IsSided m f S ![a, b, d] {0, 1} {2})
    (r : CirclePath S hb hc hbc Z) (q : CirclePath S ha hc hac Z) (q' : CirclePath S hb hd hbd Z)
    (t : CirclePath S ha hd had Z) :
    lowerHom h₁ r q ≫ upperHom h₂ q t = upperHom h₃ r q' ≫ lowerHom h₄ q' t :=
  comm_of_ne h (i := 0) (j := 1) (l := 2) (o := 3) h₁ h₂ h₃ h₄ (by simp) (by simp) (by simp)
    (by simp) (by decide) (by decide) r q q' t

end Four

end FurtherProofs.FloerNaturality
