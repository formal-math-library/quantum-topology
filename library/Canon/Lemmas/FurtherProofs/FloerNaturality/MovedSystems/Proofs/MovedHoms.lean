/-
Diffeomorphisms of a surface that fix the basepoints carry the maps of families of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedRules
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.CircleHoms

/-!
# Moved families of circles

A diffeomorphism of the surface of a diagram that preserves the orientation and the basepoints
carries each family of circles to its image, and the discs and triangles of the one to those of the
other.  So the relabelling of the generators is a morphism of complexes.  It commutes with
continuation maps, with the identifications over different complex structures and with the maps of
changes of the circles.

## Main definition

* `FurtherProofs.FloerNaturality.movedHom`: the morphism.

## Main results

* `FurtherProofs.FloerNaturality.pathIso_comp_movedHom`,
  `FurtherProofs.FloerNaturality.transport_comp_movedHom`: changes of the path.
* `FurtherProofs.FloerNaturality.exists_isUpperRule_moved`,
  `FurtherProofs.FloerNaturality.exists_isLowerRule_moved`: triangle maps are carried along.
* `FurtherProofs.FloerNaturality.upperHom_comp_movedHom`,
  `FurtherProofs.FloerNaturality.lowerHom_comp_movedHom`: changes of the circles.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Relabel

/-- The image of a set, for an equivalence of the set with another one. -/
theorem image_eq_of_equiv {A B : Type*} {g : A → B} {S : Set A} {T : Set B} {e : S ≃ T}
    (he : ∀ x, (e x).1 = g x.1) : g '' S = T := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact he ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2
  · intro hy
    exact ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, (he _).symm.trans (by simp)⟩

/-- Each map of chains has a corresponding one for relabelled generators. -/
theorem exists_comp_relabel {R G G' H H' : Type*} [CommRing R] {L : Set ℤ} (e : G ≃ G')
    (e' : H ≃ H') (φ : (G × L →₀ R) →ₗ[R] (H × L →₀ R)) :
    ∃ ψ, ψ ∘ₗ relabel R L e = relabel R L e' ∘ₗ φ := by
  refine ⟨relabel R L e' ∘ₗ φ ∘ₗ relabel R L e.symm, ?_⟩
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← relabel_trans, e.self_trans_symm]
  exact congrArg _ (LinearMap.ext fun z => congrArg φ
    (LinearMap.ext_iff.1 (Finsupp.lmapDomain_id _ _) z))

end Relabel

section Data

variable {D : PointedDiagram} {S : Set D.Generator} [Fact (1 ≤ (3 : ℝ≥0∞))] (m : Fin D.k)
  (f : Flavour) (hk : D.k = 1) {X Y : MarkedSurface D.Surface} (r : PathDatum S X)
  {A B : AnalyticData D} (hr : (markedData X A).IsPath r.2.1)

/-- Continuation maps do not depend on the data of the paths. -/
theorem pathIso_of_data (hS : IsDiscSetting D f S) (q : PathDatum S X)
    (hq : (markedData X B).IsPath q.2.1) :
    pathIso m f hk hS (⟨A, r.2.1, hr, r.2.2.2⟩ : PathDatum S X)
      (⟨B, q.2.1, hq, q.2.2.2⟩ : PathDatum S X) = pathIso m f hk hS r q := by
  have h := pathIso_trans m f hk hS r ⟨A, r.2.1, hr, r.2.2.2⟩ ⟨B, q.2.1, hq, q.2.2.2⟩
  have h' := pathIso_trans m f hk hS r q ⟨B, q.2.1, hq, q.2.2.2⟩
  rw [pathIso_data m f hk hS r hr] at h
  rw [pathIso_data m f hk hS q hq] at h'
  exact (Iso.refl_trans _).symm.trans (h.trans (h'.symm.trans (Iso.trans_refl _)))

/-- Nor do the identifications over different marked surfaces. -/
theorem transport_of_data (hS : IsClassClosed D S) (hord : HasDomainOrder D S) (q : PathDatum S Y)
    (hq : (markedData Y B).IsPath q.2.1) :
    transport m f hk hS hord (⟨A, r.2.1, hr, r.2.2.2⟩ : PathDatum S X)
      (⟨B, q.2.1, hq, q.2.2.2⟩ : PathDatum S Y) = transport m f hk hS hord r q := by
  have hr' := (transport_eq_pathIso m f hk hS hord r ⟨A, r.2.1, hr, r.2.2.2⟩).trans
    (pathIso_data m f hk (hord.isDiscSetting hS) r hr)
  have hq' := (transport_eq_pathIso m f hk hS hord q ⟨B, q.2.1, hq, q.2.2.2⟩).trans
    (pathIso_data m f hk (hord.isDiscSetting hS) q hq)
  have h := transport_trans m f hk hS hord r ⟨A, r.2.1, hr, r.2.2.2⟩ ⟨B, q.2.1, hq, q.2.2.2⟩
  have h' := transport_trans m f hk hS hord r q ⟨B, q.2.1, hq, q.2.2.2⟩
  rw [hr'] at h
  rw [hq'] at h'
  exact (Iso.refl_trans _).symm.trans (h.trans (h'.symm.trans (Iso.trans_refl _)))

end Data

section Marked

variable {D : PointedDiagram} {X : MarkedSurface D.Surface} {S : Set D.Generator}
  {T : Set (markedDiagram D X).Generator} {e : S ≃ T}
  (he : ∀ x, (e x).1 = markedGenerator D X x.1) {m : Fin D.k} {f : Flavour}
  {Y Z : MarkedSurface X.Carrier}
include he

/-- The map of the generators is a chain map. -/
theorem isEquivariantChainMap_through (P : (markedDiagram (markedDiagram D X) Y).target.Path D.d) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S (markedThrough X Y) P) f.levels)
      (lowerLevel (ZMod 2) T f.levels)
      (levelDifferential (markedCount (D := markedDiagram D X) m T Y P) f.levels)
      (relabel (ZMod 2) f.levels e) := by
  obtain rfl := image_eq_of_equiv he
  obtain rfl : e = (markedGenerator D X).image S := Equiv.ext fun x => Subtype.ext (he x)
  exact isEquivariantChainMap_relabel _ (markedCount_through m P)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {hk : D.k = 1} (r' : PathDatum (D := markedDiagram D X) T Y)

/-- A path over a surface that is marked by a marked surface is a path of the diagram. -/
theorem exists_pathDatum_eq : ∃ r : PathDatum S (markedThrough X Y), r.2.1 = r'.2.1 := by
  obtain rfl := image_eq_of_equiv he
  exact ⟨throughDatum r', rfl⟩

variable {r'} {r : PathDatum S (markedThrough X Y)} (hr : r.2.1 = r'.2.1)
include hr

/-- Continuation maps are natural. -/
theorem pathIso_comp_through {q' : PathDatum (D := markedDiagram D X) T Y}
    {q : PathDatum S (markedThrough X Y)} (hq : q.2.1 = q'.2.1) {hS : IsDiscSetting D f S}
    {hT : IsDiscSetting (markedDiagram D X) f T} {h h'} :
    (pathIso m f hk hS r q).hom ≫ VariableComplex.homMk
        (C := lowComplex m f S (markedThrough X Y) q.2.1)
        (C' := lowComplex (D := markedDiagram D X) m f T Y q'.2.1)
        (relabel (ZMod 2) f.levels e) h' =
      VariableComplex.homMk (C := lowComplex m f S (markedThrough X Y) r.2.1)
        (C' := lowComplex (D := markedDiagram D X) m f T Y r'.2.1) (relabel (ZMod 2) f.levels e) h ≫
          (pathIso (D := markedDiagram D X) m f hk hT r' q').hom := by
  obtain rfl := image_eq_of_equiv he
  obtain rfl : e = (markedGenerator D X).image S := Equiv.ext fun x => Subtype.ext (he x)
  obtain ⟨A, J, hJ⟩ := r
  obtain ⟨B, K, hK⟩ := q
  obtain rfl : J = r'.2.1 := hr
  obtain rfl : K = q'.2.1 := hq
  have h := pathIso_through m f hk hS r' q'
  rw [← pathIso_of_data m f hk (throughDatum r') hJ.1 hS (throughDatum q') hK.1] at h
  exact h

/-- The identifications over different marked surfaces are natural. -/
theorem transport_comp_through {q' : PathDatum (D := markedDiagram D X) T Z}
    {q : PathDatum S (markedThrough X Z)} (hq : q.2.1 = q'.2.1) {hS : IsClassClosed D S}
    {hord : HasDomainOrder D S} {hS' : IsClassClosed (markedDiagram D X) T}
    {hord' : HasDomainOrder (markedDiagram D X) T} {h h'} :
    (transport m f hk hS hord r q).hom ≫ VariableComplex.homMk
        (C := lowComplex m f S (markedThrough X Z) q.2.1)
        (C' := lowComplex (D := markedDiagram D X) m f T Z q'.2.1)
        (relabel (ZMod 2) f.levels e) h' =
      VariableComplex.homMk (C := lowComplex m f S (markedThrough X Y) r.2.1)
        (C' := lowComplex (D := markedDiagram D X) m f T Y r'.2.1) (relabel (ZMod 2) f.levels e) h ≫
          (transport (D := markedDiagram D X) m f hk hS' hord' r' q').hom := by
  obtain rfl := image_eq_of_equiv he
  obtain rfl : e = (markedGenerator D X).image S := Equiv.ext fun x => Subtype.ext (he x)
  obtain ⟨A, J, hJ⟩ := r
  obtain ⟨B, K, hK⟩ := q
  obtain rfl : J = r'.2.1 := hr
  obtain rfl : K = q'.2.1 := hq
  have h := transport_through m f hk hS hord r' q'
  rw [← transport_of_data m f hk (throughDatum r') hJ.1 hS hord (throughDatum q') hK.1] at h
  exact h

end Marked

section Rules

variable {N : ℕ} {M : MultiDiagram N} {X : MarkedSurface M.Surface} {Y : MarkedSurface X.Carrier}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin M.k} {f : Flavour} {S : ∀ a b : Fin N, Set (M.Generator a b)}
  {i j l : Fin N} {Δ : MultiAnalyticData M}

/-- A path over a surface that is marked by a marked surface, for the image diagram. -/
theorem exists_pathDatum_through {hij : i ≠ j} {T : Set ((markedMulti M X).Generator i j)}
    (e : S i j ≃ T) (he : ∀ x, (e x).1 = markedPoint M X i j x.1)
    (r : PathDatum (D := M.pair i j hij) (S i j) (markedThrough X Y))
    (hr : (markedData (D := M.pair i j hij) (markedThrough X Y)
      (Δ.pairData i j hij)).IsPath r.2.1) :
    ∃ r' : PathDatum (D := (markedMulti M X).pair i j hij) T Y, r.2.1 = r'.2.1 ∧
      (markedData (D := (markedMulti M X).pair i j hij) Y
        ((markedMultiData X Δ).pairData i j hij)).IsPath r'.2.1 := by
  obtain rfl := image_eq_of_equiv he
  have h : (markedData (D := (markedMulti M X).pair i j hij) Y
        ((markedMultiData X Δ).pairData i j hij)).IsPath r.2.1 := by
    refine (isNearlySymmetricPathFor_markedMultiData (M := markedMulti M X) Y (markedMultiData X Δ)
      hij).1 ?_
    rw [markedMultiData_through]
    exact (isNearlySymmetricPathFor_markedMultiData (markedThrough X Y) Δ hij).2 hr
  exact ⟨⟨_, r.2.1, h, (image_markedGenerator_through (D := M.pair i j hij) (S i j) Y).symm ▸
    r.2.2.2⟩, rfl, h⟩

variable {T' : Set ((markedMulti M X).Generator i l)} {e' : S i l ≃ T'}
  (he' : ∀ x, (e' x).1 = markedPoint M X i l x.1)
include he'

/-- Changes of the upper circles, for the image diagram. -/
theorem exists_isUpperMap_through {T : Set ((markedMulti M X).Generator i j)} {e : S i j ≃ T}
    (he : ∀ x, (e x).1 = markedPoint M X i j x.1)
    {φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {ψ : (T × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (T' × f.levels →₀ ZMod 2)}
    (h : ψ ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ) {hjl : j ≠ l}
    {P R : MarkedPath (markedThrough X Y)}
    (hφ : IsUpperRule hjl m f S (markedThrough X Y) Δ P R φ) :
    ∃ χ, IsUpperMap (markedMultiData (M := markedMulti M X) Y (markedMultiData X Δ)) m f hjl P R χ ∧
      IsReadOn (M := markedMulti M X) Y ψ χ := by
  obtain rfl := image_eq_of_equiv he
  obtain rfl := image_eq_of_equiv he'
  obtain rfl : e = (markedPoint M X i j).image (S i j) := Equiv.ext fun x => Subtype.ext (he x)
  obtain rfl : e' = (markedPoint M X i l).image (S i l) := Equiv.ext fun x => Subtype.ext (he' x)
  exact (isUpperRule_through_iff h).1 hφ

/-- Changes of the lower circles, for the image diagram. -/
theorem exists_isLowerMap_through {T : Set ((markedMulti M X).Generator j l)} {e : S j l ≃ T}
    (he : ∀ x, (e x).1 = markedPoint M X j l x.1)
    {φ : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {ψ : (T × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (T' × f.levels →₀ ZMod 2)}
    (h : ψ ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ) {hij : i ≠ j}
    {P R : MarkedPath (markedThrough X Y)}
    (hφ : IsLowerRule hij m f S (markedThrough X Y) Δ P R φ) :
    ∃ χ, IsLowerMap (markedMultiData (M := markedMulti M X) Y (markedMultiData X Δ)) m f hij P R χ ∧
      IsReadOn (M := markedMulti M X) Y ψ χ := by
  obtain rfl := image_eq_of_equiv he
  obtain rfl := image_eq_of_equiv he'
  obtain rfl : e = (markedPoint M X j l).image (S j l) := Equiv.ext fun x => Subtype.ext (he x)
  obtain rfl : e' = (markedPoint M X i l).image (S i l) := Equiv.ext fun x => Subtype.ext (he' x)
  exact (isLowerRule_through_iff h).1 hφ

end Rules

/-- The diagram `E`, with its basepoints given by an equal function. -/
abbrev repoint (E : PointedDiagram) (w : Fin E.k → E.Surface) (h : w = E.w) : PointedDiagram :=
  { E with
    w := w
    w_injective := h ▸ E.w_injective
    w_notMem := h ▸ E.w_notMem
    lower_component := h ▸ E.lower_component
    upper_component := h ▸ E.upper_component }

section Moved

variable {E : PointedDiagram} {X : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
  (hor : IsOrientationPreservingOn X univ) {w : Fin E.k → E.Surface} (hw : w = E.w)
  (hX : X ∘ E.w = w) {S : TupleSystem E} {S' : TupleSystem (repoint E w hw)} {m : Fin E.k}
  {f : Flavour} [Fact (1 ≤ (3 : ℝ≥0∞))] {Y Z : MarkedSurface E.Surface}

section Pair

variable {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hx : CurveFamily.Crosses a b} {ha' : IsDiagramFamily (repoint E w hw) fun i => X ∘ a i}
  {hb' : IsDiagramFamily (repoint E w hw) fun i => X ∘ b i}
  {hx' : CurveFamily.Crosses (fun i => X ∘ a i) fun i => X ∘ b i}
  {e : {x : (withCircles ha hb hx).Generator | x.1 ∈ S a b} ≃
    {x : (withCircles ha' hb' hx').Generator | x.1 ∈ S' (fun i => X ∘ a i) fun i => X ∘ b i}}
  (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
  {r' : CirclePath (E := repoint E w hw) S' ha' hb' hx' Y}
  {r : CirclePath S ha hb hx (markedThrough ⟨E.Surface, X, hor⟩ Y)} (hr : r.2.1 = r'.2.1)

include hX he in
variable (r') in
/-- A path for the images of the circles is a path for the circles. -/
theorem exists_circlePath_eq :
    ∃ r : CirclePath S ha hb hx (markedThrough ⟨E.Surface, X, hor⟩ Y), r.2.1 = r'.2.1 := by
  subst hX
  exact exists_pathDatum_eq (D := withCircles ha hb hx) (X := ⟨E.Surface, X, hor⟩)
    (fun x => Subtype.ext (he x)) r'

include hX he hr in
/-- The map of the generators is a chain map. -/
theorem isEquivariantChainMap_moved :
    IsEquivariantChainMap (circleComplex m f r).variableMap (circleComplex m f r).differential
      (circleComplex (E := repoint E w hw) m f r').variableMap
      (circleComplex (E := repoint E w hw) m f r').differential (relabel (ZMod 2) f.levels e) := by
  subst hX
  have key : ∀ P : (markedDiagram (withCircles ha' hb' hx') Y).target.Path E.d, r.2.1 = P →
      IsEquivariantChainMap (circleComplex m f r).variableMap (circleComplex m f r).differential
        (lowerLevel (ZMod 2) {x : (withCircles ha' hb' hx').Generator |
          x.1 ∈ S' (fun i => X ∘ a i) fun i => X ∘ b i} f.levels)
        (levelDifferential (markedCount (D := withCircles ha' hb' hx') m
          {x | x.1 ∈ S' (fun i => X ∘ a i) fun i => X ∘ b i} Y P) f.levels)
        (relabel (ZMod 2) f.levels e) := by
    rintro _ rfl
    exact isEquivariantChainMap_through (D := withCircles ha hb hx) (X := ⟨E.Surface, X, hor⟩)
      (fun x => Subtype.ext (he x)) r.2.1
  exact key _ hr

variable (m f) in
/-- The morphism of complexes that carries the generators along. -/
def movedHom : circleComplex m f r ⟶ circleComplex (E := repoint E w hw) m f r' :=
  VariableComplex.homMk (relabel (ZMod 2) f.levels e) (isEquivariantChainMap_moved hor hw hX he hr)

/-- Continuation maps are natural. -/
theorem pathIso_comp_movedHom {q' : CirclePath (E := repoint E w hw) S' ha' hb' hx' Y}
    {q : CirclePath S ha hb hx (markedThrough ⟨E.Surface, X, hor⟩ Y)} (hq : q.2.1 = q'.2.1)
    {hk : E.k = 1} {hS hS'} :
    (pathIso (D := withCircles ha hb hx) m f hk hS r q).hom ≫ movedHom hor hw hX m f he hq =
      movedHom hor hw hX m f he hr ≫
        (pathIso (D := withCircles ha' hb' hx') m f hk hS' r' q').hom := by
  subst hX
  exact pathIso_comp_through (D := withCircles ha hb hx) (X := ⟨E.Surface, X, hor⟩)
    (fun x => Subtype.ext (he x)) hr hq

/-- The identifications over different marked surfaces are natural. -/
theorem transport_comp_movedHom {q' : CirclePath (E := repoint E w hw) S' ha' hb' hx' Z}
    {q : CirclePath S ha hb hx (markedThrough ⟨E.Surface, X, hor⟩ Z)} (hq : q.2.1 = q'.2.1)
    {hk : E.k = 1} {hS hord hS' hord'} :
    (transport (D := withCircles ha hb hx) m f hk hS hord r q).hom ≫ movedHom hor hw hX m f he hq =
      movedHom hor hw hX m f he hr ≫
        (transport (D := withCircles ha' hb' hx') m f hk hS' hord' r' q').hom := by
  subst hX
  exact transport_comp_through (D := withCircles ha hb hx) (X := ⟨E.Surface, X, hor⟩)
    (fun x => Subtype.ext (he x)) hr hq

end Pair

section Families

variable {N : ℕ} {c : Fin N → CircleFamily E} (hc : AreFamilies E c)
  (hc' : AreFamilies (repoint E w hw) fun a i => X ∘ c a i) {i j l : Fin N}
  {Δ : MultiAnalyticData hc.multi}

include hX in
/-- **Changes of the upper circles are carried along.** -/
theorem exists_isUpperRule_moved {hij : i ≠ j} {hil : i ≠ l} {hjl : j ≠ l}
    {e : hc.gens S i j ≃ hc'.gens S' i j} (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {e' : hc.gens S i l ≃ hc'.gens S' i l} (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph X x.1.1)
    {r : PathDatum (D := hc.multi.pair i j hij) (hc.gens S i j)
      (markedThrough ⟨E.Surface, X, hor⟩ Y)}
    {q : PathDatum (D := hc.multi.pair i l hil) (hc.gens S i l)
      (markedThrough ⟨E.Surface, X, hor⟩ Y)} {φ : _}
    (hr : (markedData (D := hc.multi.pair i j hij) (markedThrough ⟨E.Surface, X, hor⟩ Y)
      (Δ.pairData i j hij)).IsPath r.2.1)
    (hq : (markedData (D := hc.multi.pair i l hil) (markedThrough ⟨E.Surface, X, hor⟩ Y)
      (Δ.pairData i l hil)).IsPath q.2.1)
    (hφ : IsUpperRule (M := hc.multi) hjl m f (hc.gens S) (markedThrough ⟨E.Surface, X, hor⟩ Y) Δ
      r.2.1 q.2.1 φ) :
    ∃ (Δ' : MultiAnalyticData hc'.multi)
      (r' : PathDatum (D := hc'.multi.pair i j hij) (hc'.gens S' i j) Y)
      (q' : PathDatum (D := hc'.multi.pair i l hil) (hc'.gens S' i l) Y) (ψ : _),
      r.2.1 = r'.2.1 ∧ q.2.1 = q'.2.1 ∧
      (markedData (D := hc'.multi.pair i j hij) Y (Δ'.pairData i j hij)).IsPath r'.2.1 ∧
      (markedData (D := hc'.multi.pair i l hil) Y (Δ'.pairData i l hil)).IsPath q'.2.1 ∧
      IsUpperRule (M := hc'.multi) hjl m f (hc'.gens S') Y Δ' r'.2.1 q'.2.1 ψ ∧
      ψ ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ := by
  subst hX
  obtain ⟨r', hr₁, hr'⟩ := exists_pathDatum_through (M := hc.multi) (X := ⟨E.Surface, X, hor⟩)
    (T := hc'.gens S' i j) e (fun x => Subtype.ext (he x)) r hr
  obtain ⟨q', hq₁, hq'⟩ := exists_pathDatum_through (M := hc.multi) (X := ⟨E.Surface, X, hor⟩)
    (T := hc'.gens S' i l) e' (fun x => Subtype.ext (he' x)) q hq
  obtain ⟨ψ, hψ⟩ := exists_comp_relabel e e' φ
  refine ⟨markedMultiData (M := hc.multi) ⟨E.Surface, X, hor⟩ Δ, r', q', ψ, hr₁, hq₁, hr', hq', ?_,
    hψ⟩
  rw [hr₁, hq₁] at hφ
  exact exists_isUpperMap_through (M := hc.multi) (X := ⟨E.Surface, X, hor⟩)
    (fun x => Subtype.ext (he' x)) (fun x => Subtype.ext (he x)) hψ hφ

include hX in
/-- **Changes of the lower circles are carried along.** -/
theorem exists_isLowerRule_moved {hij : i ≠ j} {hil : i ≠ l} {hjl : j ≠ l}
    {e : hc.gens S j l ≃ hc'.gens S' j l} (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {e' : hc.gens S i l ≃ hc'.gens S' i l} (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph X x.1.1)
    {r : PathDatum (D := hc.multi.pair j l hjl) (hc.gens S j l)
      (markedThrough ⟨E.Surface, X, hor⟩ Y)}
    {q : PathDatum (D := hc.multi.pair i l hil) (hc.gens S i l)
      (markedThrough ⟨E.Surface, X, hor⟩ Y)} {φ : _}
    (hr : (markedData (D := hc.multi.pair j l hjl) (markedThrough ⟨E.Surface, X, hor⟩ Y)
      (Δ.pairData j l hjl)).IsPath r.2.1)
    (hq : (markedData (D := hc.multi.pair i l hil) (markedThrough ⟨E.Surface, X, hor⟩ Y)
      (Δ.pairData i l hil)).IsPath q.2.1)
    (hφ : IsLowerRule (M := hc.multi) hij m f (hc.gens S) (markedThrough ⟨E.Surface, X, hor⟩ Y) Δ
      r.2.1 q.2.1 φ) :
    ∃ (Δ' : MultiAnalyticData hc'.multi)
      (r' : PathDatum (D := hc'.multi.pair j l hjl) (hc'.gens S' j l) Y)
      (q' : PathDatum (D := hc'.multi.pair i l hil) (hc'.gens S' i l) Y) (ψ : _),
      r.2.1 = r'.2.1 ∧ q.2.1 = q'.2.1 ∧
      (markedData (D := hc'.multi.pair j l hjl) Y (Δ'.pairData j l hjl)).IsPath r'.2.1 ∧
      (markedData (D := hc'.multi.pair i l hil) Y (Δ'.pairData i l hil)).IsPath q'.2.1 ∧
      IsLowerRule (M := hc'.multi) hij m f (hc'.gens S') Y Δ' r'.2.1 q'.2.1 ψ ∧
      ψ ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ := by
  subst hX
  obtain ⟨r', hr₁, hr'⟩ := exists_pathDatum_through (M := hc.multi) (X := ⟨E.Surface, X, hor⟩)
    (T := hc'.gens S' j l) e (fun x => Subtype.ext (he x)) r hr
  obtain ⟨q', hq₁, hq'⟩ := exists_pathDatum_through (M := hc.multi) (X := ⟨E.Surface, X, hor⟩)
    (T := hc'.gens S' i l) e' (fun x => Subtype.ext (he' x)) q hq
  obtain ⟨ψ, hψ⟩ := exists_comp_relabel e e' φ
  refine ⟨markedMultiData (M := hc.multi) ⟨E.Surface, X, hor⟩ Δ, r', q', ψ, hr₁, hq₁, hr', hq', ?_,
    hψ⟩
  rw [hr₁, hq₁] at hφ
  exact exists_isLowerMap_through (M := hc.multi) (X := ⟨E.Surface, X, hor⟩)
    (fun x => Subtype.ext (he' x)) (fun x => Subtype.ext (he x)) hψ hφ

variable {hi : IsDiagramFamily E (c i)} {hj : IsDiagramFamily E (c j)}
  {hl : IsDiagramFamily E (c l)} {hij : CurveFamily.Crosses (c i) (c j)}
  {hil : CurveFamily.Crosses (c i) (c l)} {hjl : CurveFamily.Crosses (c j) (c l)}
  {hi' : IsDiagramFamily (repoint E w hw) fun k => X ∘ c i k}
  {hj' : IsDiagramFamily (repoint E w hw) fun k => X ∘ c j k}
  {hl' : IsDiagramFamily (repoint E w hw) fun k => X ∘ c l k}
  {hij' : CurveFamily.Crosses (fun k => X ∘ c i k) fun k => X ∘ c j k}
  {hil' : CurveFamily.Crosses (fun k => X ∘ c i k) fun k => X ∘ c l k}
  {hjl' : CurveFamily.Crosses (fun k => X ∘ c j k) fun k => X ∘ c l k}
  {T T' : Set (Fin N)} (H : IsSideSetting hc.multi m f T T' (hc.gens S))
include hc' H

/-- Changes of the upper circles are natural, for three of several families. -/
private theorem upperHom_comp_movedHom_of_ne (hiT : i ∈ T) (hjT : j ∈ T') (hlT : l ∈ T')
    (hjl : j ≠ l)
    {e : {x : (withCircles hi hj hij).Generator | x.1 ∈ S (c i) (c j)} ≃
      {x : (withCircles hi' hj' hij').Generator | x.1 ∈ S' (fun k => X ∘ c i k) fun k => X ∘ c j k}}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {e' : {x : (withCircles hi hl hil).Generator | x.1 ∈ S (c i) (c l)} ≃
      {x : (withCircles hi' hl' hil').Generator | x.1 ∈ S' (fun k => X ∘ c i k) fun k => X ∘ c l k}}
    (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph X x.1.1)
    (h₁ : IsSided m f S ![c i, c j, c l] {0} {1, 2})
    (h₂ : IsSided (E := repoint E w hw) m f S'
      ![fun k => X ∘ c i k, fun k => X ∘ c j k, fun k => X ∘ c l k] {0} {1, 2})
    {r' : CirclePath (E := repoint E w hw) S' hi' hj' hij' Y}
    {r : CirclePath S hi hj hij (markedThrough ⟨E.Surface, X, hor⟩ Y)} (hr : r.2.1 = r'.2.1)
    {q' : CirclePath (E := repoint E w hw) S' hi' hl' hil' Y}
    {q : CirclePath S hi hl hil (markedThrough ⟨E.Surface, X, hor⟩ Y)} (hq : q.2.1 = q'.2.1) :
    upperHom h₁ r q ≫ movedHom hor hw hX m f he' hq =
      movedHom hor hw hX m f he hr ≫ upperHom (E := repoint E w hw) h₂ r' q' := by
  have nij := H.ne i hiT j hjT
  have nil := H.ne i hiT l hlT
  obtain ⟨Δ, r₀, q₀, φ, hr₀, hq₀, hφ⟩ := H.hasMaps_upper (hij := nij) (hjl := hjl) (hil := nil) hjT
    hlT (markedThrough ⟨E.Surface, X, hor⟩ Y)
  obtain ⟨Δ', r₀', q₀', ψ, er, eq, hr₀', hq₀', hψ, hφψ⟩ := exists_isUpperRule_moved hor hw hX hc hc'
    (S' := S') (e := e) (e' := e') he he' hr₀ hq₀ hφ
  obtain ⟨k₁, e₁⟩ := upperHom_eq_homMk (hi := hi) (hj := hj) (hl := hl) hc h₁ nij hjl nil hr₀ hq₀ hφ
  obtain ⟨k₂, e₂⟩ := upperHom_eq_homMk (E := repoint E w hw) (hi := hi') (hj := hj') (hl := hl') hc'
    h₂ nij hjl nil hr₀' hq₀' hψ
  have sq : upperHom h₁ r₀ q₀ ≫ movedHom hor hw hX m f he' eq =
      movedHom hor hw hX m f he er ≫ upperHom (E := repoint E w hw) h₂ r₀' q₀' := by
    rw [e₁, e₂]
    refine (VariableComplex.homMk_comp _ _).trans
      (Eq.trans ?_ (VariableComplex.homMk_comp _ _).symm)
    congr 1
    exact hφψ.symm
  rw [← pathIso_comp_upperHom h₁ r r₀ q, ← upperHom_comp_pathIso h₁ r₀ q₀ q,
    ← pathIso_comp_upperHom (E := repoint E w hw) h₂ r' r₀' q',
    ← upperHom_comp_pathIso (E := repoint E w hw) h₂ r₀' q₀' q']
  exact ((CommSq.mk (pathIso_comp_movedHom hor hw hX he hr er)).horiz_comp
    ((CommSq.mk sq).horiz_comp ⟨pathIso_comp_movedHom hor hw hX he' eq hq⟩)).w

/-- Changes of the lower circles are natural, for three of several families. -/
private theorem lowerHom_comp_movedHom_of_ne (hiT : i ∈ T) (hjT : j ∈ T) (hlT : l ∈ T')
    (hij : i ≠ j)
    {e : {x : (withCircles hj hl hjl).Generator | x.1 ∈ S (c j) (c l)} ≃
      {x : (withCircles hj' hl' hjl').Generator | x.1 ∈ S' (fun k => X ∘ c j k) fun k => X ∘ c l k}}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {e' : {x : (withCircles hi hl hil).Generator | x.1 ∈ S (c i) (c l)} ≃
      {x : (withCircles hi' hl' hil').Generator | x.1 ∈ S' (fun k => X ∘ c i k) fun k => X ∘ c l k}}
    (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph X x.1.1)
    (h₁ : IsSided m f S ![c i, c j, c l] {0, 1} {2})
    (h₂ : IsSided (E := repoint E w hw) m f S'
      ![fun k => X ∘ c i k, fun k => X ∘ c j k, fun k => X ∘ c l k] {0, 1} {2})
    {r' : CirclePath (E := repoint E w hw) S' hj' hl' hjl' Y}
    {r : CirclePath S hj hl hjl (markedThrough ⟨E.Surface, X, hor⟩ Y)} (hr : r.2.1 = r'.2.1)
    {q' : CirclePath (E := repoint E w hw) S' hi' hl' hil' Y}
    {q : CirclePath S hi hl hil (markedThrough ⟨E.Surface, X, hor⟩ Y)} (hq : q.2.1 = q'.2.1) :
    lowerHom h₁ r q ≫ movedHom hor hw hX m f he' hq =
      movedHom hor hw hX m f he hr ≫ lowerHom (E := repoint E w hw) h₂ r' q' := by
  have njl := H.ne j hjT l hlT
  have nil := H.ne i hiT l hlT
  obtain ⟨Δ, r₀, q₀, φ, hr₀, hq₀, hφ⟩ := H.hasMaps_lower (hij := hij) (hjl := njl) (hil := nil) hiT
    hjT (markedThrough ⟨E.Surface, X, hor⟩ Y)
  obtain ⟨Δ', r₀', q₀', ψ, er, eq, hr₀', hq₀', hψ, hφψ⟩ := exists_isLowerRule_moved hor hw hX hc hc'
    (S' := S') (e := e) (e' := e') he he' hr₀ hq₀ hφ
  obtain ⟨k₁, e₁⟩ := lowerHom_eq_homMk (hi := hi) (hj := hj) (hl := hl) hc h₁ hij njl nil hr₀ hq₀ hφ
  obtain ⟨k₂, e₂⟩ := lowerHom_eq_homMk (E := repoint E w hw) (hi := hi') (hj := hj') (hl := hl') hc'
    h₂ hij njl nil hr₀' hq₀' hψ
  have sq : lowerHom h₁ r₀ q₀ ≫ movedHom hor hw hX m f he' eq =
      movedHom hor hw hX m f he er ≫ lowerHom (E := repoint E w hw) h₂ r₀' q₀' := by
    rw [e₁, e₂]
    refine (VariableComplex.homMk_comp _ _).trans
      (Eq.trans ?_ (VariableComplex.homMk_comp _ _).symm)
    congr 1
    exact hφψ.symm
  rw [← pathIso_comp_lowerHom h₁ r r₀ q, ← lowerHom_comp_pathIso h₁ r₀ q₀ q,
    ← pathIso_comp_lowerHom (E := repoint E w hw) h₂ r' r₀' q',
    ← lowerHom_comp_pathIso (E := repoint E w hw) h₂ r₀' q₀' q']
  exact ((CommSq.mk (pathIso_comp_movedHom hor hw hX he hr er)).horiz_comp
    ((CommSq.mk sq).horiz_comp ⟨pathIso_comp_movedHom hor hw hX he' eq hq⟩)).w

end Families

section Three

variable {a b c : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hc : IsDiagramFamily E c} {hx : CurveFamily.Crosses a b} {hy : CurveFamily.Crosses a c}
  {hz : CurveFamily.Crosses b c} {ha' : IsDiagramFamily (repoint E w hw) fun i => X ∘ a i}
  {hb' : IsDiagramFamily (repoint E w hw) fun i => X ∘ b i}
  {hc' : IsDiagramFamily (repoint E w hw) fun i => X ∘ c i}
  {hx' : CurveFamily.Crosses (fun i => X ∘ a i) fun i => X ∘ b i}
  {hy' : CurveFamily.Crosses (fun i => X ∘ a i) fun i => X ∘ c i}
  {hz' : CurveFamily.Crosses (fun i => X ∘ b i) fun i => X ∘ c i}
  {e' : {x : (withCircles ha hc hy).Generator | x.1 ∈ S a c} ≃
    {x : (withCircles ha' hc' hy').Generator | x.1 ∈ S' (fun i => X ∘ a i) fun i => X ∘ c i}}
  (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph X x.1.1)
  {q' : CirclePath (E := repoint E w hw) S' ha' hc' hy' Y}
  {q : CirclePath S ha hc hy (markedThrough ⟨E.Surface, X, hor⟩ Y)} (hq : q.2.1 = q'.2.1)

/-- **Changes of the upper circles are natural.** -/
theorem upperHom_comp_movedHom (h₁ : IsSided m f S ![a, b, c] {0} {1, 2})
    (h₂ : IsSided (E := repoint E w hw) m f S'
      ![fun i => X ∘ a i, fun i => X ∘ b i, fun i => X ∘ c i] {0} {1, 2})
    {e : {x : (withCircles ha hb hx).Generator | x.1 ∈ S a b} ≃
      {x : (withCircles ha' hb' hx').Generator | x.1 ∈ S' (fun i => X ∘ a i) fun i => X ∘ b i}}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {r' : CirclePath (E := repoint E w hw) S' ha' hb' hx' Y}
    {r : CirclePath S ha hb hx (markedThrough ⟨E.Surface, X, hor⟩ Y)} (hr : r.2.1 = r'.2.1) :
    upperHom h₁ r q ≫ movedHom hor hw hX m f he' hq =
      movedHom hor hw hX m f he hr ≫ upperHom (E := repoint E w hw) h₂ r' q' := by
  have hF : AreFamilies (repoint E w hw) fun x i => X ∘ ![a, b, c] x i := by
    have h := h₂.choose
    rwa [show ![fun i => X ∘ a i, fun i => X ∘ b i, fun i => X ∘ c i] =
      fun x i => X ∘ ![a, b, c] x i from funext fun x => by fin_cases x <;> rfl] at h
  exact upperHom_comp_movedHom_of_ne hor hw hX (c := ![a, b, c]) (i := 0) (j := 1) (l := 2)
    h₁.choose hF h₁.choose_spec (by simp) (by simp) (by simp) (by decide) he he' h₁ h₂ hr hq

/-- **Changes of the lower circles are natural.** -/
theorem lowerHom_comp_movedHom (h₁ : IsSided m f S ![a, b, c] {0, 1} {2})
    (h₂ : IsSided (E := repoint E w hw) m f S'
      ![fun i => X ∘ a i, fun i => X ∘ b i, fun i => X ∘ c i] {0, 1} {2})
    {e : {x : (withCircles hb hc hz).Generator | x.1 ∈ S b c} ≃
      {x : (withCircles hb' hc' hz').Generator | x.1 ∈ S' (fun i => X ∘ b i) fun i => X ∘ c i}}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {r' : CirclePath (E := repoint E w hw) S' hb' hc' hz' Y}
    {r : CirclePath S hb hc hz (markedThrough ⟨E.Surface, X, hor⟩ Y)} (hr : r.2.1 = r'.2.1) :
    lowerHom h₁ r q ≫ movedHom hor hw hX m f he' hq =
      movedHom hor hw hX m f he hr ≫ lowerHom (E := repoint E w hw) h₂ r' q' := by
  have hF : AreFamilies (repoint E w hw) fun x i => X ∘ ![a, b, c] x i := by
    have h := h₂.choose
    rwa [show ![fun i => X ∘ a i, fun i => X ∘ b i, fun i => X ∘ c i] =
      fun x i => X ∘ ![a, b, c] x i from funext fun x => by fin_cases x <;> rfl] at h
  exact lowerHom_comp_movedHom_of_ne hor hw hX (c := ![a, b, c]) (i := 0) (j := 1) (l := 2)
    h₁.choose hF h₁.choose_spec (by simp) (by simp) (by simp) (by decide) he he' h₁ h₂ hr hq

end Three

end Moved

end FurtherProofs.FloerNaturality
