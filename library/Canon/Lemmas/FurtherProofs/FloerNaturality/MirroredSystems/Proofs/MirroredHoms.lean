/-
Diffeomorphisms that reverse the orientation carry the maps of families of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.MirroredPaths

/-!
# Mirrored families of circles

A diffeomorphism of the surface of a diagram that reverses the orientation and preserves the
basepoints carries two families of circles to their images in the other order.  The relabelling of
the generators is a morphism of complexes, which commutes with continuation maps and with the
identifications over different complex structures.  It carries the maps of changes of the upper
circles to those of changes of the lower circles, and conversely.

## Main definitions

* `FurtherProofs.FloerNaturality.mirrorMulti`: the image of a multi-diagram.
* `FurtherProofs.FloerNaturality.mirrorHom`: the morphism.

## Main results

* `FurtherProofs.FloerNaturality.pathIso_comp_mirrorHom`,
  `FurtherProofs.FloerNaturality.transport_comp_mirrorHom`: changes of the path.
* `FurtherProofs.FloerNaturality.isTurnRule_mirror`,
  `FurtherProofs.FloerNaturality.isLowTurnRule_mirror`: triangle maps are carried along.
* `FurtherProofs.FloerNaturality.upperHom_comp_mirrorHom`,
  `FurtherProofs.FloerNaturality.lowerHom_comp_mirrorHom`: changes of the circles.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Maps that correspond to each other after one relabelling and after another one. -/
theorem comp_relabel_trans {R G G₁ G₂ H H₁ H₂ : Type*} [CommRing R] {L : Set ℤ} {e : G ≃ G₁}
    {e₁ : G₁ ≃ G₂} {e' : H ≃ H₁} {e₁' : H₁ ≃ H₂} {φ : (G × L →₀ R) →ₗ[R] (H × L →₀ R)}
    {ψ : (G₁ × L →₀ R) →ₗ[R] (H₁ × L →₀ R)} {χ : (G₂ × L →₀ R) →ₗ[R] (H₂ × L →₀ R)}
    (h : ψ ∘ₗ relabel R L e = relabel R L e' ∘ₗ φ)
    (h' : χ ∘ₗ relabel R L e₁ = relabel R L e₁' ∘ₗ ψ) :
    χ ∘ₗ relabel R L (e.trans e₁) = relabel R L (e'.trans e₁') ∘ₗ φ := by
  rw [relabel_trans, relabel_trans, ← LinearMap.comp_assoc, h', LinearMap.comp_assoc, h,
    LinearMap.comp_assoc]

/-- Each map of chains of relabelled generators corresponds to one. -/
theorem exists_relabel_comp {R G G' H H' : Type*} [CommRing R] {L : Set ℤ} (e : G ≃ G')
    (e' : H ≃ H') (ψ : (G' × L →₀ R) →ₗ[R] (H' × L →₀ R)) :
    ∃ φ, ψ ∘ₗ relabel R L e = relabel R L e' ∘ₗ φ := by
  let g := LinearEquiv.ofBijective _ (bijective_relabel (R := R) (L := L) e')
  exact ⟨g.symm ∘ₗ ψ ∘ₗ relabel R L e, LinearMap.ext fun x => (g.apply_symm_apply _).symm⟩

section Multi

variable {N : ℕ} (M : MultiDiagram N) {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] [Nonempty S'] (ρ : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
  (hρ : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ p : ℂ →L[ℝ] ℂ).det < 0)

/-- The image of a multi-diagram under a diffeomorphism that reverses the orientation. -/
abbrev mirrorMulti : MultiDiagram N where
  two_le := M.two_le
  genus := M.genus
  k := M.k
  d := M.d
  d_add_one := M.d_add_one
  d_pos := M.d_pos
  Surface := S'
  isOfType := M.isOfType.of_homeomorph ρ.toHomeomorph
  curve a i := ρ ∘ M.curve a i
  w := ρ ∘ M.w
  curve_isSmoothEmbedding a i :=
    isSmoothEmbedding_comp_surfaceDiffeomorph ρ (M.curve_isSmoothEmbedding a i)
  curve_disjoint a i j hij := by
    simpa only [range_comp] using
      (disjoint_image_iff (f := ⇑ρ) ρ.injective).2 (M.curve_disjoint a hij)
  transverse a b hab := (mirrorDiagram (M.pair b a hab.symm) ρ hρ).transverse
  no_triple_point := (markedMulti (conjMulti M) (conjMarking (S := M.Surface) ρ hρ)).no_triple_point
  w_injective := ρ.injective.comp M.w_injective
  w_notMem := (markedMulti (conjMulti M) (conjMarking (S := M.Surface) ρ hρ)).w_notMem
  component := (markedMulti (conjMulti M) (conjMarking (S := M.Surface) ρ hρ)).component

variable {M ρ hρ} {Y : MarkedSurface S'}

/-- The generators on the conjugates of marked surfaces. -/
theorem conjCorner_markedPoint {i j : Fin N} {x : M.Generator j i}
    {x' : (mirrorMulti M ρ hρ).Generator i j} (h : x'.1 = symmetricHomeomorph ρ x.1) :
    conjCorner (markedMulti (mirrorMulti M ρ hρ) Y) i j
        (markedPoint (mirrorMulti M ρ hρ) Y i j x') =
      markedPoint M (mirrorMarked ρ hρ Y) j i x :=
  Subtype.ext ((map_mirror Y x.1).trans (congrArg (fun y => symHomeomorph (toConj Y.Carrier) M.d
    (symmetricHomeomorph Y.map y)) h.symm)).symm

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin M.k} {f f₁ f₂ : Flavour} {i j l : Fin N}
  {Δ : MultiAnalyticData M} {Δ' : MultiAnalyticData (mirrorMulti M ρ hρ)}
  (hΔ : markedMultiData (mirrorMarked ρ hρ Y) Δ = conjMultiData (markedMultiData Y Δ'))

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Maps that correspond to a map on the conjugate of a marked surface are read there. -/
theorem exists_isReadOn_mirror {a b a' b' : Fin N} {S₁ : Set (M.Generator b a)}
    {S₂ : Set (M.Generator b' a')} {T₁ : Set ((mirrorMulti M ρ hρ).Generator a b)}
    {T₂ : Set ((mirrorMulti M ρ hρ).Generator a' b')} {e : S₁ ≃ T₁} {e' : S₂ ≃ T₂}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph ρ x.1.1)
    (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph ρ x.1.1)
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₂ × f.levels →₀ ZMod 2)}
    {φ' : (T₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (T₂ × f.levels →₀ ZMod 2)}
    (h : φ' ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ)
    {ψ : (markedPoint (mirrorMulti M ρ hρ) Y a b '' T₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint (mirrorMulti M ρ hρ) Y a' b' '' T₂ × f.levels →₀ ZMod 2)}
    (hψ : IsReadOn (M := mirrorMulti M ρ hρ) Y φ' ψ)
    (C : ∀ {V : Set ((markedMulti M (mirrorMarked ρ hρ Y)).Generator b a)}
      {V' : Set ((markedMulti M (mirrorMarked ρ hρ Y)).Generator b' a')},
      ((V × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (V' × f.levels →₀ ZMod 2)) → Prop)
    (hC : ∃ χ : (conjCorner (markedMulti (mirrorMulti M ρ hρ) Y) a b ''
        (markedPoint (mirrorMulti M ρ hρ) Y a b '' T₁) × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
        (conjCorner (markedMulti (mirrorMulti M ρ hρ) Y) a' b' ''
          (markedPoint (mirrorMulti M ρ hρ) Y a' b' '' T₂) × f.levels →₀ ZMod 2), C χ ∧
      χ ∘ₗ relabel (ZMod 2) f.levels
          ((conjCorner (markedMulti (mirrorMulti M ρ hρ) Y) a b).image _) =
        relabel (ZMod 2) f.levels
          ((conjCorner (markedMulti (mirrorMulti M ρ hρ) Y) a' b').image _) ∘ₗ ψ) :
    ∃ χ, C χ ∧ IsReadOn (mirrorMarked ρ hρ Y) φ χ := by
  have key : ∀ {V : Set ((markedMulti M (mirrorMarked ρ hρ Y)).Generator b a)}
      {V' : Set ((markedMulti M (mirrorMarked ρ hρ Y)).Generator b' a')} (g : S₁ ≃ V)
      (g' : S₂ ≃ V') (χ : (V × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (V' × f.levels →₀ ZMod 2)),
      (∀ x, (g x).1 = markedPoint M (mirrorMarked ρ hρ Y) b a x) →
      (∀ x, (g' x).1 = markedPoint M (mirrorMarked ρ hρ Y) b' a' x) → C χ →
      χ ∘ₗ relabel (ZMod 2) f.levels g = relabel (ZMod 2) f.levels g' ∘ₗ φ →
      ∃ χ, C χ ∧ IsReadOn (mirrorMarked ρ hρ Y) φ χ := by
    intro V V' g g' χ hg hg' hχ hφ
    obtain rfl := image_eq_of_equiv hg
    obtain rfl := image_eq_of_equiv hg'
    obtain rfl : g = (markedPoint M (mirrorMarked ρ hρ Y) b a).image S₁ :=
      Equiv.ext fun x => Subtype.ext (hg x)
    obtain rfl : g' = (markedPoint M (mirrorMarked ρ hρ Y) b' a').image S₂ :=
      Equiv.ext fun x => Subtype.ext (hg' x)
    exact ⟨χ, hχ, hφ⟩
  obtain ⟨χ, hχ, hχψ⟩ := hC
  refine key ((e.trans ((markedPoint (mirrorMulti M ρ hρ) Y a b).image _)).trans
      ((conjCorner (markedMulti (mirrorMulti M ρ hρ) Y) a b).image _))
    ((e'.trans ((markedPoint (mirrorMulti M ρ hρ) Y a' b').image _)).trans
      ((conjCorner (markedMulti (mirrorMulti M ρ hρ) Y) a' b').image _)) χ
    (fun x => conjCorner_markedPoint (he x)) (fun x => conjCorner_markedPoint (he' x)) hχ ?_
  exact comp_relabel_trans (comp_relabel_trans h hψ) hχψ

include hΔ

/-- **Changes of the lower circles** of the image are changes of the upper circles. -/
theorem isTurnRule_mirror {S₂ : Set (M.Generator l j)} {S₃ : Set (M.Generator l i)}
    {T₂ : Set ((mirrorMulti M ρ hρ).Generator j l)} {T₃ : Set ((mirrorMulti M ρ hρ).Generator i l)}
    (G : IsProductSetting (markedMulti (mirrorMulti M ρ hρ) Y) m f₁ f₂ f
      (torsionGenerators (markedMulti (mirrorMulti M ρ hρ) Y) m i j)
      (markedPoint (mirrorMulti M ρ hρ) Y j l '' T₂) (markedPoint (mirrorMulti M ρ hρ) Y i l '' T₃))
    {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {e : S₂ ≃ T₂}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph ρ x.1.1) {e' : S₃ ≃ T₃}
    (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph ρ x.1.1)
    {Q R : MarkedPath (M := mirrorMulti M ρ hρ) Y}
    (hQ : (markedMultiData (M := mirrorMulti M ρ hρ) Y Δ').IsRegularPath 3 j l hjl Q)
    (hR : (markedMultiData (M := mirrorMulti M ρ hρ) Y Δ').IsRegularPath 3 i l hil R)
    {φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    {φ' : (T₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (T₃ × f.levels →₀ ZMod 2)}
    (h : φ' ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ)
    (hφ : IsLowTurnRule (M := mirrorMulti M ρ hρ) hij m f T₂ T₃ Y Δ' Q R φ') :
    IsTurnRule hij.symm m f S₂ S₃ (mirrorMarked ρ hρ Y) Δ (conjStructures Q :) (conjStructures R :)
      φ := by
  obtain ⟨ψ, hψ, hφψ⟩ := hφ
  refine exists_isReadOn_mirror he he' h hφψ (fun χ => IsUpperMap (markedMultiData
    (mirrorMarked ρ hρ Y) Δ) m f hij.symm (conjStructures Q :) (conjStructures R :) χ) ?_
  rw [hΔ]
  exact exists_isUpperMap_conj hR G hQ hψ

/-- **Changes of the upper circles** of the image are changes of the lower circles. -/
theorem isLowTurnRule_mirror {S₁ : Set (M.Generator j i)} {S₃ : Set (M.Generator l i)}
    {T₁ : Set ((mirrorMulti M ρ hρ).Generator i j)} {T₃ : Set ((mirrorMulti M ρ hρ).Generator i l)}
    (G : IsProductSetting (markedMulti (mirrorMulti M ρ hρ) Y) m f₁ f₂ f
      (markedPoint (mirrorMulti M ρ hρ) Y i j '' T₁)
      (torsionGenerators (markedMulti (mirrorMulti M ρ hρ) Y) m j l)
      (markedPoint (mirrorMulti M ρ hρ) Y i l '' T₃))
    {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {e : S₁ ≃ T₁}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph ρ x.1.1) {e' : S₃ ≃ T₃}
    (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph ρ x.1.1)
    {P R : MarkedPath (M := mirrorMulti M ρ hρ) Y}
    (hP : (markedMultiData (M := mirrorMulti M ρ hρ) Y Δ').IsRegularPath 3 i j hij P)
    (hR : (markedMultiData (M := mirrorMulti M ρ hρ) Y Δ').IsRegularPath 3 i l hil R)
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    {φ' : (T₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (T₃ × f.levels →₀ ZMod 2)}
    (h : φ' ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ)
    (hφ : IsTurnRule (M := mirrorMulti M ρ hρ) hjl m f T₁ T₃ Y Δ' P R φ') :
    IsLowTurnRule hjl.symm m f S₁ S₃ (mirrorMarked ρ hρ Y) Δ (conjStructures P :)
      (conjStructures R :) φ := by
  obtain ⟨ψ, hψ, hφψ⟩ := hφ
  refine exists_isReadOn_mirror he he' h hφψ (fun χ => IsLowerMap (markedMultiData
    (mirrorMarked ρ hρ Y) Δ) m f hjl.symm (conjStructures P :) (conjStructures R :) χ) ?_
  rw [hΔ]
  exact exists_isLowerMap_conj hR G hP hψ

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The conjugate of a path of data of the image is one of the data with these conjugates. -/
theorem isPath_mirrorMulti {hij : i ≠ j} {P : MarkedPath (M := mirrorMulti M ρ hρ) Y}
    (hP : (markedData (D := (mirrorMulti M ρ hρ).pair i j hij) Y (Δ'.pairData i j hij)).IsPath P) :
    (markedData (D := M.pair j i hij.symm) (mirrorMarked ρ hρ Y)
      (Δ.pairData j i hij.symm)).IsPath (conjStructures P :) := by
  refine (isNearlySymmetricPathFor_markedMultiData (mirrorMarked ρ hρ Y) Δ hij.symm).1 ?_
  rw [hΔ]
  exact (isPath_conjStructures_iff ((markedMultiData Y Δ').pairData i j hij)).2
    ((isNearlySymmetricPathFor_markedMultiData (M := mirrorMulti M ρ hρ) Y Δ' hij).2 hP)

end Multi

section Mirrored

variable {E : PointedDiagram} {X : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
  (hdet : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X p : ℂ →L[ℝ] ℂ).det < 0) {w : Fin E.k → E.Surface}
  (hw : w = E.w) (hX : X ∘ E.w = w) {S : TupleSystem E} {S' : TupleSystem (repoint E w hw)}
  {m : Fin E.k} {f : Flavour} [Fact (1 ≤ (3 : ℝ≥0∞))] {Y Z : MarkedSurface E.Surface}

section Pair

variable {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hx : CurveFamily.Crosses a b} {ha' : IsDiagramFamily (repoint E w hw) fun i => X ∘ a i}
  {hb' : IsDiagramFamily (repoint E w hw) fun i => X ∘ b i}
  {hx' : CurveFamily.Crosses (fun i => X ∘ b i) fun i => X ∘ a i}
  {e : {x : (withCircles ha hb hx).Generator | x.1 ∈ S a b} ≃
    {x : (withCircles hb' ha' hx').Generator | x.1 ∈ S' (fun i => X ∘ b i) fun i => X ∘ a i}}
  (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
  {r' : CirclePath (E := repoint E w hw) S' hb' ha' hx' Y}
  {r : CirclePath S ha hb hx (mirrorMarked X hdet Y)} (hr : r.2.1 = (conjStructures r'.2.1 :))

include hX he in
variable (r') in
/-- The conjugate of a path for the images of the circles is a path for the circles. -/
theorem exists_circlePath_conj :
    ∃ r : CirclePath S ha hb hx (mirrorMarked X hdet Y), r.2.1 = (conjStructures r'.2.1 :) := by
  subst hX
  exact ⟨mirrorDatum (D := withCircles ha hb hx) (ρ := X) (hρ := hdet) he r', rfl⟩

include hX he hr in
/-- The map of the generators is a chain map. -/
theorem isEquivariantChainMap_mirrorHom :
    IsEquivariantChainMap (circleComplex m f r).variableMap (circleComplex m f r).differential
      (circleComplex (E := repoint E w hw) m f r').variableMap
      (circleComplex (E := repoint E w hw) m f r').differential (relabel (ZMod 2) f.levels e) := by
  subst hX
  exact isEquivariantChainMap_mirror (D := withCircles ha hb hx) (ρ := X) (hρ := hdet) he hr

variable (m f) in
/-- The morphism of complexes that carries the generators along. -/
def mirrorHom : circleComplex m f r ⟶ circleComplex (E := repoint E w hw) m f r' :=
  VariableComplex.homMk (relabel (ZMod 2) f.levels e)
    (isEquivariantChainMap_mirrorHom hdet hw hX he hr)

/-- Continuation maps are natural. -/
theorem pathIso_comp_mirrorHom {q' : CirclePath (E := repoint E w hw) S' hb' ha' hx' Y}
    {q : CirclePath S ha hb hx (mirrorMarked X hdet Y)} (hq : q.2.1 = (conjStructures q'.2.1 :))
    {hk : E.k = 1} {hS hS'} :
    (pathIso (D := withCircles ha hb hx) m f hk hS r q).hom ≫ mirrorHom hdet hw hX m f he hq =
      mirrorHom hdet hw hX m f he hr ≫
        (pathIso (D := withCircles hb' ha' hx') m f hk hS' r' q').hom := by
  subst hX
  exact pathIso_comp_mirror (D := withCircles ha hb hx) (ρ := X) (hρ := hdet) he hr hq

/-- The identifications over different marked surfaces are natural. -/
theorem transport_comp_mirrorHom {q' : CirclePath (E := repoint E w hw) S' hb' ha' hx' Z}
    {q : CirclePath S ha hb hx (mirrorMarked X hdet Z)} (hq : q.2.1 = (conjStructures q'.2.1 :))
    {hk : E.k = 1} {hS hord hS' hord'} :
    (transport (D := withCircles ha hb hx) m f hk hS hord r q).hom ≫
        mirrorHom hdet hw hX m f he hq =
      mirrorHom hdet hw hX m f he hr ≫
        (transport (D := withCircles hb' ha' hx') m f hk hS' hord' r' q').hom := by
  subst hX
  exact transport_comp_mirror (D := withCircles ha hb hx) (ρ := X) (hρ := hdet) he hr hq

end Pair

section Families

variable {N : ℕ} {c : Fin N → CircleFamily E} (hc : AreFamilies E c)
  (hc' : AreFamilies (repoint E w hw) fun a i => X ∘ c a i) {i j l : Fin N}

section Rules

variable {f₁ f₂ : Flavour} {U : TupleSystem E} {U' : TupleSystem (repoint E w hw)}
include hX

/-- **Changes of the lower circles** of the images are changes of the upper circles. -/
theorem exists_isTurnRule_mirrored {nji : j ≠ i} {nli : l ≠ i} {njl : j ≠ l}
    {e : hc.gens S i j ≃ hc'.gens S' j i} (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {e' : hc.gens U i l ≃ hc'.gens U' l i} (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph X x.1.1)
    (G : IsProductSetting (markedMulti hc'.multi Y) m f₁ f₂ f
      (torsionGenerators (markedMulti hc'.multi Y) m l j)
      (markedPoint hc'.multi Y j i '' hc'.gens S' j i)
      (markedPoint hc'.multi Y l i '' hc'.gens U' l i))
    {Δ' : MultiAnalyticData hc'.multi} {P R : MarkedPath (M := hc'.multi) Y}
    (hP : (markedMultiData (M := hc'.multi) Y Δ').IsRegularPath 3 j i nji P)
    (hR : (markedMultiData (M := hc'.multi) Y Δ').IsRegularPath 3 l i nli R) {φ' : _}
    (hφ : IsLowTurnRule (M := hc'.multi) njl.symm m f (hc'.gens S' j i) (hc'.gens U' l i) Y Δ' P R
      φ') :
    ∃ (Δ : MultiAnalyticData hc.multi) (φ : _),
      (markedData (D := hc.multi.pair i j nji.symm) (mirrorMarked X hdet Y)
        (Δ.pairData i j nji.symm)).IsPath (conjStructures P :) ∧
      (markedData (D := hc.multi.pair i l nli.symm) (mirrorMarked X hdet Y)
        (Δ.pairData i l nli.symm)).IsPath (conjStructures R :) ∧
      IsTurnRule (M := hc.multi) njl m f (hc.gens S i j) (hc.gens U i l) (mirrorMarked X hdet Y) Δ
        (conjStructures P :) (conjStructures R :) φ ∧
      φ' ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ := by
  subst hX
  obtain ⟨Δ, hΔ⟩ := exists_markedMultiData_eq (M := hc.multi) (mirrorMarked X hdet Y)
    (conjMultiData (markedMultiData (M := mirrorMulti hc.multi X hdet) Y Δ'))
  obtain ⟨φ, h⟩ := exists_relabel_comp e e' φ'
  exact ⟨Δ, φ,
    isPath_mirrorMulti (M := hc.multi) (ρ := X) (hρ := hdet) hΔ (lowPathOf univ hP).2.1,
    isPath_mirrorMulti (M := hc.multi) (ρ := X) (hρ := hdet) hΔ (lowPathOf univ hR).2.1,
    isTurnRule_mirror (M := hc.multi) (ρ := X) (hρ := hdet) hΔ G he he' hP hR h hφ, h⟩

/-- **Changes of the upper circles** of the images are changes of the lower circles. -/
theorem exists_isLowTurnRule_mirrored {nlj : l ≠ j} {nli : l ≠ i} {nji : j ≠ i}
    {e : hc.gens S j l ≃ hc'.gens S' l j} (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {e' : hc.gens U i l ≃ hc'.gens U' l i} (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph X x.1.1)
    (G : IsProductSetting (markedMulti hc'.multi Y) m f₁ f₂ f
      (markedPoint hc'.multi Y l j '' hc'.gens S' l j)
      (torsionGenerators (markedMulti hc'.multi Y) m j i)
      (markedPoint hc'.multi Y l i '' hc'.gens U' l i))
    {Δ' : MultiAnalyticData hc'.multi} {P R : MarkedPath (M := hc'.multi) Y}
    (hP : (markedMultiData (M := hc'.multi) Y Δ').IsRegularPath 3 l j nlj P)
    (hR : (markedMultiData (M := hc'.multi) Y Δ').IsRegularPath 3 l i nli R) {φ' : _}
    (hφ : IsTurnRule (M := hc'.multi) nji m f (hc'.gens S' l j) (hc'.gens U' l i) Y Δ' P R φ') :
    ∃ (Δ : MultiAnalyticData hc.multi) (φ : _),
      (markedData (D := hc.multi.pair j l nlj.symm) (mirrorMarked X hdet Y)
        (Δ.pairData j l nlj.symm)).IsPath (conjStructures P :) ∧
      (markedData (D := hc.multi.pair i l nli.symm) (mirrorMarked X hdet Y)
        (Δ.pairData i l nli.symm)).IsPath (conjStructures R :) ∧
      IsLowTurnRule (M := hc.multi) nji.symm m f (hc.gens S j l) (hc.gens U i l)
        (mirrorMarked X hdet Y) Δ (conjStructures P :) (conjStructures R :) φ ∧
      φ' ∘ₗ relabel (ZMod 2) f.levels e = relabel (ZMod 2) f.levels e' ∘ₗ φ := by
  subst hX
  obtain ⟨Δ, hΔ⟩ := exists_markedMultiData_eq (M := hc.multi) (mirrorMarked X hdet Y)
    (conjMultiData (markedMultiData (M := mirrorMulti hc.multi X hdet) Y Δ'))
  obtain ⟨φ, h⟩ := exists_relabel_comp e e' φ'
  exact ⟨Δ, φ,
    isPath_mirrorMulti (M := hc.multi) (ρ := X) (hρ := hdet) hΔ (lowPathOf univ hP).2.1,
    isPath_mirrorMulti (M := hc.multi) (ρ := X) (hρ := hdet) hΔ (lowPathOf univ hR).2.1,
    isLowTurnRule_mirror (M := hc.multi) (ρ := X) (hρ := hdet) hΔ G he he' hP hR h hφ, h⟩

end Rules

variable {hi : IsDiagramFamily E (c i)} {hj : IsDiagramFamily E (c j)}
  {hl : IsDiagramFamily E (c l)}
  {hij : CurveFamily.Crosses (c i) (c j)} {hil : CurveFamily.Crosses (c i) (c l)}
  {hjl : CurveFamily.Crosses (c j) (c l)}
  {hi' : IsDiagramFamily (repoint E w hw) fun k => X ∘ c i k}
  {hj' : IsDiagramFamily (repoint E w hw) fun k => X ∘ c j k}
  {hl' : IsDiagramFamily (repoint E w hw) fun k => X ∘ c l k}
  {hil' : CurveFamily.Crosses (fun k => X ∘ c l k) fun k => X ∘ c i k} {T T' : Set (Fin N)}
  (H : IsSideSetting hc'.multi m f T T' (hc'.gens S'))
include hc H

/-- Changes of the upper circles are changes of the lower ones, for three of several families. -/
private theorem upperHom_comp_mirrorHom_of_ne (hjT : j ∈ T) (hlT : l ∈ T) (hiT : i ∈ T')
    (njl : j ≠ l) {hij' : CurveFamily.Crosses (fun k => X ∘ c j k) fun k => X ∘ c i k}
    {e : {x : (withCircles hi hj hij).Generator | x.1 ∈ S (c i) (c j)} ≃
      {x : (withCircles hj' hi' hij').Generator | x.1 ∈ S' (fun k => X ∘ c j k) fun k => X ∘ c i k}}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {e' : {x : (withCircles hi hl hil).Generator | x.1 ∈ S (c i) (c l)} ≃
      {x : (withCircles hl' hi' hil').Generator | x.1 ∈ S' (fun k => X ∘ c l k) fun k => X ∘ c i k}}
    (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph X x.1.1)
    (h₁ : IsSided m f S ![c i, c j, c l] {0} {1, 2})
    (h₂ : IsSided (E := repoint E w hw) m f S'
      ![fun k => X ∘ c l k, fun k => X ∘ c j k, fun k => X ∘ c i k] {0, 1} {2})
    {r' : CirclePath (E := repoint E w hw) S' hj' hi' hij' Y}
    {r : CirclePath S hi hj hij (mirrorMarked X hdet Y)} (hr : r.2.1 = (conjStructures r'.2.1 :))
    {q' : CirclePath (E := repoint E w hw) S' hl' hi' hil' Y}
    {q : CirclePath S hi hl hil (mirrorMarked X hdet Y)} (hq : q.2.1 = (conjStructures q'.2.1 :)) :
    upperHom h₁ r q ≫ mirrorHom hdet hw hX m f he' hq =
      mirrorHom hdet hw hX m f he hr ≫ lowerHom (E := repoint E w hw) h₂ r' q' := by
  have nji := H.ne j hjT i hiT
  have nli := H.ne l hlT i hiT
  obtain ⟨Δ'⟩ := nonempty_multiAnalyticData hc'.multi
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Y Δ') nji
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Y Δ') nli
  obtain ⟨ψ, hψ⟩ := (H.marked Y).exists_isLowerMap (hij := njl.symm) hlT hjT hP hR
  obtain ⟨φ', hφ'⟩ := exists_isReadOn ψ
  obtain ⟨Δ, φ, hP₁, hR₁, hφ, h⟩ := exists_isTurnRule_mirrored hdet hw hX hc hc' (nji := nji)
    (nli := nli) (njl := njl) he he' ((H.marked Y).product_lower (markedMultiData Y Δ') hlT hjT hiT
      njl.symm) hP hR ⟨ψ, hψ, hφ'⟩
  let r₀' : CirclePath (E := repoint E w hw) S' hj' hi' hij' Y := ⟨_, lowPathOf _ hP⟩
  let q₀' : CirclePath (E := repoint E w hw) S' hl' hi' hil' Y := ⟨_, lowPathOf _ hR⟩
  obtain ⟨r₀, er⟩ := exists_circlePath_conj hdet hw hX he r₀'
  obtain ⟨q₀, eq⟩ := exists_circlePath_conj hdet hw hX he' q₀'
  rw [← show r₀.2.1 = (conjStructures P :) from er] at hP₁ hφ
  rw [← show q₀.2.1 = (conjStructures R :) from eq] at hR₁ hφ
  obtain ⟨k₁, e₁⟩ := upperHom_eq_homMk (hi := hi) (hj := hj) (hl := hl) hc h₁ nji.symm njl nli.symm
    hP₁ hR₁ hφ
  obtain ⟨k₂, e₂⟩ := lowerHom_eq_homMk (E := repoint E w hw) (hi := hl') (hj := hj') (hl := hi') hc'
    h₂ njl.symm nji nli (r := r₀') (q := q₀') r₀'.2.2.1 q₀'.2.2.1 ⟨ψ, hψ, hφ'⟩
  have sq : upperHom h₁ r₀ q₀ ≫ mirrorHom hdet hw hX m f he' eq =
      mirrorHom hdet hw hX m f he er ≫ lowerHom (E := repoint E w hw) h₂ r₀' q₀' := by
    rw [e₁, e₂]
    refine (VariableComplex.homMk_comp _ _).trans
      (Eq.trans ?_ (VariableComplex.homMk_comp _ _).symm)
    congr 1
    exact h.symm
  rw [← pathIso_comp_upperHom h₁ r r₀ q, ← upperHom_comp_pathIso h₁ r₀ q₀ q,
    ← pathIso_comp_lowerHom (E := repoint E w hw) h₂ r' r₀' q',
    ← lowerHom_comp_pathIso (E := repoint E w hw) h₂ r₀' q₀' q']
  exact ((CommSq.mk (pathIso_comp_mirrorHom hdet hw hX he hr er)).horiz_comp
    ((CommSq.mk sq).horiz_comp ⟨pathIso_comp_mirrorHom hdet hw hX he' eq hq⟩)).w

/-- Changes of the lower circles are changes of the upper ones, for three of several families. -/
private theorem lowerHom_comp_mirrorHom_of_ne (hlT : l ∈ T) (hjT : j ∈ T') (hiT : i ∈ T')
    (nji : j ≠ i) {hjl' : CurveFamily.Crosses (fun k => X ∘ c l k) fun k => X ∘ c j k}
    {e : {x : (withCircles hj hl hjl).Generator | x.1 ∈ S (c j) (c l)} ≃
      {x : (withCircles hl' hj' hjl').Generator | x.1 ∈ S' (fun k => X ∘ c l k) fun k => X ∘ c j k}}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {e' : {x : (withCircles hi hl hil).Generator | x.1 ∈ S (c i) (c l)} ≃
      {x : (withCircles hl' hi' hil').Generator | x.1 ∈ S' (fun k => X ∘ c l k) fun k => X ∘ c i k}}
    (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph X x.1.1)
    (h₁ : IsSided m f S ![c i, c j, c l] {0, 1} {2})
    (h₂ : IsSided (E := repoint E w hw) m f S'
      ![fun k => X ∘ c l k, fun k => X ∘ c j k, fun k => X ∘ c i k] {0} {1, 2})
    {r' : CirclePath (E := repoint E w hw) S' hl' hj' hjl' Y}
    {r : CirclePath S hj hl hjl (mirrorMarked X hdet Y)} (hr : r.2.1 = (conjStructures r'.2.1 :))
    {q' : CirclePath (E := repoint E w hw) S' hl' hi' hil' Y}
    {q : CirclePath S hi hl hil (mirrorMarked X hdet Y)} (hq : q.2.1 = (conjStructures q'.2.1 :)) :
    lowerHom h₁ r q ≫ mirrorHom hdet hw hX m f he' hq =
      mirrorHom hdet hw hX m f he hr ≫ upperHom (E := repoint E w hw) h₂ r' q' := by
  have nlj := H.ne l hlT j hjT
  have nli := H.ne l hlT i hiT
  obtain ⟨Δ'⟩ := nonempty_multiAnalyticData hc'.multi
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Y Δ') nlj
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Y Δ') nli
  obtain ⟨ψ, hψ⟩ := (H.marked Y).exists_isUpperMap (hjl := nji) hjT hiT hP hR
  obtain ⟨φ', hφ'⟩ := exists_isReadOn ψ
  obtain ⟨Δ, φ, hP₁, hR₁, hφ, h⟩ := exists_isLowTurnRule_mirrored hdet hw hX hc hc' (nlj := nlj)
    (nli := nli) (nji := nji) he he' ((H.marked Y).product_upper (markedMultiData Y Δ') hlT hjT hiT
      nji) hP hR ⟨ψ, hψ, hφ'⟩
  let r₀' : CirclePath (E := repoint E w hw) S' hl' hj' hjl' Y := ⟨_, lowPathOf _ hP⟩
  let q₀' : CirclePath (E := repoint E w hw) S' hl' hi' hil' Y := ⟨_, lowPathOf _ hR⟩
  obtain ⟨r₀, er⟩ := exists_circlePath_conj hdet hw hX he r₀'
  obtain ⟨q₀, eq⟩ := exists_circlePath_conj hdet hw hX he' q₀'
  rw [← show r₀.2.1 = (conjStructures P :) from er] at hP₁ hφ
  rw [← show q₀.2.1 = (conjStructures R :) from eq] at hR₁ hφ
  obtain ⟨k₁, e₁⟩ := lowerHom_eq_homMk (hi := hi) (hj := hj) (hl := hl) hc h₁ nji.symm nlj.symm
    nli.symm hP₁ hR₁ hφ
  obtain ⟨k₂, e₂⟩ := upperHom_eq_homMk (E := repoint E w hw) (hi := hl') (hj := hj') (hl := hi') hc'
    h₂ nlj nji nli (r := r₀') (q := q₀') r₀'.2.2.1 q₀'.2.2.1 ⟨ψ, hψ, hφ'⟩
  have sq : lowerHom h₁ r₀ q₀ ≫ mirrorHom hdet hw hX m f he' eq =
      mirrorHom hdet hw hX m f he er ≫ upperHom (E := repoint E w hw) h₂ r₀' q₀' := by
    rw [e₁, e₂]
    refine (VariableComplex.homMk_comp _ _).trans
      (Eq.trans ?_ (VariableComplex.homMk_comp _ _).symm)
    congr 1
    exact h.symm
  rw [← pathIso_comp_lowerHom h₁ r r₀ q, ← lowerHom_comp_pathIso h₁ r₀ q₀ q,
    ← pathIso_comp_upperHom (E := repoint E w hw) h₂ r' r₀' q',
    ← upperHom_comp_pathIso (E := repoint E w hw) h₂ r₀' q₀' q']
  exact ((CommSq.mk (pathIso_comp_mirrorHom hdet hw hX he hr er)).horiz_comp
    ((CommSq.mk sq).horiz_comp ⟨pathIso_comp_mirrorHom hdet hw hX he' eq hq⟩)).w

end Families

section Three

variable {a b c : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hc : IsDiagramFamily E c} {hx : CurveFamily.Crosses a b} {hy : CurveFamily.Crosses a c}
  {hz : CurveFamily.Crosses b c} {ha' : IsDiagramFamily (repoint E w hw) fun i => X ∘ a i}
  {hb' : IsDiagramFamily (repoint E w hw) fun i => X ∘ b i}
  {hc' : IsDiagramFamily (repoint E w hw) fun i => X ∘ c i}
  {hx' : CurveFamily.Crosses (fun i => X ∘ b i) fun i => X ∘ a i}
  {hy' : CurveFamily.Crosses (fun i => X ∘ c i) fun i => X ∘ a i}
  {hz' : CurveFamily.Crosses (fun i => X ∘ c i) fun i => X ∘ b i}
  {e' : {x : (withCircles ha hc hy).Generator | x.1 ∈ S a c} ≃
    {x : (withCircles hc' ha' hy').Generator | x.1 ∈ S' (fun i => X ∘ c i) fun i => X ∘ a i}}
  (he' : ∀ x, (e' x).1.1 = symmetricHomeomorph X x.1.1)
  {q' : CirclePath (E := repoint E w hw) S' hc' ha' hy' Y}
  {q : CirclePath S ha hc hy (mirrorMarked X hdet Y)} (hq : q.2.1 = (conjStructures q'.2.1 :))

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Three families in the other order. -/
private theorem comp_reverse_eq :
    (![fun i => X ∘ c i, fun i => X ∘ b i, fun i => X ∘ a i] : Fin 3 → CircleFamily E) =
      fun x i => X ∘ ![c, b, a] x i :=
  funext fun x => by fin_cases x <;> rfl

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Three families in the other order. -/
private theorem areFamilies_reverse (h : AreFamilies E ![a, b, c]) : AreFamilies E ![c, b, a] := by
  have h := h.comp (e := ![2, 1, 0]) (by decide) (by decide)
  rwa [show ![a, b, c] ∘ ![2, 1, 0] = ![c, b, a] from
    funext fun x => by fin_cases x <;> rfl] at h

/-- **Changes of the upper circles** become changes of the lower circles. -/
theorem upperHom_comp_mirrorHom (h₁ : IsSided m f S ![a, b, c] {0} {1, 2})
    (h₂ : IsSided (E := repoint E w hw) m f S'
      ![fun i => X ∘ c i, fun i => X ∘ b i, fun i => X ∘ a i] {0, 1} {2})
    {e : {x : (withCircles ha hb hx).Generator | x.1 ∈ S a b} ≃
      {x : (withCircles hb' ha' hx').Generator | x.1 ∈ S' (fun i => X ∘ b i) fun i => X ∘ a i}}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {r' : CirclePath (E := repoint E w hw) S' hb' ha' hx' Y}
    {r : CirclePath S ha hb hx (mirrorMarked X hdet Y)} (hr : r.2.1 = (conjStructures r'.2.1 :)) :
    upperHom h₁ r q ≫ mirrorHom hdet hw hX m f he' hq =
      mirrorHom hdet hw hX m f he hr ≫ lowerHom (E := repoint E w hw) h₂ r' q' := by
  have h : IsSided (E := repoint E w hw) m f S' (fun x i => X ∘ ![c, b, a] x i) {0, 1} {2} :=
    comp_reverse_eq (X := X) ▸ h₂
  exact upperHom_comp_mirrorHom_of_ne hdet hw hX (c := ![c, b, a]) (i := 2) (j := 1) (l := 0)
    (areFamilies_reverse h₁.choose) h.choose h.choose_spec (by simp) (by simp) (by simp) (by decide)
    he he' h₁ h₂ hr hq

/-- **Changes of the lower circles** become changes of the upper circles. -/
theorem lowerHom_comp_mirrorHom (h₁ : IsSided m f S ![a, b, c] {0, 1} {2})
    (h₂ : IsSided (E := repoint E w hw) m f S'
      ![fun i => X ∘ c i, fun i => X ∘ b i, fun i => X ∘ a i] {0} {1, 2})
    {e : {x : (withCircles hb hc hz).Generator | x.1 ∈ S b c} ≃
      {x : (withCircles hc' hb' hz').Generator | x.1 ∈ S' (fun i => X ∘ c i) fun i => X ∘ b i}}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph X x.1.1)
    {r' : CirclePath (E := repoint E w hw) S' hc' hb' hz' Y}
    {r : CirclePath S hb hc hz (mirrorMarked X hdet Y)} (hr : r.2.1 = (conjStructures r'.2.1 :)) :
    lowerHom h₁ r q ≫ mirrorHom hdet hw hX m f he' hq =
      mirrorHom hdet hw hX m f he hr ≫ upperHom (E := repoint E w hw) h₂ r' q' := by
  have h : IsSided (E := repoint E w hw) m f S' (fun x i => X ∘ ![c, b, a] x i) {0} {1, 2} :=
    comp_reverse_eq (X := X) ▸ h₂
  exact lowerHom_comp_mirrorHom_of_ne hdet hw hX (c := ![c, b, a]) (i := 2) (j := 1) (l := 0)
    (areFamilies_reverse h₁.choose) h.choose h.choose_spec (by simp) (by simp) (by simp) (by decide)
    he he' h₁ h₂ hr hq

end Three

end Mirrored

end FurtherProofs.FloerNaturality
