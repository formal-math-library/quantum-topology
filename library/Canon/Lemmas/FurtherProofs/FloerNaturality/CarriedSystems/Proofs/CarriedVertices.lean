/-
The transitive systems of related circles are natural for diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedRules
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.CopiedVertices

/-!
# Carried systems of circles

A diffeomorphism of surfaces may carry the circles of a vertex of one transitive system, in any
order, to those of a vertex of another one.  When all tuples of the first vertex belong to the
second one, the complex of the first is a part of that of the second.  These inclusions are natural
for the identifications of the complexes of each system.

## Main definitions

* `FurtherProofs.FloerNaturality.IsCarriedVertex`: the vertices.
* `FurtherProofs.FloerNaturality.IsCarriedVertex.hom`: the inclusion of the complexes.

## Main results

* `FurtherProofs.FloerNaturality.upperHom_comp_hom`,
  `FurtherProofs.FloerNaturality.lowerHom_comp_hom`: changes of the upper and of the lower
  circles.
* `FurtherProofs.FloerNaturality.IsCarriedVertex.commSq_reference`: the identifications with a
  reference vertex.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  {a b c : CircleFamily P} {a' b' c' : CircleFamily Q} {ha : IsDiagramFamily P a}
  {hb : IsDiagramFamily P b} {hc : IsDiagramFamily P c} {ha' : IsDiagramFamily Q a'}
  {hb' : IsDiagramFamily Q b'} {hc' : IsDiagramFamily Q c'} {hab : CurveFamily.Crosses a b}
  {hac : CurveFamily.Crosses a c} {hbc : CurveFamily.Crosses b c} {hab' : CurveFamily.Crosses a' b'}
  {hac' : CurveFamily.Crosses a' c'} {hbc' : CurveFamily.Crosses b' c'}

/-- Families of circles are carried when two diagrams of them are. -/
theorem IsCarriedDiagram.isCarriedMulti
    (h : IsCarriedDiagram (withCircles ha hb hab) (withCircles ha' hb' hab') Φ) {N : ℕ}
    {d : Fin N → CircleFamily P} {d' : Fin N → CircleFamily Q} (hd : AreFamilies P d)
    (hd' : AreFamilies Q d')
    (hdd : ∀ i, (range fun k => range (Φ ∘ d i k)) = range (range ∘ d' i)) :
    IsCarriedMulti hd.multi hd'.multi id Φ where
  surjective := surjective_id
  genus := by
    have h1 := P.d_add_one
    have h2 := Q.d_add_one
    have h3 : Q.d = P.d := h.d_eq
    have h4 : P.k = 1 := h.one
    have h5 : Q.k = 1 := h.one'
    show Q.genus = P.genus
    omega
  one := h.one
  one' := h.one'
  curve := hdd
  w := h.basepoint

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin P.k} {m' : Fin Q.k} {f : Flavour} {S : TupleSystem P}
  {S' : TupleSystem Q} {Y : MarkedSurface Q.Surface}

/-- **Changes of the upper circles** are carried along. -/
theorem upperHom_comp_hom (h : IsSided m f S ![a, b, c] {0} {1, 2})
    (h' : IsSided m' f S' ![a', b', c'] {0} {1, 2})
    (h₀₁ : IsCarriedDiagram (withCircles ha hb hab) (withCircles ha' hb' hab') Φ)
    (h₀₂ : IsCarriedDiagram (withCircles ha hc hac) (withCircles ha' hc' hac') Φ)
    (hS : ∀ x ∈ {x | x.1 ∈ S a b}, h₀₁.generatorEquiv x ∈ {x | x.1 ∈ S' a' b'})
    (hS₁ : ∀ x ∈ {x | x.1 ∈ S a c}, h₀₂.generatorEquiv x ∈ {x | x.1 ∈ S' a' c'}) {hd hd₁}
    (r : CirclePath S' ha' hb' hab' Y) (q : CirclePath S' ha' hc' hac' Y) :
    upperHom h (h₀₁.datum hS r) (h₀₂.datum hS₁ q) ≫ h₀₂.hom hS₁ m f m' hd₁ q =
      h₀₁.hom hS m f m' hd r ≫ upperHom h' r q := by
  have hC := h₀₁.isCarriedMulti h.choose h'.choose (Fin.forall_fin_succ.2 ⟨h₀₁.lower,
    Fin.forall_fin_succ.2 ⟨h₀₁.upper, Fin.forall_fin_succ.2 ⟨h₀₂.upper, fun i => i.elim0⟩⟩⟩)
  have H := h.choose_spec
  have H' := h'.choose_spec
  exact hC.upper_comp_hom h₀₁.orientation H H' (i := 0) (j := 1) (l := 2) (by simp) (by simp)
    (by simp) hS hS₁
    (isRuleHom_upperMaps h.choose (i := 0) (j := 1) (l := 2) (hij := by decide)
      (hjl := by decide) (hil := by decide) (hk := H.one) (hS := H.isDiscSetting rfl (by simp) _)
      (hS' := H.isDiscSetting rfl (by simp) _) h)
    (isRuleHom_upperMaps h'.choose (i := 0) (j := 1) (l := 2) (hij := by decide)
      (hjl := by decide) (hil := by decide) (hk := H'.one) (hS := H'.isDiscSetting rfl (by simp) _)
      (hS' := H'.isDiscSetting rfl (by simp) _) h') r q

/-- **Changes of the lower circles** are carried along. -/
theorem lowerHom_comp_hom (h : IsSided m f S ![a, b, c] {0, 1} {2})
    (h' : IsSided m' f S' ![a', b', c'] {0, 1} {2})
    (h₁₂ : IsCarriedDiagram (withCircles hb hc hbc) (withCircles hb' hc' hbc') Φ)
    (h₀₂ : IsCarriedDiagram (withCircles ha hc hac) (withCircles ha' hc' hac') Φ)
    (hS : ∀ x ∈ {x | x.1 ∈ S b c}, h₁₂.generatorEquiv x ∈ {x | x.1 ∈ S' b' c'})
    (hS₁ : ∀ x ∈ {x | x.1 ∈ S a c}, h₀₂.generatorEquiv x ∈ {x | x.1 ∈ S' a' c'}) {hd hd₁}
    (r : CirclePath S' hb' hc' hbc' Y) (q : CirclePath S' ha' hc' hac' Y) :
    lowerHom h (h₁₂.datum hS r) (h₀₂.datum hS₁ q) ≫ h₀₂.hom hS₁ m f m' hd₁ q =
      h₁₂.hom hS m f m' hd r ≫ lowerHom h' r q := by
  have hC := h₁₂.isCarriedMulti h.choose h'.choose (Fin.forall_fin_succ.2 ⟨h₀₂.lower,
    Fin.forall_fin_succ.2 ⟨h₁₂.lower, Fin.forall_fin_succ.2 ⟨h₁₂.upper, fun i => i.elim0⟩⟩⟩)
  have H := h.choose_spec
  have H' := h'.choose_spec
  exact hC.lower_comp_hom h₁₂.orientation H H' (i := 0) (j := 1) (l := 2) (by simp) (by simp)
    (by simp) hS hS₁
    (isRuleHom_lowerMaps h.choose (i := 0) (j := 1) (l := 2) (hij := by decide)
      (hjl := by decide) (hil := by decide) (hk := H.one) (hS'' := H.isDiscSetting (by simp) rfl _)
      (hS' := H.isDiscSetting (by simp) rfl _) h)
    (isRuleHom_lowerMaps h'.choose (i := 0) (j := 1) (l := 2) (hij := by decide)
      (hjl := by decide) (hil := by decide) (hk := H'.one)
      (hS'' := H'.isDiscSetting (by simp) rfl _) (hS' := H'.isDiscSetting (by simp) rfl _) h') r q

section Vertices

variable {R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily P) → Set (Fin N) → Set (Fin N) → Prop}
  {R' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily Q) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily P} {a₀' b₀' : CircleFamily Q}

/-- The generators of a vertex are closed under classes. -/
theorem IsSidedClass.isClassClosed (hR : IsSidedClass m S R) (v : CircleVertex m f S R a₀ b₀) :
    IsClassClosed (withCircles v.isLower v.isUpper v.crosses) {x | x.1 ∈ S v.lower v.upper} :=
  ((hR.isSided v.isSetting).isDiscSetting (i := 0) (j := 1) (by simp) (by simp)).closed

/-- The diffeomorphism `Φ` carries the circles and the generators of the vertex `v` to those of `w`,
and the path of `v` is a copy of that of `w`. -/
structure IsCarriedVertex (Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface)
    (v : CircleVertex m f S R a₀ b₀) (w : CircleVertex m' f S' R' a₀' b₀') : Prop where
  /-- The circles. -/
  diagram : IsCarriedDiagram (withCircles v.isLower v.isUpper v.crosses)
    (withCircles w.isLower w.isUpper w.crosses) Φ
  /-- The generators. -/
  mem : ∀ x ∈ {x | x.1 ∈ S v.lower v.upper},
    diagram.generatorEquiv x ∈ {x | x.1 ∈ S' w.lower w.upper}
  /-- The paths. -/
  isCopy : IsCopy v.path.2.1 (diagram.datum mem w.path).2.1

/-- The complex of `v` in that of `w`. -/
def IsCarriedVertex.hom {v : CircleVertex m f S R a₀ b₀} {w : CircleVertex m' f S' R' a₀' b₀'}
    (h : IsCarriedVertex Φ v w) (hR : IsSidedClass m S R) : v.complex ⟶ w.complex :=
  IsCopy.hom (D := withCircles v.isLower v.isUpper v.crosses) m f h.isCopy ≫
    h.diagram.hom h.mem m f m' (hR.isClassClosed v) w.path

namespace IsCarriedVertex

variable {v : CircleVertex m f S R a₀ b₀} {w : CircleVertex m' f S' R' a₀' b₀'}
  (hv : IsCarriedVertex Φ v w) (hR : IsSidedClass m S R) (hE : HasReferences m R a₀ b₀)
  (hR' : IsSidedClass m' S' R') (hE' : HasReferences m' R' a₀' b₀')

/-- The circles of `v` with the path of `w`. -/
abbrev source : CircleVertex m f S R a₀ b₀ :=
  { v with surface := markedThrough hv.diagram.surface w.surface
           path := hv.diagram.datum hv.mem w.path }

/-- They are carried to `w`. -/
theorem isCarriedVertex_source : IsCarriedVertex Φ hv.source w :=
  ⟨hv.diagram, hv.mem, .refl _⟩

/-- The complex of this vertex is that of `v`. -/
theorem vertexIso_comp_hom_source : (vertexIso hR hE v hv.source).hom ≫
    hv.isCarriedVertex_source.hom hR = hv.hom hR := by
  obtain ⟨h₀, e⟩ := vertexIso_eq_homMk_id hR hE v _ hv.isCopy
  rw [e]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ hv.diagram.hom hv.mem m f m'
    (hR.isClassClosed v) w.path) (VariableComplex.homMk_comp _ _))

/-- The complex of this vertex in that of `w`. -/
theorem hom_source : hv.isCarriedVertex_source.hom hR =
    hv.diagram.hom hv.mem m f m' (hR.isClassClosed v) w.path :=
  Category.id_comp _

include hE in
/-- **The complex of `v` is a part of that of `w`.** -/
theorem mono_hom : Mono (hv.hom hR) := by
  have h := hv.vertexIso_comp_hom_source hR hE
  rw [hom_source] at h
  have := hv.diagram.mono_hom hv.mem m f m' (hR.isClassClosed v) w.path
  exact h ▸ mono_comp (vertexIso hR hE v hv.source).hom
    (hv.diagram.hom hv.mem m f m' (hR.isClassClosed v) w.path)

/-- **The identifications with the complex of a reference vertex** are carried along. -/
theorem commSq_reference {u : CircleVertex m f S R a₀ b₀} {x : CircleVertex m' f S' R' a₀' b₀'}
    (hu : IsCarriedVertex Φ u x) (h₁ : R f ![v.lower, v.upper, u.upper] {0} {1, 2})
    (h₂ : R .minus ![u.lower, v.lower, u.upper] {0, 1} {2})
    (h₁' : R' f ![w.lower, w.upper, x.upper] {0} {1, 2})
    (h₂' : R' .minus ![x.lower, w.lower, x.upper] {0, 1} {2})
    (hmem : ∀ {y z}, y ∈ torus (range ∘ v.lower) ∩ torus (range ∘ u.upper) →
      y ∈ S v.lower u.upper → Carries Φ y z → z ∈ S' w.lower x.upper) :
    CommSq (vertexIso hR hE v u).hom (hv.hom hR) (hu.hom hR) (vertexIso hR' hE' w x).hom := by
  have hy : CurveFamily.Crosses v.lower u.upper := (hR.isSided h₂).choose.crosses 1 2 (by decide)
  have hy' : CurveFamily.Crosses w.lower x.upper := (hR'.isSided h₂').choose.crosses 1 2 (by decide)
  have D : IsCarriedDiagram (withCircles v.isLower u.isUpper hy)
      (withCircles w.isLower x.isUpper hy') Φ :=
    ⟨hv.diagram.one, hv.diagram.one', hv.diagram.orientation, hv.diagram.basepoint,
      hv.diagram.lower, hu.diagram.upper⟩
  have hD : ∀ y ∈ {y | y.1 ∈ S v.lower u.upper},
      D.generatorEquiv y ∈ {y | y.1 ∈ S' w.lower x.upper} :=
    fun y hy => hmem y.2 hy (D.carries_iff.2 rfl)
  obtain ⟨q⟩ : Nonempty (CirclePath S' w.isLower x.isUpper hy' w.surface) := nonempty_pathDatum _ _
  obtain ⟨t⟩ : Nonempty (CirclePath S' x.isLower x.isUpper x.crosses w.surface) :=
    nonempty_pathDatum _ _
  let v₁ : CircleVertex m f S R a₀ b₀ := ⟨v.lower, u.upper, v.isLower, u.isUpper, hy,
    v.related_lower, u.related_upper, hR.pair (hR.of_minus h₂) (i := 1) (j := 2) (by decide)
      (by simp) (by simp), markedThrough hv.diagram.surface w.surface, D.datum hD q⟩
  let w₁ : CircleVertex m' f S' R' a₀' b₀' := ⟨w.lower, x.upper, w.isLower, x.isUpper, hy',
    w.related_lower, x.related_upper, hR'.pair (hR'.of_minus h₂') (i := 1) (j := 2) (by decide)
      (by simp) (by simp), w.surface, q⟩
  let u₁ : CircleVertex m f S R a₀ b₀ :=
    { u with surface := markedThrough hu.diagram.surface w.surface
             path := hu.diagram.datum hu.mem t }
  let x₁ : CircleVertex m' f S' R' a₀' b₀' := { x with surface := w.surface, path := t }
  have e₁ : (vertexIso hR hE hv.source v₁).hom = upperHom (hR.isSided h₁) hv.source.path v₁.path :=
    (isEdgeRelation_vertexIso hR hE).upper hv.source _ (hR.isSided h₁) h₁
  have e₁' : (vertexIso hR' hE' w w₁).hom = upperHom (hR'.isSided h₁') w.path w₁.path :=
    (isEdgeRelation_vertexIso hR' hE').upper w _ (hR'.isSided h₁') h₁'
  have e₂ : (vertexIso hR hE v₁ u₁).hom =
      lowerHom (hR.isSided (hR.of_minus h₂)) v₁.path u₁.path :=
    (isEdgeRelation_vertexIso hR hE).lower v₁ _ (hR.isSided (hR.of_minus h₂)) (hR.of_minus h₂)
  have e₂' : (vertexIso hR' hE' w₁ x₁).hom =
      lowerHom (hR'.isSided (hR'.of_minus h₂')) w₁.path x₁.path :=
    (isEdgeRelation_vertexIso hR' hE').lower w₁ _ (hR'.isSided (hR'.of_minus h₂'))
      (hR'.of_minus h₂')
  have s₁ : CommSq (vertexIso hR hE hv.source v₁).hom
      (hv.diagram.hom hv.mem m f m' (hR.isClassClosed v) w.path)
      (D.hom hD m f m' (hR.isClassClosed v₁) q) (vertexIso hR' hE' w w₁).hom := by
    rw [e₁, e₁']
    exact ⟨upperHom_comp_hom (hR.isSided h₁) (hR'.isSided h₁') hv.diagram D hv.mem hD w.path q⟩
  have s₂ : CommSq (vertexIso hR hE v₁ u₁).hom (D.hom hD m f m' (hR.isClassClosed v₁) q)
      (hu.diagram.hom hu.mem m f m' (hR.isClassClosed u) t) (vertexIso hR' hE' w₁ x₁).hom := by
    rw [e₂, e₂']
    exact ⟨lowerHom_comp_hom (hR.isSided (hR.of_minus h₂)) (hR'.isSided (hR'.of_minus h₂')) D
      hu.diagram hD hu.mem q t⟩
  have hs : R .minus ![u.lower, u.upper] {0} {1} :=
    hR.pair h₂ (i := 0) (j := 2) (by decide) (by simp) (by simp)
  have hs' : R' .minus ![x.lower, x.upper] {0} {1} :=
    hR'.pair h₂' (i := 0) (j := 2) (by decide) (by simp) (by simp)
  have hc := (hR.isSided hs).isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper)
    (hx := u.crosses) (by simp) (by simp)
  have hc' := (hR'.isSided hs').isStrong (i := 0) (j := 1) (ha := x.isLower) (hb := x.isUpper)
    (hx := x.crosses) (by simp) (by simp)
  have e₃ : (vertexIso hR hE u₁ hu.source).hom = (transport (D := withCircles u.isLower u.isUpper
      u.crosses) m f hu.diagram.one hc.1 hc.2 u₁.path hu.source.path).hom :=
    (isEdgeRelation_vertexIso hR hE).transport u₁ _ hs
  have e₃' : (vertexIso hR' hE' x₁ x).hom = (transport (D := withCircles x.isLower x.isUpper
      x.crosses) m' f hu.diagram.one' hc'.1 hc'.2 x₁.path x.path).hom :=
    (isEdgeRelation_vertexIso hR' hE').transport x₁ _ hs'
  have s₃ : CommSq (vertexIso hR hE u₁ hu.source).hom
      (hu.diagram.hom hu.mem m f m' (hR.isClassClosed u) t)
      (hu.diagram.hom hu.mem m f m' (hR.isClassClosed u) x.path) (vertexIso hR' hE' x₁ x).hom := by
    rw [e₃, e₃']
    exact ⟨hu.diagram.transport_comp_hom hu.mem hc.1 hc.2 hc'.1 hc'.2 t x.path⟩
  have a₁ := hv.vertexIso_comp_hom_source hR hE
  have a₂ := hu.vertexIso_comp_hom_source hR hE
  rw [hom_source] at a₁ a₂
  have s := ((CommSq.mk (a₁.trans (Category.comp_id _).symm)).horiz_comp
    ((s₁.horiz_comp s₂).horiz_comp s₃)).horiz_comp (CommSq.horiz_inv
      (f := vertexIso hR hE u hu.source) (i := Iso.refl _)
      ⟨a₂.trans (Category.comp_id (hu.hom hR)).symm⟩)
  rw [← (isEdgeRelation_vertexIso hR hE).inv (g := vertexIso hR hE u hu.source) rfl] at s
  simp only [← Iso.trans_hom, vertexIso_trans] at s
  exact ⟨s.w.trans (congrArg (hv.hom hR ≫ ·) ((Category.comp_id _).trans (Category.id_comp _)))⟩

end IsCarriedVertex

end Vertices

end FurtherProofs.FloerNaturality
