/-
Vertices with the same circles in a transitive system.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.TrivialMotions

/-!
# Vertices with the same circles

In the transitive system of the complexes of related families of circles the order and the
parameters of the circles do not matter: two vertices with the same circles and the same path are
identified by the identity of the generators.  When isotopies carry the system to itself, a vertex
and its image are identified by the map of the generators.

## Main definition

* `FurtherProofs.FloerNaturality.DependsOnCircles`: tuples that depend on the circles only.

## Main results

* `FurtherProofs.FloerNaturality.vertexIso_eq_homMk_of_range_eq`: the same circles.
* `FurtherProofs.FloerNaturality.vertexIso_eq_homMk_of_isTrivial`: the images of the circles.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram}

/-- The tuples of points for two families depend on the circles only, not on their order and their
parameters. -/
def DependsOnCircles (S : TupleSystem E) : Prop :=
  ∀ {a b a' b' : CircleFamily E}, IsDiagramFamily E a → IsDiagramFamily E b →
    IsDiagramFamily E a' → IsDiagramFamily E b' → CurveFamily.Crosses a b →
      range (range ∘ a) = range (range ∘ a') → range (range ∘ b) = range (range ∘ b') →
        S a b ⊆ S a' b'

section Diagrams

variable {S : TupleSystem E} {a b a' b' : CircleFamily E} {ha : IsDiagramFamily E a}
  {hb : IsDiagramFamily E b} {ha' : IsDiagramFamily E a'} {hb' : IsDiagramFamily E b'}
  {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a' b'} (hk : E.k = 1)
  (hl : range (range ∘ a) = range (range ∘ a')) (hu : range (range ∘ b) = range (range ∘ b'))
include hk hl hu

/-- The identity carries a diagram to one with the same circles. -/
theorem isCarriedDiagram_refl :
    IsCarriedDiagram (withCircles ha hb hx) (withCircles ha' hb' hx') (.refl _ _ _) :=
  have : Subsingleton (Fin E.k) := hk ▸ inferInstance
  ⟨hk, hk, MOV.isOrientationPreservingOn_refl E,
    fun m m' => congrArg E.w (Subsingleton.elim m m'), hl, hu⟩

/-- The generators have the same points. -/
theorem isCarriedDiagram_refl_generatorEquiv {x : (withCircles ha hb hx).Generator}
    {y : (withCircles ha' hb' hx').Generator} :
    (isCarriedDiagram_refl hk hl hu (hx := hx) (hx' := hx')).generatorEquiv x = y ↔ y.1 = x.1 :=
  (isCarriedDiagram_refl hk hl hu).carries_iff.symm.trans (carries_id_iff _ _)

/-- The generators in the tuples of the system correspond. -/
theorem DependsOnCircles.mem (hS : DependsOnCircles S) :
    ∀ x ∈ {x : (withCircles ha hb hx).Generator | x.1 ∈ S a b},
      (isCarriedDiagram_refl hk hl hu (hx' := hx')).generatorEquiv x ∈
        {x : (withCircles ha' hb' hx').Generator | x.1 ∈ S a' b'} := fun x hx₁ => by
  have h := hS ha hb ha' hb' hx hl hu hx₁
  rwa [← (isCarriedDiagram_refl_generatorEquiv hk hl hu).1 rfl] at h

end Diagrams

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily E} (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
  (hS : DependsOnCircles S) {v w : CircleVertex m f S Q a₀ b₀}
include hS

/-- **The same circles**: the identification of two vertices with the same circles and the same path
is the identity of the generators. -/
theorem vertexIso_eq_homMk_of_range_eq
    {q : CirclePath S v.isLower v.isUpper v.crosses w.surface} (hq : q.2.1 = w.path.2.1)
    (hl : range (range ∘ v.lower) = range (range ∘ w.lower))
    (hu : range (range ∘ v.upper) = range (range ∘ w.upper))
    {e : {x : (withCircles v.isLower v.isUpper v.crosses).Generator | x.1 ∈ S v.lower v.upper} ≃
      {x : (withCircles w.isLower w.isUpper w.crosses).Generator | x.1 ∈ S w.lower w.upper}}
    (he : ∀ x, (e x).1.1 = x.1.1) :
    ∃ h, (vertexIso hQ hR { v with surface := w.surface, path := q } w).hom =
      VariableComplex.homMk (C := circleComplex m f q) (C' := w.complex)
        (relabel (ZMod 2) f.levels e) h := by
  have hk : E.k = 1 := (hQ.isSided v.isSetting).choose_spec.one
  let v' : CircleVertex m f S Q a₀ b₀ := { v with surface := w.surface, path := q }
  have hv : IsCarriedVertex (.refl _ _ _) v' w :=
    ⟨isCarriedDiagram_refl hk hl hu, hS.mem hk hl hu, hq ▸ .refl _⟩
  have := hR.choose_spec.1
  obtain ⟨p, ⟨hp, hp'⟩, h, h'⟩ := (hR.choose_spec.2.1.and (((hR.choose_spec.2.2 f v.lower v.lower
    v.upper v.upper v.related_lower v.related_upper).1 v.isSetting).and ((hR.choose_spec.2.2 f
      w.lower w.lower w.upper w.upper w.related_lower w.related_upper).1 w.isSetting))).exists
  have H := (hQ.isSided h.2).choose
  obtain ⟨t⟩ : Nonempty (CirclePath S (H.isDiagramFamily 0) (H.isDiagramFamily 2)
    (H.crosses 0 2 (by decide)) w.surface) := nonempty_pathDatum _ _
  let x : CircleVertex m f S Q a₀ b₀ := ⟨p.1, p.2, _, _, _, hp, hp', hQ.of_minus (hQ.pair h.2
    (i := 0) (j := 2) (by decide) (by simp) (by simp)), w.surface, t⟩
  have hx : IsCarriedVertex (.refl _ _ _) x x :=
    ⟨isCarriedDiagram_refl hk rfl rfl, hS.mem hk rfl rfl, .refl _⟩
  have s := hv.commSq_reference hQ hR hQ hR hx h.1 h.2 h'.1 h'.2 fun _ hy hz =>
    (carries_id_iff _ _).1 hz ▸ hS v.isLower x.isUpper w.isLower x.isUpper
      (H.crosses 1 2 (by decide)) hl rfl hy
  have e₁ : hx.hom hQ = 𝟙 _ := by
    have : chainsOn (ZMod 2) f.levels (hx.diagram.member hx.mem) ∘ₗ LinearMap.id =
        LinearMap.id := by
      rw [show hx.diagram.member hx.mem = id from funext fun y => Subtype.ext
        ((isCarriedDiagram_refl_generatorEquiv hk rfl rfl).2 rfl)]
      exact Finsupp.lmapDomain_id _ _
    refine (VariableComplex.homMk_comp _ _).trans ((VariableComplex.homMk_eq_iff _ .id).2 ?_)
    rw [this]
    exact IsEquivariantChainMap.id.homotopic
  have e₂ : ∃ h, hv.hom hQ = VariableComplex.homMk (C := circleComplex m f q) (C' := w.complex)
        (relabel (ZMod 2) f.levels e) h := by
    have : chainsOn (ZMod 2) f.levels (hv.diagram.member hv.mem) ∘ₗ LinearMap.id =
        relabel (ZMod 2) f.levels e := by
      rw [show hv.diagram.member hv.mem = e from funext fun y => Subtype.ext
        ((isCarriedDiagram_refl_generatorEquiv hk hl hu).2 (he y))]
      rfl
    rw [← this]
    exact ⟨_, VariableComplex.homMk_comp _ _⟩
  obtain ⟨h₀, e₂⟩ := e₂
  refine ⟨h₀, e₂ ▸ (cancel_mono (vertexIso hQ hR w x).hom).1 ?_⟩
  exact (vertexIso_comp hQ hR v' w x).trans ((Category.comp_id _).symm.trans (e₁ ▸ s.w))

/-- **The images of the circles**: when isotopies carry the system to itself, the identification of
a vertex with one whose circles and path are the images under an isotopy is the map of the
generators. -/
theorem vertexIso_eq_homMk_of_isTrivial
    (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀) {X : SurfaceMotion E}
    (hX : X.IsTrivial) {q : CirclePath S v.isLower v.isUpper v.crosses (X.marked w.surface)}
    (hq : q.2.1 = w.path.2.1)
    (hl : (range fun i => range (X.map ∘ v.lower i)) = range (range ∘ w.lower))
    (hu : (range fun i => range (X.map ∘ v.upper i)) = range (range ∘ w.upper))
    {e : {x : (withCircles v.isLower v.isUpper v.crosses).Generator | x.1 ∈ S v.lower v.upper} ≃
      {x : (withCircles w.isLower w.isUpper w.crosses).Generator | x.1 ∈ S w.lower w.upper}}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph X.map x.1.1) :
    ∃ h, (vertexIso hQ hR { v with surface := X.marked w.surface, path := q } w).hom =
      VariableComplex.homMk (C := circleComplex m f q) (C' := w.complex)
        (relabel (ZMod 2) f.levels e) h := by
  have hk : E.k = 1 := (hQ.isSided v.isSetting).choose_spec.one
  have hX' := H X hX
  let t : CirclePath S (X.isDiagramFamily v.isLower) (X.isDiagramFamily v.isUpper)
      (X.crosses v.isLower v.isUpper v.crosses) w.surface :=
    (isCarriedDiagram_refl hk hl hu).datum (hS.mem hk hl hu) w.path
  let M : MovedPath X S v := ⟨w.surface, t, q, hq⟩
  obtain ⟨h₁, e₁⟩ := vertexIso_eq_homMk_of_range_eq hQ hR hS (v := M.target hX') (w := w) (q := t)
    rfl hl hu (e := (hX'.equiv v).symm.trans e) fun x => (he _).trans
      (congrArg (fun y => y.1.1) ((hX'.equiv v).apply_symm_apply x))
  have e₂ : (vertexIso hQ hR M.source (M.target hX')).hom = M.hom hX' :=
    congrArg Iso.hom ((moveIso_eq_vertexIso hQ hR H hX _ _).symm.trans
      (moveIso_source hX' v hQ hR hQ hR M))
  have e₃ := vertexIso_comp hQ hR M.source (M.target hX') w
  rw [e₁, e₂] at e₃
  have : relabel (ZMod 2) f.levels ((hX'.equiv v).symm.trans e) ∘ₗ
      relabel (ZMod 2) f.levels (hX'.equiv v) = relabel (ZMod 2) f.levels e := by
    rw [← relabel_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  rw [← this]
  exact ⟨_, e₃.symm.trans (VariableComplex.homMk_comp _ _)⟩

end FurtherProofs.FloerNaturality
