/-
Diffeomorphisms that carry one transitive system of circles to a part of another one.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.ImageCircles

/-!
# Carried transitive systems

A diffeomorphism between the surfaces of two diagrams may carry the settings and the tuples of one
transitive system of circles to those of another one, whatever the order and the parameters of the
circles.  Then the inclusions of the complexes commute with the identifications of both systems.

## Main definition

* `FurtherProofs.FloerNaturality.IsCarriedSystem`: the diffeomorphisms.

## Main result

* `FurtherProofs.FloerNaturality.IsCarriedSystem.commSq`: the inclusions are natural.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {P Q : PointedDiagram}

/-- The diffeomorphism `Φ` carries circles related to `a₀` and `b₀`, in any order, to circles
related to `a₀'` and `b₀'`, their settings to settings, and their tuples in `S` to tuples in
`S'`. -/
structure IsCarriedSystem (Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface) (m : Fin P.k)
    (S : TupleSystem P)
    (R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily P) → Set (Fin N) → Set (Fin N) → Prop)
    (a₀ b₀ : CircleFamily P) (m' : Fin Q.k) (S' : TupleSystem Q)
    (R' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily Q) → Set (Fin N) → Set (Fin N) → Prop)
    (a₀' b₀' : CircleFamily Q) : Prop where
  /-- The lower circles. -/
  lower : ∀ {a : CircleFamily P} {a' : CircleFamily Q}, AreEquivalentFamilies (P.w m) a₀ a →
    IsDiagramFamily Q a' → (range fun k => range (Φ ∘ a k)) = range (range ∘ a') →
      AreEquivalentFamilies (Q.w m') a₀' a'
  /-- The upper circles. -/
  upper : ∀ {b : CircleFamily P} {b' : CircleFamily Q}, AreEquivalentFamilies (P.w m) b₀ b →
    IsDiagramFamily Q b' → (range fun k => range (Φ ∘ b k)) = range (range ∘ b') →
      AreEquivalentFamilies (Q.w m') b₀' b'
  /-- The settings. -/
  setting : ∀ {N f} {c : Fin N → CircleFamily P} {c' : Fin N → CircleFamily Q} {T T'}, R f c T T' →
    (∀ i, IsDiagramFamily Q (c' i)) →
    (∀ i, (range fun k => range (Φ ∘ c i k)) = range (range ∘ c' i)) → R' f c' T T'
  /-- The tuples. -/
  mem : ∀ {a b : CircleFamily P} {a' b' : CircleFamily Q}, IsDiagramFamily P a →
    IsDiagramFamily P b → CurveFamily.Crosses a b → AreEquivalentFamilies (P.w m) a₀ a →
    AreEquivalentFamilies (P.w m) b₀ b → IsDiagramFamily Q a' → IsDiagramFamily Q b' →
    (range fun k => range (Φ ∘ a k)) = range (range ∘ a') →
    (range fun k => range (Φ ∘ b k)) = range (range ∘ b') →
    ∀ {x y}, x ∈ torus (range ∘ a) ∩ torus (range ∘ b) → x ∈ S a b → Carries Φ x y → y ∈ S' a' b'

variable {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {m : Fin P.k} {m' : Fin Q.k}
  {f : Flavour} {S : TupleSystem P}
  {R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily P) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily P} {S' : TupleSystem Q}
  {R' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily Q) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀' b₀' : CircleFamily Q} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The inclusions of the complexes are natural** for the identifications of two transitive
systems. -/
theorem IsCarriedSystem.commSq (H : IsCarriedSystem Φ m S R a₀ b₀ m' S' R' a₀' b₀')
    (hR : IsSidedClass m S R) (hE : HasReferences m R a₀ b₀) (hR' : IsSidedClass m' S' R')
    (hE' : HasReferences m' R' a₀' b₀') {v v' : CircleVertex m f S R a₀ b₀}
    {w w' : CircleVertex m' f S' R' a₀' b₀'} (hv : IsCarriedVertex Φ v w)
    (hv' : IsCarriedVertex Φ v' w') :
    CommSq (vertexIso hR hE v v').hom (hv.hom hR) (hv'.hom hR) (vertexIso hR' hE' w w').hom := by
  have := hE.choose_spec.1
  have href := fun v : CircleVertex m f S R a₀ b₀ => (hE.choose_spec.2.2 f v.lower v.lower v.upper
    v.upper v.related_lower v.related_upper).1 v.isSetting
  obtain ⟨⟨a, b⟩, ⟨hra, hrb⟩, h, h'⟩ :=
    (hE.choose_spec.2.1.and ((href v).and (href v'))).exists
  have hf := (hR.isSided h.2).choose
  have ha : IsDiagramFamily P a := hf.isDiagramFamily 0
  have hb : IsDiagramFamily P b := hf.isDiagramFamily 2
  have hx : CurveFamily.Crosses a b := hf.crosses 0 2 (by decide)
  -- the images of the reference families
  have one := hv.diagram.one
  have one' := hv.diagram.one'
  have hd : Q.d = P.d := hv.diagram.d_eq
  have hw : Φ (P.w m) = Q.w m' := hv.diagram.basepoint m m'
  have ha' := isDiagramFamily_imageCircles hd one one' hw ha
  have hb' := isDiagramFamily_imageCircles hd one one' hw hb
  have ea := range_imageCircles (Φ := Φ) hd a
  have eb := range_imageCircles (Φ := Φ) hd b
  have hset : ∀ {v : CircleVertex m f S R a₀ b₀} {w : CircleVertex m' f S' R' a₀' b₀'},
      IsCarriedVertex Φ v w → R f ![v.lower, v.upper, b] {0} {1, 2} →
      R .minus ![a, v.lower, b] {0, 1} {2} →
      R' f ![w.lower, w.upper, imageCircles Φ hd b] {0} {1, 2} ∧
        R' .minus ![imageCircles Φ hd a, w.lower, imageCircles Φ hd b] {0, 1} {2} :=
    fun {v w} hv h₁ h₂ => ⟨H.setting h₁ (Fin.forall_fin_succ.2 ⟨w.isLower,
      Fin.forall_fin_two.2 ⟨w.isUpper, hb'⟩⟩) (Fin.forall_fin_succ.2 ⟨hv.diagram.lower,
        Fin.forall_fin_two.2 ⟨hv.diagram.upper, eb⟩⟩), H.setting h₂ (Fin.forall_fin_succ.2 ⟨ha',
      Fin.forall_fin_two.2 ⟨w.isLower, hb'⟩⟩) (Fin.forall_fin_succ.2 ⟨ea,
        Fin.forall_fin_two.2 ⟨hv.diagram.lower, eb⟩⟩)⟩
  obtain ⟨h₁, h₂⟩ := hset hv h.1 h.2
  obtain ⟨h₁', h₂'⟩ := hset hv' h'.1 h'.2
  have hx' : CurveFamily.Crosses (imageCircles Φ hd a) (imageCircles Φ hd b) :=
    (hR'.isSided h₂).choose.crosses 0 2 (by decide)
  have D : IsCarriedDiagram (withCircles ha hb hx) (withCircles ha' hb' hx') Φ :=
    ⟨one, one', hv.diagram.orientation, hv.diagram.basepoint, ea, eb⟩
  have hD : ∀ y ∈ {y | y.1 ∈ S a b},
      D.generatorEquiv y ∈ {y | y.1 ∈ S' (imageCircles Φ hd a) (imageCircles Φ hd b)} :=
    fun y hy => H.mem ha hb hx hra hrb ha' hb' ea eb y.2 hy (D.carries_iff.2 rfl)
  obtain ⟨t⟩ : Nonempty (CirclePath S' ha' hb' hx' w.surface) := nonempty_pathDatum _ _
  let x : CircleVertex m' f S' R' a₀' b₀' := ⟨_, _, ha', hb', hx', H.lower hra ha' ea,
    H.upper hrb hb' eb, hR'.of_minus (hR'.pair h₂ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)), w.surface, t⟩
  let u : CircleVertex m f S R a₀ b₀ := ⟨a, b, ha, hb, hx, hra, hrb, hR.of_minus (hR.pair h.2
    (i := 0) (j := 2) (by decide) (by simp) (by simp)), markedThrough D.surface w.surface,
      D.datum hD t⟩
  have hu : IsCarriedVertex Φ u x := ⟨D, hD, .refl _⟩
  have s : CommSq (vertexIso hR hE v u).hom (hv.hom hR) (hu.hom hR) (vertexIso hR' hE' w x).hom :=
    hv.commSq_reference hR hE hR' hE' hu h.1 h.2 h₁ h₂ fun hy hyS =>
      H.mem v.isLower hb ((hR.isSided h.2).choose.crosses 1 2 (by decide)) v.related_lower hrb
        w.isLower hb' hv.diagram.lower eb hy hyS
  have s' : CommSq (vertexIso hR hE v' u).hom (hv'.hom hR) (hu.hom hR)
      (vertexIso hR' hE' w' x).hom :=
    hv'.commSq_reference hR hE hR' hE' hu h'.1 h'.2 h₁' h₂' fun hy hyS =>
      H.mem v'.isLower hb ((hR.isSided h'.2).choose.crosses 1 2 (by decide)) v'.related_lower hrb
        w'.isLower hb' hv'.diagram.lower eb hy hyS
  have s'' := s.horiz_comp s'.horiz_inv
  rw [← (isEdgeRelation_vertexIso hR hE).inv (g := vertexIso hR hE v' u) rfl,
    ← (isEdgeRelation_vertexIso hR' hE').inv (g := vertexIso hR' hE' w' x) rfl] at s''
  simpa only [← Iso.trans_hom, vertexIso_trans] using s''

end FurtherProofs.FloerNaturality
