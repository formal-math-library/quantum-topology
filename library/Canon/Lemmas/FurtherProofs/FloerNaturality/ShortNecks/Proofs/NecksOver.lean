/-
Short necks over marked surfaces, read on one surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.MarkedThrough
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.SewnDiffeomorph
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.StretchFlow

/-!
# Short necks over marked surfaces

The stabilised diagrams of short necks of all sizes over all marked surfaces that carry a disc to a
disc are read on one surface: the disc is stretched first.  A morphism between complexes is a neck
morphism if it is the map `x ↦ x × {c}` for all short necks, followed by the identification.

## Main definitions

* `FurtherProofs.FloerNaturality.stretchedSurface`: a marked surface, with the disc stretched.
* `FurtherProofs.FloerNaturality.NeckPlace.IsKeptBy`: surfaces with a marking that is holomorphic
  on the disc.
* `FurtherProofs.FloerNaturality.NeckPlace.IsQuiet`: data that are standard over the disc.
* `FurtherProofs.FloerNaturality.IsNeckOver`: short necks, read on one surface.
* `FurtherProofs.FloerNaturality.IsNeckHom`: neck morphisms.

## Main results

* `FurtherProofs.FloerNaturality.IsMatched.stretched`: the disc of a neck of any size is carried to
  a disc of one size.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Stretch

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  (c₀ : BoundaryCoordinates S 1) (h₀ : (c₀.coord 0).target = ball 0 4)

/-- The stretch of the disc of a coordinate: inside the circle of radius two the coordinate is
multiplied by `exp (-t)`. -/
def discStretch : ℝ → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S :=
  (exists_stretchFlow c₀ h₀ (a := 2) (b := 3) two_pos (by norm_num) (by norm_num)).choose

/-- The marked surface `Z`, with the disc stretched before. -/
def stretchedSurface (Z : MarkedSurface S) (t : ℝ) : MarkedSurface S :=
  markedThrough ⟨S, discStretch c₀ h₀ t, (exists_stretchFlow c₀ h₀ (a := 2) (b := 3) two_pos
    (by norm_num) (by norm_num)).choose_spec.choose_spec.2.2.2.2.2.2 t⟩ Z

variable {c₀} {Z : MarkedSurface S} {c₀' c' : BoundaryCoordinates Z.Carrier 1}
  {c : BoundaryCoordinates S 1} {t : ℝ}

/-- **The disc of a neck** of any size is carried to a disc of one size. -/
theorem IsMatched.stretched (h : IsMatched c₀ c₀' Z.map) (hc : IsShrunkCoordinate c c₀ (1 / 2))
    (ht : 0 ≤ t) (hc' : IsShrunkCoordinate c' c₀' (Real.exp (-t) / 2)) :
    IsMatched c c' (stretchedSurface c₀ h.target Z t).map := by
  have hs := (exists_stretchFlow c₀ h.target (a := 2) (b := 3) two_pos (by norm_num)
    (by norm_num)).choose_spec.choose_spec
  have key : ∀ x ∈ (c.coord 0).source, discStretch c₀ h.target t x ∈ (c₀.coord 0).source ∧
      c₀.coord 0 (discStretch c₀ h.target t x) = Real.exp (-t) * c₀.coord 0 x ∧
        ‖c₀.coord 0 x‖ < 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := (hc.mem_source x).1 hx
    have h3 : ‖c₀.coord 0 x‖ < 2 := by linarith
    exact ⟨(hs.2.2.2.2.1 t x h1).1, hs.2.2.2.2.2.1 t ht x h1 h3, h3⟩
  have hsrc : ∀ x ∈ (c.coord 0).source, (stretchedSurface c₀ h.target Z t).map x ∈
      (c'.coord 0).source := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := key x hx
    refine (hc'.mem_source _).2 ⟨h.mem_source _ h1, ?_⟩
    have e : c₀'.coord 0 ((stretchedSurface c₀ h.target Z t).map x) =
        c₀.coord 0 (discStretch c₀ h.target t x) := h.coord_eq _ h1
    rw [e, h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    nlinarith [Real.exp_pos (-t)]
  refine ⟨hc.target, hc'.target, hsrc, fun x hx => ?_⟩
  obtain ⟨h1, h2, -⟩ := key x hx
  have e : c₀'.coord 0 ((stretchedSurface c₀ h.target Z t).map x) =
      c₀.coord 0 (discStretch c₀ h.target t x) := h.coord_eq _ h1
  have e' := hc'.coord_eq _ (hsrc x hx)
  rw [e, h2, hc.coord_eq x hx] at e'
  have hne : ((Real.exp (-t) / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos (Real.exp_pos _) two_pos).ne'
  refine mul_left_cancel₀ hne (e'.symm.trans ?_)
  push_cast
  ring

end Stretch

variable {D : PointedDiagram} (N : NeckPlace D)

/-- The marking is holomorphic on the disc. -/
def NeckPlace.IsKeptBy (Z : MarkedSurface D.Surface) : Prop :=
  ∀ x ∈ (N.coord.coord 0).source, ∀ u : ℂ,
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z.map x (Complex.I * u : ℂ)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z.map x u)

variable {N} in
/-- The surface, marked by itself, is standard on every disc. -/
theorem NeckPlace.isKeptBy_refl : N.IsKeptBy (.refl D.Surface) := fun x _ v => by
  have h (v : ℂ) : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (MarkedSurface.refl D.Surface).map x v) =
      v := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (mfderiv_id (I := 𝓘(ℝ, ℂ)) (x := x))
  exact (h _).trans (congrArg (Complex.I * ·) (h v).symm)

/-- The tuples with a point in the disc are in the open set of the data. -/
def NeckPlace.IsQuiet (A : AnalyticData D) : Prop :=
  ∀ x : SymmetricProductSpace D.Surface D.d,
    (∃ a ∈ SymmetricProductSpace.points x, a ∈ (N.coord.coord 0).source) → x ∈ A.nearDiagonal

variable {c : BoundaryCoordinates D.Surface 1} (hc : IsShrunkCoordinate c N.coord (1 / 2))
  {Z : MarkedSurface D.Surface}

/-- **Short necks over a marked surface** that carries the disc of the neck to a disc, read on one
surface: the disc is stretched before.  They are short for this disc divided by `r`. -/
inductive IsNeckOver (A : AnalyticData D)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d))
    (U : Set AngleTorus) (K : ℝ≥0) (r : ℝ) (P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus) (b : ℝ) :
    ∀ X : MarkedSurface (ModelSurface c), EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (SymmetricProductSpace X.Carrier (D.d + 1)) → Prop
  /-- A short neck of size `exp (-t) / 2`. -/
  | mk (N' : NeckPlace (markedDiagram D Z)) (hN : IsMatched N.coord N'.coord Z.map) (t : ℝ)
      (ht : 0 ≤ t) (hb : Real.exp (-t) / 2 ≤ b) {c' : BoundaryCoordinates Z.Carrier 1}
      (hc' : IsShrunkCoordinate c' N'.coord (Real.exp (-t) / 2))
      (N₁ : NeckPlace (markedDiagram D Z)) (hr : IsShrunkCoordinate N₁.coord N'.coord r) {l : ℝ}
      (hc₁ : IsShrunkCoordinate c' N₁.coord l) (X : MarkedSurface (ModelSurface c'))
      (A' : AnalyticData (N₁.model hc₁))
      (Q : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace X.Carrier (D.d + 1)))
      (h : IsShortNeck N₁ hc₁ (markedData Z A) J U K b P X A' Q) :
      IsNeckOver A J U K r P b (markedThrough (sewnMarking (stretchedSurface N.coord N.target Z t)
        (hN.stretched hc ht hc')) X) Q

variable {S : Set D.Generator} {S' : Set (N.model hc).Generator}

variable (S S') in
/-- The generators in `S'` are those over the generators in `S`. -/
def NeckPlace.IsOver : Prop :=
  ∀ x, modelGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint) x ∈ S' ↔ x ∈ S

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hS : N.IsOver hc S S') (m : Fin D.k) (f : Flavour)
  (hk : D.k = 1) (hS' : IsClassClosed (N.model hc) S') (hord : HasDomainOrder (N.model hc) S')

/-- **Neck morphisms**: for all short necks over the path `r` the morphism `g` to the complex of the
path `w` is the map `x ↦ x × {c}`, followed by the identification. -/
def IsNeckHom (r : PathDatum S Z) {Y : MarkedSurface (N.model hc).Surface} (w : PathDatum S' Y)
    (g : lowComplex m f S Z r.2.1 ⟶ lowComplex (D := N.model hc) m f S' Y w.2.1) : Prop :=
  ∀ U ∈ 𝓝 (AngleTorus.mk 1 1), ∀ (K : ℝ≥0), ∀ l ∈ Ioc (0 : ℝ) 1, ∀ P, IsTorusStructure P →
    ∃ δ > 0, ∀ b ∈ Ioo 0 δ, ∀ (X : MarkedSurface (N.model hc).Surface) Q,
      IsNeckOver N hc r.1 r.2.1 U K l P b X Q → ∀ A' : AnalyticData (N.model hc),
        (markedData X A').IsPath Q → ∃ O ∈ 𝓝 Q, ∀ q : LowPath A' 3 S' X, q.1 ∈ O →
          ∃ h, g = VariableComplex.homMk (C := lowComplex m f S Z r.2.1)
            (C' := lowComplex (D := N.model hc) m f S' X q.1) (relabel (ZMod 2) f.levels
              ((modelGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint)).subtypeEquiv
                fun x => (hS x).symm)) h ≫
            (transport (D := N.model hc) m f hk hS' hord (⟨A', q⟩ : PathDatum S' X) w).hom

end FurtherProofs.FloerNaturality

end
