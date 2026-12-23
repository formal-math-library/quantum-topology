/-
Morphisms of linked balls read in product coordinates, and the map they give.
-/
import Canon.FoamCategories.Ball.Standard
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.CarriedTo
import Canon.Lemmas.FloerLinks.Ball.Comparison

/-!
# Readings of morphisms of linked balls

A reading of a morphism of linked balls is a link cobordism between the links in two charts, seen
in some product coordinates.  If readings exist, give one map for equivalent morphisms and compose
along composites, each morphism has one map between the homologies in any two charts.

## Main definitions and results

* `FloerLinks.Ball.IsReading f c c' S`: `S` is `f` read in coordinates with the charts `c`, `c'`.
* `FloerLinks.Ball.HasCoordinates`: every morphism is read in all adapted coordinates.
* `FloerLinks.Ball.HasReadings`, `FloerLinks.Ball.RespectsEquivalence N k`,
  `FloerLinks.Ball.RespectsComposites N k`: what the topology of the annulus provides.
* `FloerLinks.Ball.morphismMap`: the map of a morphism, and its properties.
-/

open FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Ball

variable {X Y Z : BallLink}

/-- The cobordism `S` is the morphism `f` read in some product coordinates and a chart of the
sphere, with the charts `c` and `c'` at its two ends. -/
def IsReading (f : BallCobordism X Y) (c : LinkChart X) (c' : LinkChart Y)
    (S : LinkCobordism c.link c'.link) : Prop :=
  ∃ (Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space)
    (τ : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    IsSphereChart q τ ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier) ∧
      f.embedding c.point = Θ (q, 0) ∧ (∀ x, f.embedding (c.toFun x) = Θ (τ x, 0)) ∧
      c'.point = Θ (q, 1) ∧ (∀ x, c'.toFun x = Θ (τ x, 1)) ∧
      f.IsCobordismInCoordinates Θ τ S

/-- Every morphism of linked balls has a reading. -/
def HasReadings : Prop :=
  ∀ (X Y : BallLink) (f : BallCobordism X Y),
    ∃ (c : LinkChart X) (c' : LinkChart Y) (S : LinkCobordism c.link c'.link), IsReading f c c' S

/-- Every morphism has product coordinates, positive at the bottom for the inner ball, and in all
of them, off a vertical segment, it is a cobordism between the links in two charts. -/
def HasCoordinates : Prop :=
  ∀ (X Y : BallLink) (f : BallCobordism X Y),
    Exists f.IsAnnulusChart ∧ (∀ q, Exists (IsSphereChart q)) ∧
    ∀ Θ, f.IsAnnulusChart Θ →
      (∃ j, (∀ p, f.embedding (j p) = Θ (p, 0)) ∧
        (Manifold.sphereOrientation 3).IsBoundary j X.orientation) ∧
      (∃ q, ∀ t ∈ Set.Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier) ∧
      ∀ q τ, IsSphereChart q τ → (∀ t ∈ Set.Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier) →
        ∃ (c : LinkChart X) (c' : LinkChart Y),
          f.embedding c.point = Θ (q, 0) ∧ (∀ x, f.embedding (c.toFun x) = Θ (τ x, 0)) ∧
          c'.point = Θ (q, 1) ∧ (∀ x, c'.toFun x = Θ (τ x, 1)) ∧
          ∃ S : Knot.LinkCobordism c.link c'.link, f.IsCobordismInCoordinates Θ τ S

/-- Coordinates give readings. -/
theorem hasReadings (hK : HasCoordinates) : HasReadings := fun X Y f => by
  obtain ⟨⟨Θ, hΘ⟩, hτ, h⟩ := hK X Y f
  obtain ⟨-, ⟨q, hq⟩, h⟩ := h Θ hΘ
  obtain ⟨τ, hτ⟩ := hτ q
  obtain ⟨c, c', h1, h2, h3, h4, S, hS⟩ := h q τ hτ hq
  exact ⟨c, c', S, Θ, τ, q, hτ, hq, h1, h2, h3, h4, hS⟩

variable (N : ℕ) (k : Type) [CommRing k]

/-- Readings of equivalent morphisms have maps that agree through comparisons. -/
def RespectsEquivalence : Prop :=
  ∀ (X Y : BallLink) (f f' : BallCobordism X Y) (c d : LinkChart X) (c' d' : LinkChart Y)
    (S : LinkCobordism c.link c'.link) (T : LinkCobordism d.link d'.link)
    (u : LinkKhR N k c.link →ₗ[k] LinkKhR N k d.link)
    (u' : LinkKhR N k c'.link →ₗ[k] LinkKhR N k d'.link)
    (g : LinkKhR N k c.link →ₗ[k] LinkKhR N k c'.link)
    (h : LinkKhR N k d.link →ₗ[k] LinkKhR N k d'.link),
    f.Equivalent f' → IsReading f c c' S → IsReading f' d d' T → IsComparison c d u →
    IsComparison c' d' u' → IsKhRMap N k S g → IsKhRMap N k T h → u'.comp g = h.comp u

/-- A reading of a composite has the composite of the maps of readings of its two parts. -/
def RespectsComposites : Prop :=
  ∀ (X Y Z : BallLink) (f : BallCobordism X Y) (f' : BallCobordism Y Z) (fg : BallCobordism X Z)
    (c d : LinkChart X) (a b : LinkChart Y) (e e' : LinkChart Z)
    (S : LinkCobordism c.link a.link) (T : LinkCobordism b.link e.link)
    (U : LinkCobordism d.link e'.link)
    (u : LinkKhR N k d.link →ₗ[k] LinkKhR N k c.link)
    (v : LinkKhR N k a.link →ₗ[k] LinkKhR N k b.link)
    (w : LinkKhR N k e.link →ₗ[k] LinkKhR N k e'.link)
    (g : LinkKhR N k c.link →ₗ[k] LinkKhR N k a.link)
    (g' : LinkKhR N k b.link →ₗ[k] LinkKhR N k e.link)
    (h : LinkKhR N k d.link →ₗ[k] LinkKhR N k e'.link),
    BallCobordism.IsComposite fg f f' → IsReading f c a S → IsReading f' b e T →
    IsReading fg d e' U → IsComparison d c u → IsComparison a b v → IsComparison e e' w →
    IsKhRMap N k S g → IsKhRMap N k T g' → IsKhRMap N k U h →
    h = w.comp (g'.comp (v.comp (g.comp u)))

variable {N k}

/-- A morphism is equivalent to itself. -/
theorem equivalent_refl (f : BallCobordism X Y) : f.Equivalent f :=
  (AdditionalLemmas.LinkedBalls.IsCarriedTo.refl f).equivalent

variable (hM : HasLinkMaps N k) (hP : HasChartPaths) (hind : IsPathIndependent N k)
  (hR : HasReadings) (hE : RespectsEquivalence N k)

/-- The map of a morphism between the homologies in the charts `a` and `b`: that of a reading,
carried to these charts by comparisons. -/
def morphismMap (f : BallCobordism X Y) (a : LinkChart X) (b : LinkChart Y) :
    LinkKhR N k a.link →ₗ[k] LinkKhR N k b.link :=
  ((comparison hM hP hind (hR X Y f).choose_spec.choose b).toLinearMap.comp
    (hM.existsUnique (hR X Y f).choose_spec.choose_spec.choose).choose).comp
      (comparison hM hP hind a (hR X Y f).choose).toLinearMap

include hE in
/-- The map of a morphism is that of any reading of an equivalent one. -/
theorem morphismMap_eq {f f' : BallCobordism X Y} (hff : f.Equivalent f') {c : LinkChart X}
    {c' : LinkChart Y} {T : LinkCobordism c.link c'.link} (hT : IsReading f' c c' T)
    {h : LinkKhR N k c.link →ₗ[k] LinkKhR N k c'.link} (hh : IsKhRMap N k T h)
    (a : LinkChart X) (b : LinkChart Y) :
    morphismMap hM hP hind hR f a b =
      ((comparison hM hP hind c' b).toLinearMap.comp h).comp
        (comparison hM hP hind a c).toLinearMap := by
  set c₀ := (hR X Y f).choose
  set c₀' := (hR X Y f).choose_spec.choose
  set g := (hM.existsUnique (hR X Y f).choose_spec.choose_spec.choose).choose
  have key := hE X Y f f' c₀ c c₀' c' _ T _ _ g h hff (hR X Y f).choose_spec.choose_spec.choose_spec
    hT (isComparison_comparison hM hP hind c₀ c) (isComparison_comparison hM hP hind c₀' c')
    (hM.existsUnique _).choose_spec.1 hh
  show ((comparison hM hP hind c₀' b).toLinearMap.comp g).comp _ = _
  rw [← comparison_trans hM hP hind c₀' c' b, ← comparison_trans hM hP hind a c₀ c,
    LinearMap.comp_assoc g, key]
  simp only [LinearMap.comp_assoc]
  rfl

/-- The map of a morphism is homogeneous: it moves the bidegree by one amount. -/
theorem exists_morphismMap_mem_part (f : BallCobordism X Y) (a : LinkChart X) (b : LinkChart Y) :
    ∃ d : ℤ × ℤ, ∀ p, ∀ x ∈ LinkKhR.part a.link p,
      morphismMap hM hP hind hR f a b x ∈ LinkKhR.part b.link (p + d) :=
  ⟨_, fun p x hx => comparison_mem_part hM hP hind _ b _ _
    (hM.mem_part (hM.existsUnique _).choose_spec.1 p _ (comparison_mem_part hM hP hind a _ p x hx))⟩

/-- A composite has the composite of the maps. -/
theorem morphismMap_comp (hC : RespectsComposites N k) {f : BallCobordism X Y}
    {f' : BallCobordism Y Z} {fg : BallCobordism X Z} (h : BallCobordism.IsComposite fg f f')
    (a : LinkChart X) (b : LinkChart Y) (e : LinkChart Z) :
    morphismMap hM hP hind hR fg a e =
      (morphismMap hM hP hind hR f' b e).comp (morphismMap hM hP hind hR f a b) := by
  have key := hC X Y Z f f' fg (hR X Y f).choose (hR X Z fg).choose
    (hR X Y f).choose_spec.choose (hR Y Z f').choose (hR Y Z f').choose_spec.choose
    (hR X Z fg).choose_spec.choose _ _ _ _ _ _ _ _ _ h
    (hR X Y f).choose_spec.choose_spec.choose_spec (hR Y Z f').choose_spec.choose_spec.choose_spec
    (hR X Z fg).choose_spec.choose_spec.choose_spec
    (isComparison_comparison hM hP hind _ _) (isComparison_comparison hM hP hind _ _)
    (isComparison_comparison hM hP hind _ _) (hM.existsUnique _).choose_spec.1
    (hM.existsUnique _).choose_spec.1 (hM.existsUnique _).choose_spec.1
  rw [morphismMap, key]
  simp only [morphismMap, ← comparison_trans hM hP hind (hR Y Z f').choose_spec.choose
    (hR X Z fg).choose_spec.choose e, ← comparison_trans hM hP hind a (hR X Z fg).choose
    (hR X Y f).choose, ← comparison_trans hM hP hind (hR X Y f).choose_spec.choose b
    (hR Y Z f').choose, LinearMap.comp_assoc]

end FloerLinks.Ball

end
