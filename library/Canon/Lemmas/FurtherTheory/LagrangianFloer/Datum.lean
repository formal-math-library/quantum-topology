/-
Families of twisted vanishing cycles and the complexes of sheaves glued from them.
-/
import Canon.TopologicalTheories.SkeinFloer.LagrangianPair
import Canon.FurtherTheory.LagrangianFloer.PerverseSheaf

/-!
# Complexes of sheaves glued from twisted vanishing cycles

The functions of which the two descriptions of charts of a pair of Lagrangians are made, and the
gluing property in terms of them.
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

open FarTopology.SkeinFloer (twistedVanishingCycles twistedVanishingCyclesPullback)

/-- The functions of a family of charts over a space `X`. -/
structure Datum (n : ℕ) (X : TopCat.{0}) where
  /-- The number of parameters. -/
  d : ℕ
  /-- The base. -/
  U : Set (Coord d × Coord n)
  /-- The critical points. -/
  S : Set U
  /-- The potential. -/
  f : U → ℂ
  /-- The function whose square roots twist. -/
  φ : U → ℂ
  /-- The points of the space under the critical points. -/
  x : TopCat.of S ⟶ X

namespace Datum

variable {n : ℕ} {X : TopCat.{0}}

/-- Data with the same functions are equal. -/
theorem mk_eq {d : ℕ} {U U' : Set (Coord d × Coord n)} {S : Set U} {S' : Set U'} {f φ : U → ℂ}
    {f' φ' : U' → ℂ} {x : TopCat.of S ⟶ X} {x' : TopCat.of S' ⟶ X} (hU : U = U')
    (hS : ∀ z h h', (⟨z, h⟩ : U) ∈ S ↔ (⟨z, h'⟩ : U') ∈ S') (hf : ∀ z h h', f ⟨z, h⟩ = f' ⟨z, h'⟩)
    (hφ : ∀ z h h', φ ⟨z, h⟩ = φ' ⟨z, h'⟩)
    (hx : ∀ z h h' k k', x ⟨⟨z, h⟩, k⟩ = x' ⟨⟨z, h'⟩, k'⟩) :
    (⟨d, U, S, f, φ, x⟩ : Datum n X) = ⟨d, U', S', f', φ', x'⟩ := by
  subst hU
  obtain rfl : S = S' := Set.ext fun z => hS z.1 z.2 z.2
  obtain rfl : f = f' := funext fun z => hf z.1 z.2 z.2
  obtain rfl : φ = φ' := funext fun z => hφ z.1 z.2 z.2
  obtain rfl : x = x' := ConcreteCategory.hom_ext _ _ fun z => hx z.1.1 z.1.2 z.1.2 z.2 z.2
  rfl

/-- The inclusion of the critical points. -/
def incl (D : Datum n X) : TopCat.of D.S ⟶ TopCat.of D.U :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The twisted vanishing cycles. -/
def cycles (k : Type) [Field k] (D : Datum n X) :
    CochainComplex ((TopCat.of D.S).Sheaf (ModuleCat.{0} k)) ℤ :=
  twistedVanishingCycles k (U := TopCat.of D.U) D.f D.φ D.incl n

/-- A map of bases which preserves all functions. -/
@[ext]
structure Hom (D' D : Datum n X) where
  /-- The map. -/
  G : TopCat.of D'.U ⟶ TopCat.of D.U
  mem : ∀ z ∈ D'.S, G z ∈ D.S
  f_eq : ∀ u, D'.f u = D.f (G u)
  φ_eq : ∀ u, D'.φ u = D.φ (G u)
  x_eq : ∀ z : D'.S, D.x ⟨G z.1, mem _ z.2⟩ = D'.x z

namespace Hom

variable {D' D : Datum n X} (g : Hom D' D)

/-- The map of critical points. -/
def crit : TopCat.of D'.S ⟶ TopCat.of D.S :=
  TopCat.ofHom ⟨fun z => ⟨g.G z.1, g.mem _ z.2⟩,
    (g.G.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem crit_comp : g.crit ≫ D.x = D'.x := by
  ext z : 1
  exact g.x_eq z

/-- Pullback of the twisted vanishing cycles. -/
def pull (k : Type) [Field k] : inverseImage k g.crit (D.cycles k) ⟶ D'.cycles k :=
  twistedVanishingCyclesPullback k (i := D.incl) (i' := D'.incl) (j := g.crit) (G := g.G) rfl
    g.f_eq g.φ_eq n

/-- Two maps between equal data are equal if they agree on vectors. -/
theorem heq {D₁' D₂' D₁ D₂ : Datum n X} (e' : D₁' = D₂') (e : D₁ = D₂) (g₁ : Hom D₁' D₁)
    (g₂ : Hom D₂' D₂) (h : ∀ (z₁ : D₁'.U) (z₂ : D₂'.U), z₁.1 ≍ z₂.1 → (g₁.G z₁).1 ≍ (g₂.G z₂).1) :
    g₁ ≍ g₂ := by
  subst e' e
  refine heq_of_eq (Hom.ext ?_)
  ext z : 1
  exact Subtype.ext (eq_of_heq (h z z HEq.rfl))

end Hom

/-- The complex `K` has isomorphisms with the twisted vanishing cycles of all members of a family,
natural for a family of maps. -/
def IsGlued (k : Type) [Field k] {I : Type*} {HomI : I → I → Type*} (D : I → Datum n X)
    (H : ∀ i' i, HomI i' i → Datum.Hom (D i') (D i))
    (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))) : Prop :=
  ∃ θ : ∀ i, InverseImageIso k (D i).x K.obj ((D i).cycles k), ∀ i' i (g : HomI i' i),
    (θ i).IsCompatible (θ i') (H i' i g).crit (H i' i g).crit_comp ((H i' i g).pull k)

/-- The gluing property passes to a family which maps to another one. -/
theorem IsGlued.comap {k : Type} [Field k] {I J : Type*} {HomI : I → I → Type*}
    {HomJ : J → J → Type*} {D : I → Datum n X} {H : ∀ i' i, HomI i' i → Datum.Hom (D i') (D i)}
    {E : J → Datum n X} {H' : ∀ j' j, HomJ j' j → Datum.Hom (E j') (E j)}
    {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))} (h : IsGlued k D H K) (Φ : J → I)
    (hE : ∀ j, E j = D (Φ j))
    (hH : ∀ j' j (g : HomJ j' j), ∃ g' : HomI (Φ j') (Φ j), H' j' j g ≍ H (Φ j') (Φ j) g') :
    IsGlued k E H' K := by
  obtain rfl : E = fun j => D (Φ j) := funext hE
  obtain ⟨θ, hθ⟩ := h
  refine ⟨fun j => θ (Φ j), fun j' j g => ?_⟩
  obtain ⟨g', e⟩ := hH j' j g
  have key : ∀ h, h = H (Φ j') (Φ j) g' →
      (θ (Φ j)).IsCompatible (θ (Φ j')) h.crit h.crit_comp (h.pull k) := by
    rintro _ rfl
    exact hθ _ _ g'
  exact key _ (eq_of_heq e)

end Datum

open FarTopology.SkeinFloer (PairData ChartFamily zeroSection coordGradient projectionRatio)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (L : PairData V)

/-- The functions of a family of charts of a pair in a normed space. -/
def embeddedDatum (c : ChartFamily L) : Datum L.halfDim L.intersection where
  d := c.paramDim
  U := zeroSection c.domain
  S := {z | coordGradient c.gen z.1 = 0}
  f := fun z => c.gen z.1
  φ := fun z => projectionRatio L c.map c.gen z.1
  x := c.toIntersection

/-- The map of functions of a map of families. -/
def embeddedHom (c' c : ChartFamily L) (g : ChartFamily.Hom c' c) :
    Datum.Hom (embeddedDatum L c') (embeddedDatum L c) where
  G := g.baseMap
  mem := fun z hz => (g.critMap ⟨z, hz⟩).2
  f_eq := fun z => g.gen_eq z.1 z.2
  φ_eq := fun z => g.projectionRatio_eq z.2
  x_eq := fun z => ConcreteCategory.congr_hom g.critMap_toIntersection z

/-- The description of the perverse sheaf of a pair in a normed space by functions. -/
theorem isPerverseSheafOfPair_iff_isGlued (k : Type) [Field k]
    (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))) :
    FarTopology.SkeinFloer.IsPerverseSheafOfPair L k K ↔
      (∀ x : L.intersection, ∃ c : ChartFamily L, c.paramDim = 0 ∧ x ∈ Set.range c.toIntersection) ∧
        Datum.IsGlued k (embeddedDatum L) (embeddedHom L) K :=
  Iff.rfl

end FurtherTheory.LagrangianFloer

end
