/-
Commuting squares of changes of circles, read on a marked surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MultiNecks

/-!
# Squares on marked surfaces

The stabilised diagrams of a short neck have changes of circles that commute with the inclusions of
the generators, up to homotopy.  Here the short neck is the multi-diagram of a marked surface of the
model: the squares on the two are the same.

## Main results

* `FurtherProofs.FloerNaturality.IsReadOn.areEquivariantlyHomotopic_square`: squares are those on
  the marked surfaces.
* `FurtherProofs.FloerNaturality.hasLowerSquare_of_eq`,
  `FurtherProofs.FloerNaturality.hasUpperSquare_of_eq`: squares of a multi-diagram that is equal
  to that of a marked surface.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Data of a multi-diagram that is equal to one on a marked surface are carried data. -/
theorem exists_markedMultiData_heq {n : ℕ} {M W : MultiDiagram n} {X : MarkedSurface M.Surface}
    (e : markedMulti M X = W) (Δ₁ : MultiAnalyticData W) :
    ∃ Δ : MultiAnalyticData M, HEq (markedMultiData X Δ) Δ₁ := by
  subst e
  exact (exists_markedMultiData_eq X Δ₁).imp fun _ h => heq_of_eq h

/-- Paths of a multi-diagram that is equal to one on a marked surface are paths over it. -/
theorem exists_markedPath_heq {n : ℕ} {M W : MultiDiagram n} {X : MarkedSurface M.Surface}
    (e : markedMulti M X = W) {Δ : MultiAnalyticData M} {Δ₁ : MultiAnalyticData W}
    (hΔ : HEq (markedMultiData X Δ) Δ₁) {P₁ : W.PathOn}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ₁.nearDiagonal Δ₁.metric P₁) :
    ∃ P : MarkedPath (M := M) X, HEq P P₁ ∧ IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (markedMultiData X Δ).nearDiagonal (markedMultiData X Δ).metric P := by
  subst e
  obtain rfl := eq_of_heq hΔ
  exact ⟨P₁, HEq.rfl, hP⟩

section Square

/-- Maps of generators that correspond to each other have corresponding maps of chains. -/
theorem chainsOn_comp_relabel (R : Type*) [CommRing R] (L : Set ℤ) {G₀ G₁ H₀ H₁ : Type*}
    (e : G₀ ≃ G₁) (e' : H₀ ≃ H₁) {ι : G₀ → H₀} {ι' : G₁ → H₁} (h : ∀ x, ι' (e x) = e' (ι x)) :
    chainsOn R L ι' ∘ₗ relabel R L e = relabel R L e' ∘ₗ chainsOn R L ι := by
  refine (Finsupp.lmapDomain_comp ..).symm.trans (Eq.trans ?_ (Finsupp.lmapDomain_comp ..))
  exact congrArg _ (funext fun x => Prod.ext (h x.1) rfl)

variable {n n' : ℕ} {M : MultiDiagram n} {M' : MultiDiagram n'}
  {Z : MarkedSurface M.Surface} {X : MarkedSurface M'.Surface} {a b r s : Fin n}
  {a' b' r' s' : Fin n'} {m : Fin M.k} {m' : Fin M'.k} {f : Flavour} {S : Set (M.Generator a b)}
  {T : Set (M.Generator r s)} {S' : Set (M'.Generator a' b')} {T' : Set (M'.Generator r' s')}
  {φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (T × f.levels →₀ ZMod 2)}
  {ψ : (markedPoint M Z a b '' S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (markedPoint M Z r s '' T × f.levels →₀ ZMod 2)}
  {φ' : (S' × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (T' × f.levels →₀ ZMod 2)}
  {ψ' : (markedPoint M' X a' b' '' S' × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (markedPoint M' X r' s' '' T' × f.levels →₀ ZMod 2)}

/-- **Squares are those on the marked surfaces.** -/
theorem IsReadOn.areEquivariantlyHomotopic_square (hab : a ≠ b) (hrs' : r' ≠ s')
    {P : MarkedPath Z} {R : MarkedPath X} (h : IsReadOn Z φ ψ) (h' : IsReadOn X φ' ψ')
    {ι : S → S'} {κ : T → T'} {ι' : markedPoint M Z a b '' S → markedPoint M' X a' b' '' S'}
    {κ' : markedPoint M Z r s '' T → markedPoint M' X r' s' '' T'}
    (hι : ∀ x, ι' ((markedPoint M Z a b).image S x) = (markedPoint M' X a' b').image S' (ι x))
    (hκ : ∀ x, κ' ((markedPoint M Z r s).image T x) = (markedPoint M' X r' s').image T' (κ x))
    (H : AreEquivariantlyHomotopic (lowerLevel (ZMod 2) (markedPoint M Z a b '' S) f.levels)
      (pathDifferential (D := markedMulti M Z) m f (markedPoint M Z a b '' S) P)
      (lowerLevel (ZMod 2) (markedPoint M' X r' s' '' T') f.levels)
      (pathDifferential (D := markedMulti M' X) m' f (markedPoint M' X r' s' '' T') R)
      (ψ' ∘ₗ chainsOn (ZMod 2) f.levels ι') (chainsOn (ZMod 2) f.levels κ' ∘ₗ ψ)) :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount (D := M.pair a b hab) m S Z P) f.levels)
      (lowerLevel (ZMod 2) T' f.levels)
      (levelDifferential (markedCount (D := M'.pair r' s' hrs') m' T' X R) f.levels)
      (φ' ∘ₗ chainsOn (ZMod 2) f.levels ι) (chainsOn (ZMod 2) f.levels κ ∘ₗ φ) :=
  areEquivariantlyHomotopic_relabel (L := f.levels) ((markedPoint M Z a b).image S)
    ((markedPoint M' X r' s').image T') (a := markedCount (D := M.pair a b hab) m S Z P)
    (b := restrictCoeff (Associativity.discs (D := markedMulti M Z) m P) (markedPoint M Z a b '' S)
      (markedPoint M Z a b '' S)) (a' := markedCount (D := M'.pair r' s' hrs') m' T' X R)
    (b' := restrictCoeff (Associativity.discs (D := markedMulti M' X) m' R)
      (markedPoint M' X r' s' '' T') (markedPoint M' X r' s' '' T'))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (comp_comp_eq (chainsOn_comp_relabel _ _ _ _ hι) h')
    (comp_comp_eq h (chainsOn_comp_relabel _ _ _ _ hκ)) H

end Square

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} {N : MultiPlace D}
  {c : BoundaryCoordinates D.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {δ : Fin 3 → Circle → AngleTorus} {hδ : IsTorusSystem δ} {m : Fin D.k} {f : Flavour}
  {V : ∀ i j, Set (D.Generator i j)} {Δ : MultiAnalyticData D} {Z : MarkedSurface D.Surface}
  {P Q : MarkedPath (M := D) Z} {X : MarkedSurface (N.model hc hδ).Surface}
  {Δ' : MultiAnalyticData (N.model hc hδ)} {P' Q' : MarkedPath (M := N.model hc hδ) X}
  {W : MultiDiagram 3} {Δ₁ : MultiAnalyticData W} {P₁ Q₁ : W.PathOn} {m₁ : Fin W.k}
  {o : ∀ i j, (markedMulti D Z).Generator i j → ∀ p ∈ range (δ i) ∩ range (δ j), W.Generator i j}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The images of the selected generators on the marked surface. -/
theorem AreAbove.mem_image_markedPoint_iff {i j : Fin 3} {S : Set (D.Generator i j)}
    {S' : Set ((N.model hc hδ).Generator i j)}
    (h : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ S S')
    {o : (markedMulti D Z).Generator i j → ∀ p ∈ range (δ i) ∩ range (δ j),
      (markedMulti (N.model hc hδ) X).Generator i j}
    (ho : ∀ x p hp, o (markedPoint D Z i j x) p hp = markedPoint (N.model hc hδ) X i j
      (overGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ x hp)) (y p hp) :
    o y p hp ∈ markedPoint (N.model hc hδ) X i j '' S' ↔ y ∈ markedPoint D Z i j '' S := by
  obtain ⟨x, rfl⟩ := (markedPoint D Z i j).surjective y
  rw [ho, (markedPoint _ _ _ _).injective.mem_set_image,
    (markedPoint _ _ _ _).injective.mem_set_image]
  exact h x p hp

variable (e : markedMulti (N.model hc hδ) X = W) (hΔ : HEq (markedMultiData X Δ') Δ₁)
  (hP : HEq P' P₁) (hQ : HEq Q' Q₁) (hm : HEq m m₁)
  (ho : ∀ i j x p hp, HEq (o i j (markedPoint D Z i j x) p hp).1
    (markedPoint (N.model hc hδ) X i j (overGenerator hc.target
      (disjoint_source_of_shrunk hc N.disjoint) hδ x hp)).1)
include e hΔ hP hQ hm ho

/-- **Changes of the lower circles**, on a multi-diagram that is equal to that of the marked surface
of the model. -/
theorem hasLowerSquare_of_eq
    (H : ∀ (S₂ : Set (W.Generator 1 2)) (S₃ : Set (W.Generator 0 2))
      (h₂ : ∀ y p hp, o 1 2 y p hp ∈ S₂ ↔ y ∈ markedPoint D Z 1 2 '' V 1 2)
      (h₃ : ∀ y p hp, o 0 2 y p hp ∈ S₃ ↔ y ∈ markedPoint D Z 0 2 '' V 0 2) (q r : AngleTorus)
      (hq : q ∈ range (δ 1) ∩ range (δ 2)) (hr : r ∈ range (δ 0) ∩ range (δ 2)),
      IsProductSetting W m₁ .minus f f (torsionGenerators W m₁ 0 1) S₂ S₃ →
      ∀ᶠ R in nearPaths Δ₁ (i := 1) (j := 2) (by decide) P₁ ×ˢ
          nearPaths Δ₁ (i := 0) (j := 2) (by decide) Q₁,
        Δ₁.IsRegularPath 3 1 2 (by decide) R.1 → Δ₁.IsRegularPath 3 0 2 (by decide) R.2 →
        ∀ φ φ', IsLowerMap (markedMultiData Z Δ) m f (show (0 : Fin 3) ≠ 1 by decide) P Q φ →
          IsLowerMap Δ₁ m₁ f (show (0 : Fin 3) ≠ 1 by decide) R.1 R.2 φ' →
          AreEquivariantlyHomotopic (lowerLevel (ZMod 2) (markedPoint D Z 1 2 '' V 1 2) f.levels)
            (pathDifferential (D := markedMulti D Z) m f (markedPoint D Z 1 2 '' V 1 2) P)
            (lowerLevel (ZMod 2) S₃ f.levels) (pathDifferential m₁ f S₃ R.2)
            (φ' ∘ₗ chainsOn (ZMod 2) f.levels fun x : ↥(markedPoint D Z 1 2 '' V 1 2) =>
              (⟨o 1 2 x.1 q hq, (h₂ _ _ _).2 x.2⟩ : S₂))
            ((chainsOn (ZMod 2) f.levels fun x : ↥(markedPoint D Z 0 2 '' V 0 2) =>
              (⟨o 0 2 x.1 r hr, (h₃ _ _ _).2 x.2⟩ : S₃)) ∘ₗ φ)) :
    HasLowerSquare N hc hδ m f V Δ P Q Δ' P' Q' := by
  subst e
  obtain rfl := eq_of_heq hΔ
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hm
  have ho := fun i j x p hp => Subtype.ext (eq_of_heq (ho i j x p hp))
  intro V' h₁ h₀ q r hq hr hprod
  obtain ⟨p₁, hp₁, p₀, hp₀, key⟩ := eventually_prod_iff.1 (H _ _
    (h₁.mem_image_markedPoint_iff (ho 1 2)) (h₀.mem_image_markedPoint_iff (ho 0 2)) q r hq hr
      (hprod X))
  exact ⟨_, eventually_nhdsWithin_iff.1 hp₁, _, eventually_nhdsWithin_iff.1 hp₀,
    fun R₁ hR₁ R₀ hR₀ hr₁ hr₀ φ φ' ⟨ψ, hψ, e⟩ ⟨ψ', hψ', e'⟩ =>
      e.areEquivariantlyHomotopic_square (by decide) (by decide) e'
        (fun x => Subtype.ext (ho 1 2 x.1 q hq)) (fun x => Subtype.ext (ho 0 2 x.1 r hr))
        (key (hR₁ hr₁.path) (hR₀ hr₀.path) hr₁ hr₀ ψ ψ' hψ hψ')⟩

/-- **Changes of the upper circles**, on a multi-diagram that is equal to that of the marked surface
of the model. -/
theorem hasUpperSquare_of_eq
    (H : ∀ (S₁ : Set (W.Generator 0 1)) (S₃ : Set (W.Generator 0 2))
      (h₁ : ∀ y p hp, o 0 1 y p hp ∈ S₁ ↔ y ∈ markedPoint D Z 0 1 '' V 0 1)
      (h₃ : ∀ y p hp, o 0 2 y p hp ∈ S₃ ↔ y ∈ markedPoint D Z 0 2 '' V 0 2) (q r : AngleTorus)
      (hq : q ∈ range (δ 0) ∩ range (δ 1)) (hr : r ∈ range (δ 0) ∩ range (δ 2)),
      IsProductSetting W m₁ f .minus f S₁ (torsionGenerators W m₁ 1 2) S₃ →
      ∀ᶠ R in nearPaths Δ₁ (i := 0) (j := 1) (by decide) P₁ ×ˢ
          nearPaths Δ₁ (i := 0) (j := 2) (by decide) Q₁,
        Δ₁.IsRegularPath 3 0 1 (by decide) R.1 → Δ₁.IsRegularPath 3 0 2 (by decide) R.2 →
        ∀ φ φ', IsUpperMap (markedMultiData Z Δ) m f (show (1 : Fin 3) ≠ 2 by decide) P Q φ →
          IsUpperMap Δ₁ m₁ f (show (1 : Fin 3) ≠ 2 by decide) R.1 R.2 φ' →
          AreEquivariantlyHomotopic (lowerLevel (ZMod 2) (markedPoint D Z 0 1 '' V 0 1) f.levels)
            (pathDifferential (D := markedMulti D Z) m f (markedPoint D Z 0 1 '' V 0 1) P)
            (lowerLevel (ZMod 2) S₃ f.levels) (pathDifferential m₁ f S₃ R.2)
            (φ' ∘ₗ chainsOn (ZMod 2) f.levels fun x : ↥(markedPoint D Z 0 1 '' V 0 1) =>
              (⟨o 0 1 x.1 q hq, (h₁ _ _ _).2 x.2⟩ : S₁))
            ((chainsOn (ZMod 2) f.levels fun x : ↥(markedPoint D Z 0 2 '' V 0 2) =>
              (⟨o 0 2 x.1 r hr, (h₃ _ _ _).2 x.2⟩ : S₃)) ∘ₗ φ)) :
    HasUpperSquare N hc hδ m f V Δ P Q Δ' P' Q' := by
  subst e
  obtain rfl := eq_of_heq hΔ
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hm
  have ho := fun i j x p hp => Subtype.ext (eq_of_heq (ho i j x p hp))
  intro V' h₁ h₀ q r hq hr hprod
  obtain ⟨p₁, hp₁, p₀, hp₀, key⟩ := eventually_prod_iff.1 (H _ _
    (h₁.mem_image_markedPoint_iff (ho 0 1)) (h₀.mem_image_markedPoint_iff (ho 0 2)) q r hq hr
      (hprod X))
  exact ⟨_, eventually_nhdsWithin_iff.1 hp₁, _, eventually_nhdsWithin_iff.1 hp₀,
    fun R₁ hR₁ R₀ hR₀ hr₁ hr₀ φ φ' ⟨ψ, hψ, e⟩ ⟨ψ', hψ', e'⟩ =>
      e.areEquivariantlyHomotopic_square (by decide) (by decide) e'
        (fun x => Subtype.ext (ho 0 1 x.1 q hq)) (fun x => Subtype.ext (ho 0 2 x.1 r hr))
        (key (hR₁ hr₁.path) (hR₀ hr₀.path) hr₁ hr₀ ψ ψ' hψ hψ')⟩

end FurtherProofs.FloerNaturality

end
