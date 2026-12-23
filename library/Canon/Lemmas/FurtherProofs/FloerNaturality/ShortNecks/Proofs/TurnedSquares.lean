/-
Changes of the upper circles for necks on triples in another order.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.ChangeInverses
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CarriedBack
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.CarriedModels
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReadSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReversedNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedFaces

/-!
# Squares on triples in another order

The stabilised triple over a marked surface is compared with a stabilised triple that begins with
the second family and has other circles on the torus.  When a diffeomorphism carries one to the
other, changes of the upper circles that commute with the inclusions of the generators there do so
for the first triple.

## Main definitions

* `FurtherProofs.FloerNaturality.HasNeckCounts`: the discs near the path of a neck.

## Main results

* `FurtherProofs.FloerNaturality.hasNeckCounts_of_isReadAs`: the discs are carried back.
* `FurtherProofs.FloerNaturality.hasUpperSquare_of_isReadAs`: the squares are carried back.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality SymmetricProductSpace
open FurtherProofs.NeckTriangles
open FurtherTheory.FloerNaturality.Associativity (discs)
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The generator over a generator and a crossing, read on another stabilised multi-diagram. -/
theorem IsReadAs.apply_overGenerator {n n' : ℕ} {D : MultiDiagram n} {D' : MultiDiagram n'}
    {ι : Fin n → Fin n'} {g : D.Surface → D'.Surface} {c : BoundaryCoordinates D.Surface 1}
    {c' : BoundaryCoordinates D'.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hc' : (c'.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)}
    {hdis' : Disjoint (c'.coord 0).source (circleUnion D' ∪ range D'.w)}
    {δ : Fin n → Circle → AngleTorus} {hδ : IsTorusSystem δ} {δ' : Fin n' → Circle → AngleTorus}
    {hδ' : IsTorusSystem δ'} {Φ : (modelMultiDiagram D c hc hdis hδ).Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
      (modelMultiDiagram D' c' hc' hdis' hδ').Surface} {hΦ : IsOrientationPreservingOn Φ univ}
    {hd : D'.d + 1 = D.d + 1} {Δ : MultiAnalyticData (modelMultiDiagram D c hc hdis hδ)}
    {Δ' : MultiAnalyticData (modelMultiDiagram D' c' hc' hdis' hδ')}
    {e : ∀ i j, (modelMultiDiagram D c hc hdis hδ).Generator i j ≃
      (modelMultiDiagram D' c' hc' hdis' hδ').Generator (ι i) (ι j)}
    (h : IsReadAs ι Φ hΦ hd Δ Δ' e) {ρ : AngleTorus → AngleTorus}
    (hold : ∀ x ∈ circleUnion D ∪ range D.w, Φ (oldMap c x) = oldMap c' (g x))
    (hnew : ∀ i t, Φ (newMap c (δ i t)) = newMap c' (ρ (δ i t))) {i j : Fin n}
    {x : D.Generator i j} {y : D'.Generator (ι i) (ι j)} (hxy : Carries g x.1 y.1) {p : AngleTorus}
    (hp : p ∈ range (δ i) ∩ range (δ j)) (hp' : ρ p ∈ range (δ' (ι i)) ∩ range (δ' (ι j))) :
    e i j (overGenerator hc hdis hδ x hp) = overGenerator hc' hdis' hδ' y hp' :=
  Subtype.ext (Carries.unique (h.carries i j _) (carries_overGenerator hold hnew hxy hp hp'))

variable {D : MultiDiagram 3}

/-- Near `P'` the discs between the generators over selected ones with one crossing are those of
`P`. -/
def HasNeckCounts (N : MultiPlace D) {c : BoundaryCoordinates D.Surface 1}
    (hc : IsShrunkCoordinate c N.coord (1 / 2)) {δ : Fin 3 → Circle → AngleTorus}
    (hδ : IsTorusSystem δ) {i j : Fin 3} (hij : i ≠ j) (m : Fin D.k) (S : Set (D.Generator i j))
    {Z : MarkedSurface D.Surface} (P : MarkedPath (M := D) Z)
    (Δ' : MultiAnalyticData (N.model hc hδ)) {X : MarkedSurface (N.model hc hδ).Surface}
    (P' : MarkedPath (M := N.model hc hδ) X) : Prop :=
  ∃ O ∈ 𝓝 P', ∀ R ∈ O, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (markedMultiData X Δ').nearDiagonal (markedMultiData X Δ').metric R →
    ∀ (S' : Set ((N.model hc hδ).Generator i j))
      (h : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ S S') {q : AngleTorus}
      (hq : q ∈ range (δ i) ∩ range (δ j)) (x y : S) (n : ℤ),
      markedCount (D := (N.model hc hδ).pair i j hij) m S' X R (h.lift hq x) (h.lift hq y) n =
        markedCount (D := D.pair i j hij) m S Z P x y n

variable {N : MultiPlace D}
  {c : BoundaryCoordinates D.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {δ δ' : Fin 3 → Circle → AngleTorus} {hδ : IsTorusSystem δ} {hδ' : IsTorusSystem δ'}
  {m : Fin D.k} {f : Flavour} {V : ∀ i j, Set (D.Generator i j)} {Δ : MultiAnalyticData D}
  {Z : MarkedSurface D.Surface}
  {P Q : MarkedPath (M := D) Z} {N₁ : MultiPlace (turnedTriple (markedMulti D Z))}
  {c' : BoundaryCoordinates Z.Carrier 1} {l : ℝ} {hc' : IsShrunkCoordinate c' N₁.coord l}

variable {Φ : (N.model hc hδ).Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (N₁.model hc' hδ').Surface}
  {hΦ : IsOrientationPreservingOn Φ univ} {Δ₁ : MultiAnalyticData (N.model hc hδ)}
  {Δ' : MultiAnalyticData (N₁.model hc' hδ')}
  {e : ∀ i j, (N.model hc hδ).Generator i j ≃
    (N₁.model hc' hδ').Generator (![2, 0, 1] i) (![2, 0, 1] j)}
  (h : IsReadAs ![2, 0, 1] Φ hΦ rfl Δ₁ Δ' e) {ρ : AngleTorus ≃ AngleTorus}
  (hρ : ∀ i, ρ '' range (δ i) = range (δ' (![2, 0, 1] i)))
  (hold : ∀ x ∈ circleUnion D ∪ range D.w, Φ (oldMap c x) = oldMap c' (Z.map x))
  (hnew : ∀ i t, Φ (newMap c (δ i t)) = newMap c' (ρ (δ i t)))
  {P' Q' : (N₁.model hc' hδ').PathOn}

include h hρ hold hnew

/-- **The discs near the paths of a neck**, read on a stabilised triple that begins with the second
family. -/
theorem hasNeckCounts_of_isReadAs
    (h₁ : ∀ᶠ R in nearPaths Δ' (i := 2) (j := 0) (by decide) P', HasDiscsAbove
      (D := turnedTriple (markedMulti D Z)) (i := 2) (j := 0) hc'.target
      (disjoint_source_of_shrunk hc' N₁.disjoint) hδ' m (markedPoint D Z 0 1 '' V 0 1) P R)
    (h₀ : ∀ᶠ R in nearPaths Δ' (i := 2) (j := 1) (by decide) Q', HasDiscsAbove
      (D := turnedTriple (markedMulti D Z)) (i := 2) (j := 1) hc'.target
      (disjoint_source_of_shrunk hc' N₁.disjoint) hδ' m (markedPoint D Z 0 2 '' V 0 2) Q R) :
    HasNeckCounts N hc hδ (show (0 : Fin 3) ≠ 1 by decide) m (V 0 1) P Δ₁
        (X := ⟨(N₁.model hc' hδ').Surface, Φ, hΦ⟩) P' ∧
      HasNeckCounts N hc hδ (show (0 : Fin 3) ≠ 2 by decide) m (V 0 2) Q Δ₁
        (X := ⟨(N₁.model hc' hδ').Surface, Φ, hΦ⟩) Q' := by
  have hρ' : ∀ {i p}, p ∈ range (δ i) → ρ p ∈ range (δ' (![2, 0, 1] i)) := fun {i _} hp =>
    hρ i ▸ mem_image_of_mem ρ hp
  have key {i j : Fin 3} (hij : i ≠ j) (hij' : ![(2 : Fin 3), 0, 1] i ≠ ![2, 0, 1] j)
      {S : Set (D.Generator i j)} {P : MarkedPath (M := D) Z} {P' : (N₁.model hc' hδ').PathOn}
      (H : ∀ᶠ R in nearPaths Δ' hij' P', ∀ x ∈ S, ∀ y ∈ S, ∀ (q : AngleTorus)
        (hq : q ∈ range (δ i) ∩ range (δ j)) (n : ℤ), discs (D := N₁.model hc' hδ') m R
          (e i j (overGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ x hq))
          (e i j (overGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ y hq)) n =
        discs (D := markedMulti D Z) m P (markedPoint D Z i j x) (markedPoint D Z i j y) n) :
      HasNeckCounts N hc hδ hij m S P Δ₁ (X := ⟨(N₁.model hc' hδ').Surface, Φ, hΦ⟩) P' :=
    ⟨_, eventually_nhdsWithin_iff.1 H, fun R hR hpath S' a q hq x y n =>
      (h.discs_eq hij m m S' R (a.lift hq x) (a.lift hq y) n).symm.trans
        (hR ((h.isPath_iff hij hij' R).1 hpath) x.1 x.2 y.1 y.2 q hq n)⟩
  refine ⟨key (by decide) (by decide) (h₁.mono fun R hR x hx y hy q hq n => ?_),
    key (by decide) (by decide) (h₀.mono fun R hR x hx y hy q hq n => ?_)⟩
  all_goals
    rw [h.apply_overGenerator hold hnew (carries_markedPoint Z x) hq ⟨hρ' hq.1, hρ' hq.2⟩,
      h.apply_overGenerator hold hnew (carries_markedPoint Z y) hq ⟨hρ' hq.1, hρ' hq.2⟩]
    exact hR _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) _ ⟨hρ' hq.1, hρ' hq.2⟩ n

/-- **Changes of the upper circles**, read on a stabilised triple that begins with the second
family. -/
theorem hasUpperSquare_of_isReadAs
    (key : ∀ {S₁' : Set ((N₁.model hc' hδ').Generator 2 0)}
      {S₃' : Set ((N₁.model hc' hδ').Generator 2 1)}
      (h₁ : AreAbove (D := turnedTriple (markedMulti D Z)) (i := 2) (j := 0) hc'.target
        (disjoint_source_of_shrunk hc' N₁.disjoint) hδ' (markedPoint D Z 0 1 '' V 0 1) S₁')
      (h₃ : AreAbove (D := turnedTriple (markedMulti D Z)) (i := 2) (j := 1) hc'.target
        (disjoint_source_of_shrunk hc' N₁.disjoint) hδ' (markedPoint D Z 0 2 '' V 0 2) S₃')
      {q r : AngleTorus} (hq : q ∈ range (δ' 2) ∩ range (δ' 0))
      (hr : r ∈ range (δ' 2) ∩ range (δ' 1)),
      IsProductSetting (N₁.model hc' hδ') m f .minus f S₁'
        (torsionGenerators (N₁.model hc' hδ') m 0 1) S₃' →
      ∀ᶠ R in nearPaths Δ' (i := 2) (j := 0) (by decide) P' ×ˢ
          nearPaths Δ' (i := 2) (j := 1) (by decide) Q',
        Δ'.IsRegularPath 3 2 0 (by decide) R.1 → Δ'.IsRegularPath 3 2 1 (by decide) R.2 →
        ∀ φ φ', IsUpperMap (D := turnedTriple (markedMulti D Z)) (i := 2) (j := 0) (l := 1)
            (S₁ := markedPoint D Z 0 1 '' V 0 1) (S₃ := markedPoint D Z 0 2 '' V 0 2)
            ((markedMultiData Z Δ).face ![1, 2, 0] (by decide) D.two_le) m f (by decide) P Q φ →
          IsUpperMap Δ' m f (show (0 : Fin 3) ≠ 1 by decide) R.1 R.2 φ' →
          AreEquivariantlyHomotopic (lowerLevel (ZMod 2) (markedPoint D Z 0 1 '' V 0 1) f.levels)
            (pathDifferential (D := markedMulti D Z) m f (markedPoint D Z 0 1 '' V 0 1) P)
            (lowerLevel (ZMod 2) S₃' f.levels)
            (pathDifferential (D := N₁.model hc' hδ') m f S₃' R.2)
            (φ' ∘ₗ chainsOn (ZMod 2) f.levels (h₁.lift hq))
            (chainsOn (ZMod 2) f.levels (h₃.lift hr) ∘ₗ φ)) :
    HasUpperSquare N hc hδ m f V Δ P Q (X := ⟨(N₁.model hc' hδ').Surface, Φ, hΦ⟩) Δ₁ P' Q' := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  intro V' h₁ h₀ q r hq hr hprod
  have hδρ : ∀ i p, ρ p ∈ range (δ' (![2, 0, 1] i)) ↔ p ∈ range (δ i) := fun i p => by
    rw [← hρ, ρ.injective.mem_set_image]
  have hover₁ : ∀ (x : D.Generator 0 1) p (hp : p ∈ range (δ 0) ∩ range (δ 1))
      (hp' : ρ p ∈ range (δ' 2) ∩ range (δ' 0)),
      e 0 1 (overGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ x hp) =
        overGenerator (D := turnedTriple (markedMulti D Z)) (i := 2) (j := 0) hc'.target
          (disjoint_source_of_shrunk hc' N₁.disjoint) hδ' (markedPoint D Z 0 1 x) hp' :=
    fun x _ => h.apply_overGenerator hold hnew (carries_markedPoint Z x)
  have hover₀ : ∀ (x : D.Generator 0 2) p (hp : p ∈ range (δ 0) ∩ range (δ 2))
      (hp' : ρ p ∈ range (δ' 2) ∩ range (δ' 1)),
      e 0 2 (overGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ x hp) =
        overGenerator (D := turnedTriple (markedMulti D Z)) (i := 2) (j := 1) hc'.target
          (disjoint_source_of_shrunk hc' N₁.disjoint) hδ' (markedPoint D Z 0 2 x) hp' :=
    fun x _ => h.apply_overGenerator hold hnew (carries_markedPoint Z x)
  have a₁ := h₁.carried (D' := turnedTriple (markedMulti D Z)) (i' := 2) (j' := 0)
    (markedPoint D Z 0 1) (e 0 1) (ρ := ρ) (fun p hp => ⟨(hδρ 0 p).1 hp.1, (hδρ 1 p).1 hp.2⟩) hover₁
  have a₀ := h₀.carried (D' := turnedTriple (markedMulti D Z)) (i' := 2) (j' := 1)
    (markedPoint D Z 0 2) (e 0 2) (ρ := ρ) (fun p hp => ⟨(hδρ 0 p).1 hp.1, (hδρ 2 p).1 hp.2⟩) hover₀
  have H' : IsProductSetting (N₁.model hc' hδ') m f .minus f (e 0 1 '' V' 0 1)
      (torsionGenerators (N₁.model hc' hδ') m 0 1) (e 0 2 '' V' 0 2) := by
    have := hprod ⟨(N₁.model hc' hδ').Surface, Φ, hΦ⟩
    rw [← image_markedPoint_torsionGenerators (M := N.model hc hδ) m h12] at this
    exact h.image_torsionGenerators m m h12 ▸ h.isProductSetting m this
  have hq' : ρ q ∈ range (δ' 2) ∩ range (δ' 0) := ⟨(hδρ 0 q).2 hq.1, (hδρ 1 q).2 hq.2⟩
  have hr' : ρ r ∈ range (δ' 2) ∩ range (δ' 1) := ⟨(hδρ 0 r).2 hr.1, (hδρ 2 r).2 hr.2⟩
  obtain ⟨p₁, hp₁, p₀, hp₀, key⟩ := eventually_prod_iff.1 (key a₁ a₀ hq' hr' H')
  refine ⟨_, eventually_nhdsWithin_iff.1 hp₁, _, eventually_nhdsWithin_iff.1 hp₀,
    fun R₁ hR₁ R₀ hR₀ hr₁ hr₀ φ φ' ⟨ψ, hψ, hφψ⟩ hφ' => ?_⟩
  obtain ⟨ψ', hψ', hφψ'⟩ := h.exists_isUpperMap h01 (by decide) m hφ'
  have hr₁' := (h.isRegularPath_iff h01 (by decide) R₁).1 hr₁
  have hr₀' := (h.isRegularPath_iff h02 (by decide) R₀).1 hr₀
  have hψf := IsUpperMap.face (D := markedMulti D Z) (e := ![1, 2, 0]) (a := 2) (b := 0) (c := 1)
    (hab := by decide) (by decide) D.two_le (hbc := by decide) hψ
  have K := key (hR₁ hr₁'.path) (hR₀ hr₀'.path) hr₁' hr₀' ψ ψ' hψf hψ'
  exact areEquivariantlyHomotopic_relabel (L := f.levels) ((markedPoint D Z 0 1).image (V 0 1))
    ((e 0 2).image (V' 0 2)) (a := markedCount (D := D.pair 0 1 h01) m (V 0 1) Z P)
    (b := restrictCoeff (Associativity.discs (D := markedMulti D Z) m P)
      (markedPoint D Z 0 1 '' V 0 1) (markedPoint D Z 0 1 '' V 0 1)) (fun _ _ _ => rfl)
    (fun x y n => h.discs_eq h02 m m (V' 0 2) R₀ x y n)
    (comp_comp_eq (chainsOn_comp_relabel _ _ _ _ fun x => Subtype.ext (hover₁ x.1 q hq hq').symm)
      hφψ')
    (comp_comp_eq hφψ (chainsOn_comp_relabel _ _ _ _ fun x =>
      Subtype.ext (hover₀ x.1 r hr hr').symm)) K

end FurtherProofs.FloerNaturality

end
