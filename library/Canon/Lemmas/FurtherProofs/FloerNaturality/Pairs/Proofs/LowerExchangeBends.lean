/-
Bend morphisms and exchanges of the lower circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.LowExchangeHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.LowerBends

/-!
# Bend morphisms and exchanges of the lower circles

The bend morphisms commute with the exchanges of the lower circles of two systems, since these are
the morphisms of triangle maps.

## Main results

* `FurtherProofs.FloerNaturality.isBentLowTurn_lowExchangeHom`: exchanges are given by triangles.
* `FurtherProofs.FloerNaturality.lowExchangeHom_comp_of_isBendHom`: exchanges and bends.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {M N : NeckPlace E}

variable (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour} {S S₂ : TupleSystem E}
  {Q Q₂ : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ a₂ b₀ : CircleFamily E} {S' S₂' : TupleSystem (N.model hc)}
  {Q' Q₂' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' a₂' b₀' : CircleFamily (N.model hc)}
  (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀') (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')
  (hB₂ : N.Bends hc m S₂ Q₂ a₂ b₀ S₂' Q₂' a₂' b₀') (hQ₂' : IsSidedClass (E := N.model hc) m S₂' Q₂')
  (hR₂' : HasReferences (E := N.model hc) m Q₂' a₂' b₀')
  {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
  {v' : CircleVertex (E := N.model hc) m f S₂' Q₂' a₂' b₀'}

section Core

variable {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i))

/-- The morphism of exchanges for families of two handlebodies. -/
theorem isBentLowTurn_lowExchangeHom
    {R' : ∀ {n : ℕ}, (Fin n → CircleFamily (N.model hc)) → (Fin n → Fin 3) → Prop}
    (hY : IsLowExchangeClass (E := N.model hc) m S' S₂' Q' Q₂' a₀' a₂' b₀' R')
    {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)
    (h : R' ![N.addCircle hc (a 2) (δ 2), N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 0) (δ 0)]
      ![0, 1, 2]) :
    IsBentLowTurn hY.isSided_fst hY.references_fst hY.isSided_snd hY.references_snd H ha hδ
      (lowExchangeHom hY v v') := by
  have e : ![N.addCircle hc (a 0) (δ 0), N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 2) (δ 2)] =
      fun i => N.addCircle hc (a i) (δ i) := funext fun i => by fin_cases i <;> rfl
  have h' := hY.triple h (i := 2) (j := 1) (l := 0) (by decide) (by decide) (by decide)
  obtain ⟨K, G, h₁, h₂, HK⟩ : IsLowExchanged (E := N.model hc) m f S' S₂'
    (fun i => N.addCircle hc (a i) (δ i)) ![2, 1, 0] := e ▸ hY.isExchanged f h'
  refine ⟨hY.isSided_fst.pair (hY.isSided_fst.of_minus (hY.fst h)) (i := 1) (j := 0) (by decide)
    rfl rfl, ?_, ?_⟩
  · have := HK.corner 0 rfl 1 rfl 2 rfl (by decide)
    rwa [← h₁ 1 2 rfl rfl, ← h₂ 0 2 rfl rfl] at this
  intro X Δ r q φ ra rb hs ra' rb' hs' hr hq hφ
  obtain ⟨i, e'⟩ := lowExchangeHom_eq_homMk hY K (i := 0) (j := 1) (l := 2) h (by decide)
    (by decide) (by decide) (r := r) (q := q) (h₁ := ra) (h₂ := rb) (h₃ := hs) (h₁' := ra')
    (h₂' := rb') (h₃' := hs') ((isNearlySymmetricPathFor_markedMultiData X Δ _).1 hr.path)
    ((isNearlySymmetricPathFor_markedMultiData X Δ _).1 hq.path) hφ
  let u : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' := ⟨_, _, _, _, _, ra, rb, hs, X, r⟩
  let w : CircleVertex (E := N.model hc) m f S₂' Q₂' a₂' b₀' := ⟨_, _, _, _, _, ra', rb', hs', X, q⟩
  exact ⟨i, (vertexIso_comp_lowExchangeHom hY u v v').trans ((lowExchangeHom_comp_vertexIso hY u w
    v').symm.trans (congrArg (· ≫ (vertexIso hY.isSided_snd hY.references_snd w v').hom) e'))⟩

end Core

variable (hQ : IsSidedClass m S Q) {Z : MarkedSurface E.Surface} {a' a b : CircleFamily E}
  {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {ha' : IsDiagramFamily E a'}
  {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a' b}

include hM in
/-- **Bend morphisms and exchanges** of the lower circles. -/
theorem lowExchangeHom_comp_of_isBendHom (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    (hS₂' : DependsOnCircles S₂') (hX₂' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
      X.Carries m S₂' Q₂' a₂' b₀' S₂' Q₂' a₂' b₀')
    {R : ∀ {n : ℕ}, (Fin n → CircleFamily E) → (Fin n → Fin 3) → Prop}
    {R' : ∀ {n : ℕ}, (Fin n → CircleFamily (N.model hc)) → (Fin n → Fin 3) → Prop}
    (hX : IsLowExchangeClass m S S₂ Q Q₂ a₀ a₂ b₀ R)
    (hY : IsLowExchangeClass (E := N.model hc) m S' S₂' Q' Q₂' a₀' a₂' b₀' R')
    (h : R ![b, a, a'] ![0, 1, 2])
    (h' : ∀ {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}, IsTorusMotion σ →
      IsTorusSystem ![torusLower, σ ∘ torusLower, torusUpper] →
      IsThinSystem ![torusLower, σ ∘ torusLower, torusUpper] id →
      R' ![N.addCircle hc b torusUpper, N.addCircle hc a (σ ∘ torusLower),
        N.addCircle hc a' torusLower] ![0, 1, 2])
    (H : AreFamilies E ![a', a, b]) {n : ℕ}
    (hn : HasLowTriangleBound H.multi (H.lowTurnGens m S S₂) n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
      (H.lowTurnGens m S S₂ i j) n) {Δ : MultiAnalyticData H.multi}
    (hΔ : M.IsQuietSet Δ.nearDiagonal) {ra rb hs ra' rb' hs'}
    (r : LowPath (D := withCircles ha hb hx) (Δ.pairData 1 2 (by decide)) 3 {x | x.1 ∈ S a b} Z)
    (q : LowPath (D := withCircles ha' hb hx') (Δ.pairData 0 2 (by decide)) 3 {x | x.1 ∈ S₂ a' b} Z)
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 1 2 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1)
    (hu' : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hu : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    (hw' : (⟨a', b, ha', hb, hx', ra', rb', hs', Z, ⟨_, q⟩⟩ :
      CircleVertex m f S₂ Q₂ a₂ b₀).IsGood M)
    (hw : (⟨a', b, ha', hb, hx', ra', rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S₂ Q₂ a₂ b₀).IsGood N)
    {g g'} (hg : IsBendHom hB hY.isSided_fst hY.references_fst hu v g)
    (hg' : IsBendHom hB₂ hY.isSided_snd hY.references_snd hw v' g') :
    lowExchangeHom hX ⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩
      ⟨a', b, ha', hb, hx', ra', rb', hs', Z, ⟨_, q⟩⟩ ≫ g' = g ≫ lowExchangeHom hY v v' := by
  obtain ⟨K, G, h₁, h₂, HK⟩ := hX.isExchanged f (hX.triple h (i := 2) (j := 1) (l := 0) (by decide)
    (by decide) (by decide))
  have hm : ∀ i, N.Misses (![a', a, b] i) := Fin.forall_fin_succ.2
    ⟨hw.lower, Fin.forall_fin_two.2 ⟨hu.lower, hu.upper⟩⟩
  have hT : IsLowCorner H.multi m f (show (0 : Fin 3) ≠ 1 by decide) (H.lowTurnGens m S S₂ 1 2)
      (H.lowTurnGens m S S₂ 0 2) := by
    have := HK.corner 0 rfl 1 rfl 2 rfl (by decide)
    rwa [← h₁ 1 2 rfl rfl, ← h₂ 0 2 rfl rfl] at this
  obtain ⟨ψ, φ, hψ, hφ⟩ := hT.exists_isLowerMap hr hq
  obtain ⟨i, e⟩ := lowExchangeHom_eq_homMk hX H (i := 0) (j := 1) (l := 2) h (by decide)
    (by decide) (by decide) (r := ⟨_, r⟩) (q := ⟨_, q⟩) (h₁ := ra) (h₂ := rb) (h₃ := hs)
    (h₁' := ra') (h₂' := rb') (h₃' := hs') r.2.1 q.2.1 ⟨ψ, hψ, hφ⟩
  refine (congrArg (· ≫ g') e).trans (comp_eq_of_isBentLowTurn hM hB _ _ hB₂ _ _ H hm
    hX.isSided_fst hX.isSided_snd hΔ hn hn' hT hr hq hu' hu hw' hw hg hg' ?_ hS' hX' hS₂' hX₂'
      ⟨ψ, hψ, hφ⟩)
  intro σ hδ hσ ht
  exact isBentLowTurn_lowExchangeHom H hm hY hδ (h' hσ hδ ht)

end FurtherProofs.FloerNaturality
