/-
Bend morphisms and changes of the upper circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendReferences
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.FamilyPlaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.SewnSettings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.TurnedBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.DiscTranslations
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.QuietData
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.UpperNecks

/-!
# Bend morphisms and changes of the upper circles

A disc is off three families `a, b, b'` of circles, and the model surface has one handle more there.
With the thin triple of the torus, whose first two circles are the standard ones, the new families
are again three families.  Over short necks the square of the triangle maps of `a, b, b'`, of those
of the new families and of the maps `x ↦ x × {c}` commutes.  So the bend morphisms commute with the
morphisms of the triangle maps: with the identifications for two pairs of circles of one system, and
with the exchanges of two systems.

## Main definitions

* `FurtherProofs.FloerNaturality.AreFamilies.turnGens`: the generators at the pairs of a triple.
* `FurtherProofs.FloerNaturality.HaveUpperNecks`: short necks with commuting squares.
* `FurtherProofs.FloerNaturality.IsBentTurn`: the triangle maps of the new families give one
  morphism.

## Main results

* `FurtherProofs.FloerNaturality.haveUpperNecks_of_lowBounds`: there are such necks.
* `FurtherProofs.FloerNaturality.IsBendOver.lifted`: bend morphisms over necks on a triple.
* `FurtherProofs.FloerNaturality.comp_eq_of_isBentTurn`: the square of the triangle maps.
* `FurtherProofs.FloerNaturality.upperHom_comp_of_isBendHom`: changes of the upper circles.
* `FurtherProofs.FloerNaturality.exchangeHom_comp_of_isBendHom`: exchanges.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Bounds

variable {D : MultiDiagram 3} {m : Fin D.k} {V S : ∀ i j, Set (D.Generator i j)}

/-- The bounds of low triangles and discs when second corners are torsion generators, and windings
along the second circles that come from the others are windings along the third ones. -/
theorem exists_lowBounds_of_span (hk : D.k = 1) {B B₁ B₂ : AddSubgroup (D.Surface → ℤ)}
    (hV : V 1 2 = torsionGenerators D m 1 2)
    (h : familySpan D 1 ⊓ (familySpan D 0 ⊔ familySpan D 2) ≤ familySpan D 2)
    (hB : blockDomains D {1, 2} ≤ B) (h₀₂ : HasDomainGuard D B ∅ (V 0 2))
    (h₀₁ : HasDomainGuard D B₁ ∅ (V 0 1)) (h₁₂ : HasDomainGuard D B₂ ∅ (V 1 2)) :
    ∃ n, HasLowTriangleBound D V n ∧
      ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n := by
  refine exists_lowBounds_of_guards (B := ⊥) hk (exists_hasLowTriangleBound_of_hasCornerLoops hk
    (fun x _ y hy v _ => hasCornerLoops_second hk m (by decide) (by decide) (by decide) hB
      (hV.subset hy) h) h₀₂) fun i j hij => ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
  exacts [h₀₁.mono bot_le le_rfl le_rfl, h₀₂.mono bot_le le_rfl le_rfl,
    h₁₂.mono bot_le le_rfl le_rfl]

/-- The bounds of low triangles and discs for two handlebodies. -/
theorem IsExchangeSetting.exists_lowBounds {T T' T'' : Set (Fin 3)}
    (H : IsExchangeSetting D m .minus T T' T'' S) (h0 : 0 ∈ T) (h1 : 1 ∈ T') (h2 : 2 ∈ T'')
    (h₀₁ : S 0 1 = V 0 1) (h₀₂ : S 0 2 = V 0 2) (h₁₂ : V 1 2 = torsionGenerators D m 1 2) :
    ∃ n, HasLowTriangleBound D V n ∧
      ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n :=
  have h : (-1 : ℤ) ∈ Flavour.minus.levels := show (-1 : ℤ) < 0 by norm_num
  exists_lowBounds_of_span H.fst.one h₁₂ (H.span 0 h0 1 h1 2 h2)
    ((blockDomains_pair_le (.inl h1) (.inr h2)).trans le_sup_right) (h₀₂ ▸ H.strong h 0 h0 2 h2)
    (h₀₁ ▸ H.fst.strong h 0 h0 1 h1) (h₁₂ ▸ H.turn.strong h 1 h1 2 h2)

end Bounds

variable {E : PointedDiagram} {M N : NeckPlace E}

/-- The generators in `S` for the first two families, those in `S₂` for the first and the last one,
and the torsion generators of the last two. -/
def AreFamilies.turnGens {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (m : Fin E.k)
    (S S₂ : TupleSystem E) (i j : Fin 3) : Set (H.multi.Generator i j) :=
  Fin.cases (motive := fun i => Set (H.multi.Generator i j))
    {x | x.1 ∈ (![S, S, S₂] : Fin 3 → TupleSystem E) j (a 0) (a j)}
    (fun i => torsionGenerators H.multi m i.succ j) i

/-- **Short necks for a change of the upper circles**: when the data are quiet on a larger disc `M`,
then after arbitrarily small translations of `M` there is a thin triple of the torus, and over all
short necks with these circles the square of the triangle maps of the three families, of those of
the new ones and of the maps `x ↦ x × {c}` commutes. -/
def HaveUpperNecks (N : NeckPlace E) {c : BoundaryCoordinates E.Surface 1}
    (hc : IsShrunkCoordinate c N.coord (1 / 2)) {a : Fin 3 → CircleFamily E} (H : AreFamilies E a)
    (m : Fin E.k) (f : Flavour) (V : ∀ i j, Set (H.multi.Generator i j)) : Prop :=
  ∀ (ha : ∀ i, N.Misses (a i)) {M : NeckPlace E} (haM : ∀ i, M.Misses (a i)),
    IsShrunkCoordinate N.coord M.coord (1 / 2) → ∀ {Δ : MultiAnalyticData H.multi},
    M.IsQuietSet Δ.nearDiagonal → ∀ {Z : MarkedSurface E.Surface}, M.IsKeptBy Z →
    ∀ {P Q : MarkedPath (M := H.multi) Z},
    (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 1 (by decide) P →
    (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) Q →
    ∃ᶠ p in 𝓝 (0 : ℂ), ∃ (σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (hσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ y = y)
      (hδ : IsTorusSystem ![torusLower, torusUpper, σ ∘ torusUpper]),
      IsTorusMotion σ ∧ σ '' range torusLower = range torusLower ∧
      IsThinSystem ![torusLower, torusUpper, σ ∘ torusUpper] ![1, 2, 0] ∧
      ∀ (τ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface) (hτ : IsDiscTranslation M.coord p τ),
        ∃ S₁ S₀, IsTorusStructure S₁ ∧ IsTorusStructure S₀ ∧
        ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ K : ℝ≥0, ∃ l ∈ Ioc (0 : ℝ) 1, ∀ᶠ b in 𝓝[>] (0 : ℝ),
          ∃ (X : MarkedSurface ((N.ofFamilies H ha).model hc hδ).Surface)
            (Δ' : MultiAnalyticData ((N.ofFamilies H ha).model hc hδ))
            (P' Q' : MarkedPath (M := (N.ofFamilies H ha).model hc hδ) X),
            IsMultiNeck (N.ofFamilies H ha) hc hδ (show (0 : Fin 3) ≠ 1 by decide) Δ
              (Z := markedThrough ⟨E.Surface, τ, hτ.1⟩ Z) P U K l S₁ b (σ := .refl _ _ _)
                (fun _ _ => rfl) X P' ∧
            IsMultiNeck (N.ofFamilies H ha) hc hδ (show (0 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨E.Surface, τ, hτ.1⟩ Z) Q U K l S₀ b hσ X Q' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk
              (markedMultiData X Δ').nearDiagonal (markedMultiData X Δ').metric P' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk
              (markedMultiData X Δ').nearDiagonal (markedMultiData X Δ').metric Q' ∧
            HasUpperSquare (N.ofFamilies H ha) hc hδ m f V Δ P Q Δ' P' Q'

/-- There are such necks when the triangles of negative multiplicity are bounded. -/
theorem haveUpperNecks_of_lowBounds [Fact (1 ≤ (3 : ℝ≥0∞))] {c : BoundaryCoordinates E.Surface 1}
    {hc : IsShrunkCoordinate c N.coord (1 / 2)} {a : Fin 3 → CircleFamily E} {H : AreFamilies E a}
    {m : Fin E.k} {f : Flavour} {V : ∀ i j, Set (H.multi.Generator i j)} {n : ℕ}
    (hn : HasLowTriangleBound H.multi V n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne) (V i j) n)
    (hV : V 1 2 = torsionGenerators H.multi m 1 2)
    (hT : IsTopCorner H.multi m f V 0 (show (1 : Fin 3) ≠ 2 by decide)) :
    HaveUpperNecks N hc H m f V := by
  intro ha M haM hM Δ hΔ Z hZ P Q hP hQ
  refine (frequently_exists_upperNecks (N.ofFamilies H ha) hc (hT.product Z).one hn hn' hV
    hT.product (M := M.ofFamilies H haM) hM hΔ hZ (hT.top Z Δ) hP hQ).mono
      fun p ⟨σ, h₁, h₂, h₃, h₄, h₅, h⟩ => ⟨σ, h₁, h₂, h₃, h₄, h₅, fun τ hτ => ?_⟩
  obtain ⟨S₁, S₀, hS₁, hS₀, U, hU, K, l, hl, h⟩ := h τ hτ
  refine ⟨S₁, S₀, hS₁, hS₀, U, hU, K, l, hl, h.mono ?_⟩
  rintro b ⟨X, Δ', P', Q', k₁, k₂, k₃, k₄, -, k⟩
  exact ⟨X, Δ', P', Q', k₁, k₂, k₃, k₄, k⟩

variable (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour} {S S₂ : TupleSystem E}
  {Q Q₂ : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ b₂ : CircleFamily E} {S' S₂' : TupleSystem (N.model hc)}
  {Q' Q₂' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' b₂' : CircleFamily (N.model hc)}
  (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀') (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')
  (hB₂ : N.Bends hc m S₂ Q₂ a₀ b₂ S₂' Q₂' a₀' b₂') (hQ₂' : IsSidedClass (E := N.model hc) m S₂' Q₂')
  (hR₂' : HasReferences (E := N.model hc) m Q₂' a₀' b₂')
  {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
  {v' : CircleVertex (E := N.model hc) m f S₂' Q₂' a₀' b₂'}

section Core

variable {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i))

include ha in
/-- **Bend morphisms for two of three families**: over short necks on the triple a bend morphism is
the class of the inclusion of the generators. -/
theorem IsBendOver.lifted {Δ : MultiAnalyticData H.multi} {i j : Fin 3} {hij : i ≠ j}
    {δ : Fin 3 → Circle → AngleTorus}
    (hδ : IsTorusSystem δ) {h₀ : IsDiagramFamily E (a i)} {h₁ : IsDiagramFamily E (a j)}
    {h₀₁ : CurveFamily.Crosses (a i) (a j)} {ra rb hs} {Z : MarkedSurface E.Surface}
    {r : LowPath (D := withCircles h₀ h₁ h₀₁) (Δ.pairData i j hij) 3 {x | x.1 ∈ S (a i) (a j)} Z}
    {hu : (⟨_, _, h₀, h₁, h₀₁, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N}
    {Y : MarkedSurface E.Surface}
    {J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace Y.Carrier E.d)} {g}
    (hg : IsBendOver hB hQ' hR' hu Y J v g) (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (hσ : IsTorusMotion σ)
    (hα : range (δ i) = σ '' range torusLower) (hβ : range (δ j) = σ '' range torusUpper)
    (hA : AreAbove (D := H.multi) (i := i) (j := j) hc.target
      (disjoint_source_of_shrunk hc (N.ofFamilies H ha).disjoint) hδ {x | x.1 ∈ S (a i) (a j)}
      {x | x.1 ∈ S' (N.addCircle hc (a i) (δ i)) (N.addCircle hc (a j) (δ j))})
    (hp : σ (AngleTorus.mk 1 1) ∈ range (δ i) ∩ range (δ j))
    {h₀' : IsDiagramFamily (N.model hc) (N.addCircle hc (a i) (δ i))}
    {h₁' : IsDiagramFamily (N.model hc) (N.addCircle hc (a j) (δ j))}
    {h₀₁' : CurveFamily.Crosses (N.addCircle hc (a i) (δ i)) (N.addCircle hc (a j) (δ j))}
    {ra' rb' hs'} :
    ∀ U ∈ 𝓝 (AngleTorus.mk 1 1), ∀ (K : ℝ≥0), ∀ l ∈ Ioc (0 : ℝ) 1, ∀ P, IsTorusStructure P →
      ∀ᶠ b in 𝓝[>] 0, ∀ (X : MarkedSurface (N.model hc).Surface)
        (Δ' : MultiAnalyticData (H.addCircle N hc ha hδ).multi)
        (R : MarkedPath (M := (H.addCircle N hc ha hδ).multi) X),
        IsMultiNeck (N.ofFamilies H ha) hc hδ hij Δ (Z := Y) J U K l P b hσ.eq_self X R →
          IsNearlySymmetricPathFor SymmetricProductSpace.mk
            (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').nearDiagonal
            (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').metric R →
            ∃ O ∈ 𝓝 R, ∀ q : LowPath (D := withCircles h₀' h₁' h₀₁') (Δ'.pairData i j hij) 3
              {x | x.1 ∈ S' (N.addCircle hc (a i) (δ i)) (N.addCircle hc (a j) (δ j))} X, q.1 ∈ O →
              ∃ h, g = VariableComplex.homMk
                (C := circleComplex m f (⟨_, r⟩ : CirclePath S h₀ h₁ h₀₁ Z))
                (C' := circleComplex (E := N.model hc) m f
                  (⟨_, q⟩ : CirclePath S' h₀' h₁' h₀₁' X))
                (chainsOn (ZMod 2) f.levels (hA.lift hp)) h ≫
                  (vertexIso hQ' hR' ⟨_, _, h₀', h₁', h₀₁', ra', rb', hs', X, ⟨_, q⟩⟩ v).hom := by
  have hall : ∀ r ∈ range (δ i) ∩ range (δ j), r = σ (AngleTorus.mk 1 1) := fun r hr => by
    rw [hα, hβ, ← image_inter (f := σ) σ.injective, range_torusLower_inter_range_torusUpper,
      image_singleton] at hr
    exact hr
  intro U hU K l hl P hP
  obtain ⟨ε, hε, h⟩ := hg.turned hB hQ' hR' hu hσ hS' hX' hα hβ (ha := h₀') (hb := h₁')
    (hx := h₀₁') (ra := ra') (rb := rb') (hs := hs')
    (Equiv.ofBijective (hA.lift hp) (hA.bijective_lift hp hall)) (fun _ => rfl) U hU K l hl P hP
  filter_upwards [Ioo_mem_nhdsGT hε] with b hb X Δ' R hR hR'
  exact h b hb X R hR (Δ'.pairData i j hij)
    ((isNearlySymmetricPathFor_markedMultiData X Δ' hij).1 hR')

/-- The families `a`, with the circles `δ` of the torus, have triangle maps, and these are the
morphism `g` after the identifications. -/
structure IsBentTurn {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)
    (g : v.complex ⟶ v'.complex) : Prop where
  /-- The first and the last family are a setting. -/
  pair : Q₂' f ![N.addCircle hc (a 0) (δ 0), N.addCircle hc (a 2) (δ 2)] {0} {1}
  /-- The maps have antichains and top generators. -/
  corner : IsTopCorner (H.addCircle N hc ha hδ).multi m f
    ((H.addCircle N hc ha hδ).turnGens m S' S₂') 0 (show (1 : Fin 3) ≠ 2 by decide)
  /-- The morphism is the class of the maps. -/
  eq_homMk : ∀ {X : MarkedSurface (N.model hc).Surface}
    {Δ : MultiAnalyticData (H.addCircle N hc ha hδ).multi}
    {r : CirclePath (E := N.model hc) S' ((H.addCircle N hc ha hδ).isDiagramFamily 0)
      ((H.addCircle N hc ha hδ).isDiagramFamily 1)
      ((H.addCircle N hc ha hδ).crosses 0 1 (by decide)) X}
    {q : CirclePath (E := N.model hc) S₂' ((H.addCircle N hc ha hδ).isDiagramFamily 0)
      ((H.addCircle N hc ha hδ).isDiagramFamily 2)
      ((H.addCircle N hc ha hδ).crosses 0 2 (by decide)) X} {φ ra rb hs ra' rb' hs'},
    (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ).IsRegularPath 3 0 1 (by decide)
      r.2.1 →
    (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ).IsRegularPath 3 0 2 (by decide)
      q.2.1 →
    IsTurnRule (M := (H.addCircle N hc ha hδ).multi) (i := 0) (show (1 : Fin 3) ≠ 2 by decide) m f
      ((H.addCircle N hc ha hδ).turnGens m S' S₂' 0 1)
      ((H.addCircle N hc ha hδ).turnGens m S' S₂' 0 2) X Δ r.2.1 q.2.1 φ →
    ∃ h, (vertexIso hQ' hR' ⟨_, _, _, _, _, ra, rb, hs, X, r⟩ v).hom ≫ g =
      VariableComplex.homMk (C := circleComplex (E := N.model hc) m f r)
        (C' := circleComplex (E := N.model hc) m f q) φ h ≫
        (vertexIso hQ₂' hR₂' ⟨_, _, _, _, _, ra', rb', hs', X, q⟩ v').hom

include hM in
/-- **Bend morphisms commute with changes of the upper circles.** -/
theorem comp_eq_of_isBentTurn (hQ : IsSidedClass m S Q) (hQ₂ : IsSidedClass m S₂ Q₂)
    {Δ : MultiAnalyticData H.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal)
    (hneck : HaveUpperNecks N hc H m f (H.turnGens m S S₂))
    {h₀ : IsDiagramFamily E (a 0)} {h₁ : IsDiagramFamily E (a 1)} {h₂ : IsDiagramFamily E (a 2)}
    {h₀₁ : CurveFamily.Crosses (a 0) (a 1)} {h₀₂ : CurveFamily.Crosses (a 0) (a 2)}
    {Z : MarkedSurface E.Surface} {ra rb hs ra' rb' hs'}
    {r : LowPath (D := withCircles h₀ h₁ h₀₁) (Δ.pairData 0 1 (by decide)) 3
      {x | x.1 ∈ S (a 0) (a 1)} Z}
    {q : LowPath (D := withCircles h₀ h₂ h₀₂) (Δ.pairData 0 2 (by decide)) 3
      {x | x.1 ∈ S₂ (a 0) (a 2)} Z}
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 1 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1)
    (hu' : (⟨_, _, h₀, h₁, h₀₁, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hu : (⟨_, _, h₀, h₁, h₀₁, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    (hw' : (⟨_, _, h₀, h₂, h₀₂, ra', rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S₂ Q₂ a₀ b₂).IsGood M)
    (hw : (⟨_, _, h₀, h₂, h₀₂, ra', rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S₂ Q₂ a₀ b₂).IsGood N)
    {g g'} (hg : IsBendHom hB hQ' hR' hu v g) (hg' : IsBendHom hB₂ hQ₂' hR₂' hw v' g')
    {g₁ : v.complex ⟶ v'.complex}
    (hg₁ : ∀ {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
      (hδ : IsTorusSystem ![torusLower, torusUpper, σ ∘ torusUpper]), IsTorusMotion σ →
        IsThinSystem ![torusLower, torusUpper, σ ∘ torusUpper] ![1, 2, 0] →
          IsBentTurn hQ' hR' hQ₂' hR₂' H ha hδ g₁)
    (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    (hS₂' : DependsOnCircles S₂') (hX₂' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
      X.Carries m S₂' Q₂' a₀' b₂' S₂' Q₂' a₀' b₂')
    {φ} (hφ : IsTurnRule (M := H.multi) (i := 0) (show (1 : Fin 3) ≠ 2 by decide) m f
      (H.turnGens m S S₂ 0 1) (H.turnGens m S S₂ 0 2) Z Δ r.1 q.1 φ) {hc'} :
    VariableComplex.homMk (C := circleComplex m f (⟨_, r⟩ : CirclePath S h₀ h₁ h₀₁ Z))
      (C' := circleComplex m f (⟨_, q⟩ : CirclePath S₂ h₀ h₂ h₀₂ Z)) φ hc' ≫ g' = g ≫ g₁ := by
  have haM : ∀ i, M.Misses (a i) := Fin.forall_fin_succ.2 ⟨hu'.lower, Fin.forall_fin_succ.2
    ⟨hu'.upper, Fin.forall_fin_succ.2 ⟨hw'.upper, fun i => i.elim0⟩⟩⟩
  obtain ⟨ψ, hψ, h0, hid, hev, hor⟩ := exists_discTranslation M.coord M.target
  obtain ⟨p, ⟨σ, hσ', hδ, hσ, hσl, ht, key⟩, hpu, hpw, hp⟩ :=
    ((hneck ha haM hM hΔ hu'.isKeptBy hr hq).and_eventually
        ((hg.eventually_translated hQ hM hu' hψ h0 hor hid hev).and
          ((hg'.eventually_translated hQ₂ hM hw' hψ h0 hor hid hev).and hev))).exists
  obtain ⟨S₁, S₀, hS₁, hS₀, U, hU, K, l, hl, key⟩ := key (ψ p) ⟨hor p, hid p, hp⟩
  have hT' := hg₁ hδ hσ ht
  let K' := H.addCircle N hc ha hδ
  have hl₁ : range torusLower ∩ range torusUpper = {AngleTorus.mk 1 1} :=
    range_torusLower_inter_range_torusUpper
  have hl₀ : range torusLower ∩ range (σ ∘ torusUpper) = {σ (AngleTorus.mk 1 1)} := by
    rw [range_comp, ← hσl, ← image_inter (f := σ) σ.injective, hl₁, image_singleton]
  have hdis := disjoint_source_of_shrunk hc (N.ofFamilies H ha).disjoint
  have A₁ : AreAbove hc.target hdis hδ (H.turnGens m S S₂ 0 1) (K'.turnGens m S' S₂' 0 1) :=
    fun x p hp => hB.mem_iff hu.lower hu.upper h₀ h₁ h₀₁ isTorusMotion_refl isTorusMotion_refl
      isTorusMotion_refl (image_id _) (image_id _) ra rb x.1 x.2 p hp
  have A₀ : AreAbove hc.target hdis hδ (H.turnGens m S S₂ 0 2) (K'.turnGens m S' S₂' 0 2) :=
    fun x p hp => hB₂.mem_iff hw.lower hw.upper h₀ h₂ h₀₂ isTorusMotion_refl hσ hσ hσl
      (range_comp _ _).symm ra' rb' x.1 x.2 p hp
  have m₁ : AngleTorus.mk 1 1 ∈ range torusLower ∩ range torusUpper := hl₁ ▸ rfl
  have m₀ : σ (AngleTorus.mk 1 1) ∈ range torusLower ∩ range (σ ∘ torusUpper) := hl₀ ▸ rfl
  have r₁ : AreEquivalentFamilies ((N.model hc).w m) a₀' (N.addCircle hc (a 0) torusLower) :=
    hB.lower (σ := .refl _ _ _) hu.lower h₀ isTorusMotion_refl ra
  have r₂ : AreEquivalentFamilies ((N.model hc).w m) b₀' (N.addCircle hc (a 1) torusUpper) :=
    hB.upper (σ := .refl _ _ _) hu.upper h₁ isTorusMotion_refl rb
  have k₁ := hpu.lifted hB hQ' hR' H ha hδ hS' hX' isTorusMotion_refl
    (image_id _).symm (image_id _).symm A₁ m₁ (h₀' := K'.isDiagramFamily 0)
    (h₁' := K'.isDiagramFamily 1) (h₀₁' := K'.crosses 0 1 (by decide))
    (ra' := r₁) (rb' := r₂) (hs' := hB.pair hu.lower hu.upper hs) U hU K l hl S₁ hS₁
  have k₀ := hpw.lifted hB₂ hQ₂' hR₂' H ha hδ hS₂' hX₂' hσ hσl.symm (range_comp σ torusUpper)
    A₀ m₀ (h₀' := K'.isDiagramFamily 0) (h₁' := K'.isDiagramFamily 2)
    (h₀₁' := K'.crosses 0 2 (by decide)) (ra' := r₁)
    (rb' := hB₂.upper hw.upper h₂ hσ rb') (hs' := hT'.pair) U hU K l hl S₀ hS₀
  obtain ⟨b, ⟨X, Δ', P', R', hP₁, hR₁, hP₂, hR₂, hsq⟩, k₁, k₀⟩ := (key.and (k₁.and k₀)).exists
  obtain ⟨O₁, hO₁, k₁⟩ := k₁ X Δ' P' hP₁ hP₂
  obtain ⟨O₀, hO₀, k₀⟩ := k₀ X Δ' R' hR₁ hR₂
  obtain ⟨W₁, hW₁, W₀, hW₀, hsq⟩ := hsq (K'.turnGens m S' S₂') A₁ A₀ m₁ m₀ hT'.corner.product
  obtain ⟨P₁, hP₁', hP₁O⟩ := ((frequently_isRegularPath (markedMultiData (M := K'.multi) X Δ')
    (show (0 : Fin 3) ≠ 1 by decide) hP₂).and_eventually
      (mem_nhdsWithin_of_mem_nhds (inter_mem hO₁ hW₁))).exists
  obtain ⟨P₀, hP₀', hP₀O⟩ := ((frequently_isRegularPath (markedMultiData (M := K'.multi) X Δ')
    (show (0 : Fin 3) ≠ 2 by decide) hR₂).and_eventually
      (mem_nhdsWithin_of_mem_nhds (inter_mem hO₀ hW₀))).exists
  obtain ⟨ψ', φ', hψ', hφ'⟩ := hT'.corner.exists_isUpperMap hP₁' hP₀'
  obtain ⟨i₁, e₁⟩ := k₁ (lowPathOf _ hP₁') hP₁O.1
  obtain ⟨i₀, e₀⟩ := k₀ (lowPathOf _ hP₀') hP₀O.1
  obtain ⟨i, e⟩ := hT'.eq_homMk (r := ⟨_, lowPathOf _ hP₁'⟩) (q := ⟨_, lowPathOf _ hP₀'⟩)
    (ra := r₁) (rb := r₂) (hs := hB.pair hu.lower hu.upper hs) (ra' := r₁)
    (rb' := hB₂.upper hw.upper h₂ hσ rb') (hs' := hT'.pair) hP₁' hP₀' ⟨ψ', hψ', hφ'⟩
  have h := hsq P₁ hP₁O.2 P₀ hP₀O.2 hP₁' hP₀' φ φ' hφ ⟨ψ', hψ', hφ'⟩
  have s := (VariableComplex.homMk_comp hc' i₀).trans
    (((VariableComplex.homMk_eq_iff _ _).2 h.symm).trans (VariableComplex.homMk_comp i₁ i).symm)
  rw [e₁, e₀]
  exact (CommSq.vert_comp ⟨s⟩ ⟨e.symm⟩).w

include hB in
/-- The identity for families of one handlebody. -/
theorem isBentTurn_id {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (hσ : IsTorusMotion σ)
    (hδ : IsTorusSystem ![torusLower, torusUpper, σ ∘ torusUpper])
    (ht : IsThinSystem ![torusLower, torusUpper, σ ∘ torusUpper] ![1, 2, 0])
    (h : Q f ![a 0, a 1, a 2] {0} {1, 2}) :
    IsBentTurn hQ' hR' hQ' hR' H ha hδ (𝟙 v.complex) := by
  have h' := hB.upper_triple (ha 0) (ha 1) (ha 2) hσ hδ rfl ht h
  have e : ![N.addCircle hc (a 0) torusLower, N.addCircle hc (a 1) torusUpper,
      N.addCircle hc (a 2) (σ ∘ torusUpper)] = fun i =>
        N.addCircle hc (a i) (![torusLower, torusUpper, σ ∘ torusUpper] i) :=
    funext fun i => by fin_cases i <;> rfl
  obtain ⟨K, HK⟩ : IsSided (E := N.model hc) m f S' (fun i =>
      N.addCircle hc (a i) (![torusLower, torusUpper, σ ∘ torusUpper] i)) {0} {1, 2} :=
    e ▸ hQ'.isSided h'
  have hT := HK.isTopCorner (l := 2) (by simp) (show (1 : Fin 3) ≠ 2 by decide) (i := 0) rfl
    (by simp)
  refine ⟨hQ'.pair h' (i := 0) (j := 2) (by decide) (by simp) (by simp), ⟨hT.1, hT.2, hT.3⟩, ?_⟩
  intro X Δ r q φ ra rb hs ra' rb' hs' hr hq hφ
  obtain ⟨i, e'⟩ := upperHom_eq_homMk (E := N.model hc) K (i := 0) (j := 1) (l := 2)
    (hQ'.isSided h') (by decide) (by decide) (by decide) (r := r) (q := q)
    ((isNearlySymmetricPathFor_markedMultiData X Δ _).1 hr.path)
    ((isNearlySymmetricPathFor_markedMultiData X Δ _).1 hq.path) hφ
  let u : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' := ⟨_, _, _, _, _, ra, rb, hs, X, r⟩
  let w : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' := ⟨_, _, _, _, _, ra', rb', hs', X, q⟩
  have e₁ := (isEdgeRelation_vertexIso hQ' hR').upper u (hc := w.isUpper) (hx := w.crosses)
    (hc₀ := rb') (hs := hs') q (hQ'.isSided h') h'
  exact ⟨i, (Category.comp_id _).trans ((vertexIso_comp hQ' hR' u w v).symm.trans
    (congrArg (· ≫ (vertexIso hQ' hR' w v).hom) (e₁.trans e')))⟩

variable {R : ∀ {n : ℕ}, (Fin n → CircleFamily E) → (Fin n → Fin 3) → Prop}
  {R' : ∀ {n : ℕ}, (Fin n → CircleFamily (N.model hc)) → (Fin n → Fin 3) → Prop}
  (hX : IsExchangeClass m f S S₂ Q Q₂ a₀ b₀ b₂ R)
  (hY : IsExchangeClass (E := N.model hc) m f S' S₂' Q' Q₂' a₀' b₀' b₂' R')

/-- A corner depends on the sets of generators at two of the vertices. -/
theorem IsTopCorner.congr {n : ℕ} {D : MultiDiagram n} {m : Fin D.k} {f : Flavour}
    {V V' : ∀ i j, Set (D.Generator i j)} {i j l : Fin n} {hjl : j ≠ l}
    (h : IsTopCorner D m f V i hjl) (h₁ : V i j = V' i j) (h₂ : V i l = V' i l) :
    IsTopCorner D m f V' i hjl :=
  ⟨fun Z => h₁ ▸ h₂ ▸ h.product Z, h.order, h.top⟩

/-- The corner of three families with exchanges. -/
theorem IsExchanged.isTopCorner {E : PointedDiagram} {m : Fin E.k} {f : Flavour}
    {S S₂ : TupleSystem E} {a : Fin 3 → CircleFamily E} (h : IsExchanged m f S S₂ a ![0, 1, 2])
    (H : AreFamilies E a) :
    IsTopCorner H.multi m f (H.turnGens m S S₂) 0 (show (1 : Fin 3) ≠ 2 by decide) := by
  obtain ⟨_, G, h₁, h₂, K⟩ := h
  exact (K.corner 0 rfl 1 rfl 2 rfl (by decide)).congr (h₁ 0 1 rfl rfl).symm (h₂ 0 2 rfl rfl).symm

/-- The morphism of exchanges for families of two handlebodies. -/
theorem isBentTurn_exchangeHom {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)
    (h : R' ![N.addCircle hc (a 0) (δ 0), N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 2) (δ 2)]
      ![0, 1, 2]) :
    IsBentTurn hY.isSided_fst hY.references_fst hY.isSided_snd hY.references_snd H ha hδ
      (exchangeHom hY v v') := by
  have e : ![N.addCircle hc (a 0) (δ 0), N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 2) (δ 2)] =
      fun i => N.addCircle hc (a i) (δ i) := funext fun i => by fin_cases i <;> rfl
  have K : IsExchanged (E := N.model hc) m f S' S₂' (fun i => N.addCircle hc (a i) (δ i))
    ![0, 1, 2] := e ▸ hY.isExchanged h
  refine ⟨hY.isSided_snd.pair (hY.isSided_snd.of_minus (hY.snd h)) (i := 0) (j := 2) (by decide)
    rfl rfl, K.isTopCorner _, ?_⟩
  intro X Δ r q φ ra rb hs ra' rb' hs' hr hq hφ
  obtain ⟨i, e'⟩ := exchangeHom_eq_homMk hY K.choose (i := 0) (j := 1) (l := 2) h (by decide)
    (by decide) (by decide) (r := r) (q := q) (h₁ := ra) (h₂ := rb) (h₃ := hs) (h₁' := ra')
    (h₂' := rb') (h₃' := hs') ((isNearlySymmetricPathFor_markedMultiData X Δ _).1 hr.path)
    ((isNearlySymmetricPathFor_markedMultiData X Δ _).1 hq.path) hφ
  let u : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' := ⟨_, _, _, _, _, ra, rb, hs, X, r⟩
  let w : CircleVertex (E := N.model hc) m f S₂' Q₂' a₀' b₂' := ⟨_, _, _, _, _, ra', rb', hs', X, q⟩
  exact ⟨i, (vertexIso_comp_exchangeHom hY u v v').trans ((exchangeHom_comp_vertexIso hY u w
    v').symm.trans (congrArg (· ≫ (vertexIso hY.isSided_snd hY.references_snd w v').hom) e'))⟩

end Core

variable (hQ : IsSidedClass m S Q) {Z : MarkedSurface E.Surface} {a b b' : CircleFamily E}
  {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'}
  {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}

include hM in
/-- **Bend morphisms and changes of the upper circles.** -/
theorem upperHom_comp_of_isBendHom (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    (h : Q .minus ![a, b, b'] {0} {1, 2}) (H : AreFamilies E ![a, b, b'])
    {Δ : MultiAnalyticData H.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal) {ra rb rb' hs hs'}
    (r : LowPath (D := withCircles ha hb hx) (Δ.pairData 0 1 (by decide)) 3 {x | x.1 ∈ S a b} Z)
    (q : LowPath (D := withCircles ha hb' hx') (Δ.pairData 0 2 (by decide)) 3 {x | x.1 ∈ S a b'} Z)
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 1 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1)
    (hu' : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hu : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    (hw' : (⟨a, b', ha, hb', hx', ra, rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hw : (⟨a, b', ha, hb', hx', ra, rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    {g g'} (hg : IsBendHom hB hQ' hR' hu v g) (hg' : IsBendHom hB hQ' hR' hw v g') :
    upperHom (hQ.isSided (hQ.of_minus h)) ⟨_, r⟩ ⟨_, q⟩ ≫ g' = g := by
  obtain ⟨K, HK⟩ := hQ.isSided h
  have ha : ∀ i, N.Misses (![a, b, b'] i) := Fin.forall_fin_succ.2 ⟨hu.lower, Fin.forall_fin_succ.2
    ⟨hu.upper, Fin.forall_fin_succ.2 ⟨hw.upper, fun i => i.elim0⟩⟩⟩
  have hT := (HK.of_minus f).isTopCorner (l := 2) (by simp) (show (1 : Fin 3) ≠ 2 by decide)
    (i := 0) rfl (by simp)
  have h1 : (-1 : ℤ) ∈ Flavour.minus.levels := show (-1 : ℤ) < 0 by norm_num
  obtain ⟨n, hn, hn'⟩ := exists_lowBounds_of_span (V := H.turnGens m S S) HK.one rfl
    (inf_le_left.trans (HK.upper.isBlock 1 (by simp) 2 (by simp)).le) le_sup_right
    (HK.strong h1 0 rfl 2 (by simp)) (HK.strong h1 0 rfl 1 (by simp))
    (HK.upper.hasBlockGuard HK.one (by decide) (by simp) (by simp) ∅)
  obtain ⟨ψ, φ, hψ, hφ⟩ := hT.exists_isUpperMap hr hq
  obtain ⟨i, e⟩ := upperHom_eq_homMk H (i := 0) (j := 1) (l := 2)
    (hQ.isSided (hQ.of_minus h)) (by decide) (by decide) (by decide) (r := ⟨_, r⟩) (q := ⟨_, q⟩)
    r.2.1 q.2.1 ⟨ψ, hψ, hφ⟩
  refine (congrArg (· ≫ g') e).trans ((comp_eq_of_isBentTurn hM hB hQ' hR' hB hQ' hR' H ha hQ hQ hΔ
    (haveUpperNecks_of_lowBounds hn hn' rfl ⟨hT.1, hT.2, hT.3⟩) hr hq hu' hu hw' hw hg hg'
      (g₁ := 𝟙 v.complex) ?_ hS' hX' hS' hX' ⟨ψ, hψ, hφ⟩).trans (Category.comp_id g))
  intro σ hδ hσ ht
  exact isBentTurn_id hB hQ' hR' H ha hσ hδ ht (hQ.of_minus h)

include hM in
/-- **Bend morphisms and exchanges.** -/
theorem exchangeHom_comp_of_isBendHom (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    (hS₂' : DependsOnCircles S₂') (hX₂' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
      X.Carries m S₂' Q₂' a₀' b₂' S₂' Q₂' a₀' b₂')
    {R : ∀ {n : ℕ}, (Fin n → CircleFamily E) → (Fin n → Fin 3) → Prop}
    {R' : ∀ {n : ℕ}, (Fin n → CircleFamily (N.model hc)) → (Fin n → Fin 3) → Prop}
    (hX : IsExchangeClass m f S S₂ Q Q₂ a₀ b₀ b₂ R)
    (hY : IsExchangeClass (E := N.model hc) m f S' S₂' Q' Q₂' a₀' b₀' b₂' R')
    (h : R ![a, b, b'] ![0, 1, 2])
    (h' : ∀ {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}, IsTorusMotion σ →
      IsTorusSystem ![torusLower, torusUpper, σ ∘ torusUpper] →
      IsThinSystem ![torusLower, torusUpper, σ ∘ torusUpper] ![1, 2, 0] →
      R' ![N.addCircle hc a torusLower, N.addCircle hc b torusUpper,
        N.addCircle hc b' (σ ∘ torusUpper)] ![0, 1, 2])
    (H : AreFamilies E ![a, b, b']) (hneck : HaveUpperNecks N hc H m f (H.turnGens m S S₂))
    {Δ : MultiAnalyticData H.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal) {ra rb hs ra' rb' hs'}
    (r : LowPath (D := withCircles ha hb hx) (Δ.pairData 0 1 (by decide)) 3 {x | x.1 ∈ S a b} Z)
    (q : LowPath (D := withCircles ha hb' hx') (Δ.pairData 0 2 (by decide)) 3 {x | x.1 ∈ S₂ a b'} Z)
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 1 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1)
    (hu' : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood M)
    (hu : (⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩ : CircleVertex m f S Q a₀ b₀).IsGood N)
    (hw' : (⟨a, b', ha, hb', hx', ra', rb', hs', Z, ⟨_, q⟩⟩ :
      CircleVertex m f S₂ Q₂ a₀ b₂).IsGood M)
    (hw : (⟨a, b', ha, hb', hx', ra', rb', hs', Z, ⟨_, q⟩⟩ : CircleVertex m f S₂ Q₂ a₀ b₂).IsGood N)
    {g g'} (hg : IsBendHom hB hY.isSided_fst hY.references_fst hu v g)
    (hg' : IsBendHom hB₂ hY.isSided_snd hY.references_snd hw v' g') :
    exchangeHom hX ⟨a, b, ha, hb, hx, ra, rb, hs, Z, ⟨_, r⟩⟩
      ⟨a, b', ha, hb', hx', ra', rb', hs', Z, ⟨_, q⟩⟩ ≫ g' = g ≫ exchangeHom hY v v' := by
  have hm : ∀ i, N.Misses (![a, b, b'] i) := Fin.forall_fin_succ.2 ⟨hu.lower, Fin.forall_fin_succ.2
    ⟨hu.upper, Fin.forall_fin_succ.2 ⟨hw.upper, fun i => i.elim0⟩⟩⟩
  obtain ⟨ψ, φ, hψ, hφ⟩ := ((hX.isExchanged h).isTopCorner H).exists_isUpperMap hr hq
  obtain ⟨i, e⟩ := exchangeHom_eq_homMk hX H (i := 0) (j := 1) (l := 2) h (by decide) (by decide)
    (by decide) (r := ⟨_, r⟩) (q := ⟨_, q⟩) (h₁ := ra) (h₂ := rb) (h₃ := hs) (h₁' := ra')
    (h₂' := rb') (h₃' := hs') r.2.1 q.2.1 ⟨ψ, hψ, hφ⟩
  refine (congrArg (· ≫ g') e).trans (comp_eq_of_isBentTurn hM hB _ _ hB₂ _ _ H hm hX.isSided_fst
    hX.isSided_snd hΔ hneck hr hq hu' hu hw' hw hg hg' ?_ hS' hX' hS₂' hX₂' ⟨ψ, hψ, hφ⟩)
  intro σ hδ hσ ht
  exact isBentTurn_exchangeHom H hm hY hδ (h' hσ hδ ht)

end FurtherProofs.FloerNaturality
