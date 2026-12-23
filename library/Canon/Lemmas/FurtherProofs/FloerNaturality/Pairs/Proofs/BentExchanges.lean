/-
Bends of pairs of handlebodies and exchanges.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.DiscExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.DiscReferences
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.SewnFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.UpperBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NestedPlaces

/-!
# Bends and exchanges

Two systems of families of circles with common lower circles are carried to systems on the surface
with a torus in the place of a disc.  The morphisms of exchanges between the systems commute with
the bends of their vertices.  For two pairs of handlebodies, one of which is an exchange of the
other, the families of circles with the circles of the torus are again the circles of an exchange.

## Main results

* `FurtherProofs.FloerNaturality.IsBend.comp_exchangeHom`: bends commute with exchanges.
* `FurtherProofs.FloerNaturality.areEquivalentFamilies_exchangeSides`: the circles of the three
  handlebodies of an exchange of pairs.
* `FurtherProofs.FloerNaturality.IsPairBend.comp_exchangeHom`: bends of pairs of handlebodies
  commute with exchanges.
* `FurtherProofs.FloerNaturality.IsPairBend.comp_rightHom`: exchanges of handlebodies.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab Canon
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

section Classes

variable {E : PointedDiagram} {L₀ L N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour} {S S₂ : TupleSystem E}
  {Q Q₂ : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ b₂ : CircleFamily E} {S' S₂' : TupleSystem (N.model hc)}
  {Q' Q₂' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' b₂' : CircleFamily (N.model hc)}
  {R : ∀ {n : ℕ}, (Fin n → CircleFamily E) → (Fin n → Fin 3) → Prop}
  {R' : ∀ {n : ℕ}, (Fin n → CircleFamily (N.model hc)) → (Fin n → Fin 3) → Prop}

/-- Bends for lower circles with other names. -/
theorem IsBend.rename {hQ : IsSidedClass m S Q} {hR : HasReferences m Q a₀ b₀}
    {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'} {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
    {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'} {v : CircleVertex m f S Q a₀ b₀}
    {v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'} {g}
    (hg : IsBend L hQ hR hB hQ' hR' v v' g) {a₁ : CircleFamily E} {a₁' : CircleFamily (N.model hc)}
    (h : a₀ = a₁) (h' : a₀' = a₁') {hR₁ hB₁ hR₁'} :
    IsBend L hQ hR₁ hB₁ hQ' hR₁' (v.rename h) (v'.rename h') g := by
  subst h h'
  exact hg

/-- **Bends commute with exchanges.** -/
theorem IsBend.comp_exchangeHom (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
    (hL : IsShrunkCoordinate N.coord L.coord (1 / 64)) (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    (hS₂' : DependsOnCircles S₂') (hX₂' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
      X.Carries m S₂' Q₂' a₀' b₂' S₂' Q₂' a₀' b₂')
    (hX : IsExchangeClass m f S S₂ Q Q₂ a₀ b₀ b₂ R)
    (hY : IsExchangeClass (E := N.model hc) m f S' S₂' Q' Q₂' a₀' b₀' b₂' R')
    {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (h : R a ![0, 1, 2])
    (hoff : ∀ i j t, a i j t ∉ L₀.closedDisc)
    (h' : (∀ i, N.Misses (a i)) → ∀ {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus},
      IsTorusMotion σ → IsTorusSystem ![torusLower, torusUpper, σ ∘ torusUpper] →
      AreTorusGuarded ![torusLower, torusUpper, σ ∘ torusUpper] →
      R' (fun i => N.addCircle hc (a i) (![torusLower, torusUpper, σ ∘ torusUpper] i)) ![0, 1, 2])
    (hneck : HaveUpperNecks N hc H m f (H.turnGens m S S₂))
    {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'} {hB₂ : N.Bends hc m S₂ Q₂ a₀ b₂ S₂' Q₂' a₀' b₂'}
    {v : CircleVertex m f S Q a₀ b₀} {w : CircleVertex m f S₂ Q₂ a₀ b₂}
    {v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
    {w' : CircleVertex (E := N.model hc) m f S₂' Q₂' a₀' b₂'} {g g'}
    (hg : IsBend L hX.isSided_fst hX.references_fst hB hY.isSided_fst hY.references_fst v v' g)
    (hg' : IsBend L hX.isSided_snd hX.references_snd hB₂ hY.isSided_snd hY.references_snd w w'
      g') : g ≫ exchangeHom hY v' w' = exchangeHom hX v w ≫ g' := by
  obtain ⟨a, b, b', rfl⟩ : ∃ x y z, a = ![x, y, z] :=
    ⟨a 0, a 1, a 2, funext fun i => by fin_cases i <;> rfl⟩
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (L := L) (N := N) (r := 1 / 32) (l := 1 / 2)
    (by convert hL using 1; norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨Δ, hΔ⟩ := exists_data_closedDisc L₀ H hoff
  obtain ⟨r, hr⟩ := exists_lowPath_isRegularPath Δ (show (0 : Fin 3) ≠ 1 by decide)
    {x | x.1 ∈ S a b} (.refl E.Surface)
  obtain ⟨q, hq⟩ := exists_lowPath_isRegularPath Δ (show (0 : Fin 3) ≠ 2 by decide)
    {x | x.1 ∈ S₂ a b'} (.refl E.Surface)
  have h₁ := hX.isSided_fst.pair (hX.fst h) (i := 0) (j := 1) (by decide) rfl rfl
  have h₂ := hX.isSided_snd.pair (hX.snd h) (i := 0) (j := 2) (by decide) rfl rfl
  let u : CircleVertex m f S Q a₀ b₀ := ⟨a, b, H.isDiagramFamily 0, H.isDiagramFamily 1,
    H.crosses 0 1 (by decide), hX.related h 0, hX.related h 1, hX.isSided_fst.of_minus h₁,
    .refl E.Surface, ⟨_, r⟩⟩
  let t : CircleVertex m f S₂ Q₂ a₀ b₂ := ⟨a, b', H.isDiagramFamily 0, H.isDiagramFamily 2,
    H.crosses 0 2 (by decide), hX.related h 0, hX.related h 2, hX.isSided_snd.of_minus h₂,
    .refl E.Surface, ⟨_, q⟩⟩
  have hu : u.IsGood L :=
    CircleVertex.isGood_of_closedDisc hL₀ (hoff 0) (hoff 1) h₁ NeckPlace.isKeptBy_refl hΔ
  have ht : t.IsGood L :=
    CircleVertex.isGood_of_closedDisc hL₀ (hoff 0) (hoff 2) h₂ NeckPlace.isKeptBy_refl hΔ
  have hu' := hu.shrunk hL
  have ht' := ht.shrunk hL
  have sq := exchangeHom_comp_of_isBendHom hN hB hB₂ hS' hX' hS₂' hX₂' hX hY h
    (fun {σ} hσ hδ hs => by
      convert h' (Fin.forall_fin_succ.2 ⟨hu'.lower, Fin.forall_fin_two.2 ⟨hu'.upper, ht'.upper⟩⟩)
        hσ hδ (hs.areTorusGuarded (by decide)) using 1
      exact funext fun i => by fin_cases i <;> rfl) H hneck (fun x ⟨a, ha, haM⟩ =>
        hΔ x ⟨a, ha, L₀.source_subset_closedDisc hL₀ ((hM.mem_source _).1 haM).1⟩)
    r q hr hq (hu.shrunk hM) hu' (ht.shrunk hM) ht' (hg u hu hu') (hg' t ht ht')
  have e₁ := vertexIso_comp_exchangeHom hX u v w
  have e₂ := exchangeHom_comp_vertexIso hX u t w
  refine (cancel_epi (vertexIso hX.isSided_fst hX.references_fst u v).hom).1 ?_
  refine (Category.assoc _ _ _).symm.trans (sq.symm.trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g') (e₂.trans e₁.symm)).trans
    (Category.assoc _ _ _))

end Classes

variable {F F' : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} {L₀ L N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
  {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
  (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (he : e.curve.range = d' '' (newMap c '' range torusUpper))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x))) {P Q : BodyPair F}
  {P' Q' : BodyPair F'} {hP : BodyPair.bend K e (BodyPair.move β P) = P'}
  {hQ : BodyPair.bend K e (BodyPair.move β Q) = Q'}
include hk hd hd' hK he hβ

variable (hP hQ) in
include hP hQ in
/-- **The circles of the three handlebodies** of an exchange of pairs, with circles of the torus. -/
theorem areEquivalentFamilies_exchangeSides {a : Fin 3 → CircleFamily E} (ha : ∀ i, N.Misses (a i))
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (hσ : IsTorusMotion σ) (i : Fin 3)
    (hF : IsDiagramFamily E (a i))
    (h : AreEquivalentFamilies (E.w m) (exchangeSides d m P Q (![0, 1, 2] i)) (a i)) :
    AreEquivalentFamilies ((N.model hc).w m)
      (exchangeSides (E := N.model hc) d' m P' Q' (![0, 1, 2] i))
      (N.addCircle hc (a i) (![torusLower, torusUpper, σ ∘ torusUpper] i)) := by
  subst hP hQ
  fin_cases i
  exacts [N.areEquivalentFamilies_addCut hc hk hd hd' hK hβ P.exists_lower (ha 0) hF
      isTorusMotion_refl h,
    N.areEquivalentFamilies_addDual hc hk hd hd' hK he hβ P.exists_upper (ha 1) hF
      isTorusMotion_refl h,
    N.areEquivalentFamilies_addDual hc hk hd hd' hK he hβ Q.exists_upper (ha 2) hF hσ h]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}
  (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
  (hL : IsShrunkCoordinate N.coord L.coord (1 / 64)) {v : PairVertex d m f P}
  {v' : PairVertex (E := N.model hc) d' m f P'} {w : PairVertex d m f Q}
  {w' : PairVertex (E := N.model hc) d' m f Q'} {b b₁}
include hL₀ hL

/-- **Bends of pairs commute with exchanges** of the second handlebody. -/
theorem IsPairBend.comp_exchangeHom
    {R : ∀ {n : ℕ}, (Fin n → CircleFamily E) → (Fin n → Fin 3) → Prop}
    {R' : ∀ {n : ℕ}, (Fin n → CircleFamily (N.model hc)) → (Fin n → Fin 3) → Prop}
    (hX : IsExchangeClass m f (pairTuples d m P) (pairTuples d m Q) (IsPairSetting d m P)
      (IsPairSetting d m Q) (bodyCircles d m P.lower) (bodyCircles d m P.upper)
      (bodyCircles d m Q.upper) R)
    (hY : IsExchangeClass (E := N.model hc) m f (pairTuples (E := N.model hc) d' m P')
      (pairTuples (E := N.model hc) d' m Q') (IsPairSetting (E := N.model hc) d' m P')
      (IsPairSetting (E := N.model hc) d' m Q') (bodyCircles (E := N.model hc) d' m P'.lower)
      (bodyCircles (E := N.model hc) d' m P'.upper) (bodyCircles (E := N.model hc) d' m Q'.upper)
      R')
    (i : bodyCircles d m Q.lower = bodyCircles d m P.lower)
    (i' : bodyCircles (E := N.model hc) d' m Q'.lower = bodyCircles (E := N.model hc) d' m P'.lower)
    {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (h : R a ![0, 1, 2])
    (hoff : ∀ i j t, a i j t ∉ L₀.closedDisc)
    (h' : (∀ i, N.Misses (a i)) → ∀ {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus},
      IsTorusMotion σ → IsTorusSystem ![torusLower, torusUpper, σ ∘ torusUpper] →
      AreTorusGuarded ![torusLower, torusUpper, σ ∘ torusUpper] →
      R' (fun i => N.addCircle hc (a i) (![torusLower, torusUpper, σ ∘ torusUpper] i)) ![0, 1, 2])
    (hneck : HaveUpperNecks N hc H m f (H.turnGens m (pairTuples d m P) (pairTuples d m Q)))
    (hb : IsPairBend L hk hd hd' hK he hβ hP v v' b)
    (hb₁ : IsPairBend L hk hd hd' hK he hβ hQ w w' b₁) :
    b ≫ exchangeHom hY v' (w'.rename i') = exchangeHom hX v (w.rename i) ≫ b₁ :=
  IsBend.comp_exchangeHom hL₀ hL (dependsOnCircles_pairTuples (E := N.model hc) hk P')
    (fun _ hX => carries_pair_of_isTrivial (E := N.model hc) hk hd' hX)
    (dependsOnCircles_pairTuples (E := N.model hc) hk Q')
    (i' ▸ fun _ hX => carries_pair_of_isTrivial (E := N.model hc) hk hd' hX) hX hY H h hoff h'
    hneck (hB₂ := i ▸ i' ▸ N.bends_bodyPair hc hk hd hd' hK he hβ hQ) hb (hb₁.rename i i')

/-- **Bends of pairs commute with exchanges** of handlebodies. -/
theorem IsPairBend.comp_rightHom (h : P.IsExchange Q) (h' : P'.IsExchange Q')
    (hb : IsPairBend L hk hd hd' hK he hβ hP v v' b)
    (hb₁ : IsPairBend L hk hd hd' hK he hβ hQ w w' b₁) :
    b ≫ rightHom (E := N.model hc) hk hd' h' v' w' = rightHom hk hd h v w ≫ b₁ := by
  obtain ⟨χ, hχ, a, hg, hoff⟩ := exists_isGuardedFamily_closedDisc hk hd L₀ P Q
  obtain ⟨χ', ho, -, hχ'⟩ := exists_isPairingOver hc hk hK hβ hχ
  obtain ⟨n, hn, hn'⟩ := (isExchangeSetting_exchangeTuples hk hd h hχ hg .minus).exists_lowBounds
    (V := hg.areFamilies.turnGens m (pairTuples d m P) (pairTuples d m Q)) rfl rfl rfl rfl rfl rfl
  have hX := isExchangeClass_isExchangeFamily (f := f) hk hd h
  exact comp_exchangeHom hk hd hd' hK he hβ hL₀ hL hX
    (isExchangeClass_isExchangeFamily (E := N.model hc) hk hd' h') _ _ hg.areFamilies ⟨χ, hχ, hg⟩
    hoff (fun ha {_} hσ hδ hδ' => ⟨χ', hQ ▸ hχ' e, hg.addCircle N hc ha ho hδ hδ'
      (areEquivalentFamilies_exchangeSides hk hd hd' hK he hβ hP hQ ha hσ)⟩)
    (haveUpperNecks_of_lowBounds hn hn' rfl ((hX.isExchanged ⟨χ, hχ, hg⟩).isTopCorner _)) hb hb₁

end FurtherProofs.FloerNaturality
