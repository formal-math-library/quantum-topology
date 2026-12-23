/-
Bends of pairs of handlebodies and surgeries of the first handlebody.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.DiscReferences
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.LowerExchangeBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NestedPlaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LowerSurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SewnSurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionBounds

/-!
# Bends and surgeries of the first handlebody

Two systems of families of circles with common upper circles are carried to systems on the surface
with a torus in the place of a disc.  The morphisms of exchanges of the lower circles commute with
the bends of their vertices.  So the morphisms of surgeries of the first handlebody of a pair
commute with the bends that give both handlebodies one more handle.

## Main results

* `FurtherProofs.FloerNaturality.IsBend.comp_lowExchangeHom`: bends commute with exchanges.
* `FurtherProofs.FloerNaturality.IsPairBend.comp_lowerSurgeryHom`: bends commute with surgeries.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

section Systems

variable {E : PointedDiagram} {L₀ L N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour} {S S₂ : TupleSystem E}
  {Q Q₂ : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ a₂ b₀ : CircleFamily E} {S' S₂' : TupleSystem (N.model hc)}
  {Q' Q₂' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' a₂' b₀' : CircleFamily (N.model hc)}
  {R : ∀ {n : ℕ}, (Fin n → CircleFamily E) → (Fin n → Fin 3) → Prop}
  {R' : ∀ {n : ℕ}, (Fin n → CircleFamily (N.model hc)) → (Fin n → Fin 3) → Prop}

/-- Bends for upper circles with other names. -/
theorem IsBend.renameUpper {hQ : IsSidedClass m S Q} {hR : HasReferences m Q a₀ b₀}
    {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'} {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
    {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'} {v : CircleVertex m f S Q a₀ b₀}
    {v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'} {g}
    (hg : IsBend L hQ hR hB hQ' hR' v v' g) {b₁ : CircleFamily E} {b₁' : CircleFamily (N.model hc)}
    (h : b₀ = b₁) (h' : b₀' = b₁') {hR₁ hB₁ hR₁'} :
    IsBend L hQ hR₁ hB₁ hQ' hR₁' (v.renameUpper h) (v'.renameUpper h') g := by
  subst h h'
  exact hg

/-- **Bends commute with exchanges** of the lower circles. -/
theorem IsBend.comp_lowExchangeHom (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
    (hL : IsShrunkCoordinate N.coord L.coord (1 / 64)) (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    (hS₂' : DependsOnCircles S₂') (hX₂' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
      X.Carries m S₂' Q₂' a₂' b₀' S₂' Q₂' a₂' b₀')
    (hX : IsLowExchangeClass m S S₂ Q Q₂ a₀ a₂ b₀ R)
    (hY : IsLowExchangeClass (E := N.model hc) m S' S₂' Q' Q₂' a₀' a₂' b₀' R')
    {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (h : R a ![2, 1, 0])
    (hoff : ∀ i j t, a i j t ∉ L₀.closedDisc)
    (h' : (∀ i, N.Misses (a i)) → ∀ {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus},
      IsTorusMotion σ → IsTorusSystem ![torusLower, σ ∘ torusLower, torusUpper] →
      AreTorusGuarded ![torusLower, σ ∘ torusLower, torusUpper] →
      R' (fun i => N.addCircle hc (a i) (![torusLower, σ ∘ torusLower, torusUpper] i)) ![2, 1, 0])
    {n : ℕ} (hn : HasLowTriangleBound H.multi (H.lowTurnGens m S S₂) n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
      (H.lowTurnGens m S S₂ i j) n) {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'}
    {hB₂ : N.Bends hc m S₂ Q₂ a₂ b₀ S₂' Q₂' a₂' b₀'} {v : CircleVertex m f S Q a₀ b₀}
    {w : CircleVertex m f S₂ Q₂ a₂ b₀} {v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
    {w' : CircleVertex (E := N.model hc) m f S₂' Q₂' a₂' b₀'} {g g'}
    (hg : IsBend L hX.isSided_fst hX.references_fst hB hY.isSided_fst hY.references_fst v v' g)
    (hg' : IsBend L hX.isSided_snd hX.references_snd hB₂ hY.isSided_snd hY.references_snd w w'
      g') : g ≫ lowExchangeHom hY v' w' = lowExchangeHom hX v w ≫ g' := by
  obtain ⟨a', a, b, rfl⟩ : ∃ x y z, a = ![x, y, z] :=
    ⟨a 0, a 1, a 2, funext fun i => by fin_cases i <;> rfl⟩
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (L := L) (N := N) (r := 1 / 32) (l := 1 / 2)
    (by convert hL using 1; norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨Δ, hΔ⟩ := exists_data_closedDisc L₀ H hoff
  obtain ⟨r, hr⟩ := exists_lowPath_isRegularPath Δ (show (1 : Fin 3) ≠ 2 by decide)
    {x | x.1 ∈ S a b} (.refl E.Surface)
  obtain ⟨q, hq⟩ := exists_lowPath_isRegularPath Δ (show (0 : Fin 3) ≠ 2 by decide)
    {x | x.1 ∈ S₂ a' b} (.refl E.Surface)
  have h₁ := hX.isSided_fst.pair (hX.fst h) (i := 1) (j := 2) (by decide) rfl rfl
  have h₂ := hX.isSided_snd.pair (hX.snd h) (i := 0) (j := 2) (by decide) rfl rfl
  let u : CircleVertex m f S Q a₀ b₀ := ⟨a, b, H.isDiagramFamily 1, H.isDiagramFamily 2,
    H.crosses 1 2 (by decide), hX.related h 1, hX.related h 2, hX.isSided_fst.of_minus h₁,
    .refl E.Surface, ⟨_, r⟩⟩
  let t : CircleVertex m f S₂ Q₂ a₂ b₀ := ⟨a', b, H.isDiagramFamily 0, H.isDiagramFamily 2,
    H.crosses 0 2 (by decide), hX.related h 0, hX.related h 2, hX.isSided_snd.of_minus h₂,
    .refl E.Surface, ⟨_, q⟩⟩
  have hu : u.IsGood L :=
    CircleVertex.isGood_of_closedDisc hL₀ (hoff 1) (hoff 2) h₁ NeckPlace.isKeptBy_refl hΔ
  have ht : t.IsGood L :=
    CircleVertex.isGood_of_closedDisc hL₀ (hoff 0) (hoff 2) h₂ NeckPlace.isKeptBy_refl hΔ
  have hu' := hu.shrunk hL
  have ht' := ht.shrunk hL
  have sq := lowExchangeHom_comp_of_isBendHom hN hB hB₂ hS' hX' hS₂' hX₂' hX hY
    (hX.triple h (i := 2) (j := 1) (l := 0) (by decide) (by decide) (by decide))
    (fun {σ} hσ hδ hs => hY.triple (h' (Fin.forall_fin_succ.2
      ⟨ht'.lower, Fin.forall_fin_two.2 ⟨hu'.lower, hu'.upper⟩⟩) hσ hδ
        (hs.areTorusGuarded injective_id)) (i := 2) (j := 1) (l := 0) (by decide) (by decide)
          (by decide)) H hn hn' (fun x ⟨a, ha, haM⟩ =>
            hΔ x ⟨a, ha, L₀.source_subset_closedDisc hL₀ ((hM.mem_source _).1 haM).1⟩)
    r q hr hq (hu.shrunk hM) hu' (ht.shrunk hM) ht' (hg u hu hu') (hg' t ht ht')
  have e₁ := vertexIso_comp_lowExchangeHom hX u v w
  have e₂ := lowExchangeHom_comp_vertexIso hX u t w
  refine (cancel_epi (vertexIso hX.isSided_fst hX.references_fst u v).hom).1 ?_
  refine (Category.assoc _ _ _).symm.trans (sq.symm.trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g') (e₂.trans e₁.symm)).trans
    (Category.assoc _ _ _))

end Systems

/-- **Bends of pairs commute with surgeries** of the first handlebody. -/
theorem IsPairBend.comp_lowerSurgeryHom {F F' : BasedSurface} {E : PointedDiagram}
    {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k} {L₀ L N : NeckPlace E}
    {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
    {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base}
    [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
    (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
    (hK : K.curve.range = d' '' (newMap c '' range torusLower))
    (he : e.curve.range = d' '' (newMap c '' range torusUpper))
    (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)))
    (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
    (hL : IsShrunkCoordinate N.coord L.coord (1 / 64)) {P Q : BodyPair F} {P' Q' : BodyPair F'}
    {hP : BodyPair.bend K e (BodyPair.move β P) = P'}
    {hQ : BodyPair.bend K e (BodyPair.move β Q) = Q'} (h : P.IsLowerSurgery Q)
    (h' : P'.IsLowerSurgery Q') {v : PairVertex d m f P}
    {v' : PairVertex (E := N.model hc) d' m f P'} {w : PairVertex d m f Q}
    {w' : PairVertex (E := N.model hc) d' m f Q'} {b b₁}
    (hb : IsPairBend L hk hd hd' hK he hβ hP v v' b)
    (hb₁ : IsPairBend L hk hd hd' hK he hβ hQ w w' b₁) :
    b ≫ lowerSurgeryHom (E := N.model hc) hk hd' h' v' w' = lowerSurgeryHom hk hd h v w ≫ b₁ := by
  obtain ⟨a, ⟨H, hadm, hj⟩, hoff⟩ := exists_isAdmissibleFamily_closedDisc hk
    (fun i => isSystem_lowExchangeSides P Q hk hd (![2, 1, 0] i)) L₀
  have ha : IsAdmissibleFamily m (lowExchangeSides d m P Q) a ![2, 1, 0] :=
    ⟨H, hadm, fun i => by fin_cases i; exacts [hj 0, hj 1, hj 2]⟩
  have hT := h.isSurgery.isTorsionExchange (m := m) (σ := ![2, 1, 0]) hk hadm hd fun i => by
    have := H.isDiagramFamily i
    fin_cases i
    exacts [Body.isReadBy_of_bodyCircles hk hd Q.exists_lower this (hj 0),
      Body.isReadBy_of_bodyCircles hk hd P.exists_lower this (hj 1),
      Body.isReadBy_of_bodyCircles hk hd P.exists_upper this (hj 2)]
  obtain ⟨n, hn, hn'⟩ := exists_lowBounds_of_pairRelations hk m hadm
    (hasPairRelations_reverse (hT.relations 2 rfl 1 rfl 0 rfl))
    (V := H.lowTurnGens m (pairTuples d m P) (pairTuples d m Q)) fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
      exacts [le_rfl, (h.right.gens_eq hk hd H (by decide) (hj 0) (h.upper_eq ▸ hj 2)).le,
        (h.left.gens_eq hk hd H (by decide) (hj 1) (hj 2)).le]
  have i := congrArg (bodyCircles d m) h.upper_eq
  have i' := congrArg (bodyCircles (E := N.model hc) d' m) h'.upper_eq
  have B := N.bends_bodyPair hc hk hd hd' hK he hβ hP
  have B₂ := N.bends_bodyPair hc hk hd hd' hK he hβ hQ
  exact IsBend.comp_lowExchangeHom hL₀ hL (dependsOnCircles_pairTuples (E := N.model hc) hk P')
    (fun _ hX => carries_pair_of_isTrivial (E := N.model hc) hk hd' hX)
    (dependsOnCircles_pairTuples (E := N.model hc) hk Q')
    (i' ▸ fun _ hX => carries_pair_of_isTrivial (E := N.model hc) hk hd' hX)
    (isLowExchangeClass_isLowSurgeryFamily hk hd h)
    (isLowExchangeClass_isLowSurgeryFamily (E := N.model hc) hk hd' h') H ha hoff
    (fun hm {_} hσ hδ hδ' => ha.addCircle hk N hc hm hδ hδ' fun i hF hi => by
      fin_cases i
      exacts [B₂.lower (σ := .refl _ _ _) (hm 0) hF isTorusMotion_refl hi,
        B.lower (hm 1) hF hσ hi, B.upper (σ := .refl _ _ _) (hm 2) hF isTorusMotion_refl hi])
    hn hn' (hB₂ := i ▸ i' ▸ B₂) hb (hb₁.renameUpper i i')

end FurtherProofs.FloerNaturality
