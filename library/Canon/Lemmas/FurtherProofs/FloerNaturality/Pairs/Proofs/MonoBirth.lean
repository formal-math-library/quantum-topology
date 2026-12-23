/-
The exchange of a birth is a monomorphism.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.DiscExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.FamilyPlaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.SewnTuples
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ThinGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.BirthNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ThinMotions
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.Grid.TorusDiagram

/-!
# Births of pairs of handlebodies

A pair of handlebodies gets one more handle on both sides, by a torus sewn to the surface in the
place of a disc.  The upper circle of the torus is then exchanged for a translate of the lower one.
The morphism of this exchange is a monomorphism.

## Main results

* `FurtherProofs.FloerNaturality.mono_exchangeHom`: exchanges one of whose maps has a left
  inverse.
* `FurtherProofs.FloerNaturality.isExchangeFamily_addCircle`: the circles of the exchange.
* `FurtherProofs.FloerNaturality.mono_rightHom_birth`: its morphism is a monomorphism.
-/

open CategoryTheory Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles Canon
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **The morphism of exchanges** is a monomorphism when the map of one exchange has a left
inverse. -/
theorem mono_exchangeHom {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour}
    {S S' : TupleSystem E} {Q Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) →
      Set (Fin N) → Prop} {a₀ b₀ b₀' : CircleFamily E}
    {R : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
    (hX : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R) {N : ℕ} {c : Fin N → CircleFamily E}
    (hc : AreFamilies E c) {σ : Fin N → Fin 3} (h : R c σ) {i j l : Fin N} (hi : σ i = 0)
    (hj : σ j = 1) (hl : σ l = 2) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    {Z : MarkedSurface E.Surface} {Δ : MultiAnalyticData hc.multi}
    {P T : MarkedPath (M := hc.multi) Z}
    (hP : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 i j hij P)
    (hT : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 i l hil T)
    (H : ∀ φ, IsTurnRule (M := hc.multi) hjl m f (hc.gens S i j) (hc.gens S' i l) Z Δ P T φ →
      HasLeftInverse (lowerLevel (ZMod 2) (hc.gens S i j) f.levels) (levelDifferential
        (markedCount (D := hc.multi.pair i j hij) m (hc.gens S i j) Z P) f.levels)
        (lowerLevel (ZMod 2) (hc.gens S' i l) f.levels) (levelDifferential
        (markedCount (D := hc.multi.pair i l hil) m (hc.gens S' i l) Z T) f.levels) φ)
    (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f S' Q' a₀ b₀') :
    Mono (exchangeHom hX v w) := by
  have h₀ : R ![c i, c j, c l] ![0, 1, 2] := by
    have := hX.triple h hij hjl hil
    rwa [hi, hj, hl] at this
  obtain ⟨_, G, -, -, hG⟩ := hX.isExchanged h
  obtain ⟨ψ, φ, hψ, hφ⟩ := (hG.corner i hi j hj l hl hjl).exists_isUpperMap hP hT
    (S₁ := hc.gens S i j) (S₃ := hc.gens S' i l)
  let t : TurnVertex S S' R := ⟨c i, c j, c l, hc.isDiagramFamily i, hc.isDiagramFamily j,
    hc.isDiagramFamily l, hc.crosses i j hij, hc.crosses i l hil, h₀, Z, ⟨_, lowPathOf _ hP⟩,
    ⟨_, lowPathOf _ hT⟩⟩
  obtain ⟨χ, hχ, e⟩ := H φ ⟨ψ, hψ, hφ⟩
  obtain ⟨hφ', e'⟩ : ∃ hφ', t.hom hX = VariableComplex.homMk φ hφ' :=
    turnHom_eq_homMk hc (hX.isExchanged h₀) hij hjl hil (lowPathOf _ hP).2.1
      (lowPathOf _ hT).2.1 ⟨ψ, hψ, hφ⟩
  have : Mono (t.hom hX) := e' ▸
    SplitMono.mono ⟨VariableComplex.homMk χ hχ, (VariableComplex.homMk_eq_iff _ .id).2 e⟩
  rw [← vertexIso_comp_exchangeHom hX v (t.source hX),
    ← exchangeHom_comp_vertexIso hX _ (t.target hX) w, exchangeHom_eq_hom hX t]
  infer_instance

open BasedSurface

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}

/-- **Guarded families off a disc**: lower circles of a pair of handlebodies and two families of
upper ones. -/
theorem exists_isGuardedFamily_misses (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) {M N : NeckPlace E}
    (hN : IsShrunkCoordinate N.coord M.coord (1 / 2)) (P : BodyPair F) :
    ∃ χ ∈ pairPairings d P, ∃ a : Fin 3 → CircleFamily E,
      IsGuardedFamily χ m (exchangeSides d m P P) 0 a ![2, 0, 1] ∧ ∀ i, N.Misses (a i) := by
  obtain ⟨χ, hχ, a, hg, ha⟩ := exists_isGuardedFamily_closedDisc hk hd M P P
  have h := hg.comp (e := ![2, 0, 1]) (by decide) (by norm_num)
  rw [show (![0, 1, 2] ∘ ![2, 0, 1] : Fin 3 → Fin 3) = ![2, 0, 1] by decide] at h
  exact ⟨χ, hχ, _, h, fun i j t h => ha _ j t (M.source_subset_closedDisc hN h)⟩

section Model

variable {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2)) {F' : BasedSurface}
  {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base}
  (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (he : e.curve.range = d' '' (newMap c '' range torusUpper))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x))) {P : BodyPair F}
  {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} (hχ : χ ∈ pairPairings d P)
  {a : Fin 3 → CircleFamily E} (hg : IsGuardedFamily χ m (exchangeSides d m P P) 0 a ![2, 0, 1])
  (ha : ∀ i, N.Misses (a i)) {T : MarkedCircles} (hT : T.IsThinTriple)
include hk hd hd' hK he hβ hχ hg ha hT

/-- **The exchange of a birth** has guarded families over those of a pair. -/
theorem isExchangeFamily_addCircle :
    IsExchangeFamily (E := N.model hc) d' m (.bend K e (.move β P)) (.sum K (.move β P))
      (fun i => N.addCircle hc (a i) (T.circle i)) ![2, 0, 1] := by
  obtain ⟨h, R, q, h0, h1, hq, e₁⟩ := hT.exists_eq
  obtain ⟨χ', hχ', hs, -⟩ := exists_isPairingOver hc hk hK hβ hχ
  obtain ⟨σ, hσ, hl, -⟩ := exists_lowerMotion (h := h) (by rw [abs_of_pos h0]; linarith)
  have hδ := T.isTorusSystem
  refine ⟨χ', hs, hg.areFamilies.addCircle N hc ha hδ, fun i => ?_, hg.isGuarded.addCircle N hc ha
    hχ' (e₁ ▸ areTorusGuarded_thinTriple h0 h1 hq) (fun i => (Grid.isSmoothEmbedding_of_velocity'
      (hδ.injective i) (hδ.contMDiff i) (hδ.velocity_ne_zero i)).isEmbedding.continuous) hδ.notMem⟩
  have h0 := N.areEquivalentFamilies_addCut hc hk hd hd' hK hβ P.exists_upper (ha 0)
    (hg.areFamilies.isDiagramFamily 0) isTorusMotion_refl (hg.joined 0)
  have h1 := N.areEquivalentFamilies_addCut hc hk hd hd' hK hβ P.exists_lower (ha 1)
    (hg.areFamilies.isDiagramFamily 1) hσ (hg.joined 1)
  have h2 := N.areEquivalentFamilies_addDual hc hk hd hd' hK he hβ P.exists_upper (ha 2)
    (hg.areFamilies.isDiagramFamily 2) isTorusMotion_refl (hg.joined 2)
  rw [hl] at h1
  rw [e₁]
  fin_cases i
  exacts [h0, h1, h2]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}

omit hχ hg ha hT in
/-- **Births are monomorphisms**: the exchange of the upper circle of the torus for a translate of
the lower one. -/
theorem mono_rightHom_birth {M : NeckPlace E} (hN : IsShrunkCoordinate N.coord M.coord (1 / 2))
    (h : BodyPair.IsExchange (.bend K e (.move β P)) (.sum K (.move β P)))
    (v : PairVertex (E := N.model hc) d' m f (.bend K e (.move β P)))
    (w : PairVertex (E := N.model hc) d' m f (.sum K (.move β P))) :
    Mono (rightHom (E := N.model hc) hk hd' h v w) := by
  obtain ⟨χ, hχ, a, hg, ha⟩ := exists_isGuardedFamily_misses hk hd hN P
  have hF := hg.areFamilies
  have hs : IsPairSetting d m P .minus a {1} {0, 2} := by
    refine ⟨χ, hχ, hF, by simp, by rintro _ rfl; exact hg.joined 1, ?_, ?_⟩
    · rintro _ (rfl | rfl)
      exacts [hg.joined 0, hg.joined 2]
    · convert hg.isGuarded using 1 <;> ext i <;> fin_cases i <;> simp
  obtain ⟨_, H⟩ := (isSidedClass_isPairSetting hk hd).isSided hs
  obtain ⟨Δ, hΔ⟩ := exists_quietData (M := N)
    (N := ⟨c, hc.target, disjoint_source_of_shrunk hc N.disjoint⟩) hc hF ha
  obtain ⟨T, hT, key⟩ := exists_birthNeck (N := N.ofFamilies hF ha) hc H hΔ
  have hR := isExchangeFamily_addCircle hc hk hd hd' hK he hβ hχ hg ha hT
  have hX := isExchangeClass_isExchangeFamily (E := N.model hc) (m := m) (f := f) hk hd' h
  obtain ⟨hF', G, e₁, e₂, hG⟩ := hX.isExchanged hR
  have e₁ := e₁ 1 2 rfl rfl
  have e₂ := e₂ 1 0 rfl rfl
  have hx : ∀ {P' : BodyPair F'} {j : Fin 3}, 1 ≠ j →
      (P' = .sum K (.move β P) ∨ ∃ e, P' = .bend K e (.move β P)) →
      AreEquivalentFamilies (E.w m) (bodyCircles d m P.upper) (a j) →
      AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m P'.lower)
        (N.addCircle hc (a 1) (T.circle 1)) →
      AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m P'.upper)
        (N.addCircle hc (a j) (T.circle j)) →
      AreAbove hc.target (disjoint_source_of_shrunk hc (N.ofFamilies hF ha).disjoint)
        T.isTorusSystem (hF.gens (pairTuples d m P) 1 j)
        (hF'.gens (pairTuples (E := N.model hc) d' m P') 1 j) := by
    obtain ⟨h, R, q, h0, h1, hq, rfl⟩ := hT.exists_eq
    exact fun hj hP hu hl' hu' x p hp => mem_pairTuples_addCircle_iff hc hk hd hd' hK hβ hP hF ha h0
      h1 hj (hg.joined 1) hu hl' hu' x.2 hp
  obtain ⟨χ', hχ', hg'⟩ := hR
  obtain ⟨X, Δ', J, L, hJ, hL, hφ⟩ := key (S' := G)
    (e₁ ▸ hx (by decide) (.inr ⟨e, rfl⟩) (hg.joined 2) (hg'.joined 1) (hg'.joined 2))
    (e₂ ▸ hx (by decide) (.inl rfl) (hg.joined 0) (hg'.joined 1) (hg'.joined 0))
    (hG.corner 1 rfl 2 rfl 0 rfl (by decide))
  rw [← e₁, ← e₂] at hφ
  exact mono_exchangeHom hX hF' ⟨χ', hχ', hg'⟩ rfl rfl rfl hJ hL hφ v _

end Model

end FurtherProofs.FloerNaturality
