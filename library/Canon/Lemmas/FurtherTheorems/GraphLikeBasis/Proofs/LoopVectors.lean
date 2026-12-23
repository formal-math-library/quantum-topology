/-
Graph-like vectors of lollipop trees with and without one more loop.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatUnique
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.VectorsExist
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ArchFactors
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorSpan
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.LoopSum
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Turnback
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughTangle

/-!
# Graph-like vectors of a tree with one loop more

A lollipop tree with one univalent vertex becomes one without, if a loop is added there.  Linear
maps that close the strands at this vertex to the new loop carry flat tangles of the old tree to
flat vectors of the new one.  Then the graph-like vectors of the new tree are the images of those of
the old one under the map of the new loop.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.jwCoeff`: the coefficients of the Jones–Wenzl idempotents.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_isFlatGraphVector_loopMap`
-/

open scoped Manifold ContDiff
open BordismB WRT Function TemperleyLiebB FurtherNotions.PointAction

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The coefficients of the Jones–Wenzl idempotent. -/
def jwCoeff (A : ℂˣ) (c : ℕ) (D : Diagram c c) : ℂ :=
  (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) c).repr (jonesWenzl ℂ _ c) D

/-- A sum over diagrams does not depend on the name of their number of points. -/
theorem sum_jwCoeff_cast {A : ℂˣ} {a b : ℕ} (h : a = b) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (u : Diagram b b → M) :
    ∑ D : Diagram a a, jwCoeff A a D • u (h ▸ D) = ∑ D, jwCoeff A b D • u D := by
  subst h
  rfl

variable {p g nV nE c : ℕ} {A : ℂˣ} {F : Type} [TopologicalSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {F' : Type} [TopologicalSpace F']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] {G : Skein.StripGraph F nV nE}
  {loop : Fin g → Fin nE} {h : Fin nE × Bool} {G' : Skein.StripGraph F' nV (nE + 1)}
  {S E T E' : ExtendedSurface} [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
  {P : BandedPoints S} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}
  {H' : ExtendedBordismB E' T} {κ' : H'.toBordismB.carrier → F' × ℝ}
  {t : Diagram (c + c) (c + c) → Diagram c c → ℕ →
    RawSpace p A P →ₗ[ℂ] RawSpace p A (BandedPoints.empty T)}

/-- Tangles `w D s` in flat position span an expansion of the tree with the new loop: the image of
their sum, if the linear maps `t` carry flat tangles to flat vectors and all diagrams but the
identity vanish at the univalent vertex. -/
theorem isExpansion_loopMap {σ : Fin (nE + 1) → ℕ} {n : Fin (g + 1) → ℕ} {m : Fin g → ℕ}
    (hm : m = fun i => n i.castSucc) (h1 : σ h.1.castSucc = c + c) (h2 : σ (Fin.last nE) = c)
    {w : (∀ e : Fin nE, Diagram (σ e.castSucc) (σ e.castSucc)) → Finset (Σ i, Fin (m i)) →
      RawSpace p A P} (hw0 : ∀ D s, D h.1 ≠ Diagram.id _ → w D s = 0)
    (hw1 : ∀ D s, D h.1 = Diagram.id _ → ∃ (C : Set F) (K : Set H.toBordismB.carrier)
      (hK : P.IsTangle H.toBordismB.outCollar K), G.IsTangleState (fun e => σ e.castSucc) D C ∧
        IsFlatTangle G P H κ (fun q => loop q.1) s C K ∧
          w D s = rawMk p A ⟨⟨E, inferInstance⟩, H, K, hK⟩)
    (hflat : ∀ (D : ∀ e, Diagram (σ e) (σ e)) (s : Finset (Σ i, Fin (n i))) {C : Set F}
      {K : Set H.toBordismB.carrier} (hK : P.IsTangle H.toBordismB.outCollar K),
      G.IsTangleState (fun e => σ e.castSucc)
        (update (fun e => D e.castSucc) h.1 (Diagram.id _)) C →
      IsFlatTangle G P H κ (fun q : Σ i : Fin g, Fin (n i.castSucc) => loop q.1)
        {q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s} C K →
      IsFlatVector G' (addLoop loop) H' κ' σ D s (toState p A (BandedPoints.empty T)
        (t (h1 ▸ D h.1.castSucc) (h2 ▸ D (Fin.last nE))
          (Finset.card {k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s})
          (rawMk p A ⟨⟨E, inferInstance⟩, H, K, hK⟩)))) (r : ℂ) :
    IsExpansion G' (addLoop loop) H' κ' σ n ((1 - (A : ℂ) ^ 2)⁻¹ ^ c * r)
      (toState p A (BandedPoints.empty T) (loopMap (jwCoeff A c)
        (fun D n => ∑ D₀, jwCoeff A (c + c) D₀ • t D₀ D n) A c (n (Fin.last g))
        (r • ∑ D, ∑ s, ((1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ i, m i) * 2 ^ sᶜ.card *
          ∏ e : Fin nE, jwCoeff A (σ e.castSucc) (D e)) • w D s))) := by
  classical
  subst h2 hm
  -- the vectors of the new tree
  obtain ⟨w', hw'⟩ : ∃ w' : (∀ e, Diagram (σ e) (σ e)) → Finset (Σ i, Fin (n i)) →
      PointStateSpace p A (BandedPoints.empty T), ∀ D s, w' D s = toState p A (BandedPoints.empty T)
        (t (h1 ▸ D h.1.castSucc) (D (Fin.last nE))
          (Finset.card {k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s})
          (w (update (fun e => D e.castSucc) h.1 (Diagram.id _))
            {q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s})) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : RawSpace p A P, X = ∑ D, ∑ s, ((1 - (A : ℂ) ^ 2)⁻¹ ^
      (∑ i : Fin g, n i.castSucc) * 2 ^ sᶜ.card * ∏ e : Fin nE, jwCoeff A (σ e.castSucc) (D e)) •
        w D s := ⟨_, rfl⟩
  have h2 := sum_smul_last_eq (n := n) (fun i => jwCoeff A (σ i)) (e₀ := h.1)
    (x₀ := Diagram.id _) (eps_jonesWenzl _ _) ((1 - (A : ℂ) ^ 2)⁻¹) (w' := w') (w := w)
    (fun D n => toState p A (BandedPoints.empty T) ∘ₗ ∑ D₀, jwCoeff A _ D₀ • t D₀ D n)
    (fun D s hD => ?_) hw0
  · refine ⟨w', fun D s => ?_, ?_⟩
    · obtain ⟨C, K, hK, hC, hf, he⟩ := hw1 (update (fun e => D e.castSucc) h.1 (Diagram.id _))
        {q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s} (update_self ..)
      rw [hw', he]
      exact hflat D s hK hC hf
    · refine Eq.trans ?_ (congrArg (((1 - (A : ℂ) ^ 2)⁻¹ ^ σ (Fin.last nE) * r) • ·) h2.symm)
      rw [← hX]
      simp only [loopMap, map_smul, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        map_sum, smul_smul]
      congr 1
      ring
  · have h3 : ∀ x, update (fun e : Fin nE => update D h.1.castSucc x e.castSucc) h.1
        (Diagram.id _) = fun e : Fin nE => D e.castSucc := fun x => funext fun e => by
      rcases eq_or_ne e h.1 with rfl | he
      · rw [update_self, hD]
      · rw [update_of_ne he, update_of_ne ((Fin.castSucc_injective nE).ne he)]
    simp only [hw', h3, update_self, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
      LinearMap.smul_apply, map_smul, update_of_ne (Fin.castSucc_ne_last h.1).symm]
    exact sum_jwCoeff_cast h1 fun x => toState p A (BandedPoints.empty T) (t x _ _ _)

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F}

/-- **Graph-like vectors and one more loop.**  The graph-like vectors of the tree with the new loop,
for the colour `c + j` of this loop, are the images of those of the old tree with the colour `2 c`
at its univalent vertex, if the linear maps `t` carry flat tangles to flat vectors. -/
theorem exists_isFlatGraphVector_loopMap (hG : IsGraphLikeTree G loop) (hg : 0 < g)
    (hl : IsLoopAdded G h G') (hκ : IsFlatPresentation G o (fun _ => 2 * c) P H κ)
    (hflat : ∀ {σ : Fin (nE + 1) → ℕ} (D : ∀ e, Diagram (σ e) (σ e)) {n : Fin (g + 1) → ℕ}
      (s : Finset (Σ i, Fin (n i))) (h1 : σ h.1.castSucc = c + c) (h2 : σ (Fin.last nE) = c)
      {C : Set F} {K : Set H.toBordismB.carrier} (hK : P.IsTangle H.toBordismB.outCollar K),
      G.IsTangleState (fun e => σ e.castSucc)
        (update (fun e => D e.castSucc) h.1 (Diagram.id _)) C →
      IsFlatTangle G P H κ (fun q : Σ i : Fin g, Fin (n i.castSucc) => loop q.1)
        {q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s} C K →
      IsFlatVector G' (addLoop loop) H' κ' σ D s (toState p A (BandedPoints.empty T)
        (t (h1 ▸ D h.1.castSucc) (h2 ▸ D (Fin.last nE))
          (Finset.card {k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s})
          (rawMk p A ⟨⟨E, inferInstance⟩, H, K, hK⟩))))
    {σ : Fin nE → ℕ} (hσ : σ ∈ lollipopColourings G loop p fun _ => 2 * c) :
    ∃ x : RawSpace p A P, IsFlatGraphVector G loop H κ σ (toState p A P x) ∧
      ∀ j, IsFlatGraphVector G' (addLoop loop) H' κ' (Fin.snoc (α := fun _ => ℕ) σ (c + j))
        (toState p A (BandedPoints.empty T) (loopMap (jwCoeff A c)
          (fun D n => ∑ D₀, jwCoeff A (c + c) D₀ • t D₀ D n) A c j x)) := by
  have hG' : IsLollipopTree G loop := hG.resolve_right fun h => hg.ne' h.1
  have he : ∀ i, G.ends (loop i) false = G.ends (loop i) true := fun i => (hG.loops.2 i true).symm
  have hu := (hl.card_eq_one_iff _).2 rfl
  have hh : h ∈ G.pointEnds := Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
  have hc : σ h.1 = 2 * c := hσ.2.1 _ hu h (by simp [hl.halfEdges_old])
  have hc' := halfStickColouring_eq_point hG hσ hh
  have hex := fun D (s : Finset (Σ i, Fin (loopExponent G loop σ i))) =>
    exists_isFlatVector_halfStickColouring hG hκ hσ A D s
  -- the colours of the halved sticks in the new graph
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin (nE + 1) → ℕ, τ = Fin.snoc (halfStickColouring G loop σ) c := ⟨_, rfl⟩
  have e1 : halfStickColouring G loop σ = fun e => τ e.castSucc := funext fun e => by
    rw [hτ, Fin.snoc_castSucc]
  have e3 : τ (Fin.last nE) = c := by rw [hτ, Fin.snoc_last]
  have hσ' : ∀ j, halfStickColouring G' (addLoop loop) (Fin.snoc σ (c + j)) = τ := fun j => by
    rw [hτ, hl.halfStickColouring_snoc hG'.2.2.1 he σ (c + j), hc, c.mul_div_cancel_left two_pos]
  have hn : ∀ j, loopExponent G' (addLoop loop) (Fin.snoc (α := fun _ => ℕ) σ (c + j)) =
      Fin.snoc (α := fun _ => ℕ) (loopExponent G loop σ) j := fun j => by
    funext i
    induction i using Fin.lastCases with
    | last =>
      rw [hl.loopExponent_last, Fin.snoc_last, hc]
      omega
    | cast i => rw [hl.loopExponent_castSucc he, Fin.snoc_castSucc]
  rw [e1] at hex hc'
  -- the tangles of the old tree
  have key : ∀ D s, ∃ w : RawSpace p A P,
      (D h.1 ≠ Diagram.id _ → w = 0) ∧ (D h.1 = Diagram.id _ → ∃ (C : Set F)
        (K : Set H.toBordismB.carrier) (hK : P.IsTangle H.toBordismB.outCollar K),
        G.IsTangleState (fun e => τ e.castSucc) D C ∧
          IsFlatTangle G P H κ (fun q => loop q.1) s C K ∧
            w = rawMk p A ⟨⟨E, inferInstance⟩, H, K, hK⟩) ∧
      IsFlatVector G loop H κ (fun e => τ e.castSucc) D s (toState p A P w) := fun D s => by
    obtain ⟨w, hw⟩ := hex D s
    by_cases hD : D h.1 = Diagram.id _
    · obtain ⟨_, C, Z, l, T, K, hT, hC, hZ, hl, hfr, hK, hTl, -⟩ := hex D s
      exact ⟨_, fun h => absurd hD h,
        fun _ => ⟨C, T, hT, hC, ⟨Z, l, K, hZ, hl, hfr.directed, hK, hTl⟩, rfl⟩,
        C, Z, l, T, K, hT, hC, hZ, hl, hfr, hK, hTl, rfl⟩
    · exact ⟨0, fun _ => rfl, fun h => absurd h hD, by
        simpa using hκ.isFlatVector_zero hh hc' hD hw⟩
  choose w hw0 hw1 hw2 using key
  refine ⟨relLollipopFactor G loop A σ • ∑ D, ∑ s, ((1 - (A : ℂ) ^ 2)⁻¹ ^
    (∑ i, loopExponent G loop σ i) * 2 ^ sᶜ.card * ∏ e : Fin nE, jwCoeff A (τ e.castSucc) (D e)) •
      w D s, ?_, fun j => ?_⟩
  · change IsExpansion G loop H κ (halfStickColouring G loop σ) (loopExponent G loop σ)
      (relLollipopFactor G loop A σ) _
    rw [e1]
    refine ⟨fun D s => toState p A P (w D s), hw2, ?_⟩
    simp only [map_smul, map_sum]
    rfl
  · change IsExpansion G' _ _ _ (halfStickColouring G' _ _) (loopExponent G' _ _)
      (relLollipopFactor G' _ A _) _
    rw [hl.relLollipopFactor_snoc hG' hg A hσ (c + j), hσ', hn]
    have := isExpansion_loopMap (n := Fin.snoc (α := fun _ => ℕ) (loopExponent G loop σ) j)
      (funext fun i => by rw [Fin.snoc_castSucc]) (hc'.trans (two_mul c)) e3 hw0 hw1
      (fun D s _ _ hK => hflat D s _ e3 hK) (relLollipopFactor G loop A σ)
    rwa [Fin.snoc_last] at this

end FurtherTheorems.GraphLikeBasis
