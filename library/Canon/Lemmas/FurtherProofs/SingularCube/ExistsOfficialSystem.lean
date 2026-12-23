/-
Official families between the walls of the last links of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsFamilies
import Canon.Lemmas.FurtherProofs.SingularCube.CubeOfPairs
import Canon.Lemmas.FurtherProofs.SingularCube.EdgeRegular
import Canon.Lemmas.FurtherProofs.SingularCube.EdgeTerms
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialSystem
import Canon.Lemmas.FurtherProofs.SingularCube.PairGeometry
import Canon.Lemmas.FurtherProofs.SingularCube.RegularPairs

/-!
# The official families of a cube

The families of equations between the links of a cube of resolutions, whose metrics are those of
clocks, are the official ones, if each of their members is the equation of singular connections over
the cobordism with moved pieces.

## Main result

* `FurtherProofs.SingularCube.exists_isOfficialSystem`: **the official families.**
-/

open Diagram Function GaugeAnalysis GaugeAnalysis.CubePages Manifold Set SingularInstanton
open TranslationFamily
open scoped ContDiff Manifold Quaternion Topology
open FurtherProofs.InstantonKnot (Slab lastSign productSign frameSign)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold Bordism

variable {P : PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {H : (Fin P.numCrossings → Fin 6) → FloerSlice}
  {K : ∀ v : lastLinks P.numCrossings 5, Wall F (H v).datum r} {L : Slab r} {t : M → ℝ}
  {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {q : (Fin P.numCrossings → Fin 6) → M → ℝ}
  {p : ∀ ⦃v u : lastLinks P.numCrossings 5⦄, u < v → Passage (K v) (K u)}
  {a : ∀ ⦃v z u : lastLinks P.numCrossings 5⦄ (h : u < z) (h' : z < v),
    (p (h.trans h')).Neck (p h') (p h)}
  {S : ∀ v, VertexSlice X (H (lastLink v)) v}

/-- **The official families** between the walls exist, if the families on the passages `p` are those
of the singular connections over the cobordisms between the vertices, and the numbers of solutions
are those of the official maps. -/
theorem exists_isOfficialSystem (hK : IsClockCube t g q K) (hf : L.IsNeckClock g f)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hr : 5 ≤ r) (hL : 3 ≤ L.lower)
    (hL' : L.upper + 3 ≤ 2 * r)
    (ha : ∀ ⦃v z u : lastLinks P.numCrossings 5⦄ (h : u < z) (h' : z < v),
      (a h h').IsSign L fun _ => 1)
    {c : ∀ v : P.Crossing → Fin 2, FloerChain (X.aux v) (X.field v) ≃+ (H (lastLink v)).Chain}
    (hc : ∀ v x, c v (floerDifferential (X.aux v) (X.field v) x) =
      (H (lastLink v)).boundary (c v x))
    -- the functions of the pieces
    {χ : P.Crossing → ℍ[ℝ] → ℝ} (hχ : IsPieceFunctions (pieceBall X) χ)
    (hχc : ∀ i, ContDiff ℝ ∞ (χ i))
    -- the perturbations of the vertices and of the edges
    {R : ℝ} (hR : 2 ≤ R) {V : ∀ s : lastLinks P.numCrossings 5, TermSpace (H s).datum}
    {F : (P.Crossing → Fin 2) → ℕ → Form → ℝ} {C : (P.Crossing → Fin 2) → ℕ → ℝ}
    {x y : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → SumSpace}
    (hFC : ∀ s, IsPerturbationSpace (X.ball s).arcLink.complement (X.aux s).metric (X.model s) (F s)
      (C s))
    (hxy : ∀ (v u) (h : u < v), (differing v u).card = 1 → ∀ (T R : ℝ) d,
      d v u = edgeTerm (x v u) (y v u) → (∀ s r, r < s → (d s r).IsFor R s r) → ∀ τ t,
        ∀ B ∈ sliceConnections (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric)
          X.model v u τ t,
            staticPerturbation (fun s => (X.ball s).arcLink.complement)
              (fun s => (X.aux s).metric) v u
                (familyFunction T (fun s => (X.aux s).perturbation) F C (collarTerm d) v u) τ t B =
                  (X.cobordism v u h.le).perturbation (t - ∑ i ∈ differing v u, τ i) B)
    -- the singular connections of a family
    (hm : ∀ ⦃R' d⦄, (∀ s w, w < s → (d s w).IsFor R' s w) → ∀ ⦃v u⦄ (h : u < v)
      ⦃Q : Family (p (lastLink_lt.2 h)).bundle (Times (changes (lastLink v).1 (lastLink u).1))⦄,
      (∀ l, (p (lastLink_lt.2 h)).HasClock t (cubeClock t f q _ _ l) (Q.metric l)) →
      (p (lastLink_lt.2 h)).HasCubeTerms R V d Q →
      Q.IsIn (p (lastLink_lt.2 h)).ends (p (lastLink_lt.2 h)).late
        ((p (lastLink_lt.2 h)).dataOff (⋃ v, (K v).core)ᶜ) →
      Q.IsCylindricalAfter (p (lastLink_lt.2 h)).ends 3 → ∀ τ, Nonempty (PairMember (S v) (S u) h
        (familyFunction R (fun s => (X.aux s).perturbation) F C (collarTerm d) v u) χ
          (completion (differing v u) χ) (p (lastLink_lt.2 h)).ends Q τ))
    -- the numbers of solutions
    (hκ : ∀ ⦃R' d⦄, (∀ s w, w < s → (d s w).IsFor R' s w) →
      ∀ ⦃Q : ∀ ⦃v u : lastLinks P.numCrossings 5⦄ (h : u < v),
        Family (p h).bundle (Times (changes v.1 u.1))⦄,
      (∀ ⦃v u⦄ (h : u < v) l, (p h).HasClock t (cubeClock t f q _ _ l) ((Q h).metric l)) →
      (∀ ⦃v u⦄ (h : u < v), (p h).HasCubeTerms R V d (Q h)) →
      (∀ ⦃v u⦄ (h : u < v),
        (Q h).IsIn (p h).ends (p h).late ((p h).dataOff (⋃ v, (K v).core)ᶜ)) →
      ∀ hQ : ∀ ⦃v u⦄ (h : u < v), (p h).IsComplete (Q h) 3,
      (∀ (v u) (h : u < v), (differing v u).card = 1 → ∀ τ t,
        ∀ B ∈ sliceConnections (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric)
          X.model v u τ t,
            staticPerturbation (fun s => (X.ball s).arcLink.complement)
              (fun s => (X.aux s).metric) v u
                (familyFunction R (fun s => (X.aux s).perturbation) F C (collarTerm d) v u) τ t B =
                  (X.cobordism v u h.le).perturbation (t - ∑ i ∈ differing v u, τ i) B) →
      ∃ κ : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → ℤˣ,
        (∀ ⦃v z u⦄, u < z → z < v →
          (κ v z * κ z u * κ v u : ℤ) = -(productSign Unit ℝ * lastSign Unit)) ∧
        ∀ ⦃v u⦄ (h : u < v) (k : ℕ), k + 1 = (differing v u).card → ∀ x,
          c u (pairMap X (familyFunction R (fun s => (X.aux s).perturbation) F C (collarTerm d)) χ
            v u h x) = (κ v u * (quotientSign k * (-1) ^ (k * (k - 1) / 2)) *
              frameSign (timesBasis h) : ℤ) •
                ofMatrix ((p (lastLink_lt.2 h)).number (hQ (lastLink_lt.2 h))) (c v x)) :
    ∃ Q m κ, IsOfficialSystem X L a Q c m κ ∧ AreOfficialMaps X m := by
  -- the metrics
  choose Q₀ hQ₀ hQ₁ hQ₂ using fun (v u : lastLinks P.numCrossings 5) (h : u < v) =>
    hK.exists_hasClock (by linarith) hf (p h)
  -- the terms of the edges alone
  let e (s w : P.Crossing → Fin 2) : PairTerm P.numCrossings :=
    if (differing s w).card = 1 then edgeTerm (x s w) (y s w) else 0
  have he (s w) (_ : w < s) : (e s w).IsFor 1 s w := by
    by_cases h1 : (differing s w).card = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
      rw [show e s w = _ from if_pos h1]
      exact isFor_edgeTerm hi zero_le_one _ _
    · rw [show e s w = _ from if_neg h1]
      exact PairTerm.isFor_zero _ _ _
  -- the families
  obtain ⟨d, hdx, ⟨R', hR', hd⟩, Q, hQ, hQQ⟩ := hK.exists_families (b := 3) (R := R)
    (O := (⋃ v, (K v).core)ᶜ) hf hM le_rfl (by linarith) hL hL'
    (fun x hx v hv => hx (mem_iUnion_of_mem v hv)) p a (Q := Q₀) hQ₀ hQ₁ hQ₂ V (by linarith)
    (fun v u _ => x (resolution v.1) (resolution u.1))
    (fun v u _ => y (resolution v.1) (resolution u.1)) (fun v u hvu h1 P' hP' hPt hPi hPc => by
      obtain ⟨v, rfl⟩ := exists_lastLink_eq v
      obtain ⟨u, rfl⟩ := exists_lastLink_eq u
      have h2 := lastLink_lt.1 hvu
      have h3 : (differing v u).card = 1 := card_changes_lastLink h2.le ▸ h1
      rw [resolution_lastLink, resolution_lastLink] at hPt
      obtain ⟨m⟩ := hm he h2 (fun l => hP' ▸ hQ₁ _ _ _ l) (hPt.congr fun s w hu hws hv => by
        rw [resolution_lastLink] at hu hv
        by_cases hn : s = v ∧ w = u
        · rw [hn.1, hn.2]
          exact if_pos h3
        · have h4 := card_differing_lt hu hws.le hv hn
          rw [h3, Nat.lt_one_iff, Finset.card_eq_zero] at h4
          exact ((differing_nonempty hws).ne_empty h4).elim) hPi hPc 0
      refine m.isRegularTo h3 fun t B hB => ?_
      have h4 := hxy v u h2 h3 R 1 e (if_pos h3) he 0 t B hB
      simpa using h4)
  have hQ' ⦃v u : lastLinks P.numCrossings 5⦄ (h : u < v) (l) :
      (p h).HasClock t (cubeClock t f q _ _ l) ((Q h).metric l) := (hQ h).1 ▸ hQ₁ _ _ _ l
  -- the official perturbations
  have hFe (v u) (h : u < v) (h1 : (differing v u).card = 1) := hxy v u h h1 R R' d (by
    have h2 := hdx (lastLink_lt.2 h) ((card_changes_lastLink h.le).trans h1)
    rwa [resolution_lastLink, resolution_lastLink] at h2) hd
  have hp := isCollarTerm_collarTerm hd
  -- the numbers of solutions
  obtain ⟨κ, hκ, hmκ⟩ := hκ hd hQ' (fun v u h => (hQ h).2.1) (fun v u h => (hQ h).2.2.1)
    (fun v u h => (hQ h).2.2.2) hFe
  exact ⟨Q, pairMap X (familyFunction R (fun s => (X.aux s).perturbation) F C (collarTerm d)) χ,
    κ, ⟨fun v u h => (hQ h).2.2.1, fun v u h => (hQ h).2.2.2, hQQ, hc,
      fun v z u h₁ h₂ => ⟨1, ha _ _, (hκ h₁ h₂).trans (mul_one _).symm⟩, hmκ,
      fun u i hi => pairMap_update X hi⟩, _, χ, hχ, isFamilyPerturbation hFC hp hR' hR
        (fun v u h h1 t B hB => (hFe v u h h1 0 t B hB).trans (by simp))
        fun v u hvu => isRegularModuli_pair (fun τ => hm hd hvu (hQ' (lastLink_lt.2 hvu))
          (hQ (lastLink_lt.2 hvu)).2.1 (hQ (lastLink_lt.2 hvu)).2.2.1
            (hQ (lastLink_lt.2 hvu)).2.2.2.isCylindricalAfter τ)
          (hQ (lastLink_lt.2 hvu)).2.2.2.isComplete.isRegularTo (isFamilyBetween_pair X hvu
            (isPartition_completion (differing_nonempty hvu) hχ hχc)
              (isPairFunction hFC hp hR' hR hvu.le)), rfl⟩

end FurtherProofs.SingularCube
