/-
Long necks with the circles of a thin triple exist and are split.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.SplitNecks
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.SplitPaths
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinTriples
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ConfinedDiscs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ConfinedTriangles
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ExistsSetup
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.NeckTriplesExist

/-!
# Long necks with thin triples

Every triple of families with one basepoint and bounded domains of low index can be stabilised with
the circles of a thin triple, over two given regular paths, at every point off the circles and a
finite set near which the structures are the complex structure.  For all small parameters the models
exist, and their discs and triangles of low index are pairs.

## Main definitions and results

* `FurtherProofs.NeckTriangles.TripleSetup.HasSplitNecks`: long necks exist and are split.
* `FurtherProofs.NeckTriangles.exists_finite_thinNecks`: they do off a finite set.
* `FurtherProofs.NeckTriangles.exists_thinNecks`: they do near the basepoint.
-/

open Set Topology Filter SymmetricProductSpace HeegaardFloer

open scoped NNReal ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FurtherTheory.FloerNaturality

variable {D : MultiDiagram 3} {V : ∀ i j, Set (D.Generator i j)}

/-- Long necks exist for all small parameters, with constants that do not depend on them, and their
discs and triangles of low index are pairs. -/
def TripleSetup.HasSplitNecks {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
    {K : D.FamilyOn} {T : MarkedCircles} (S : TripleSetup Δ J K V T) : Prop :=
  ∃ (B : ℝ) (C : ℝ≥0) (O : Set (SymmetricProductSpace D.Surface D.d)),
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ρ < 2 * T.radius ∧ ∃ χ c hc hdis β Δ' J' K' Θ,
      IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ ∧ HasSplitDiscs S hc hdis J' Θ ∧
        HasSplitTriangles S hc hdis K' Θ

variable (Δ : MultiAnalyticData D) (hk : D.k = 1) {N : ℕ} (hN : HasLowTriangleBound D V N)
  (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N) {P Q : D.PathOn}
  (hP : haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    Δ.IsRegularPath 3 1 2 (by decide) P)
  (hQ : haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    Δ.IsRegularPath 3 0 2 (by decide) Q)

include hk hN hN' hP hQ

/-- **Long necks with a thin triple** exist over two given paths, at the centres of all quiet discs
off a finite set, and all of them with small parameters are split, also for other data with these
circles. -/
theorem exists_finite_thinNecks :
    ∃ (J : Fin 3 → Fin 3 → D.PathOn) (K : D.FamilyOn) (F : Set D.Surface), J 1 2 = P ∧ J 0 2 = Q ∧
      F.Finite ∧ ∀ c₀, IsQuietDisc Δ c₀ → c₀.point 0 ∉ F →
        ∃ (T : MarkedCircles) (S : TripleSetup Δ J K V T) (l : ℝ), T.IsThinTriple ∧
          Stab.IsShrunkCoordinate S.coord c₀ l ∧ S.coord.point 0 = c₀.point 0 ∧
          ∀ {Δ' : MultiAnalyticData D} (S' : TripleSetup Δ' J K V T), S'.HasSplitNecks := by
  obtain ⟨h₁, hh₁, hthin⟩ := exists_isThin_thinCircles
  obtain ⟨h₂, hh₂, hdiscs⟩ := exists_hasConfinedDiscs_thin
  obtain ⟨h, h0, hle⟩ : ∃ h > 0, h ≤ min (1 / 8) (min h₁ h₂) := ⟨_, by positivity, le_rfl⟩
  have h1 : h ≤ 1 / 8 := hle.trans (min_le_left _ _)
  obtain ⟨J, K, F, hJP, hJQ, hF, hS⟩ := exists_tripleSetup Δ hk hN hN' hP hQ h0 h1
  refine ⟨J, K, F, hJP, hJQ, hF, fun c₀ h₀ hc₀ => ?_⟩
  obtain ⟨q, R, hq, S, l, hl, hp⟩ := hS c₀ h₀ hc₀
  have hT : (thinCircles h0 h1 hq).IsThinTriple :=
    ⟨hthin h0 h1 hq (hle.trans ((min_le_right _ _).trans (min_le_left _ _))), h, R, q, h0, h1, hq,
      rfl⟩
  refine ⟨_, S, l, hT, hl, hp, fun S => ?_⟩
  have hconf := hdiscs h0 h1 hq S (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) hk N hN'
  have hconf' := S.hasConfinedTriangles hk hN hT.hasOldTriangles hT.toIsThin fun x y v => by
    unfold thinCircles
    dsimp only
    split_ifs <;> norm_num
  obtain ⟨B, C, O, hO, hξ, hneck⟩ := S.hasNeckTriples
  refine ⟨B, C, O, ?_⟩
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < 2 * (thinCircles h0 h1 hq).radius :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [(thinCircles h0 h1 hq).radius_pos]))
  filter_upwards [hρ, hneck,
    (S.eventually_hasSplitDiscs hk hN' hO hξ hT.hasSimpleDiscs hconf).curry,
    (TripleSetup.eventually_hasSplitTriangles (hasNearTriangles_thinCircles h0 h1 hq) hk hN hO hξ
      hconf').curry] with ρ hρ hn hd ht
  filter_upwards [hn, hd, ht] with t ⟨χ, c, hc, hdis, β, Δ', J', K', Θ, hn⟩ hd ht
  exact ⟨hρ, χ, c, hc, hdis, β, Δ', J', K', Θ, hn, hd.2 _ _ _ _ _ _ _ _ _ hn,
    ht.2 _ _ _ _ _ _ _ _ _ hn⟩

/-- **Long necks with a thin triple** exist over two given paths in the region of the basepoint, and
all of them with small parameters are split. -/
theorem exists_thinNecks :
    ∃ (T : MarkedCircles) (J : Fin 3 → Fin 3 → D.PathOn) (K : D.FamilyOn)
      (S : TripleSetup Δ J K V T) (B : ℝ) (C : ℝ≥0) (O : Set (SymmetricProductSpace D.Surface D.d)),
      T.IsThinTriple ∧ J 1 2 = P ∧ J 0 2 = Q ∧
      (∀ m, D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (S.coord.point 0)) ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ρ < 2 * T.radius ∧
        ∃ χ c hc hdis β Δ' J' K' Θ, IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ ∧
          HasSplitDiscs S hc hdis J' Θ ∧ HasSplitTriangles S hc hdis K' Θ := by
  obtain ⟨J, K, F, hJP, hJQ, hF, hS⟩ := exists_finite_thinNecks Δ hk hN hN' hP hQ
  obtain ⟨c₀, h₀, hc₀, hm⟩ := exists_isQuietDisc Δ ⟨0, hk ▸ one_pos⟩ hF
  obtain ⟨T, S, l, hT, -, hp, hS⟩ := hS c₀ h₀ hc₀
  obtain ⟨B, C, O, hev⟩ := hS S
  refine ⟨T, J, K, S, B, C, O, hT, hJP, hJQ, fun m => ?_, hev⟩
  rw [hp, ← connectedComponentIn_eq hm, (Fin.subsingleton_iff_le_one.2 hk.le).elim m]
  exact mem_connectedComponentIn (D.w_notMem_familySet _)

end FurtherProofs.NeckTriangles

end
