/-
Continuation maps of a vertex, read over a marked surface.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.StripFamilies
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CarriedData
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ReadingMap

/-!
# Continuation maps read over a marked surface

A regular family over the strip between two paths of a vertex is read over the marked surface of a
reading as a joining of the two paths there.  So the continuation maps of the vertex are those of
its readings.

## Main results

* `FurtherProofs.FloerNaturality.IsPair.exists_joining`: families over the strip.
* `FurtherProofs.FloerNaturality.IsReading.exists_joining_of_isStripFamily`: the maps of families.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Strips

variable {X : BasedThreeManifold} {B : AnalyticDiagram X.orientation} {hd : 0 < B.genus + 1 - 1}
  {a b : Fin (B.genus + 1 - 1) → Circle → B.Surface} (h : IsPair hd a b)
  {D : AnalyticDiagram X.orientation} {Z : MarkedSurface B.Surface} {k : Z.Carrier ≃ₜ D.Surface}

/-- **Families over the strip are read over a marked surface**: a family between two paths of a
diagram whose strips are cut out transversally gives a joining of the corresponding paths over the
marked surface with the same counts. -/
theorem IsPair.exists_joining (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k.symm)
    (hb : k (Z.map B.basepoint) = D.basepoint)
    (hl : (range fun i => range (k ∘ Z.map ∘ a i)) = range (range ∘ D.lower))
    (hu : (range fun i => range (k ∘ Z.map ∘ b i)) = range (range ∘ D.upper))
    [Fact (1 ≤ (3 : ℝ≥0∞))] {S : Set (markedDiagram h.diagram Z).Generator}
    {J₀ J₁ : (markedDiagram h.diagram Z).target.Path h.diagram.d} {J₀' J₁' : D.StructurePath}
    (h₀ : IntertwinesPaths k J₀ J₀') (h₁ : IntertwinesPaths k J₁ J₁')
    (hr₀ : IsLowRegular (D := markedDiagram h.diagram Z) 3 S J₀)
    (hr₁ : IsLowRegular (D := markedDiagram h.diagram Z) 3 S J₁) {T : ℝ}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J₀'
      J₁' T K)
    (ht : IsTransverseStripFamily K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :
    ∃ (A : AnalyticData h.diagram) (N : ℝ → (markedDiagram h.diagram Z).target.Path h.diagram.d)
      (R : ℝ), IsLowRegularJoining (markedData (D := h.diagram) Z A) 3 S N J₀ J₁ R ∧
      ∀ {x y x' y'}, Carries k x x' → Carries k y y' → ∀ z n,
        continuationCount (range ∘ (markedDiagram h.diagram Z).lower)
            (range ∘ (markedDiagram h.diagram Z).upper) z (fun s t => N t s) x y n =
          continuationCount (range ∘ D.lower) (range ∘ D.upper) (k z) K x' y' n := by
  have hg := genus_pos_of_range_eq hd hl
  obtain ⟨A', -, hA'⟩ := exists_carriedData (D := AnalyticBridge.pointed D hg)
    (Q := markedDiagram h.diagram Z) (k := k) hk hl hu (fun _ => ⟨0, hb.symm⟩)
    (AnalyticBridge.data D hg)
  obtain ⟨A, hA⟩ := exists_markedData_isPath_iff (D := h.diagram) Z A'
  obtain ⟨K', hK', ht', hc⟩ := hA' h₀ h₁ hK ht
  obtain ⟨N, R, hN, hNK⟩ := exists_isLowRegularJoining_of_isStripFamily A' (by norm_num)
    ENNReal.ofNat_ne_top hr₀ hr₁ hK' fun x _ y _ φ u hu => ht' x.1 x.2 y.1 y.2 φ u hu
  refine ⟨A, N, R, ⟨hN.joins, fun t => (hA _).2 (hN.isPath t), hN.bot, hN.top, hN.members⟩,
    fun {x y x' y'} hx hy z n => Eq.trans ?_ (hc hx hy z n)⟩
  unfold continuationCount
  simp only [continuationModuli_congr (K := fun s t => N t s) (K' := K') hNK]

end Strips

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {B : AnalyticDiagram X.orientation} {hd : 0 < B.genus + 1 - 1}
  {a b : Fin (B.genus + 1 - 1) → Circle → B.Surface}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {h : IsPair hd a b} {n : FloerVertex X f s} {Z : MarkedSurface B.Surface}
  {r r' : PathDatum (h.generators s) Z} {k : Z.Carrier ≃ₜ n.diagram.Surface}

/-- **Continuation maps are read over a marked surface**: the map of complexes of a regular family
over the strip between two paths of a vertex is the map of a joining of the two paths over the
marked surface, up to homotopy. -/
theorem IsReading.exists_joining_of_isStripFamily {J : n.diagram.StructurePath}
    {hJ : J ∈ GenericPaths n.diagram} {T : ℝ}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct)}
    {K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct}
    (hK : IsStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.marked
      n.diagram.nearDiagonal n.diagram.metric U n.path J T K)
    (hreg : IsRegularStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) K) {φ}
    (hhom : n.AreHomotopic { n with path := J, mem_generic := hJ } φ
      (continuationChainMap n.diagram f s K)) (H : IsReading s h n Z r k)
    (H' : IsReading s h { n with path := J, mem_generic := hJ } Z r' k) :
    ∃ (A : AnalyticData h.diagram) (N : ℝ → (markedDiagram h.diagram Z).target.Path h.diagram.d)
      (T : ℝ), IsLowRegularJoining (markedData (D := h.diagram) Z A) 3
        (markedGenerator h.diagram Z '' h.generators s) N r.2.1 r'.2.1 T ∧
      AreEquivariantlyHomotopic n.chainU n.chainDifferential
        (lowerLevel (ZMod 2) (h.generators s) f.levels)
        (levelDifferential (markedCount (D := h.diagram) 0 (h.generators s) Z r'.2.1) f.levels)
        (readingMap s h { n with path := J, mem_generic := hJ } (k ∘ Z.map) ∘ₗ φ)
        (levelMap (markedStrips (D := h.diagram) 0 (h.generators s) Z N) f.levels ∘ₗ
          readingMap s h n (k ∘ Z.map)) := by
  obtain ⟨A, N, R, hN, hc⟩ := h.exists_joining (S := markedGenerator h.diagram Z '' h.generators s)
    H.holomorphic H.basepoint H.lower H.upper H.path H'.path r.2.2.2 r'.2.2.2 hK hreg.1
  obtain ⟨e, he⟩ := H.exists_equiv
  have h0 := levelMap_pointCoefficient_equiv e he f.levels
  have hcar : ∀ x, Carries k (markedGenerator h.diagram Z (e x)).1 x.1.1 := fun x => by
    obtain ⟨p, σ, hp, hq⟩ := (he x _).2 rfl
    exact ⟨Z.map ∘ p, σ, (symmetricMap_mk Z.map p).symm.trans (congrArg _ hp), hq⟩
  have hrel : levelMap (markedStrips (D := h.diagram) 0 (h.generators s) Z N) f.levels ∘ₗ
      readingMap s h n (k ∘ Z.map) = readingMap s h { n with path := J, mem_generic := hJ }
        (k ∘ Z.map) ∘ₗ continuationChainMap n.diagram f s K := by
    rw [continuationChainMap_eq_levelMap]
    exact (congrArg (_ ∘ₗ ·) h0).trans ((levelMap_comp_lmapDomain e e (fun x y i =>
      (hc (hcar x) (hcar y) _ i).trans (congrArg (fun z => continuationCount _ _ z K _ _ i)
        H.basepoint)) f.levels).trans (congrArg (· ∘ₗ _) h0.symm))
  exact ⟨A, N, R, hN, hrel ▸ hhom.comp_left H'.isEquivariantChainMap.1⟩

end FurtherProofs.FloerNaturality
