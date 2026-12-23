/-
Continuation maps are the same over biholomorphic marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.CornerRules
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CarriedData
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CopiedPaths

/-!
# Continuation maps of copies

The complexes of a path and of its copy over a biholomorphic marked surface are the same, and so are
the continuation maps between two paths and between their copies.

## Main results

* `FurtherProofs.FloerNaturality.IsCopy.isEquivariantChainMap_id`: the complexes.
* `FurtherProofs.FloerNaturality.pathIso_comp_of_isCopy`: the continuation maps.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {Z Z' : MarkedSurface D.Surface} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {S : Set D.Generator} (m : Fin D.k) {f : Flavour}

/-- **The complexes of copies are the same**: the identity of the chains is a chain map. -/
theorem IsCopy.isEquivariantChainMap_id {r : PathDatum S Z} {r' : PathDatum S Z'}
    (h : IsCopy r.2.1 r'.2.1) : IsEquivariantChainMap (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S Z r.2.1) f.levels) (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S Z' r'.2.1) f.levels) LinearMap.id := by
  rw [h.markedCount_eq m S]
  exact IsEquivariantChainMap.id

/-- Two paths and their copies have joinings with the same counts of strips. -/
theorem exists_joinings_of_isCopy {A : AnalyticData D} {r q : LowPath A 3 S Z}
    {r' q' : LowPath A 3 S Z'} (h : IsCopy r.1 r'.1) (h' : IsCopy q.1 q'.1) :
    ∃ (B : AnalyticData D) (N : ℝ → (markedDiagram D Z).target.Path D.d) (T : ℝ)
      (N' : ℝ → (markedDiagram D Z').target.Path D.d) (T' : ℝ),
      IsLowRegularJoining (markedData Z B) 3 (markedGenerator D Z '' S) N r.1 q.1 T ∧
      IsLowRegularJoining (markedData Z' A) 3 (markedGenerator D Z' '' S) N' r'.1 q'.1 T' ∧
      markedStrips m S Z N = markedStrips m S Z' N' := by
  obtain ⟨N', hN', ht⟩ := exists_isLowRegularJoining (markedData Z' A) (by norm_num)
    ENNReal.ofNat_ne_top r'.2.2 q'.2.2 r'.2.1 q'.2.1
  have hc : ∀ c : Fin D.d → Circle → D.Surface,
      (range fun i => range (copyMap Z Z' ∘ Z.map ∘ c i)) = range (range ∘ fun i => Z'.map ∘ c i) :=
    fun c => congrArg range (funext fun i => congrArg range (funext fun t => copyMap_map (c i t)))
  obtain ⟨A', -, hA'⟩ := exists_carriedData (D := markedDiagram D Z') (Q := markedDiagram D Z)
    (k := copyMap Z Z') h.holomorphic (hc D.lower) (hc D.upper)
    (fun i => ⟨i, (copyMap_map (D.w i)).symm⟩) (markedData Z' A)
  obtain ⟨B, hB⟩ := exists_markedData_isPath_iff (D := D) Z A'
  obtain ⟨K, hK, hKt, hcount⟩ := hA' h.intertwinesPaths h'.intertwinesPaths
    (isStripFamily_of_isPathJoining (markedData Z' A) hN'.joins hN'.isPath) ht
  obtain ⟨N, R, hN, hNK⟩ := exists_isLowRegularJoining_of_isStripFamily A' (by norm_num)
    ENNReal.ofNat_ne_top r.2.2 q.2.2 hK fun x _ y _ φ u hu => hKt x.1 x.2 y.1 y.2 φ u hu
  refine ⟨B, N, R, N', 1, ⟨hN.joins, fun t => (hB _).2 (hN.isPath t), hN.bot, hN.top, hN.members⟩,
    hN', funext fun x => funext fun y => funext fun n => ?_⟩
  have h₀ : continuationCount (range ∘ (markedDiagram D Z).lower)
      (range ∘ (markedDiagram D Z).upper) (Z.map (D.w m)) (fun s t => N t s)
      (markedGenerator D Z x).1 (markedGenerator D Z y).1 n =
        continuationCount (range ∘ (markedDiagram D Z).lower) (range ∘ (markedDiagram D Z).upper)
          (Z.map (D.w m)) K (markedGenerator D Z x).1 (markedGenerator D Z y).1 n := by
    unfold continuationCount
    simp only [continuationModuli_congr (K := fun s t => N t s) (K' := K) hNK]
  exact h₀.trans ((hcount (carries_markedGenerator x.1) (carries_markedGenerator y.1) _ n).trans
    (congrArg (fun z => continuationCount _ _ z _ _ _ n) (copyMap_map (D.w m))))

variable (hk : D.k = 1) (hS : IsDiscSetting D f S)

/-- **Continuation maps are the same over biholomorphic marked surfaces.** -/
theorem pathIso_comp_of_isCopy {r q : PathDatum S Z} {r' q' : PathDatum S Z'}
    (h : IsCopy r.2.1 r'.2.1) (h' : IsCopy q.2.1 q'.2.1) :
    (pathIso m f hk hS r q).hom ≫
        VariableComplex.homMk (C := lowComplex m f S Z q.2.1) (C' := lowComplex m f S Z' q'.2.1)
          (LinearMap.id (R := ZMod 2) (M := S × f.levels →₀ ZMod 2))
          (h'.isEquivariantChainMap_id m) =
      VariableComplex.homMk (C := lowComplex m f S Z r.2.1) (C' := lowComplex m f S Z' r'.2.1)
          (LinearMap.id (R := ZMod 2) (M := S × f.levels →₀ ZMod 2))
          (h.isEquivariantChainMap_id m) ≫
        (pathIso m f hk hS r' q').hom := by
  have key : ∀ {r q : PathDatum S Z} {r' q' : PathDatum S Z'} (h : IsCopy r.2.1 r'.2.1)
      (h' : IsCopy q.2.1 q'.2.1) (A : AnalyticData D), (markedData Z A).IsPath r.2.1 →
      (markedData Z A).IsPath q.2.1 →
      (pathIso m f hk hS r q).hom ≫
          VariableComplex.homMk (C := lowComplex m f S Z q.2.1) (C' := lowComplex m f S Z' q'.2.1)
            (LinearMap.id (R := ZMod 2) (M := S × f.levels →₀ ZMod 2))
            (h'.isEquivariantChainMap_id m) =
        VariableComplex.homMk (C := lowComplex m f S Z r.2.1) (C' := lowComplex m f S Z' r'.2.1)
            (LinearMap.id (R := ZMod 2) (M := S × f.levels →₀ ZMod 2))
            (h.isEquivariantChainMap_id m) ≫
          (pathIso m f hk hS r' q').hom := by
    intro r q r' q' h h' A hr hq
    obtain ⟨B, N, T, N', T', hN, hN', e⟩ := exists_joinings_of_isCopy m (A := A)
      (r := ⟨r.2.1, hr, r.2.2.2⟩) (q := ⟨q.2.1, hq, q.2.2.2⟩)
      (r' := ⟨r'.2.1, h.isPath hr, r'.2.2.2⟩) (q' := ⟨q'.2.1, h'.isPath hq, q'.2.2.2⟩) h h'
    rw [pathIso_hom_eq (hk := hk) (hS := hS) (r := r) (r' := q) hN,
      pathIso_hom_eq (hk := hk) (hS := hS) (r := r') (r' := q') hN']
    have e' : LinearMap.id ∘ₗ levelMap (markedStrips m S Z N) f.levels =
        levelMap (markedStrips m S Z' N') f.levels ∘ₗ LinearMap.id :=
      (LinearMap.id_comp _).trans ((congrArg (levelMap · f.levels) e).trans
        (LinearMap.comp_id _).symm)
    have hφ := ((h'.isEquivariantChainMap_id m).comp
      (isEquivariantChainMap_joining (m := m) hk hS hN).1).homotopic
    exact (VariableComplex.homMk_eq_iff _ _).2 (Eq.subst (motive := fun ψ =>
      AreEquivariantlyHomotopic _ _ _ _ (LinearMap.id ∘ₗ levelMap (markedStrips m S Z N) _) ψ)
      e' hφ)
  obtain ⟨P, hP, hr, hq, -⟩ := exists_common S Z r.1 q.1 q.1
  obtain ⟨P', hPP⟩ := h.exists_isCopy P
  let c : PathDatum S Z := ⟨r.1, P, hr, hP⟩
  let c' : PathDatum S Z' := ⟨r.1, P', hPP.isPath hr, hPP.isLowRegular hP⟩
  have h₁ := key (r := r) (q := c) (r' := r') (q' := c') h hPP r.1 r.2.2.1 hr
  have h₂ := key (r := c) (q := q) (r' := c') (q' := q') hPP h' q.1 hq q.2.2.1
  rw [← pathIso_trans m f hk hS r c q, ← pathIso_trans m f hk hS r' c' q', Iso.trans_hom,
    Iso.trans_hom, Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]

end FurtherProofs.FloerNaturality
