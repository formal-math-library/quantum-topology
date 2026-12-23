/-
The two-handle that cancels a one-handle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckCancellation
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinNecks
import Canon.Lemmas.FurtherProofs.NeckTriangles.Loops.Proofs.ModelLoops
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.GuardedBounds

/-!
# Cancelling handles

A one-handle connects the surface to a torus with a pair of thin circles, which cross twice.  A
third thin circle cancels it: it crosses each of the two once.  So the two-handle along it returns
to the old three-manifold.  Its map is onto up to homotopy, and the action of a loop across the neck
makes up what it leaves out.

## Main results

* `FurtherProofs.FloerNaturality.exists_splitsOff`: the map of the cancelling two-handle.
* `FurtherProofs.FloerNaturality.IsProductSetting.splitsOff_of_isUpperMap`: other regular paths.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open scoped NNReal ENNReal Real

noncomputable section

namespace FurtherProofs

open NeckTriangles

namespace FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}

section Paths

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k} {i j l : Fin N}
  {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
  (H : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₃)

/-- **Other regular paths**: a change of the upper circles splits off the action of a loop at all
regular paths when it does so at some. -/
theorem IsProductSetting.splitsOff_of_isUpperMap {ι : Type*} [Fintype ι] {q : ι → D.Surface}
    (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e) {P P' R R' : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j H.ne.1 P) (hP' : Δ.IsRegularPath 3 i j H.ne.1 P')
    (hR : Δ.IsRegularPath 3 i l H.ne.2.2 R) (hR' : Δ.IsRegularPath 3 i l H.ne.2.2 R')
    {φ φ' : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f H.ne.2.1 P R φ) (hφ' : IsUpperMap Δ m f H.ne.2.1 P' R' φ')
    (h : SplitsOff (lowerLevel (ZMod 2) S₁ f.levels) (pathDifferential m f S₁ P)
      (loopMap m f S₁ q P) (lowerLevel (ZMod 2) S₃ f.levels) (pathDifferential m f S₃ R) φ) :
    SplitsOff (lowerLevel (ZMod 2) S₁ f.levels) (pathDifferential m f S₁ P')
      (loopMap m f S₁ q P') (lowerLevel (ZMod 2) S₃ f.levels) (pathDifferential m f S₃ R') φ' := by
  obtain ⟨A, hA⟩ := exists_joining S₁ hP hP'
  obtain ⟨C, hC⟩ := exists_joining S₃ hR hR'
  obtain ⟨hA', hA''⟩ := H.fst.isEquivariantChainMap_joiningMap (m := m) H.one hA
  obtain ⟨hC', hC''⟩ := H.top.isEquivariantChainMap_joiningMap (m := m) H.one hC
  exact h.of_square (.of_bijective hA' hA'') (.of_bijective hC' hC'')
    (hφ'.areHomotopicAt H hP' hR' hφ').1 (hφ.comp_joining H hP hR hP' hR' hφ' hA hC)
    (H.fst.isEquivariantChainMap_loopMap H.one hP hq) (H.fst.comp_loopMap H.one hP hP' hq hA)

omit H in
/-- A change of the upper circles has maps at all regular paths. -/
theorem IsUpperMap.exists_isUpperMap {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    {P P' R R' : D.PathOn} {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hP : Δ.IsRegularPath 3 i j hij P')
    (hR : Δ.IsRegularPath 3 i l hil R') :
    ∃ φ' : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2),
      IsUpperMap Δ m f hjl P' R' φ' := by
  obtain ⟨Q, θ, -, hQ, hθ, -⟩ := hφ
  obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
  have := isUpperMap_rightProduct (m := m) (f := f) (S₁ := S₁) (S₃ := S₃) hij hjl hK
    (by rwa [trianglePaths_snd _ _ _ hij]) (by rwa [trianglePaths_snd _ _ _ hij])
  rw [trianglePaths_fst _ _ _ hjl, trianglePaths_top] at this
  exact ⟨_, this⟩

end Paths

variable {D : MultiDiagram 3} (m : Fin D.k)

/-- **The two-handle that cancels a one-handle.** -/
theorem exists_splitsOff (hk : D.k = 1) (hD : D.IsAdmissible)
    (hrel : ∀ a ∈ ({1, 2} : Set (Fin 3)), ∀ b ∈ ({1, 2} : Set (Fin 3)),
      AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b)) :
    ∃ (η R : ℝ) (z : Fin 3 → ℂ) (h0 : 0 < η) (h1 : η ≤ 1 / 8) (hz : IsThinMarking η z R)
      (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
      (Δ : MultiAnalyticData (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem)),
      D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (c.point 0) ∧
      let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem
      ∀ P R φ, Δ.IsRegularPath 3 0 1 (by decide) P → Δ.IsRegularPath 3 0 2 (by decide) R →
        IsUpperMap (i := 0) (j := 1) (l := 2) (S₁ := torsionGenerators M m 0 1)
          (S₃ := torsionGenerators M m 0 2) Δ m f (by decide) P R φ →
        SplitsOff (lowerLevel (ZMod 2) (torsionGenerators M m 0 1) f.levels)
          (pathDifferential (D := M) m f (torsionGenerators M m 0 1) P)
          (loopMap (D := M) m f (torsionGenerators M m 0 1)
            ![newMap c (AngleTorus.proj (z 1)), oldMap c (D.w m)] P)
          (lowerLevel (ZMod 2) (torsionGenerators M m 0 2) f.levels)
          (pathDifferential (D := M) m f (torsionGenerators M m 0 2) R) φ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hmem : ∀ b ∈ ({1, 2} : Set (Fin 3)), 0 ≠ b := by
    rintro b (rfl | rfl)
    exacts [h01, h02]
  have hguard := fun b hb W => hasDomainGuard_of_isAdmissible hk m (hmem b hb) hD
    (blockDomains_mono (subset_univ {1, 2})) W subset_rfl
  have H : IsHalfSetting D m f 0 {1, 2} (torsionGenerators D m 0) :=
    ⟨hk, hmem, isSide_of_isAdmissible hD hrel, fun b _ => isClassClosed_torsionGenerators m,
      fun b hb => hguard b hb _, fun _ b hb => hguard b hb _⟩
  obtain ⟨Δ₀⟩ := D.nonempty_multiAnalyticData
  obtain ⟨N, hN, hN'⟩ := exists_lowBounds_torsion hk m H.side.isBlock hD
  obtain ⟨P₀, hP₀⟩ := exists_regularPath Δ₀ h12
  obtain ⟨R₀, hR₀⟩ := exists_regularPath Δ₀ h02
  obtain ⟨T, J, K, S, B, C, O, hT, -, -, hw, hev⟩ := exists_thinNecks Δ₀ hk hN hN' hP₀ hR₀
  obtain ⟨ρ, hev⟩ := hev.exists
  obtain ⟨t, hρ, χ, c, hc, hdis, β, Δ, J', K', Θ, h, hd, hs⟩ := hev.exists
  obtain ⟨τ, hτ⟩ := hT.exists_degree (i := 0) (j := 1) (by decide)
  obtain ⟨τ', hτ'⟩ := hT.exists_degree (i := 0) (j := 2) (by decide)
  have h₁ := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
    (by decide) hτ
  have h₃ := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
    (by decide) hτ'
  obtain ⟨η, R, z, h0, h1, hz, rfl⟩ := hT.exists_eq
  have hw := h.point_eq ▸ hw m
  refine ⟨η, R, z, h0, h1, hz, c, hc, hdis, Δ, hw, fun P' R' φ hP' hR' hφ => ?_⟩
  let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem
  -- a generator of the two related families
  obtain ⟨θ, hθ⟩ := H.side.exists_isTopGenerator hk h12 (by simp) (by simp) hP₀
  obtain ⟨x⟩ : Nonempty (D.Generator 1 2) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    obtain ⟨_, _, _, _, htop⟩ := exists_isTopCycle_torsionPart h12 hθ
    exact htop.notMem_range ⟨0, Finsupp.ext fun p => isEmptyElim p.1.1⟩
  have H' := isProductSetting_thinCircles hk m hD (H.side.isBlock 2 (by simp) 1 (by simp)) x h0 h1
    hz Δ f .minus f
  have hev := h.eventually_splitsOff hs hd hT hρ hN hN' (fun i j hij x hx y hxy =>
    ((isClassClosed_torsionGenerators m hij.ne) x y hxy).1 hx) rfl h₁ h₃ H (fun y hy _ _ ⟨ψ⟩ =>
      mem_torsionGenerators_iff hk m h01 h12 h02 H.side.isBlock (by simp) (by simp) hy ψ) H' hw
  obtain ⟨A, hA, E, hE, hAE⟩ := eventually_prod_iff.1 hev
  obtain ⟨P, hP, hPA⟩ := ((frequently_isRegularPath Δ h01 (h.path 0 1 (by decide))).and_eventually
    hA).exists
  obtain ⟨R, hR, hRE⟩ := ((frequently_isRegularPath Δ h02 (h.path 0 2 (by decide))).and_eventually
    hE).exists
  obtain ⟨ψ, hψ⟩ := hφ.exists_isUpperMap hP hR
  exact H'.splitsOff_of_isUpperMap (notMem_familySet_thinCircles h0 h1 hz 1 m) hP hP' hR hR' hψ hφ
    (hAE hPA hRE hP hR ψ hψ)

end FloerNaturality

end FurtherProofs

end
