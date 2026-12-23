/-
The two-handle that a three-handle cancels.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.CancellingHandles
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckComplements
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TurnedBounds

/-!
# Two-handles that three-handles cancel

Connect the surface to a torus with a pair of circles that cross once, and replace one of them by a
thin translate of the other one.  This two-handle adds the product of a circle and a sphere, and a
three-handle removes it again.  The map of the two-handle is injective up to homotopy, and the
action of a loop across the neck sees what its image leaves out.

## Main results

* `FurtherProofs.FloerNaturality.exists_isComplement`: the map of the two-handle.
* `FurtherProofs.FloerNaturality.IsProductSetting.isComplement_of_isUpperMap`: other regular
  paths.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open scoped NNReal ENNReal Real

noncomputable section

namespace FurtherProofs

open NeckTriangles

namespace FloerNaturality

/-- The torsion generators of a pair in the other order. -/
theorem swapSet_torsionGenerators {N : ℕ} {D : MultiDiagram N} {i j : Fin N} (m : Fin D.k)
    (hij : i ≠ j) : swapSet (torsionGenerators D m i j) = torsionGenerators D m j i :=
  Set.ext fun _ => swapGenerator_mem_torsionGenerators_iff m hij.symm

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}

/-- **Other regular paths**: the image of a change of the upper circles complements the action of a
loop at all regular paths when it does so at some. -/
theorem IsProductSetting.isComplement_of_isUpperMap {N : ℕ} {D : MultiDiagram N}
    {Δ : MultiAnalyticData D} {m : Fin D.k} {i j l : Fin N} {S₁ : Set (D.Generator i j)}
    {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₃) {ι : Type*} [Fintype ι]
    {q : ι → D.Surface} (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e) {P P' R R' : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j H.ne.1 P) (hP' : Δ.IsRegularPath 3 i j H.ne.1 P')
    (hR : Δ.IsRegularPath 3 i l H.ne.2.2 R) (hR' : Δ.IsRegularPath 3 i l H.ne.2.2 R')
    {φ φ' : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f H.ne.2.1 P R φ) (hφ' : IsUpperMap Δ m f H.ne.2.1 P' R' φ')
    (h : IsComplement (lowerLevel (ZMod 2) S₁ f.levels) (pathDifferential m f S₁ P)
      (lowerLevel (ZMod 2) S₃ f.levels) (pathDifferential m f S₃ R) (loopMap m f S₃ q R) φ) :
    IsComplement (lowerLevel (ZMod 2) S₁ f.levels) (pathDifferential m f S₁ P')
      (lowerLevel (ZMod 2) S₃ f.levels) (pathDifferential m f S₃ R') (loopMap m f S₃ q R') φ' := by
  obtain ⟨A, hA⟩ := exists_joining S₁ hP hP'
  obtain ⟨C, hC⟩ := exists_joining S₃ hR hR'
  obtain ⟨hA', hA''⟩ := H.fst.isEquivariantChainMap_joiningMap (m := m) H.one hA
  obtain ⟨hC', hC''⟩ := H.top.isEquivariantChainMap_joiningMap (m := m) H.one hC
  exact h.of_square (.of_bijective hC' hC'') (.of_bijective hA' hA'')
    (hφ'.areHomotopicAt H hP' hR' hφ').1 (hφ.comp_joining H hP hR hP' hR' hφ' hA hC).symm
    (H.top.isEquivariantChainMap_loopMap H.one hR hq)
    (H.top.isEquivariantChainMap_loopMap H.one hR' hq) (H.top.comp_loopMap H.one hR hR' hq hC)

variable {D : MultiDiagram 3} (m : Fin D.k)

/-- **The two-handle that a three-handle cancels.** -/
theorem exists_isComplement (hk : D.k = 1) (hD : D.IsAdmissible)
    (hrel : ∀ a ∈ ({0, 2} : Set (Fin 3)), ∀ b ∈ ({0, 2} : Set (Fin 3)),
      AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b)) :
    ∃ (η R : ℝ) (z : Fin 3 → ℂ) (h0 : 0 < η) (h1 : η ≤ 1 / 8) (hz : IsThinMarking η z R)
      (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
      (Δ : MultiAnalyticData (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem)),
      D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (c.point 0) ∧
      let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem
      ∀ P R φ, Δ.IsRegularPath 3 1 2 (by decide) P → Δ.IsRegularPath 3 1 0 (by decide) R →
        IsUpperMap (i := 1) (j := 2) (l := 0) (S₁ := torsionGenerators M m 1 2)
          (S₃ := torsionGenerators M m 1 0) Δ m f (by decide) P R φ →
        IsComplement (lowerLevel (ZMod 2) (torsionGenerators M m 1 2) f.levels)
          (pathDifferential (D := M) m f (torsionGenerators M m 1 2) P)
          (lowerLevel (ZMod 2) (torsionGenerators M m 1 0) f.levels)
          (pathDifferential (D := M) m f (torsionGenerators M m 1 0) R)
          (loopMap (D := M) m f (torsionGenerators M m 1 0)
            ![newMap c (AngleTorus.proj (z 1)), oldMap c (D.w m)] R) φ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hmem : ∀ b ∈ ({0, 2} : Set (Fin 3)), 1 ≠ b := by
    rintro b (rfl | rfl)
    exacts [h01.symm, h12]
  have hguard := fun b hb W => hasDomainGuard_of_isAdmissible hk m (hmem b hb) hD
    (blockDomains_mono (subset_univ {0, 2})) W subset_rfl
  have H : IsHalfSetting D m f 1 {0, 2} (torsionGenerators D m 1) :=
    ⟨hk, hmem, isSide_of_isAdmissible hD hrel, fun b _ => isClassClosed_torsionGenerators m,
      fun b hb => hguard b hb _, fun _ b hb => hguard b hb _⟩
  obtain ⟨Δ₀⟩ := D.nonempty_multiAnalyticData
  obtain ⟨N, hN, hN'⟩ := exists_lowBounds_torsion_of_last hk m H.side.isBlock hD
  obtain ⟨P₀, hP₀⟩ := exists_regularPath Δ₀ h12
  obtain ⟨R₀, hR₀⟩ := exists_regularPath Δ₀ h02
  obtain ⟨T, J, K, S, B, C, O, hT, -, -, hw, hev⟩ := exists_thinNecks Δ₀ hk hN hN' hP₀ hR₀
  obtain ⟨ρ, hev⟩ := hev.exists
  obtain ⟨t, hρ, χ, c, hc, hdis, β, Δ, J', K', Θ, h, hd, hs⟩ := hev.exists
  obtain ⟨η, R, z, h0, h1, hz, rfl⟩ := hT.exists_eq
  have hw := h.point_eq ▸ hw m
  refine ⟨η, R, z, h0, h1, hz, c, hc, hdis, Δ, hw, fun P' R' φ hP' hR' hφ => ?_⟩
  let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem
  -- a generator of the two related families
  obtain ⟨θ, hθ⟩ := H.side.exists_isTopGenerator hk h02.symm (by simp) (by simp)
    (isRegularPath_reverse hR₀)
  obtain ⟨x⟩ : Nonempty (D.Generator 2 0) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    obtain ⟨_, _, _, _, htop⟩ := exists_isTopCycle_torsionPart h02.symm hθ
    exact htop.notMem_range ⟨0, Finsupp.ext fun p => isEmptyElim p.1.1⟩
  have H' := (isProductSetting_thinCircles_first (hc := hc) (hdis := hdis) hk m hD
    (H.side.isBlock 2 (by simp) 0 (by simp)) x h0 h1 hz Δ .minus f f).turn id
  rw [swapSet_torsionGenerators (D := M) m h12.symm, swapSet_torsionGenerators (D := M) m h01] at H'
  have hev := h.eventually_isComplement hs hd hT hρ hN hN' H (fun y hy _ _ ⟨ψ⟩ =>
    mem_torsionGenerators_iff hk m h12 h02.symm h01.symm H.side.isBlock (by simp) (by simp) hy ψ) H'
    hw
  obtain ⟨A, hA, E, hE, hAE⟩ := eventually_prod_iff.1 hev
  obtain ⟨R, hR, hRA⟩ := ((frequently_isRegularPath Δ h01 (h.path 0 1 (by decide))).and_eventually
    hA).exists
  obtain ⟨P, hP, hPE⟩ := ((frequently_isRegularPath Δ h12 (h.path 1 2 (by decide))).and_eventually
    hE).exists
  obtain ⟨ψ, hψ⟩ := hφ.exists_isUpperMap hP (isRegularPath_reverse hR)
  exact H'.isComplement_of_isUpperMap (notMem_familySet_thinCircles h0 h1 hz 1 m) hP hP'
    (isRegularPath_reverse hR) hR' hψ hφ (hAE hRA hPE hR hP ψ hψ)

end FloerNaturality

end FurtherProofs

end
